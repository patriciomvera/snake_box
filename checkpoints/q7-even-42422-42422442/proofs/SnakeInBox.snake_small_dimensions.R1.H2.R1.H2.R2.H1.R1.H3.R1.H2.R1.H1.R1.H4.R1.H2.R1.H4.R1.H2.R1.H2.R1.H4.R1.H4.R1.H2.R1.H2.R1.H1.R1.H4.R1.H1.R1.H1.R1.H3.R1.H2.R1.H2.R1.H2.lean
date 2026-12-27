import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s31335 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 774708756306296856) (lf 57349) (lf 57349)) (node (lf 103914386137229) (lf 711652309108768792) (lf 103914386137229) (lf 103914386137229)) (node (lf 40136939708425) (lf 14362001462) (lf 40136939708425) (lf 40136939708425)) (node (lf 139104127639725) (lf 1130534362313244752) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1122313) (lf 1134999476013858856) (lf 1122313) (lf 1122313)) (node (lf 57727112224777) (lf 9297942725255005323292) (lf 57727112224777) (lf 57727112224777)) (node (lf 12396644407632368042000) (lf 85221278908424) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 17114718399) (lf 74774576168968) (lf 17114718399) (lf 17114718399))) (node (node (lf 1171471) (lf 116559171977292) (lf 1171471) (lf 1171471)) (node (lf 7717969971) (lf 9298122870339612098590) (lf 7717969971) (lf 7717969971)) (node (lf 12691792317210438565960) (lf 1130512368053829652) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3195187) (lf 91270471270436) (lf 3195187) (lf 3195187))) (node (node (lf 117108525670547) (lf 711647909585862672) (lf 117108525670547) (lf 117108525670547)) (node (lf 4094009373) (lf 116559775957036) (lf 4094009373) (lf 4094009373)) (node (lf 1925349) (lf 891802896575283236) (lf 1925349) (lf 1925349)) (node (lf 3342691) (lf 891820484265033796) (lf 3342691) (lf 3342691)))) (node (node (node (lf 1597579) (lf 774708756574732316) (lf 1597579) (lf 1597579)) (node (lf 8191210140077751713934) (lf 7822203197156533583896) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 57730333745161) (lf 14227767372) (lf 57730333745161) (lf 57730333745161)) (node (lf 139654017663150) (lf 16845291624) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 84122371432581) (lf 1135001675037114412) (lf 84122371432581) (lf 84122371432581)) (node (lf 8633859947400709554314) (lf 9298122869240100470812) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1744981) (lf 891797947766325260) (lf 1744981) (lf 1744981)) (node (lf 3416479) (lf 675618015336906766) (lf 3416479) (lf 3416479))) (node (node (lf 783705509597364358) (lf 1144030864524427348) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 846776247694688404) (lf 98967321215016) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1826971) (lf 891797948437413910) (lf 1826971) (lf 1826971)) (node (lf 3522881) (lf 130853024677926) (lf 3522881) (lf 3522881))) (node (node (lf 7822230220957683957892) (lf 774698305845559312) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4228309023) (lf 1008901980485500974) (lf 4228309023) (lf 4228309023)) (node (lf 7852597349) (lf 1130512369261789222) (lf 7852597349) (lf 7852597349)) (node (lf 3211639) (lf 1071986461069115480) (lf 3211639) (lf 3211639)))) (node (node (node (lf 10000343173) (lf 1144021518205829148) (lf 10000343173) (lf 10000343173)) (node (lf 99517413531813) (lf 1143997876692156440) (lf 99517413531813) (lf 99517413531813)) (node (lf 59928820162629) (lf 138552827412566) (lf 59928820162629) (lf 59928820162629)) (node (lf 13724936101522781667380) (lf 81372987424776) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 2885787659) (lf 1135014320159031342) (lf 2885787659) (lf 2885787659)) (node (lf 1062952877763674276) (lf 9297933719155262193694) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 117112082825364) (lf 698140415144149006) (lf 117112082825364) (lf 117112082825364)) (node (lf 3408145) (lf 891790799464349710) (lf 3408145) (lf 3408145))) (node (node (lf 114908697043081) (lf 16912449603) (lf 114908697043081) (lf 114908697043081)) (node (lf 499763) (lf 7822203208151649861676) (lf 499763) (lf 499763)) (node (lf 794719) (lf 11141341222) (lf 794719) (lf 794719)) (node (lf 3408207) (lf 13959364688) (lf 3408207) (lf 3408207))) (node (node (lf 118208171532435) (lf 9371756716550672252944) (lf 118208171532435) (lf 118208171532435)) (node (lf 1728707) (lf 9298122879135705120814) (lf 1728707) (lf 1728707)) (node (lf 7047274567) (lf 936856485035114564) (lf 7047274567) (lf 7047274567)) (lf 3408255))) (node (node (node (lf 2617368583) (lf 10603749406) (lf 2617368583) (lf 2617368583)) (node (lf 88859811120682653817520134) (lf 9297870667660967264284) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7449862215) (lf 738675560167014408) (lf 7449862215) (lf 7449862215)) (node (lf 2072827) (lf 747672312719130632) (lf 2072827) (lf 2072827))) (node (node (lf 42334217805837) (lf 109955995164726) (lf 42334217805837) (lf 42334217805837)) (node (lf 855780147877691534) (lf 1008893184392478750) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 122060220809414) (lf 137998239596558) (lf 122060220809414) (lf 122060220809414)) (node (lf 3195173) (lf 107762206408726) (lf 3195173) (lf 3195173))) (node (node (lf 14161436819) (lf 9297843639466133225488) (lf 14161436819) (lf 14161436819)) (node (lf 2056383) (lf 954857684640120876) (lf 2056383) (lf 2056383)) (node (lf 1843297) (lf 1269864) (lf 1843297) (lf 1843297)) (node (lf 3391835) (lf 15838642284) (lf 3391835) (lf 3391835))) (node (node (lf 84122774184073) (lf 9298113855443775946768) (lf 84122774184073) (lf 84122774184073)) (node (lf 5839069255) (lf 116560312827956) (lf 5839069255) (lf 5839069255)) (node (lf 1621353597059530792) (lf 138001997561926) (lf 1621353597059530792) (lf 1621353597059530792)) (lf 810727102260609040)))) (node (node (node (node (lf 77978150488493595035746308) (lf 89620398653464) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 990895282651873420) (lf 7379454317788934766616) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 57730333745223) (lf 1144037459110920246) (lf 57730333745223) (lf 57730333745223)) (node (lf 130307833233580) (lf 130852286480472) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 40134926082057) (lf 783720897659125804) (lf 40134926082057) (lf 40134926082057)) (node (lf 11342766217) (lf 9371756723147742019612) (lf 11342766217) (lf 11342766217)) (node (lf 14027391120) (lf 698136016963354636) (lf 14027391120) (lf 14027391120)) (node (lf 2089185) (lf 90169349013516) (lf 2089185) (lf 2089185))) (node (node (lf 2080497671) (lf 622627) (lf 2080497671) (lf 2080497671)) (node (lf 1089970077883973778) (lf 138549069316126) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 778323) (lf 85222084116500) (lf 778323) (lf 778323)) (node (lf 3359031) (lf 11006574628) (lf 3359031) (lf 3359031))) (node (node (lf 117108525703317) (lf 86871082516496) (lf 117108525703317) (lf 117108525703317)) (node (lf 12685058205) (lf 9371909854331165917228) (lf 12685058205) (lf 12685058205)) (node (lf 1925351) (lf 90170356203556) (lf 1925351) (lf 1925351)) (node (lf 3260777) (lf 1062957271447437380) (lf 3260777) (lf 3260777)))) (node (node (node (lf 1089541) (lf 810737553593761820) (lf 1089541) (lf 1089541)) (node (lf 352291) (lf 9371729699350954491928) (lf 352291) (lf 352291)) (node (lf 114912455598217) (lf 1144031961552699468) (lf 114912455598217) (lf 114912455598217)) (node (lf 7852679251) (lf 138004547928172) (lf 7852679251) (lf 7852679251))) (node (node (lf 110512261111941) (lf 95668450803758) (lf 110512261111941) (lf 110512261111941)) (node (lf 7315234859) (lf 139648446742556) (lf 7315234859) (lf 7315234859)) (node (lf 48933972254741) (lf 137998105247756) (lf 48933972254741) (lf 48933972254741)) (node (lf 3547567) (lf 107761669537806) (lf 3547567) (lf 3547567))) (node (node (lf 1187857) (lf 14362894422) (lf 1187857) (lf 1187857)) (node (lf 65424633159703) (lf 7822320299542938452008) (lf 65424633159703) (lf 65424633159703)) (node (lf 2056395) (lf 137998776336406) (lf 2056395) (lf 2056395)) (node (lf 3227973) (lf 13154058308) (lf 3227973) (lf 3227973))) (node (node (lf 30238650343447) (lf 9371720687753653223440) (lf 30238650343447) (lf 30238650343447)) (node (lf 8523341855) (lf 900815588086579246) (lf 8523341855) (lf 8523341855)) (node (lf 7315693637) (lf 91269867831334) (lf 7315693637) (lf 7315693637)) (lf 3449251))) (node (node (node (lf 11074117765) (lf 810737553727979550) (lf 11074117765) (lf 11074117765)) (node (lf 125906229502117) (lf 117657945423896) (lf 125906229502117) (lf 125906229502117)) (node (lf 12249124497688531386436) (lf 139653010145376) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 69826975260727) (lf 107761266884616) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 9597722763) (lf 954862087988478004) (lf 9597722763) (lf 9597722763)) (node (lf 1062952877763625100) (lf 9371729702649489375262) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 48934106587159) (lf 738675560569667598) (lf 48934106587159) (lf 48934106587159)) (node (lf 3375389) (lf 82473304375316) (lf 3375389) (lf 3375389))) (node (node (lf 114358941237388) (lf 17047249022) (lf 114358941237388) (lf 114358941237388)) (node (lf 516123) (lf 9297942734051098345516) (lf 516123) (lf 516123)) (node (lf 8523604055) (lf 16845930564) (lf 8523604055) (lf 8523604055)) (node (lf 3293523) (lf 13959594064) (lf 3293523) (lf 3293523))) (node (node (lf 963857191877664914) (lf 1134986279256506384) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 46734412128261) (lf 138550143057966) (lf 46734412128261) (lf 46734412128261)) (node (lf 7449927719) (lf 107762542248004) (lf 7449927719) (lf 7449927719)) (lf 3539327))) (node (node (node (lf 4765048839) (lf 1144001175226966046) (lf 4765048839) (lf 4765048839)) (node (lf 8486285992611741450374) (lf 6420241642551826022428) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12322920488879407054862) (lf 1130511267736879112) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 2072701) (lf 8707745983091911983112) (lf 2072701) (lf 2072701))) (node (node (lf 95117487743115) (lf 123156241842230) (lf 95117487743115) (lf 95117487743115)) (node (lf 1071961176664227982) (lf 8265042151815214858270) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 122060220711062) (lf 1130534357884059662) (lf 122060220711062) (lf 122060220711062)) (node (lf 3326245) (lf 10067181590) (lf 3326245) (lf 3326245))) (node (node (lf 29139004465171) (lf 6346382602065745772560) (lf 29139004465171) (lf 29139004465171)) (node (lf 1400987) (lf 1144008871808253996) (lf 1400987) (lf 1400987)) (node (lf 193520556818520) (lf 15972810779) (lf 193520556818520) (lf 193520556818520)) (node (lf 3318163) (lf 747687704002871332) (lf 3318163) (lf 3318163))) (node (node (lf 84122707067016) (lf 138548129792016) (lf 84122707067016) (lf 84122707067016)) (node (lf 127008023060679) (lf 123157382692916) (lf 127008023060679) (lf 127008023060679)) (node (lf 16040960235) (lf 1130533262130511942) (lf 16040960235) (lf 16040960235)) (lf 107212048007184)))) (node (node (node (node (lf 1335429) (lf 10939990040) (lf 1335429) (lf 1335429)) (node (lf 10551960965571011592206) (lf 774702703892070424) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 57729796874309) (lf 13422395464) (lf 57729796874309) (lf 57729796874309)) (node (lf 1957999) (lf 10402840664) (lf 1957999) (lf 1957999))) (node (node (lf 79791760605869320014209030) (lf 900827139401121836) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 3020251147) (lf 109961632350236) (lf 3020251147) (lf 3020251147)) (node (lf 1728595) (lf 10403020812) (lf 1728595) (lf 1728595)) (node (lf 3187075) (lf 129751768203276) (lf 3187075) (lf 3187075))) (node (node (lf 96216999387275) (lf 139651063988300) (lf 96216999387275) (lf 96216999387275)) (node (lf 11363464594523139899412) (lf 7895981175048344272936) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 1827037) (lf 137998642348052) (lf 1827037) (lf 1827037)) (node (lf 3473723) (lf 11006804004) (lf 3473723) (lf 3473723))) (node (node (lf 99516339626117) (lf 7379454313390888255504) (lf 99516339626117) (lf 99516339626117)) (node (lf 16980091037) (lf 9372080991117006307372) (lf 16980091037) (lf 16980091037)) (node (lf 1990891) (lf 1130534359360454692) (lf 1990891) (lf 1990891)) (node (lf 3244397) (lf 936857580050448454) (lf 3244397) (lf 3244397)))) (node (node (node (lf 4630585349) (lf 954852741669879836) (lf 4630585349) (lf 4630585349)) (node (lf 1400995) (lf 10200989720) (lf 1400995) (lf 1400995)) (node (lf 114362699792520) (lf 1144052852273938508) (lf 114362699792520) (lf 114362699792520)) (node (lf 137455262646450) (lf 5239505895649074839560) (lf 137455262646450) (lf 137455262646450))) (node (node (lf 110512261243017) (lf 95668450983982) (lf 110512261243017) (lf 110512261243017)) (node (lf 7315234853) (lf 756691603917439006) (lf 7315234853) (lf 7315234853)) (node (lf 12544182333624451366932) (lf 1130533258238197772) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3293449) (lf 9530310670) (lf 3293449) (lf 3293449))) (node (node (lf 5435957263) (lf 1144031961552699459) (lf 5435957263) (lf 5435957263)) (node (lf 11437512780695877238806) (lf 11274911784) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 16980386013) (lf 1071941933532561430) (lf 16980386013) (lf 16980386013)) (node (lf 3260743) (lf 13154287684) (lf 3260743) (lf 3260743))) (node (node (lf 47830836371475) (lf 7895990169053459496976) (lf 47830836371475) (lf 47830836371475)) (node (lf 21475344444) (lf 11677564974) (lf 21475344444) (lf 21475344444)) (node (lf 6778560549) (lf 1071947981182058534) (lf 6778560549) (lf 6778560549)) (lf 3391869))) (node (node (node (lf 13221798021) (lf 86865915330590) (lf 13221798021) (lf 13221798021)) (node (lf 8412526037914533249156) (lf 138548666662936) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 5436432455) (lf 90170356359204) (lf 5436432455) (lf 5436432455)) (node (lf 69826975031351) (lf 9127657480) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 7453250302387237781643) (lf 963877534721294388) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 7449468967) (lf 7822230222052832739358) (lf 7449468967) (lf 7449468967)) (node (lf 47834326425623) (lf 882790748645785614) (lf 47834326425623) (lf 47834326425623)) (node (lf 3490077) (lf 108861583835156) (lf 3490077) (lf 3490077))) (node (node (lf 1543675923) (lf 5829855753602429288464) (lf 1543675923) (lf 1543675923)) (node (lf 1564861) (lf 810742496027377708) (lf 1564861) (lf 1564861)) (node (lf 8523603999) (lf 13959299099) (lf 8523603999) (lf 8523603999)) (node (lf 3424597) (lf 15972810840) (lf 3424597) (lf 3424597))) (node (node (lf 1253401) (lf 7896107262643771342864) (lf 1253401) (lf 1253401)) (node (lf 97926681115943859833552900) (lf 12080037940) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16040911047) (lf 1071964473856475204) (lf 16040911047) (lf 16040911047)) (lf 878285499884830736))) (node (node (node (lf 13355786375) (lf 783718705078321192) (lf 13355786375) (lf 13355786375)) (node (lf 2751782949) (lf 7895981168451274506268) (lf 2751782949) (lf 2751782949)) (node (lf 6510223437) (lf 85221278679048) (lf 6510223437) (lf 6510223437)) (node (lf 16980484317) (lf 8707754990291166740488) (lf 16980484317) (lf 16980484317))) (node (node (lf 95118293082253) (lf 138549404860470) (lf 95118293082253) (lf 95118293082253)) (node (lf 385065) (lf 10603823134) (lf 385065) (lf 385065)) (node (lf 48934106603545) (lf 9932333076) (lf 48934106603545) (lf 48934106603545)) (node (lf 3309863) (lf 10067296278) (lf 3309863) (lf 3309863))) (node (node (lf 46731190542357) (lf 7379400270195359711248) (lf 46731190542357) (lf 46731190542357)) (node (lf 1548349) (lf 109962706092076) (lf 1548349) (lf 1548349)) (node (lf 15101305041) (lf 2056308) (lf 15101305041) (lf 15101305041)) (node (lf 3490145) (lf 90166933520420) (lf 3490145) (lf 3490145))) (node (node (lf 1286299) (lf 702645109854011416) (lf 1286299) (lf 1286299)) (node (lf 963880284776317062) (lf 1008916274136809526) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 9224444023324234301610) (lf 108862053990470) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 963849490866397200)))) (node (node (node (node (lf 1335431) (lf 1143997876691820568) (lf 1335431) (lf 1335431)) (node (lf 855771350710796430) (lf 9371720692151699734552) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 57729259970569) (lf 9371954905720602493000) (lf 57729259970569) (lf 57729259970569)) (node (lf 140203773485231) (lf 130852286480488) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 110510650499207) (lf 963864889196724268) (lf 110510650499207) (lf 110510650499207)) (node (lf 11611234443) (lf 7896161312436369653788) (lf 11611234443) (lf 11611234443)) (node (lf 14295916691) (lf 747682759690207244) (lf 14295916691) (lf 14295916691)) (node (lf 3285391) (lf 936825694213242892) (lf 3285391) (lf 3285391))) (node (node (lf 96217938911371) (lf 14227767363) (lf 96217938911371) (lf 96217938911371)) (node (lf 12148170901) (lf 7822203205952626606120) (lf 12148170901) (lf 12148170901)) (node (lf 1810587) (lf 738675561106538518) (lf 1810587) (lf 1810587)) (node (lf 3375425) (lf 114360350015526) (lf 3375425) (lf 3375425))) (node (node (lf 6641530511650192507012) (lf 9371702673355143708688) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 516143) (lf 9297969756748374245422) (lf 516143) (lf 516143)) (node (lf 1990819) (lf 137999716106276) (lf 1990819) (lf 1990819)) (node (lf 3178869) (lf 1062958370959196230) (lf 3178869) (lf 3178869)))) (node (node (node (lf 2483200005) (lf 10940022812) (lf 2483200005) (lf 2483200005)) (node (lf 88255274414894044227608610) (lf 109961363914776) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 614411) (lf 138552693194836) (lf 614411) (lf 614411)) (node (lf 68727329300533) (lf 5534662808028219293704) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 7379454317793297612932) (lf 11678277678) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 103915460010125) (lf 6641602572536254922782) (lf 103915460010125) (lf 103915460010125)) (node (lf 121510330671253) (lf 137998105477132) (lf 121510330671253) (lf 121510330671253)) (node (lf 3293453) (lf 747675609374965774) (lf 3293453) (lf 3293453))) (node (node (lf 10035389073414974177288) (lf 15033172035) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 1482905) (lf 138549740404776) (lf 1482905) (lf 1482905)) (node (lf 16980353181) (lf 85222218448918) (lf 16980353181) (lf 16980353181)) (node (lf 3440973) (lf 13288407110) (lf 3440973) (lf 3440973))) (node (node (lf 118207768879251) (lf 810727102864588816) (lf 118207768879251) (lf 118207768879251)) (node (lf 680003) (lf 8265096203806836424750) (lf 680003) (lf 680003)) (node (lf 129757741613220) (lf 91269867946022) (lf 129757741613220) (lf 129757741613220)) (lf 3506557))) (node (node (node (lf 1543577607) (lf 963859941058854942) (lf 1543577607) (lf 1543577607)) (node (lf 30239321546759) (lf 6420178592157042720796) (lf 30239321546759) (lf 30239321546759)) (node (lf 5436399631) (lf 698139315229851656) (lf 5436399631) (lf 5436399631)) (node (lf 1024123) (lf 738665111585325064) (lf 1024123) (lf 1024123))) (node (node (lf 24740957921293) (lf 12080144436) (lf 24740957921293) (lf 24740957921293)) (node (lf 96218744414351) (lf 900806791724974110) (lf 96218744414351) (lf 96218744414351)) (node (lf 103366625961301253300994070) (lf 936833944174329870) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 3473695) (lf 129752305074196) (lf 3473695) (lf 3473695))) (node (node (lf 12013707411) (lf 684626311821590544) (lf 12013707411) (lf 12013707411)) (node (lf 2056381) (lf 9297969755648862617644) (lf 2056381) (lf 2056381)) (node (lf 17114587351) (lf 720923) (lf 17114587351) (lf 17114587351)) (node (lf 3178841) (lf 15972810856) (lf 3178841) (lf 3178841))) (node (node (lf 48929945329673) (lf 9664299024) (lf 48929945329673) (lf 48929945329673)) (node (lf 1026930679425286276) (lf 963869282075770932) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1621353597059760200) (lf 138001863589956) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 774698305241579536))) (node (node (node (lf 11208417415) (lf 963862690173468712) (lf 11208417415) (lf 11208417415)) (node (lf 7046766631) (lf 783712100693688348) (lf 7046766631) (lf 7046766631)) (node (lf 53331750395977) (lf 1062934733338279944) (lf 53331750395977) (lf 53331750395977)) (node (lf 14093884496544902398014) (lf 1062924286098604040) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 774698310208405636) (lf 13422362691) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 335889) (lf 9298113863140357341214) (lf 335889) (lf 335889)) (node (lf 53332287332425) (lf 747682760227078164) (lf 53332287332425) (lf 53332287332425)) (node (lf 3178801) (lf 7231871356900223533078) (lf 3178801) (lf 3178801))) (node (node (lf 86321931657363) (lf 9371648630159615164432) (lf 86321931657363) (lf 86321931657363)) (node (lf 1024061) (lf 11543347244) (lf 1024061) (lf 1024061)) (node (lf 827459) (lf 2056310) (lf 827459) (lf 827459)) (node (lf 3195235) (lf 882796794349125670) (lf 3195235) (lf 3195235))) (node (node (lf 1286173) (lf 9371648634557661675544) (lf 1286173) (lf 1286173)) (node (lf 1646665) (lf 622646) (lf 1646665) (lf 1646665)) (node (lf 68726792429613) (lf 114359612014672) (lf 68726792429613) (lf 68726792429613)) (lf 1134996725959720976))))) (node (node (node (node (node (lf 286725) (lf 783709901133471768) (lf 286725) (lf 286725)) (node (lf 846763051944411276) (lf 7822131139562495524888) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 48933703852103) (lf 1135024762163740726) (lf 48933703852103) (lf 48933703852103)) (node (lf 139104127590573) (lf 10402725976) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 13745036271621) (lf 1144006675268616232) (lf 13745036271621) (lf 13745036271621)) (node (lf 7046766601) (lf 9371729701549977747484) (lf 7046766601) (lf 7046766601)) (node (lf 123709085524113) (lf 137997837041672) (lf 123709085524113) (lf 123709085524113)) (node (lf 1148555359906676926) (lf 78074720927756) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 2080514063) (lf 116553870311491) (lf 2080514063) (lf 2080514063)) (node (lf 92487031301390908245950482) (lf 9371909846634584522782) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 12691760790363645214744) (lf 936833944576983060) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3391797) (lf 107763145932836) (lf 3391797) (lf 3391797))) (node (node (lf 117110136283283) (lf 7379409277394614468624) (lf 117110136283283) (lf 117110136283283)) (node (lf 8389107757) (lf 9371900847131911159852) (lf 8389107757) (lf 8389107757)) (node (lf 1990885) (lf 1130512369127571492) (lf 1990885) (lf 1990885)) (node (lf 3178857) (lf 936856480538820676) (lf 3178857) (lf 3178857)))) (node (node (node (lf 1335443) (lf 878296495806578716) (lf 1335443) (lf 1335443)) (node (lf 1335331) (lf 7895990173451506008088) (lf 1335331) (lf 1335331)) (node (lf 114912455614661) (lf 1144030862041055308) (lf 114912455614661) (lf 114912455614661)) (node (lf 139654017630382) (lf 1071986464089030764) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 92918464454789) (lf 1144008874291871788) (lf 92918464454789) (lf 92918464454789)) (node (lf 1417261) (lf 9371909845535072895004) (lf 1417261) (lf 1417261)) (node (lf 46734814781461) (lf 1130512367516958732) (lf 46734814781461) (lf 46734814781461)) (node (lf 3449251) (lf 675618017350172686) (lf 3449251) (lf 3449251))) (node (node (lf 783713206245908618) (lf 1144030866671910996) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 30239992635415) (lf 11274731560) (lf 30239992635415) (lf 30239992635415)) (node (lf 1728715) (lf 1130512368188047382) (lf 1728715) (lf 1728715)) (node (lf 3547567) (lf 11141038118) (lf 3547567) (lf 3547567))) (node (node (lf 7822230220957885309060) (lf 7822194185559232315408) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 8523341879) (lf 11677384750) (lf 8523341879) (lf 8523341879)) (node (lf 7047258181) (lf 936839992360697894) (lf 7047258181) (lf 7047258181)) (lf 3252619))) (node (node (node (lf 11074084997) (lf 756691603313459230) (lf 11074084997) (lf 11074084997)) (node (lf 95119098552453) (lf 7896161310237346398232) (lf 95119098552453) (lf 95119098552453)) (node (lf 44535388872717) (lf 139652339056726) (lf 44535388872717) (lf 44535388872717)) (node (lf 13724904574675183108148) (lf 82472499068936) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 5033271307) (lf 107214463746100) (lf 5033271307) (lf 5033271307)) (node (lf 1062944631225090188) (lf 9371720695450234617886) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 990909030104334484) (lf 1130485979371716622) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 3277077) (lf 78072305614862) (lf 3277077) (lf 3277077))) (node (node (lf 79724123619464) (lf 16913031292) (lf 79724123619464) (lf 79724123619464)) (node (lf 499739) (lf 7895990184446622285868) (lf 499739) (lf 499739)) (node (lf 8523620447) (lf 16845684774) (lf 8523620447) (lf 8523620447)) (node (lf 3457359) (lf 13959495760) (lf 3457359) (lf 3457359))) (node (node (lf 118208171532423) (lf 79169937915920) (lf 118208171532423) (lf 118208171532423)) (node (lf 1613893) (lf 9371909855430677545006) (lf 1613893) (lf 1613893)) (node (lf 7047274535) (lf 1130517868833275972) (lf 7047274535) (lf 7047274535)) (lf 3441023))) (node (node (node (lf 4764852231) (lf 13087522846) (lf 4764852231) (lf 4764852231)) (node (lf 96218610196615) (lf 9371657643955939688476) (lf 96218610196615) (lf 96218610196615)) (node (lf 7449665551) (lf 1130493675550572552) (lf 7449665551) (lf 7449665551)) (node (lf 2089211) (lf 7674728314962298044424) (lf 2089211) (lf 2089211))) (node (node (lf 80999653353768227677749252) (lf 116561319460918) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1071961176664260774) (lf 10603642910) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 999917328870719638) (lf 1062934733740933134) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3227941) (lf 108861718052886) (lf 3227941) (lf 3227941))) (node (node (lf 7748434236364146507923) (lf 9371630615761105649680) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1466539) (lf 963864884029079596) (lf 1466539) (lf 1466539)) (node (lf 53332690018385) (lf 2056296) (lf 53332690018385) (lf 53332690018385)) (node (lf 3473755) (lf 15838658668) (lf 3473755) (lf 3473755))) (node (node (lf 10268893333) (lf 9371900831738748370960) (lf 10268893333) (lf 10268893333)) (node (lf 6912925767) (lf 117659824472116) (lf 6912925767) (lf 6912925767)) (node (lf 1621353596925313064) (lf 108862053875782) (lf 1621353596925313064) (lf 1621353596925313064)) (lf 878300893047848976)))) (node (node (node (node (lf 1106053) (lf 89620398833688) (lf 1106053) (lf 1106053)) (node (lf 8117414155484147122316) (lf 92369177608216) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 48933166964745) (lf 16912449590) (lf 48933166964745) (lf 48933166964745)) (node (lf 138554371817644) (lf 138004682096728) (lf 138554371817644) (lf 138554371817644))) (node (node (lf 79790579942186610048679940) (lf 878297596391964716) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 11342749833) (lf 954848888547098652) (lf 11342749833) (lf 11342749833)) (node (lf 15034097808) (lf 1130481581190922252) (lf 15034097808) (lf 15034097808)) (node (lf 2072801) (lf 107761535320076) (lf 2072801) (lf 2072801))) (node (node (lf 3154370575) (lf 1335372) (lf 3154370575) (lf 3154370575)) (node (lf 1482805) (lf 139648580960286) (lf 1482805) (lf 1482805)) (node (lf 778315) (lf 137998642249748) (lf 778315) (lf 778315)) (node (lf 3424567) (lf 11006705700) (lf 3424567) (lf 3424567))) (node (node (lf 99516071190661) (lf 9371657637358869921808) (lf 99516071190661) (lf 99516071190661)) (node (lf 16980091061) (lf 123156845821996) (lf 16980091061) (lf 16980091061)) (node (lf 1990887) (lf 1062939682415673380) (lf 1990887) (lf 1990887)) (node (lf 3309929) (lf 1071964470836396100) (lf 3309929) (lf 3309929)))) (node (node (node (lf 872488965) (lf 107212853133340) (lf 872488965) (lf 872488965)) (node (lf 417827) (lf 98966247473176) (lf 417827) (lf 417827)) (node (lf 114362699792580) (lf 15033172044) (lf 114362699792580) (lf 114362699792580)) (node (lf 7852679219) (lf 138004682145902) (lf 7852679219) (lf 7852679219))) (node (node (lf 92919001391241) (lf 900815593925050414) (lf 92919001391241) (lf 92919001391241)) (node (lf 59926403964941) (lf 9372080982320913285148) (lf 59926403964941) (lf 59926403964941)) (node (lf 64327403610133) (lf 85221547245580) (lf 64327403610133) (lf 64327403610133)) (node (lf 3178761) (lf 108861181181966) (lf 3178761) (lf 3178761))) (node (node (lf 9346855575561) (lf 1135024764781297750) (lf 9346855575561) (lf 9346855575561)) (node (lf 11437260579116744491030) (lf 7896107275837910876200) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1663131) (lf 85222218334230) (lf 1663131) (lf 1663131)) (node (lf 3293509) (lf 13154189380) (lf 3293509) (lf 3293509))) (node (node (lf 47830836387863) (lf 7379481334988652527632) (lf 47830836387863) (lf 47830836387863)) (node (lf 12819226783) (lf 109962840309806) (lf 12819226783) (lf 12819226783)) (node (lf 7315693605) (lf 137999850209318) (lf 7315693605) (lf 7315693605)) (lf 3187075))) (node (node (node (lf 13221601413) (lf 810734798842003486) (lf 13221601413) (lf 13221601413)) (node (lf 6641602578041397330052) (lf 9298122867041077215256) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12248998395249496195084) (lf 139654889193596) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 65428660084791) (lf 108860778528776) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 13624254603) (lf 954870335466537012) (lf 13624254603) (lf 13624254603)) (node (lf 1433647) (lf 810734797969588254) (lf 1433647) (lf 1433647)) (node (lf 65426915254343) (lf 1130493675953225742) (lf 65426915254343) (lf 65426915254343)) (node (lf 3391773) (lf 90169885884436) (lf 3391773) (lf 3391773))) (node (node (lf 114358941237384) (lf 1144052854756982908) (lf 114358941237384) (lf 114358941237384)) (node (lf 1007679) (lf 9371729710346070769708) (lf 1007679) (lf 1007679)) (node (lf 6376054815) (lf 13288128539) (lf 6376054815) (lf 6376054815)) (node (lf 3342675) (lf 13959610448) (lf 3342675) (lf 3342675))) (node (node (lf 963853893275631750) (lf 1143993478645465104) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 97926681115943860034904130) (lf 139649654702126) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7986798663) (lf 138001863475268) (lf 7986798663) (lf 7986798663)) (lf 1597475))) (node (node (node (lf 9597689991) (lf 1144021518340046878) (lf 9597689991) (lf 9597689991)) (node (lf 1035920284480454790) (lf 6641602571436743295004) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 12322920488879407022094) (lf 891797947497889800) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 14020088513050675347516) (lf 7674737322161552801800) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 95118293049483) (lf 1335350) (lf 95118293049483) (lf 95118293049483)) (node (lf 8781505959233624260750) (lf 109961766567966) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 999917328870719638) (lf 85221681577998) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3162407) (lf 129752439291926) (lf 3162407) (lf 3162407))) (node (node (lf 46732801122323) (lf 6420169578360718196752) (lf 46732801122323) (lf 46732801122323)) (node (lf 2056363) (lf 900814488574951468) (lf 2056363) (lf 2056363)) (node (lf 193520556818512) (lf 15973179502) (lf 193520556818512) (lf 193520556818512)) (node (lf 3375457) (lf 747687705881919524) (lf 3375457) (lf 3375457))) (node (node (lf 1269787) (lf 139647641436176) (lf 1269787) (lf 1269787)) (node (lf 118210990497927) (lf 138550545711156) (lf 118210990497927) (lf 118210990497927)) (node (lf 15906726091) (lf 1071965573368102982) (lf 15906726091) (lf 15906726091)) (lf 954852740864573456)))) (node (node (node (node (lf 1597573) (lf 10201096216) (lf 1597573) (lf 1597573)) (node (lf 10551960982613777399830) (lf 7822194189957278826520) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 44535120437257) (lf 7896161336625625464904) (lf 44535120437257) (lf 44535120437257)) (node (lf 8523735147) (lf 16845291608) (lf 8523735147) (lf 8523735147))) (node (node (lf 79791760605869320014209028) (lf 94563100811308) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 7181017131) (lf 10469605404) (lf 7181017131) (lf 7181017131)) (node (lf 5839167571) (lf 16845471756) (lf 5839167571) (lf 5839167571)) (node (lf 3195139) (lf 130851279847436) (lf 3195139) (lf 3195139))) (node (node (lf 87420906365063) (lf 963886881576763476) (lf 87420906365063) (lf 87420906365063)) (node (lf 11363716799950764785700) (lf 94569274638376) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 1810643) (lf 85222084231188) (lf 1810643) (lf 1810643)) (node (lf 3506491) (lf 11006820388) (lf 3506491) (lf 3506491))) (node (node (lf 117108525670533) (lf 756683907336044560) (lf 117108525670533) (lf 117108525670533)) (node (lf 1135011022027194524) (lf 810743594062610478) (lf 1135011022027194524) (lf 1135011022027194524)) (node (lf 1925315) (lf 90170356301860) (lf 1925315) (lf 1925315)) (node (lf 3309933) (lf 936857581124190278) (lf 3309933) (lf 3309933)))) (node (node (node (lf 1409392645) (lf 954870333855924252) (lf 1409392645) (lf 1409392645)) (node (lf 1466531) (lf 1134990677303017496) (lf 1466531) (lf 1466531)) (node (lf 114362699776136) (lf 117661971955796) (lf 114362699776136) (lf 114362699776136)) (node (lf 68727329415253) (lf 76974940848136) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 6198790635083801870468) (lf 107214061273134) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 7315234829) (lf 7822176178857304195102) (lf 7315234829) (lf 7315234829)) (node (lf 12544308436063486623764) (lf 1071941932861472780) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3326217) (lf 129751902421006) (lf 3326217) (lf 3326217))) (node (node (lf 1140957193) (lf 1144031966183538774) (lf 1140957193) (lf 1140957193)) (node (lf 11437512784544503480342) (lf 116559507521576) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 15101304989) (lf 1130534358420930582) (lf 15101304989) (lf 15101304989)) (node (lf 3293511) (lf 13154304068) (lf 3293511) (lf 3293511))) (node (node (lf 47832446984211) (lf 8264925050528321617936) (lf 47832446984211) (lf 47832446984211)) (node (lf 565315) (lf 1135002771931103278) (lf 565315) (lf 565315)) (node (lf 15906676933) (lf 1130534359494672422) (lf 15906676933) (lf 15906676933)) (lf 3416479))) (node (node (node (lf 7231862348606289805445) (lf 900806791725080606) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 8412526040113556504708) (lf 139648178307096) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 7449747531) (lf 129752774959212) (lf 7449747531) (lf 7449747531)) (node (lf 65427854778423) (lf 129751499767816) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 1155085) (lf 1008913530995081268) (lf 1155085) (lf 1155085)) (node (lf 7449468943) (lf 8264952079822667284510) (lf 7449468943) (lf 7449468943)) (node (lf 65426781003799) (lf 1130511268139532302) (lf 65426781003799) (lf 65426781003799)) (node (lf 3359007) (lf 114359142055956) (lf 3359007) (lf 3359007))) (node (node (lf 5570207763) (lf 6198790635077291409424) (lf 5570207763) (lf 5570207763)) (node (lf 1548467) (lf 7822230229749414133804) (lf 1548467) (lf 1548467)) (node (lf 15101321431) (lf 13959913552) (lf 15101321431) (lf 15101321431)) (node (lf 3359063) (lf 950360) (lf 3359063) (lf 3359063))) (node (node (lf 13745439023113) (lf 109960827043856) (lf 13745439023113) (lf 13745439023113)) (node (lf 117111478853765) (lf 1144013269854765108) (lf 117111478853765) (lf 117111478853765)) (node (lf 16040911015) (lf 1130534361507938372) (lf 16040911015) (lf 16040911015)) (lf 734172510832263184))) (node (node (node (lf 10134610055) (lf 92362600939555) (lf 10134610055) (lf 10134610055)) (node (lf 22542605918217) (lf 94568469331996) (lf 22542605918217) (lf 22542605918217)) (node (lf 5436448785) (lf 137997836812296) (lf 5436448785) (lf 5436448785)) (node (lf 1139548160517701820) (lf 936823495189987336) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 95118293049477) (lf 139648916504630) (lf 95118293049477) (lf 95118293049477)) (node (lf 385041) (lf 1134993975838081054) (lf 385041) (lf 385041)) (node (lf 53332287348809) (lf 10403086356) (lf 53332287348809) (lf 53332287348809)) (node (lf 3326247) (lf 7305649325995941199894) (lf 3326247) (lf 3326247))) (node (node (lf 46732801155093) (lf 702640711807500304) (lf 46732801155093) (lf 46732801155093)) (node (lf 499765) (lf 9298059827641410191404) (lf 499765) (lf 499765)) (node (lf 123709958095056) (lf 966683) (lf 123709958095056) (lf 123709958095056)) (node (lf 3514795) (lf 90167873044516) (lf 3514795) (lf 3514795))) (node (node (lf 1302683) (lf 7895909108658213191704) (lf 1302683) (lf 1302683)) (node (lf 1035937878814244998) (lf 13422362678) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1941613) (lf 138001997807686) (lf 1941613) (lf 1941613)) (lf 10939924496)))) (node (node (node (node (lf 1597575) (lf 1144003925751349272) (lf 1597575) (lf 1597575)) (node (lf 999886538786652302) (lf 6641611576436974796824) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 57730333810761) (lf 138551887888456) (lf 57730333810761) (lf 57730333810761)) (node (lf 140203773452463) (lf 138004682096744) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 92919001325703) (lf 11544059948) (lf 92919001325703) (lf 92919001325703)) (node (lf 15772000427) (lf 116558702215196) (lf 15772000427) (lf 15772000427)) (node (lf 16309215443) (lf 1130494775330652172) (lf 16309215443) (lf 16309215443)) (node (lf 3293443) (lf 81373390077966) (lf 3293443) (lf 3293443))) (node (node (lf 96217938911367) (lf 14228676692) (lf 96217938911367) (lf 96217938911367)) (node (lf 12685058213) (lf 7895990182247599030312) (lf 12685058213) (lf 12685058213)) (node (lf 1827027) (lf 747682760361295894) (lf 1827027) (lf 1827027)) (node (lf 3408193) (lf 11140792358) (lf 3408193) (lf 3408193))) (node (node (lf 7822122132367603810436) (lf 6420241635954756255760) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 516127) (lf 95662612332590) (lf 516127) (lf 516127)) (node (lf 8929278100447367282850) (lf 882796796832153638) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3195253) (lf 108859570847814) (lf 3195253) (lf 3195253)))) (node (node (node (lf 4630683653) (lf 10469531676) (lf 4630683653) (lf 4630683653)) (node (lf 88255274378863047984037892) (lf 963853888912982040) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 128656485138570) (lf 139652204838996) (lf 128656485138570) (lf 128656485138570)) (node (lf 68727329169461) (lf 78074452492296) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 7379454317793767399558) (lf 11677491246) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 130304812884133) (lf 774706000950558750) (lf 130304812884133) (lf 130304812884133)) (node (lf 120960574963908) (lf 85221547360268) (lf 120960574963908) (lf 120960574963908)) (node (lf 3162383) (lf 882783598196326414) (lf 3162383) (lf 3162383))) (node (node (lf 79724190736521) (lf 15033983072) (lf 79724190736521) (lf 79724190736521)) (node (lf 1384601) (lf 139649252048936) (lf 1384601) (lf 1384601)) (node (lf 1135030266232471708) (lf 137998776582166) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 3457357) (lf 129755660517446) (lf 3457357) (lf 3457357))) (node (node (lf 87421443301511) (lf 7822230214356251344912) (lf 87421443301511) (lf 87421443301511)) (node (lf 1614019) (lf 116559910174766) (lf 1614019) (lf 1614019)) (node (lf 1892455) (lf 137999850324006) (lf 1892455) (lf 1892455)) (lf 3539325))) (node (node (node (lf 2617319431) (lf 963857187447791646) (lf 2617319431) (lf 2617319431)) (node (lf 56628540153895) (lf 711654506655629340) (lf 56628540153895) (lf 56628540153895)) (node (lf 7449747471) (lf 1130484879457419272) (lf 7449747471) (lf 7449747471)) (node (lf 1040507) (lf 738665113464373256) (lf 1040507) (lf 1040507))) (node (node (lf 42333143965709) (lf 1135006073083625524) (lf 42333143965709) (lf 42333143965709)) (node (lf 131403384971407) (lf 86866519310366) (lf 131403384971407) (lf 131403384971407)) (node (lf 103367511432038939215151126) (lf 85221681332238) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3490079) (lf 9933062164) (lf 3490079) (lf 3490079))) (node (node (lf 14161191059) (lf 7379382255796850196496) (lf 14161191059) (lf 14161191059)) (node (lf 1564851) (lf 9371756731943835041836) (lf 1564851) (lf 1564851)) (node (lf 14967038111) (lf 1269848) (lf 14967038111) (lf 14967038111)) (node (lf 3211609) (lf 950376) (lf 3211609) (lf 3211609))) (node (node (lf 1261021641035644936) (lf 1134986279256686608) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 8412670170696942895236) (lf 12080218164) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1621353597059760168) (lf 936857584546742342) (lf 1621353597059760168) (lf 1621353597059760168)) (lf 878296495001272336))) (node (node (node (lf 13355901063) (lf 11275624488) (lf 13355901063) (lf 13355901063)) (node (lf 57727112241161) (lf 783712102170083356) (lf 57727112241161) (lf 57727112241161)) (node (lf 44535388905489) (lf 1130533257969762312) (lf 44535388905489) (lf 44535388905489)) (node (lf 14093884496544365527102) (lf 74774576037896) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 774704907479523466) (lf 13423370312) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 1369119578441187344) (lf 9371900839435329765406) (lf 1369119578441187344) (lf 1369119578441187344)) (node (lf 53332287332377) (lf 882790749048438804) (lf 53332287332377) (lf 53332287332377)) (node (lf 3211569) (lf 882787996242837526) (lf 3211569) (lf 3211569))) (node (node (lf 99516071190675) (lf 6198817656675055681552) (lf 99516071190675) (lf 99516071190675)) (node (lf 4094074925) (lf 1135001672419475500) (lf 4094074925) (lf 4094074925)) (node (lf 843843) (lf 747687708499165220) (lf 843843) (lf 843843)) (node (lf 3228003) (lf 91266445148198) (lf 3228003) (lf 3228003))) (node (node (lf 1279055281468424212) (lf 6198817661073102192664) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 44535120453701) (lf 139646433067062) (lf 44535120453701) (lf 44535120453701)) (node (lf 68726792233005) (lf 138002668781648) (lf 68726792233005) (lf 68726792233005)) (lf 1144003925214478352))))) (node (node (node (node (node (lf 548869) (lf 878297595049787416) (lf 548869) (lf 548869)) (node (lf 990878240020267148) (lf 86871619387416) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 57729796874311) (lf 1144031961552699446) (lf 57729796874311) (lf 57729796874311)) (node (lf 138554371817700) (lf 16845176920) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 22541666230281) (lf 1144021519011135528) (lf 22541666230281) (lf 22541666230281)) (node (lf 11342766245) (lf 7822230220953321111580) (lf 11342766245) (lf 11342766245)) (node (lf 15034097864) (lf 85221278924808) (lf 15034097864) (lf 15034097864)) (node (lf 2089213) (lf 7674485122781442850828) (lf 2089213) (lf 2089213))) (node (node (lf 3154255887) (lf 116561319460940) (lf 3154255887) (lf 3154255887)) (node (lf 12148170899) (lf 123155906297886) (lf 12148170899) (lf 12148170899)) (node (lf 12691792317210438467608) (lf 85222083985428) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3424565) (lf 108862657576996) (lf 3424565) (lf 3424565))) (node (node (lf 86321931657349) (lf 711647911062257680) (lf 86321931657349) (lf 86321931657349)) (node (lf 8389107741) (lf 117659287601196) (lf 8389107741) (lf 8389107741)) (node (lf 1876163) (lf 90170356072484) (lf 1876163) (lf 1876163)) (node (lf 3211625) (lf 936856481612562500) (lf 3211625) (lf 3211625)))) (node (node (node (lf 1597587) (lf 783715955829489692) (lf 1597587) (lf 1597587)) (node (lf 303139) (lf 95667712540696) (lf 303139) (lf 303139)) (node (lf 110514274869385) (lf 14362001484) (lf 110514274869385) (lf 110514274869385)) (node (lf 1144045712696983726) (lf 1130534364192292972) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 110510650499205) (lf 1144021519279570988) (lf 110510650499205) (lf 110510650499205)) (node (lf 3020251173) (lf 123155772080156) (lf 3020251173) (lf 3020251173)) (node (lf 64327135158293) (lf 936833944040112140) (lf 64327135158293) (lf 64327135158293)) (node (lf 3482023) (lf 90169483231246) (lf 3482023) (lf 3482023))) (node (node (lf 783713206245908614) (lf 14362632278) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 65424633258007) (lf 1134999473396039720) (lf 65424633258007) (lf 65424633258007)) (node (lf 2056403) (lf 936833944711200790) (lf 2056403) (lf 2056403)) (node (lf 3178821) (lf 108864805060676) (lf 3178821) (lf 3178821))) (node (node (lf 1237015) (lf 94567664025616) (lf 1237015) (lf 1237015)) (node (lf 4228243487) (lf 1135002771930923054) (lf 4228243487) (lf 4228243487)) (node (lf 7047258149) (lf 91269867700262) (lf 7047258149) (lf 7047258149)) (lf 3277175))) (node (node (node (lf 13221568645) (lf 774708756708950046) (lf 13221568645) (lf 13221568645)) (node (lf 99517145063557) (lf 116558433779736) (lf 99517145063557) (lf 99517145063557)) (node (lf 59928820162573) (lf 9372081014206750490710) (lf 59928820162573) (lf 59928820162573)) (node (lf 13724936101521842143284) (lf 90169080578056) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 2885804043) (lf 900818886352986164) (lf 2885804043) (lf 2885804043)) (node (lf 1062952877763674252) (lf 95668115193886) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 120960574849172) (lf 10403037198) (lf 120960574849172) (lf 120960574849172)) (node (lf 3408153) (lf 1071934784022446094) (lf 3408153) (lf 3408153))) (node (node (lf 936828446616682632) (lf 17046986878) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 1007677) (lf 8264925065921484406828) (lf 1007677) (lf 1007677)) (node (lf 6510338079) (lf 13153894427) (lf 6510338079) (lf 6510338079)) (node (lf 3244369) (lf 129756331606096) (lf 3244369) (lf 3244369))) (node (node (lf 711652314142883974) (lf 954842291477331984) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 46734412161093) (lf 123156980039726) (lf 46734412161093) (lf 46734412161093)) (node (lf 7986864231) (lf 107762542116932) (lf 7986864231) (lf 7986864231)) (lf 3473791))) (node (node (node (lf 2617434119) (lf 1134996726899245086) (lf 2617434119) (lf 2617434119)) (node (lf 127004935774343) (lf 756690504405811228) (lf 127004935774343) (lf 127004935774343)) (node (lf 12322920488879407054918) (lf 1130494775062216712) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 2056435) (lf 882780299661443080) (lf 2056435) (lf 2056435))) (node (node (lf 81000834017446539126980612) (lf 117658683621430) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1071952929991475342) (lf 1134993975837900830) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 122060220809366) (lf 1130533258372415502) (lf 122060220809366) (lf 122060220809366)) (node (lf 3260709) (lf 114359276273686) (lf 3260709) (lf 3260709))) (node (node (lf 1220629) (lf 5829873768000938803216) (lf 1220629) (lf 1220629)) (node (lf 1466523) (lf 11543167020) (lf 1466523) (lf 1466523)) (node (lf 1585320401457315920) (lf 15838961772) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3490139) (lf 15972876398) (lf 3490139) (lf 3490139))) (node (node (lf 10268893321) (lf 117657408552976) (lf 10268893321) (lf 10268893321)) (node (lf 5839052807) (lf 9298122882434240004148) (lf 5839052807) (lf 5839052807)) (node (lf 7449976939) (lf 138001997692998) (lf 7449976939) (lf 7449976939)) (lf 89619861782544)))) (node (node (node (node (lf 1138821) (lf 954852741401444376) (lf 1138821) (lf 1138821)) (node (lf 1302559) (lf 6420241640352802766872) (lf 1302559) (lf 1302559)) (node (lf 57729259986953) (lf 17046683702) (lf 57729259986953) (lf 57729259986953)) (node (lf 1135037413930598572) (lf 10402824280) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 79791760605864921497911300) (lf 810742501865848876) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 92919873962120) (lf 10469425180) (lf 92919873962120) (lf 92919873962120)) (node (lf 123159329702032) (lf 698139315498287116) (lf 123159329702032) (lf 123159329702032)) (node (lf 17047716064) (lf 108861046964236) (lf 17047716064) (lf 17047716064))) (node (node (lf 81604190059559036492267526) (lf 622659) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 64324987412501) (lf 6420241649148895789096) (lf 64324987412501) (lf 64324987412501)) (node (lf 680011) (lf 1062934734143586324) (lf 680011) (lf 680011)) (node (lf 3359035) (lf 129753378816036) (lf 3359035) (lf 3359035))) (node (node (lf 117108257235077) (lf 6346436645261274316816) (lf 117108257235077) (lf 117108257235077)) (node (lf 12684992669) (lf 138550008840236) (lf 12684992669) (lf 12684992669)) (node (lf 1892547) (lf 1130533259848810532) (lf 1892547) (lf 1892547)) (node (lf 3342697) (lf 107760059088964) (lf 3342697) (lf 3342697)))) (node (node (node (lf 1409359877) (lf 900827138327379996) (lf 1409359877) (lf 1409359877)) (node (lf 1351843) (lf 900803493190090776) (lf 1351843) (lf 1351843)) (node (lf 936859236700815496) (lf 16912449612) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 7986896979) (lf 130852286546030) (lf 7986896979) (lf 7986896979))) (node (node (lf 110511187435657) (lf 900827139535339566) (lf 110511187435657) (lf 110511187435657)) (node (lf 4094009381) (lf 6346436652957855711262) (lf 4094009381) (lf 4094009381)) (node (lf 64327135043605) (lf 137998105378828) (lf 64327135043605) (lf 64327135043605)) (node (lf 3211529) (lf 114358739402766) (lf 3211529) (lf 3211529))) (node (node (lf 1140973581) (lf 1135024766928781398) (lf 1140973581) (lf 1140973581)) (node (lf 11437512784544503578662) (lf 109962437656616) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 9224371956932425629850) (lf 137998776467478) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3162439) (lf 129755526299716) (lf 3162439) (lf 3162439))) (node (node (lf 47832447000599) (lf 783705505100316688) (lf 47832447000599) (lf 47832447000599)) (node (lf 17114325167) (lf 954858784151928878) (lf 17114325167) (lf 17114325167)) (node (lf 7852564549) (lf 1062940781927301158) (lf 7852564549) (lf 7852564549)) (lf 3219847))) (node (node (node (lf 11074183301) (lf 86865042759710) (lf 11074183301) (lf 11074183301)) (node (lf 8412526040113757855906) (lf 9371909843336049639448) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12249124497688531386380) (lf 85221278965768) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 69826975162455) (lf 114358336749576) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 11476787339) (lf 963869282075574307) (lf 11476787339) (lf 11476787339)) (node (lf 3154468903) (lf 7379508364282998194206) (lf 3154468903) (lf 3154468903)) (node (lf 48934106488855) (lf 747682759824424974) (lf 48934106488855) (lf 48934106488855)) (node (lf 3440925) (lf 91269397528596) (lf 3440925) (lf 3440925))) (node (node (lf 114358941221000) (lf 1144052856904466556) (lf 114358941221000) (lf 114358941221000)) (node (lf 417819) (lf 810742494550982700) (lf 417819) (lf 417819)) (node (lf 1040479) (lf 13288824902) (lf 1040479) (lf 1040479)) (node (lf 3375445) (lf 852056) (lf 3375445) (lf 3375445))) (node (node (lf 963857191877664902) (lf 900799095412162576) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 97926681079912863791333380) (lf 9372080992216517935150) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7986798631) (lf 1062957274601717828) (lf 7986798631) (lf 7986798631)) (lf 1335363))) (node (node (node (lf 10134560903) (lf 774711505823563816) (lf 10134560903) (lf 10134560903)) (node (lf 1035923583015338118) (lf 774704901438930972) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1712209) (lf 1130512367248523272) (lf 1712209) (lf 1712209)) (node (lf 1711436586065756220) (lf 891787498916200456) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 86321394720901) (lf 548918) (lf 86321394720901) (lf 86321394720901)) (node (lf 385069) (lf 954849988058906654) (lf 385069) (lf 385069)) (node (lf 53332287348821) (lf 137998239711246) (lf 53332287348821) (lf 53332287348821)) (node (lf 3211559) (lf 130851950936086) (lf 3211559) (lf 3211559))) (node (node (lf 15944596496389) (lf 6641530507245635469328) (lf 15944596496389) (lf 15944596496389)) (node (lf 2056347) (lf 7822320301741961707564) (lf 2056347) (lf 2056347)) (node (lf 193520556769360) (lf 16846274670) (lf 193520556769360) (lf 193520556769360)) (node (lf 3408225) (lf 891802892078989348) (lf 3408225) (lf 3408225))) (node (node (lf 237595) (lf 9372080975723843518480) (lf 237595) (lf 237595)) (node (lf 127008023044231) (lf 139650057355316) (lf 127008023044231) (lf 127008023044231)) (node (lf 16040943819) (lf 1130534361642156102) (lf 16040943819) (lf 16040943819)) (lf 954842291477438480)))) (node (node (node (node (lf 1138823) (lf 13087473688) (lf 1138823) (lf 1138823)) (node (lf 10551960982613777399822) (lf 7895981166252251250712) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 57730333745221) (lf 116561655005256) (lf 57730333745221) (lf 57730333745221)) (node (lf 8523735143) (lf 129752774836328) (lf 8523735143) (lf 8523735143))) (node (node (lf 84122371432583) (lf 107213927055404) (lf 84122371432583) (lf 84122371432583)) (node (lf 90068884478223274941366282) (lf 1134992876326453276) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 102158438002440724053245970) (lf 738675560435449868) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 3219847) (lf 9396207628) (lf 3219847) (lf 3219847))) (node (node (lf 96216999387271) (lf 1008922877850550356) (lf 96216999387271) (lf 96216999387271)) (node (lf 11363716799950764785684) (lf 7379481348182792060968) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 1810635) (lf 10403102742) (lf 1810635) (lf 1810635)) (node (lf 3522875) (lf 107763280150566) (lf 3522875) (lf 3522875))) (node (node (lf 117110136348821) (lf 7895963147455695224848) (lf 117110136348821) (lf 117110136348821)) (node (lf 1564735) (lf 810743595539005486) (lf 1564735) (lf 1564735)) (node (lf 1925283) (lf 137999716089892) (lf 1925283) (lf 1925283)) (node (lf 3285391) (lf 108858631192646) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2483134469) (lf 963877533110681628) (lf 2483134469) (lf 2483134469)) (node (lf 1351717) (lf 7822320290746845429784) (lf 1351717) (lf 1351717)) (node (lf 630859) (lf 9371909876321398472788) (lf 630859) (lf 630859)) (node (lf 68727329415221) (lf 7674476113383164837896) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 7379382255801213173892) (lf 954870335063883822) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 59926403915789) (lf 8264898036627138740254) (lf 59926403915789) (lf 59926403915789)) (node (lf 12544308434414017740820) (lf 1130534357749841932) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3457291) (lf 130851414065166) (lf 3457291) (lf 3457291))) (node (node (lf 5435957261) (lf 15033172003) (lf 5435957261) (lf 5435957261)) (node (lf 12148088985) (lf 117659019165736) (lf 12148088985) (lf 12148088985)) (node (lf 16980353237) (lf 85222218432534) (lf 16980353237) (lf 16980353237)) (node (lf 3375437) (lf 114362497499206) (lf 3375437) (lf 3375437))) (node (node (lf 47832447049751) (lf 95667175669776) (lf 47832447049751) (lf 47832447049751)) (node (lf 581699) (lf 1144009971320061998) (lf 581699) (lf 581699)) (node (lf 15906676901) (lf 91269867929638) (lf 15906676901) (lf 15906676901)) (lf 3441021))) (node (node (node (lf 1105927) (lf 86866519416862) (lf 1105927) (lf 1105927)) (node (lf 1368103) (lf 9372080980121890029592) (lf 1368103) (lf 1368103)) (node (lf 6376005703) (lf 130852286586990) (lf 6376005703) (lf 6376005703)) (node (lf 13798732086116386390102) (lf 130851011411976) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 24740957888523) (lf 12080021539) (lf 24740957888523) (lf 24740957888523)) (node (lf 61026049810471) (lf 98966650126366) (lf 61026049810471) (lf 61026049810471)) (node (lf 65426780905495) (lf 891797947900542990) (lf 65426780905495) (lf 65426780905495)) (node (lf 3408159) (lf 9932832788) (lf 3408159) (lf 3408159))) (node (node (lf 5570224147) (lf 6420151563962208682000) (lf 5570224147) (lf 5570224147)) (node (lf 1548459) (lf 7896017206044386557996) (lf 1548459) (lf 1548459)) (node (lf 17114603743) (lf 13959651408) (lf 17114603743) (lf 17114603743)) (node (lf 3424599) (lf 966744) (lf 3424599) (lf 3424599))) (node (node (lf 48929945346069) (lf 9298059812248247402512) (lf 48929945346069) (lf 48929945346069)) (node (lf 1026937276696404162) (lf 109963242962996) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 15503777959) (lf 107762542346308) (lf 15503777959) (lf 15503777959)) (lf 878287698908119056))) (node (node (node (lf 11208351879) (lf 92369916100648) (lf 11208351879) (lf 11208351879)) (node (lf 57727112241189) (lf 9297933718055750565916) (lf 57727112241189) (lf 57727112241189)) (node (lf 6510223433) (lf 85221278810120) (lf 6510223433) (lf 6510223433)) (node (lf 2089087) (lf 936823496263729160) (lf 2089087) (lf 2089087))) (node (node (lf 6346382602072256233604) (lf 139651063988278) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 368681) (lf 1144001175227039774) (lf 368681) (lf 368681)) (node (lf 53332287348761) (lf 16845537300) (lf 53332287348761) (lf 53332287348761)) (node (lf 3244331) (lf 738672808166719510) (lf 3244331) (lf 3244331))) (node (node (lf 46732801187861) (lf 7822122127965194256400) (lf 46732801187861) (lf 46732801187861)) (node (lf 499757) (lf 954857684640301100) (lf 499757) (lf 499757)) (node (lf 843877) (lf 1269878) (lf 843877) (lf 843877)) (node (lf 3539297) (lf 90167738957860) (lf 3539297) (lf 3539297))) (node (node (lf 1269907) (lf 85772107743256) (lf 1269907) (lf 1269907)) (node (lf 8486466154191170060422) (lf 116553870311478) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 68726792478797) (lf 114359611883600) (lf 68726792478797) (lf 68726792478797)) (lf 9664225296)))) (node (node (node (node (lf 1204363) (lf 1144021517937393688) (lf 1204363) (lf 1204363)) (node (lf 999903581552459926) (lf 783709901670432792) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 48933703852041) (lf 139651399532616) (lf 48933703852041) (lf 48933703852041)) (node (lf 139654017663206) (lf 16845275240) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 110511187370119) (lf 11543273516) (lf 110511187370119) (lf 110511187370119)) (node (lf 11745452171) (lf 9371900838335818137628) (lf 11745452171) (lf 11745452171)) (node (lf 14430134419) (lf 882790748511567884) (lf 14430134419) (lf 14430134419)) (node (lf 3326211) (lf 82472901722126) (lf 3326211) (lf 3326211))) (node (node (lf 6420178585566483398790) (lf 1135023665269669972) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 12685058197) (lf 95668786282536) (lf 12685058197) (lf 12685058197)) (node (lf 1827019) (lf 882790749182656534) (lf 1827019) (lf 1827019)) (node (lf 3440961) (lf 11140923430) (lf 3440961) (lf 3440961))) (node (node (lf 7822230220957885309074) (lf 6641602564839673528336) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1040447) (lf 954858784151748654) (lf 1040447) (lf 1040447)) (node (lf 1876069) (lf 1130511269750145062) (lf 1876069) (lf 1876069)) (node (lf 3277173) (lf 114356189331536) (lf 3277173) (lf 3277173)))) (node (node (node (lf 4630814725) (lf 13087506460) (lf 4630814725) (lf 4630814725)) (node (lf 88255274414891845003001860) (lf 10201169944) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 42336231399437) (lf 123159664394326) (lf 42336231399437) (lf 42336231399437)) (node (lf 13724936101522781798484) (lf 7674485120582419595272) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 7379454317793767399556) (lf 13087653934) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 130303739076749) (lf 774706002426953758) (lf 130303739076749) (lf 130303739076749)) (node (lf 990909030104334484) (lf 137998105493516) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 3211535) (lf 882783599270068238) (lf 3211535) (lf 3211535))) (node (node (lf 114908697059469) (lf 1135030262339436640) (lf 114908697059469) (lf 114908697059469)) (node (lf 12080971928) (lf 783720896786710572) (lf 12080971928) (lf 12080971928)) (node (lf 1826911) (lf 11007123492) (lf 1826911) (lf 1826911)) (node (lf 3490125) (lf 130855172161606) (lf 3490125) (lf 3490125))) (node (node (lf 118208171548823) (lf 98965710602256) (lf 118208171548823) (lf 118208171548823)) (node (lf 1630403) (lf 9371900848231422787630) (lf 1630403) (lf 1630403)) (node (lf 7449944167) (lf 891820488761327684) (lf 7449944167) (lf 7449944167)) (lf 3359103))) (node (node (node (lf 4764803079) (lf 1008893184392323102) (lf 4764803079) (lf 4764803079)) (node (lf 88858040197222780681601030) (lf 711654508132024348) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 7449698375) (lf 10402988040) (lf 7449698375) (lf 7449698375)) (node (lf 1007731) (lf 7674593206973476683784) (lf 1007731) (lf 1007731))) (node (node (lf 42334217707533) (lf 1144013269854871604) (lf 42334217707533) (lf 42334217707533)) (node (lf 105015105872015) (lf 954849988058726430) (lf 105015105872015) (lf 105015105872015)) (node (lf 118211661586583) (lf 137998239465486) (lf 118211661586583) (lf 118211661586583)) (node (lf 3522847) (lf 9933078548) (lf 3522847) (lf 3522847))) (node (node (lf 12013723795) (lf 7822104113566684741648) (lf 12013723795) (lf 12013723795)) (node (lf 1564843) (lf 900814488306368556) (lf 1564843) (lf 1564843)) (node (lf 17114587295) (lf 1007704) (lf 17114587295) (lf 17114587295)) (node (lf 3277145) (lf 966760) (lf 3277145) (lf 3277145))) (node (node (lf 1261056275853262868) (lf 1143993478645645328) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 1026937276495052932) (lf 1135006070465986612) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 13282128667113555558440) (lf 1130517868967493702) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 783715955024183312))) (node (node (node (lf 13356032135) (lf 11274838056) (lf 13356032135) (lf 13356032135)) (node (lf 2751766537) (lf 7895990175650529263644) (lf 2751766537) (lf 2751766537)) (node (lf 53331750395921) (lf 1071941932593037320) (lf 53331750395921) (lf 53331750395921)) (node (lf 115457101795695841518534718) (lf 74774710255624) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 774704907278172292) (lf 1144024267454660680) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1466419) (lf 8265105202209998159902) (lf 1466419) (lf 1466419)) (node (lf 48933972287513) (lf 1130511268542185492) (lf 48933972287513) (lf 48933972287513)) (node (lf 3244337) (lf 891795196571336726) (lf 3244337) (lf 3244337))) (node (node (lf 117108257235091) (lf 6346391609265000529936) (lf 117108257235091) (lf 117108257235091)) (node (lf 4094074909) (lf 1144008871808434220) (lf 4094074909) (lf 4094074909)) (node (lf 106994141370981130044981282) (lf 1130494776941264932) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3260771) (lf 1071947978161979430) (lf 3260771) (lf 3260771))) (node (node (lf 1279055281468424204) (lf 6420178589958019465240) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 48933166964805) (lf 14227767350) (lf 48933166964805) (lf 48933166964805)) (node (lf 13429788191944845590604) (lf 1062963871671484496) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 734172511369134104))))) (node (node (node (node (node (lf 548871) (lf 810737553325326360) (lf 548871) (lf 548871)) (node (lf 990895282651873428) (lf 9297870665461944008728) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 44535120453641) (lf 15033172022) (lf 44535120453641) (lf 44535120453641)) (node (lf 1135037413930598572) (lf 138004547862616) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 40133852274697) (lf 783720904101576748) (lf 40133852274697) (lf 40133852274697)) (node (lf 92919941079177) (lf 98966515908636) (lf 92919941079177) (lf 92919941079177)) (node (lf 123159329702032) (lf 137997837058056) (lf 123159329702032) (lf 123159329702032)) (node (lf 17114833121) (lf 81373255860236) (lf 17114833121) (lf 17114833121))) (node (node (lf 2080497675) (lf 117660831105100) (lf 2080497675) (lf 2080497675)) (node (lf 16308936883) (lf 9371954882630858309662) (lf 16308936883) (lf 16308936883)) (node (lf 12691792317210304249880) (lf 137998642118676) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3522869) (lf 114360215797796) (lf 3522869) (lf 3522869))) (node (node (lf 99516339658901) (lf 7822131135164449013776) (lf 99516339658901) (lf 99516339658901)) (node (lf 12685058221) (lf 9298122878036193493036) (lf 12685058221) (lf 12685058221)) (node (lf 1876131) (lf 137999715860516) (lf 1876131) (lf 1876131)) (node (lf 3228009) (lf 107759119564868) (lf 3228009) (lf 3228009)))) (node (node (node (lf 7158066364012550996100) (lf 878297595318222876) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 319523) (lf 9297942723055982067736) (lf 319523) (lf 319523)) (node (lf 114912455614601) (lf 1135024762163740748) (lf 114912455614601) (lf 114912455614601)) (node (lf 7986913395) (lf 129752774901868) (lf 7986913395) (lf 7986913395))) (node (node (lf 110511187370117) (lf 810743593928343587) (lf 110511187370117) (lf 110511187370117)) (node (lf 3020251149) (lf 138548935098396) (lf 3020251149) (lf 3020251149)) (node (lf 64327403610181) (lf 85221547114508) (lf 64327403610181) (lf 64327403610181)) (node (lf 3514795) (lf 91268994875406) (lf 3514795) (lf 3514795))) (node (node (lf 783713206178758790) (lf 14362001475) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 34638307581975) (lf 900812289551695912) (lf 34638307581975) (lf 34638307581975)) (node (lf 1728667) (lf 85222218203158) (lf 1728667) (lf 1728667)) (node (lf 3195205) (lf 114362363281476) (lf 3195205) (lf 3195205))) (node (node (lf 17044108140563) (lf 9297933711458680799248) (lf 17044108140563) (lf 17044108140563)) (node (lf 8523341871) (lf 1144009971319881774) (lf 8523341871) (lf 8523341871)) (node (lf 7852630117) (lf 137999850078246) (lf 7852630117) (lf 7852630117)) (lf 3342711))) (node (node (node (lf 10000375941) (lf 878296495940796446) (lf 10000375941) (lf 10000375941)) (node (lf 99517413499013) (lf 9371900836136794882072) (lf 99517413499013) (lf 99517413499013)) (node (lf 59928551661581) (lf 138553498501216) (lf 59928551661581) (lf 59928551661581)) (node (lf 69826975260759) (lf 91268592222216) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 80396297311661228071944203) (lf 98966985867316) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 8707709974640019669132) (lf 9297942726354516951070) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1761367) (lf 16845488142) (lf 1761367) (lf 1761367)) (node (lf 3424537) (lf 78073245138958) (lf 3424537) (lf 3424537))) (node (node (lf 936828446616682632) (lf 17046683715) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 516147) (lf 95669054717996) (lf 516147) (lf 516147)) (node (lf 778327) (lf 13154607172) (lf 778327) (lf 778327)) (node (lf 3162451) (lf 130855843250256) (lf 3162451) (lf 3162451))) (node (node (lf 7895918115861830975622) (lf 9664118800) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 55531042086981) (lf 9371954891426951331886) (lf 55531042086981) (lf 55531042086981)) (node (lf 7449927751) (lf 138001863344196) (lf 7449927751) (lf 7449927751)) (lf 3506559))) (node (node (node (lf 4764917767) (lf 1144003926154002462) (lf 4764917767) (lf 4764917767)) (node (lf 783718705347707014) (lf 92369446043676) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 12322848423588385046542) (lf 882790748243132424) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 2056427) (lf 882780300735184904) (lf 2056427) (lf 2056427))) (node (node (lf 86321394720907) (lf 117660831105078) (lf 86321394720907) (lf 86321394720907)) (node (lf 1071961176664260750) (lf 1144001175226859550) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 118211594469526) (lf 1071941932995690510) (lf 118211594469526) (lf 118211594469526)) (node (lf 3309861) (lf 10067050518) (lf 3309861) (lf 3309861))) (node (node (lf 15944596496403) (lf 6198808649475800924176) (lf 15944596496403) (lf 15944596496403)) (node (lf 2056371) (lf 1135001672419295276) (lf 2056371) (lf 2056371)) (node (lf 1585320401457315920) (lf 16846258284) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3539291) (lf 966772) (lf 3539291) (lf 3539291))) (node (node (lf 10268876937) (lf 123154966773776) (lf 10268876937) (lf 10268876937)) (node (lf 98531217821732469624815622) (lf 9371909858729212428340) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7315742763) (lf 1062958374113345606) (lf 7315742763) (lf 7315742763)) (lf 79169938022416)))) (node (node (node (node (lf 1204357) (lf 10200834072) (lf 1204357) (lf 1204357)) (node (lf 10551816850382935736334) (lf 774702702415675416) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 48933703852101) (lf 1144052852273938486) (lf 48933703852101) (lf 48933703852101)) (node (lf 138554371768492) (lf 16845275224) (lf 138554371768492) (lf 138554371768492))) (node (node (lf 79791760605869319544422404) (lf 900814494413422636) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 3154485291) (lf 1144000075715231772) (lf 3154485291) (lf 3154485291)) (node (lf 123159329702032) (lf 698140415009931276) (lf 123159329702032) (lf 123159329702032)) (node (lf 3162371) (lf 114358605185036) (lf 3162371) (lf 3162371))) (node (node (lf 87420906365067) (lf 1597516) (lf 87420906365067) (lf 87420906365067)) (node (lf 64324987297813) (lf 774711499985092648) (lf 64324987297813) (lf 64324987297813)) (node (lf 12765696389844098957338) (lf 1130534358286712852) (lf 12765696389844098957338) (lf 12765696389844098957338)) (node (lf 3391803) (lf 130852890460196) (lf 3391803) (lf 3391803))) (node (node (lf 117110136316053) (lf 6420223621556246741008) (lf 117110136316053) (lf 117110136316053)) (node (lf 16980091053) (lf 139649520484396) (lf 16980091053) (lf 16980091053)) (node (lf 1892515) (lf 1071946881670430756) (lf 1892515) (lf 1892515)) (node (lf 3195245) (lf 1062957271447568452) (lf 3195245) (lf 3195245)))) (node (node (node (lf 2483101701) (lf 107212853313564) (lf 2483101701) (lf 2483101701)) (node (lf 1368227) (lf 83567984427032) (lf 1368227) (lf 1368227)) (node (lf 110514207752328) (lf 17046683724) (lf 110514207752328) (lf 110514207752328)) (node (lf 16309182643) (lf 138004682162286) (lf 16309182643) (lf 16309182643))) (node (node (lf 110512261177481) (lf 95662612267043) (lf 110512261177481) (lf 110512261177481)) (node (lf 3020201997) (lf 7379454321087469649950) (lf 3020201997) (lf 3020201997)) (node (lf 12544308436063486623812) (lf 1062934733606715404) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 3227913) (lf 9530179598) (lf 3227913) (lf 3227913))) (node (node (lf 1140973577) (lf 1144031964036055126) (lf 1140973577) (lf 1140973577)) (node (lf 11437512784544503578646) (lf 9298059825442386935848) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 15101305045) (lf 1130533258909286422) (lf 15101305045) (lf 15101305045)) (node (lf 3211591) (lf 130855037943876) (lf 3211591) (lf 3211591))) (node (node (lf 30238650327059) (lf 7822203192758487072784) (lf 30238650327059) (lf 30238650327059)) (node (lf 17114325151) (lf 963865983540887598) (lf 17114325151) (lf 17114325151)) (node (lf 7852564517) (lf 1130533259983028262) (lf 7852564517) (lf 7852564517)) (lf 3375485))) (node (node (node (lf 13221666949) (lf 89620801306654) (lf 13221666949) (lf 13221666949)) (node (lf 8412490009117514285188) (lf 123155503644696) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12249124496039062568972) (lf 85221681618958) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 69826975162423) (lf 9127526408) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 13624270987) (lf 963869287243235380) (lf 13624270987) (lf 13624270987)) (node (lf 3154436111) (lf 810734799445983262) (lf 3154436111) (lf 3154436111)) (node (lf 65426915254295) (lf 1130494775464869902) (lf 65426915254295) (lf 65426915254295)) (node (lf 3473693) (lf 107762072190996) (lf 3473693) (lf 3473693))) (node (node (lf 1204243) (lf 5756068777307456864272) (lf 1204243) (lf 1204243)) (node (lf 94905178124558540946620442) (lf 7379508371979579588652) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 778271) (lf 16845946950) (lf 778271) (lf 778271)) (node (lf 3391829) (lf 15838576728) (lf 3391829) (lf 3391829))) (node (node (lf 963857191810515078) (lf 7822320286348798918672) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 97926681115941660810297348) (lf 98961147215924) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6912794663) (lf 1130533261996294212) (lf 6912794663) (lf 6912794663)) (lf 734170311808974864))) (node (node (node (lf 11208302727) (lf 878296496611885096) (lf 11208302727) (lf 11208302727)) (node (lf 1384489) (lf 774704902915325980) (lf 1384489) (lf 1384489)) (node (lf 5436448841) (lf 936833943771676680) (lf 5436448841) (lf 5436448841)) (node (lf 1711436586065690684) (lf 891787499989942280) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 95117487743109) (lf 1597494) (lf 95117487743109) (lf 95117487743109)) (node (lf 3154485265) (lf 963857187447865374) (lf 3154485265) (lf 3154485265)) (node (lf 48934106603593) (lf 698140415546802196) (lf 48934106603593) (lf 48934106603593)) (node (lf 3227943) (lf 10067279894) (lf 3227943) (lf 3227943))) (node (node (lf 29139004497941) (lf 702640710331105296) (lf 29139004497941) (lf 29139004497941)) (node (lf 9224227824150015983770) (lf 7896107278036934131756) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 15101321425) (lf 950299) (lf 15101321425) (lf 15101321425)) (node (lf 3440993) (lf 891802894092255268) (lf 3440993) (lf 3440993))) (node (node (lf 253979) (lf 6420169582758764707864) (lf 253979) (lf 253979)) (node (lf 1035945575462789314) (lf 9372080995515052818484) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16040943787) (lf 138001997791302) (lf 16040943787) (lf 16040943787)) (lf 963859940119330832)))) (node (node (node (node (lf 1204359) (lf 1134996726496591896) (lf 1204359) (lf 1204359)) (node (lf 105014031999119) (lf 94568200896536) (lf 105014031999119) (lf 105014031999119)) (node (lf 48933166948361) (lf 117661166649416) (lf 48933166948361) (lf 48933166948361)) (node (lf 8523735087) (lf 138004547862632) (lf 8523735087) (lf 8523735087))) (node (node (lf 92918464454791) (lf 954857689941966892) (lf 92918464454791) (lf 92918464454791)) (node (lf 11745468587) (lf 1144000075715411996) (lf 11745468587) (lf 11745468587)) (node (lf 14430150867) (lf 1130493675819008012) (lf 14430150867) (lf 14430150867)) (node (lf 3260675) (lf 882782498684698636) (lf 3260675) (lf 3260675))) (node (node (lf 96217938927759) (lf 14228414548) (lf 96217938927759) (lf 96217938927759)) (node (lf 12148170917) (lf 783718699239850024) (lf 12148170917) (lf 12148170917)) (node (lf 2056413) (lf 16845553686) (lf 2056413) (lf 2056413)) (node (lf 3350935) (lf 108862791794726) (lf 3350935) (lf 3350935))) (node (node (lf 117110136283269) (lf 92368640737296) (lf 117110136283269) (lf 117110136283269)) (node (lf 516151) (lf 98967723868206) (lf 516151) (lf 516151)) (node (lf 1990851) (lf 90170356318244) (lf 1990851) (lf 1990851)) (node (lf 3482023) (lf 1062958370959065158) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4630618117) (lf 1008913529384468508) (lf 4630618117) (lf 4630618117)) (node (lf 29140078370853) (lf 8265042148516679974936) (lf 29140078370853) (lf 29140078370853)) (node (lf 876619) (lf 123159530176596) (lf 876619) (lf 876619)) (node (lf 68727329300565) (lf 5460875831733246869512) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 7379454313395251101828) (lf 11677319203) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 130303739125925) (lf 92369580261406) (lf 130303739125925) (lf 130303739125925)) (node (lf 117112149942421) (lf 85221547343884) (lf 117112149942421) (lf 117112149942421)) (node (lf 3244301) (lf 9530425358) (lf 3244301) (lf 3244301))) (node (node (lf 5435957257) (lf 15033720928) (lf 5435957257) (lf 5435957257)) (node (lf 1482921) (lf 123156577386536) (lf 1482921) (lf 1482921)) (node (lf 14832803997) (lf 137998776565782) (lf 14832803997) (lf 14832803997)) (node (lf 3391821) (lf 13288276038) (lf 3391821) (lf 3391821))) (node (node (lf 87421443301523) (lf 9371729694952907980816) (lf 87421443301523) (lf 87421443301523)) (node (lf 614467) (lf 7896161322331974303790) (lf 614467) (lf 614467)) (node (lf 15369543845) (lf 137999850307622) (lf 15369543845) (lf 15369543845)) (lf 3473789))) (node (node (node (lf 1006706695) (lf 107212987531294) (lf 1006706695) (lf 1006706695)) (node (lf 30239724216359) (lf 6346391615862070296604) (lf 30239724216359) (lf 30239724216359)) (node (lf 7449747527) (lf 698134917183275016) (lf 7449747527) (lf 7449747527)) (node (lf 13798700558169410289718) (lf 9127772168) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 42333143932939) (lf 12080930868) (lf 42333143932939) (lf 42333143932939)) (node (lf 61026049777679) (lf 9371756724247253647390) (lf 61026049777679) (lf 61026049777679)) (node (lf 103367511432038939215151174) (lf 1130512367651176462) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3440927) (lf 9932963860) (lf 3440927) (lf 3440927))) (node (node (lf 10134659219) (lf 6641512492847125954576) (lf 10134659219) (lf 10134659219)) (node (lf 1548443) (lf 98967589650476) (lf 1548443) (lf 1548443)) (node (lf 15101321375) (lf 16846028880) (lf 15101321375) (lf 15101321375)) (node (lf 3490135) (lf 15838576744) (lf 3490135) (lf 3490135))) (node (node (lf 48929945346057) (lf 954842291477512208) (lf 48929945346057) (lf 48929945346057)) (node (lf 954873085387358340) (lf 954862082686812212) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 130857387475110) (lf 138001863573572) (lf 130857387475110) (lf 130857387475110)) (lf 774708755769425936))) (node (node (node (lf 13355835527) (lf 107213658619944) (lf 13355835527) (lf 13355835527)) (node (lf 2751782921) (lf 9371720694350722990108) (lf 2751782921) (lf 2751782921)) (node (lf 6510223377) (lf 137997836943368) (lf 6510223377) (lf 6510223377)) (node (lf 14093884496544902529118) (lf 74773770731528) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 702640716170477700) (lf 109964249628744) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 368657) (lf 116558836432926) (lf 368657) (lf 368657)) (node (lf 48934106505241) (lf 738675560972320788) (lf 48934106505241) (lf 48934106505241)) (node (lf 3326251) (lf 738672810179985430) (lf 3326251) (lf 3326251))) (node (node (lf 83418980840614172431630340) (lf 85771570872336) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 499741) (lf 963864884029259820) (lf 499741) (lf 499741)) (node (lf 942181) (lf 1007734) (lf 942181) (lf 942181)) (node (lf 3162467) (lf 882796792335859750) (lf 3162467) (lf 3162467))) (node (node (lf 1269899) (lf 9297861658262689251352) (lf 1269899) (lf 1269899)) (node (lf 1035945575395639430) (lf 117653516156982) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 68726792429645) (lf 138002668650576) (lf 68726792429645) (lf 68726792429645)) (lf 13087408144)))) (node (node (node (node (lf 1335435) (lf 756694358065217564) (lf 1335435) (lf 1335435)) (node (lf 999903581552459918) (lf 783709903146827800) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 57729796874249) (lf 963886874261880908) (lf 57729796874249) (lf 57729796874249)) (node (lf 131407344877742) (lf 10402840680) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 110512261111943) (lf 13087637548) (lf 110512261111943) (lf 110512261111943)) (node (lf 15772016811) (lf 117658213859356) (lf 15772016811) (lf 15772016811)) (node (lf 8929188018558074372242) (lf 1130511268005314572) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 3350935) (lf 7305586271203111387150) (lf 3350935) (lf 3350935))) (node (node (lf 711647915559436422) (lf 1135023667417153620) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 12148056213) (lf 7379508369780556333096) (lf 12148056213) (lf 12148056213)) (node (lf 2056415) (lf 1130511268676403222) (lf 2056415) (lf 2056415)) (node (lf 3506497) (lf 129753513033766) (lf 3506497) (lf 3506497))) (node (node (lf 7822230218758660702340) (lf 7379472327789397770256) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 4228309039) (lf 963865983540707374) (lf 4228309039) (lf 4228309039)) (node (lf 7315726437) (lf 891803996086911014) (lf 7315726437) (lf 7315726437)) (node (lf 3162487) (lf 129749620686936) (lf 3162487) (lf 3162487)))) (node (node (node (lf 9463472261) (lf 1135014318951071772) (lf 9463472261) (lf 9463472261)) (node (lf 88255274414894044026257412) (lf 1134990677303197720) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 59928551710733) (lf 9371954913417183887446) (lf 59928551710733) (lf 59928551710733)) (node (lf 13724936101522781798452) (lf 639585919782993928) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 1006739467) (lf 1135002774548742190) (lf 1006739467) (lf 1006739467)) (node (lf 846771849111306380) (lf 94568603549726) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 120960574963860) (lf 698139315632504846) (lf 120960574963860) (lf 120960574963860)) (node (lf 3375377) (lf 891790797451083790) (lf 3375377) (lf 3375377))) (node (node (lf 114908697059465) (lf 16912769148) (lf 114908697059465) (lf 114908697059465)) (node (lf 516157) (lf 783720898263105580) (lf 516157) (lf 516157)) (node (lf 6510338135) (lf 16845668388) (lf 6510338135) (lf 6510338135)) (node (lf 3359055) (lf 13288521798) (lf 3359055) (lf 3359055))) (node (node (lf 118207768879239) (lf 9297969740255699828752) (lf 118207768879239) (lf 118207768879239)) (node (lf 1663171) (lf 117659421818926) (lf 1663171) (lf 1663171)) (node (lf 7986815079) (lf 1130512371275055172) (lf 7986815079) (lf 7986815079)) (lf 3383707))) (node (node (node (lf 1543626759) (lf 10940039198) (lf 1543626759) (lf 1543626759)) (node (lf 88859811084653856798556166) (lf 86871887822876) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7449698319) (lf 16845438984) (lf 7449698319) (lf 7449698319)) (node (lf 1007723) (lf 747672310840082440) (lf 1007723) (lf 1007723))) (node (node (lf 42333143932933) (lf 1144021519816441908) (lf 42333143932933) (lf 42333143932933)) (node (lf 131403384938639) (lf 963857187447685150) (lf 131403384938639) (lf 131403384938639)) (node (lf 122609976533143) (lf 85221681463310) (lf 122609976533143) (lf 122609976533143)) (node (lf 3178789) (lf 91269531746326) (lf 3178789) (lf 3178789))) (node (node (lf 14161207443) (lf 83572547584016) (lf 14161207443) (lf 14161207443)) (node (lf 1564827) (lf 94563100704812) (lf 1564827) (lf 1564827)) (node (lf 1144037465621446814) (lf 2056280) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 3359067) (lf 130857722298476) (lf 3359067) (lf 3359067))) (node (node (lf 1261056275853246472) (lf 116557896908816) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 1630279) (lf 1144013269854945332) (lf 1630279) (lf 1630279)) (node (lf 13282128667113555558440) (lf 108862053744710) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 810737552788455440))) (node (node (node (lf 7305658333200028598407) (lf 13087604776) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 7046766629) (lf 95667980976156) (lf 7046766629) (lf 7046766629)) (node (lf 53331750363153) (lf 1130534357481406472) (lf 53331750363153) (lf 53331750363153)) (node (lf 17114718431) (lf 1062924286098735112) (lf 17114718431) (lf 17114718431))) (node (node (lf 774704907479523460) (lf 1144024264971190339) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 3691421747) (lf 117658348077086) (lf 3691421747) (lf 3691421747)) (node (lf 53332287234073) (lf 891797948303196180) (lf 53332287234073) (lf 53332287234073)) (node (lf 3309873) (lf 82471291781142) (lf 3309873) (lf 3309873))) (node (node (lf 99516339626131) (lf 6420178585559972954128) (lf 99516339626131) (lf 99516339626131)) (node (lf 8389107765) (lf 7896161321232462676012) (lf 8389107765) (lf 8389107765)) (node (lf 1892581) (lf 882795697320525860) (lf 1892581) (lf 1892581)) (node (lf 3309923) (lf 91267250585638) (lf 3309923) (lf 3309923))) (node (node (lf 10478020865789331144716) (lf 6641539518842936737816) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 57729259987013) (lf 1144030862041055286) (lf 57729259987013) (lf 57729259987013)) (node (lf 13429720636300764741676) (lf 1071971070926241872) (lf 13429720636300764741676) (lf 13429720636300764741676)) (lf 711652308504789016))))))
set_option maxRecDepth 524288 in
private def p31335 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x441e26683e6a183089c86051058b864352881c0cb0a59440603b83f6a1ff168c87ec5bd0bb943ee099808ca1f3168484f46b38bd614b215ac6b3056a177287bc2b50d6543ce0f390f287e70ef403883f28f1f1eb43c746bb8f561aea875c2b30b52111c87550f58dd60bea879c04101711c363df870d069d4356113827721a943c62c8861e9fef08bc7fb44c583c202e2260c4c10a2613121edc3bb07b51be629b82048dd71be437550ef8776012c1ec50ed863a0c641b747278e4e12a43d6875b0a0d43ae2f285fea1d316342c78026a1cf0b2c09050c9876a0ca485d90d721921cca872c05d21a11de63d687790af9438e117826a8f3f1eac3cf40938bd21822048c0910002024a870c3b300620f3a86fc5e90c3d40d60f19034a1bb1b2c36a50db853e0dba837d06f0e4d436601887b0a1af089c2e78260a1ab0b3c12f50d38596049a868c3b50b96132c1f350cf8f061772866c3af219715740d1478d89aa189c32b46f38f1a1bca864c7690de1431e39990c58bb21da43c550c3a0b61e0a860c2d104bd1ec61d985ad094e0f3a274c3bd084a1ec2273c4e70a3613a2807c07d201d42fe24b84e4a17b12a41e750af865242ba3c6c7170f1a176a85dc5cb09aa0f9a85cd09f00ba42de3c5808f0d631da435850b5807e04ec84950af844e42ba859c00f00160712858c00b038d42be2e1806504c10fbe1de83eea15b01dc1f950ab8a5e42a62a985729fef01f47fb50a7837a156c27250a5831214dc25f4b598afa19543bc87ad0f4107361bc837306ea2d620e4c1cd002e0722851c1570331183e29785728c17183c2c0860aa14308140ab8622a13f17042ef509d896e14b2136c3ab04d9426e0ab81c6a133198c09242b58e2e1e3211dc225006a0ad411d509782ae067a34fc5df044a0ad401a869ea12b032408e5093819203e27e3c1f31f8e14b2844c18121114246090829901920b1a847c3bb0a5e0f72846c7c90e2b0d3c3918714a1170cbc3e1870b8f521c2a844c5371f4d421e1dd85b7205e06041ee420983e20822842c5570ae5420e06480f6a10307dc0f880f68f371eb43cd507f8192047a83ec2310532009a83dc3b500d20f9a83cc6e50f3b1e543ce507786ae0da415f5075845e174c2cd50738c421aaa838c08d0dc31b84837c7ad0d5941b63c386fd8f461bf2835c5dd20d3097c833c6210f051be63d586f8a0cb023439687ab0d55418e00b801d023d4186257905f8f6a1d463d487508f6301141ed46a18f621a843b68568a0bb0ddc1d843cd87660f3282dc7ab0e59416682c8f1d04e23c2a82cc27f04f23c0282bc1711d9d4156112823a8cd71964335505385c2187a828c3b30b4610441e6504f8d6e1b8a826c61f052e0dba825c5a3082a177a741ce83026a04b47564e839d0604c4747504982ae066a07fc435089503ee07d800d01fd411e0f783a10352084a1d2c1ef074a042c10a5045870617ec337421d8ee21dcc38f41a383e608720cec6610a6a19ca05ec19d001e068a05dc0bd001602ea34ac04f07ad1a4e00486950d25410e2f6843aa083032c07c503f8ad619ec80ec7bd0ed51b1e3d486c6800f001c000901ca07b0eb4341503b8b4a08ea81cc5bd0bc140de027819e8ebb1eac3c146998d321d74281503582ae072a341c6630d0540ce2119018a0631584245502f877608b40288026a05b1284281502b8b660f72814d0250bbd409e6748ce70a59409680f8784a04716dc02883d8a0431da4395501f8f5a1b82374c4a914691a7e3c6823b0d3e1ba2068c1f701a140762818fed079d406e06d80dd14e51d5e3ca875c8da71d5c36943f1877a0fc280cc3bd07e5405e2e890158baa0b8a807c3bd201d1aa636e856b0d521dd2802d0050da5404e30882e69f7b119c36cc6a50db11d0e7de8742a02317a430e500f8baa0fca806c22f04d9402e0ab81c48da314cc3685009852e0b9a803c38d040d40163df876aa007064c0c08026a00305f40c68026840f14dc10343f7877a0fda7ffcff10ad53ff61de85d507ed3fee39486b78f461ada39fc7bf0e7d1b0e3ca86c28f231e8c3c847078d521c1a7fcc7ad0e4d3fde2ea826a9feb001c00085a90bfe0f343c887a30e511d4e3df87529fe71b2c3b646a58d4a1d0a7f8cfb50ed91d5e3df87ae8eab1dcc3ab46a38d461d527f1c1f11fc53fbe39587690dcd3fb639387ad0eb53fae38287a90d993f8e29c8fe29fd3177c7f3c7270f5a1e127f2c1f303ee047a7f1c39104113f8638287a90f693f7e14b82e29fbb162c2c8861c9fb715fc2c0861c9fb31a9c3dc4fd781a617cc7e84fd58f7a1eba175c36305d53f4e118823306dd3f4614b82c48cdb19643364fcf80d602dc006811e9f9b3efc1d84fcb8e361b2e3d986ca9f9309041c382be843f046c10f4fc782be0872381c7b30e053f161df83c10a593f0e24984da9f830a5c1c3836e83f707b40fd4fbf9f6a1c6a3bbc389030e3e9a311c209040a0e240cf46218f561baa092c6210b12188a091c123002a0492390c6a90e411a4634887770af93ef63cb87c49f77055c0134fb983e6087a7dbc497097d3ed63d987b09f671c647d8c7bf0da53ebe3e386db8ee61b6a3dec7bf0f793eb61c382c09f571ef43df87188da30e3410446a78d4e1b427d4c5410ad5081e0f88189040d3e9e0f882069f4b07b41bb81fa9f4707bc2a2839b0425) (ReplayFast.packedGroup 6 0x8f28e6c07921c5472e2388a4ea393012c1eb51c7811a1ac43c59044a38b169484f51c389be0fda8e0c5a5232d46fe2db805107b9410e0659042a37b44f404851bb811a44f6358913ca3731704206802f236f16948d742a18bde0a82814c5a50b7a40a48cb50fd8b4a43f215ac2b5221700ac02b910aa36b055c18f819ea3670a147fb51b180a20f6a8d7c2b5011946b621190eea357168c3a3c3cf079a124c226873b0e8d46a615782faa34f16bc8cb50c18b9243028d2c31f04a1468e2e48770a34316c41e6517b895245ea8cfc08d20e6097a8cec5d504d1466e20285dc964f110c593519980d604ec0649158a32f00d41579054a0db0bec83685e0a32b144427251938afe40628c8c3871fa1463e0dc8162a31b01b40f280b8a31709e488f9067209546262ea9122a30f12f48c2c51b0ae5460e25483cea30309fc20a917aa2ff170c8b3517d899a100c1f3517b8b6241547f783cea2f340a43b251778b6e09424e8c9d112b606ac4c1517586ba0b128b9c045085202da8b8c5b7049d45be88384cd0d331a64398516d80da0794059516b8b4a40a28b4d01f0f0a176a8b3c03d0b4a17743c2901f20aa459615190b4a2c716942ef50a18b8642828b0c5c304f6097a8afc05b04f644228aed15922b700740e551598b9e01a431090e704bd455e16f91258ba6403277bc157224a426a361c2df0d853bd677a84cd1ded41463c28ff908e64142883c067220d45562b4870f0ed9454e14f859aa2a3058c0134ef38b1218123a2c7451de53fee2d480bf006e0acc0728ffb079944ee13c913aa29f1104828514d86160cf281cd0391d49141686884cb0a09431e2cf90c6a2970d5410451498b3e176281cd0391d4a01c4783845b07ee174478747278e4e1c8a8a3c5d107ed4286850906aa27744ec83551459ff2450e3c285e0a2830ebc2ae8fb8a27f1e0c84f513d8f16178289dc6210bc544e67fc87852095060e0c18162a26f16842ef503b806e40ea89ac5ad079d44ce0d683e6a263282459581ab155d44ae2d18794a23f0b3c12f5105875608627b9d0c30bc13bde26a8f729deb3bd42658ef68a0b1cc43ab85049edf0c140b14745899a133c7b747298e8a1ca22f1c7830bc3178c2ba85e0a1f3155c10d50d58f06176281cd0391e0d432603883f0a18b157411050bb9b02360c29650b98d361bc2850d0672089421e82285a300761e147fc83cea0d7018416785c304bd41162d185dca077110c828503988b23c127f4c5b307b11efe07380268f67155c7dc47ad888600dc2d18fe920a11eae29982048d87174c13440098d8600223d4c5d507e91e9603c912a8f47103485c479783e24282311c1f10c451e562e1906a8f03170c81c477f8b8643123bec051210d1dee20490f88ee7015c882477180b643523b4c06921911d9e1da90ba8ecb089481d47638cb2411207fc47101fd083e0f7820e842b07bc10a4239844a08e211fc225047d08f6112823c83fb07b40fe41ff83da07fa1e5c3b307950f461d983d0842707bc109421183de084212ec22704b90f9e1da83e684bf089c12f421f8756087a33ec65b0cf919e632d86788cef196c33b466f8cb219ba33dc65b0cf51c8e20a911e8dbb1c8c36e47118ee61c4239ec7730ee11c5e3b9873c8d2f1c5c34b469d8e2e1a7237bc7690ded1a6e3b4869a8e671da439946b98ed21ae2063c797018d1cee3cb873a8e0b1ea4382470f8f661c3a35ac7b30d691cde3d987368e271efc38947098f7e1c223b0c7950f490a563d182948e8b1e8c3a243038f5a0c0a380c7ab0e011a3e3d5868e8afb1e042be475f8efe15f23a5c77d0af91d263bd857c8a1f1d9c28747478ec6143a389c75f0a1d1c463b2850e8e1f1d8428744958e961252380c74709291bde3a48494869f1c4c1a746f58e220d3a35ac70f069d0c0e3808302852b1bd414a46978dee0a52063c6b5018d002634b80088d1f1a3c004469b8d36002234ec69d00111be60f886f8a25f14cc84250d780d2435a872c40b21c942b61de90ac84db08bc136423b8b5608ea821c3bf20850e962a783a48d2b0eec34a502b877640aa368c1f10da1058e0fa81628c63199431842a184620a82134c22f04d110ee1df843a840707c4101420583e20812105c1f10415094e116825284a308b4128424d845a0932127c22d049d099e117826687af0eec1eb43dd87760f722f8c6670be10fd61de83f4861308cc184449f8782127a125c22d0495086e0f9821a844307cc110421983e60862339c6610ce544b61c2866c87b30eec1ec43d587760f52811c3bb204544ae11781c9022e099a894c49709c1449e0db8026a24b043c0134fe7882a3f9a164c2891fed0b0e16183550591448e2129018a24301c41fb51178a1e0d3c88b8764a17b105485e511f807642f2835c27920d54476038911b8ba240623aec5e90c091cb62e0872d0eba427a88cc5b321dd445e3b98712a22b0a24037826b845e174c13550698eda159a396c3b50e5a0f9c26381caa07309e4113903905a241a2862c2790bc141ae11382d120d51cae862872aa22716842ec51118ab240f27f3c03b20963f9c85e503f8a8640fa887d0670bbd4436059800d02411d3e3d9874ea17b0ecc2d190bca20f0ed48834ffd80fa3ff284ec15b0a5912e625c909c879f0ecc1e74261844e0982885c12b0119442601681d9011d)) (q (ReplayFast.packedGroup 6 0x326413485bb19560a0c944484784ee211a459c2b3116631e62238c59967e14841af86830c2e2df2459c2b318ce37241418b129123013402181f703ea40bc014826f048a224415988b318ce04cc1428d9b05a2172402d82fb0dd6097a459c2b303e2111c2d490eb14de2d443c99021079a0f440ba8c5908323422448c26f195616f4944484785a2172402d825f0dda3fe42e3d1d1194d10f61ab8369058a07d41af81f7087a211c1168235205e208c0138dfd0b8e0acc9488cb319320b8c16888bc8b8f0ef41b481f106be32bc7118dcd1bce171c1718dad05a222cc07088268b8f171c01b826f050e31e470a8133080201748e34847887a0d5c1b482c503ea0d7c0fb928d108e0b8c1178d0c908f4a340fa81f703e64a3c94d88471c46362c16882d3006a36b4671822f023a009c0948890908f4a3c0fb81f3024e07d40fb9299045e009c1dd8846a5374a3c0fb81f319660b4c0938c88a51b4a6c9468caea5370abc1598d8aa5334a6416982cf1b614a6629585210a32149c66682d1204d434e0fb81f3024d414e6cd82cf19a1208e0fa81f721a510f621e835706d20b1441181f503ee37f415882b3192a08b481780270b0a093c1379053112a243a829c2b3077a32840fb81f5056232548178c9d1932414c03485cf0e82315c0188401252d414e2c9858d06d20d7c829529783ee07cc0938fe5059604a48cf5293a0e60232869c24f045a16140134dfd86ae0da416281f503ee226c686c89f004d314e1cd83b0912b225422284411939225665284471b81211e0f98895108e042c66884471911222e445827f04f235ea445cd8904e236a23a0c13f1fc910f60fa81f7195e10f4013822d1b160abc1ab8369058a226a21ec35706d20b144118dad195e18440fb81f307760ef46e68de7006e173c034843d1b160abc2d8827120aa1d0436f443d8b0a093c129843d1c291d06310911f04be434c671443d84de36b41de8de700d2173c1dd8dcd006e314c1b481eb03e20d7c1ff85a31a1a37f48108733079e0f3481d83e7087a124c2a3870f0e8211a408082cf05c2209c070888a9bfb01a42e781f703e61bc43c5906b04be466c67182cb1bfa389e09f811c9a1b0eec6e683bd1bce0ffc1378dad00d200dc63c8133063e02346868e270d5a3fe489a482383ea07dc117802707760ef42c29293195e37346f380371046362c127826f050e31e470a8133083201742e091c690470eec6e6803703e20abc44a882301b6224670a87db077a379c1dd8dcd07fe09fc3b2889110de1b9c05786b118f201740465293a5264a4294ac27f22f14a4e158889ea523161494882b3113d4a4664a8285049d4a3e0fa81f71116221c013528d85623252945c1291fc94a260fb81f5205e3274021804d18ae323420c9287a10e12b465b528583ee07cc04881b30252047c644469989961a64868528381c207f2940c5b3097549fe7e6866ea4fb0e5c19583b10e161c7293dc231045e0b8293cc537019e03242968359041149de7f1804724a149d60e081c3004d49ce2a1865b03da1c3a938c29d05cd49be2ad81bd043549b62ad81bd034549ae8f78ff30ad149a623b854123de499e7f9856aa4cb148c28e84e4a4c740142b451ef870203640fe466ba3de19aa928c53924a1498603b84eaa4a714e492942e9890a052a172c2e906ba0b9292fc1890df1491e1c49246a4bb48443b1525b89261c4a92cc1890979495e390850ea4ab14cc3bb5253830e49461c88fa6a49f18ec18a524d893a058a925c237062112ce25987b4a4930ea42a8867aa48f061c10152458b6a093a921c0792015404e0809012a4830d04195523f8b6a19ca335c5fb0cd548f61c88206a47718ec7f05239886a1132259c751096548de34d875ea46b0e7433c475586fe18ec33644db8eaa136a919c4350e2548c607780e9004d48be2d983da8e2f1c5c224522d886a1122915c18f097d48a629986d11f4e011c0758179004d3f861bf8fe10cd91b5e38586d6a44f14cc7d35221871a4882912c7bd0cf5488e24c8162a44314cc8f6521f81e2080c16282bf030a48762da8250a437125c271521981e23f8a90bc0f10405485621a8468a42701d401351e58b064792908c7b90e7a1592907c07b20151b6636c8468a11b196c32882ff211947de1d591f6a41b0ea433c920b9f5e0852904c74308c9481e2a6843524051a5e30b867a8afb1a5c2be520582de07ea7f0cfe10629480e33d874308d148061908363058147fe24b84baa3fb06547d351fb8bf62a9a388c7110f8d4236846867ca3f3194433c51f3a3e6112a8fbc1170f6547d608b82e683b71b140ed51f38e761b3a3aac7550f8d1c5e38b87b8a3e310ec29651ef8f6e1cec22651ed81e20822362c6cb0d8947ae15f829b0c0947a625d91e7809e3fa28f2c5910c09478e026824aa1af14cc10446f580f60fc2193c5b1232d0c8e4aa810b12a10ab6021824e8367015c097808a818f08941da86ad0d56407c310905b20aa435c1f382ad054a0c9c19181b30dea1a4c21c80c69f7701cc7dd51e18b9e097a8efd197026641c28eec1590611455e03a9156a3b700bc0999071238147660998090a3af0234358878b213d475603b911aa26b12b489a46c380ea1b0a8e9c5c30bbd43c635586210ee5162e2c590f0a3a300b420b9182a36316dc8d851cf84fa16bc187808b0dc2) (ReplayFast.packedGroup 6 0x37ac2d291c10b7a45a262bc08b18ae31f463085bd0b4a09fc8b491c08117014c0fa81f7205e022c633841518e1022e0fb81f5205e08b41fc82830832103464e8dbd077a009c045824586d20d7c0fb81f3024e4054856408b809a33ec099802b1ba20da40f8835f05ce334405f805705a622ec58e8a7f116e09145cb816902de1a4c356808a990b118c668405380a6356a640c05719b5024e2d9809298f336f46bf8c4d80ba46e2448c27f2381014e0fa81f700a6224462b8c67205e318413f91c1203e1e140fb81f5205e318413f85e091230a0c4488c9d0bc204cc01582830f0a1e2c80f86b1238202346bf805d00b636f48d98d9a91230a0c0fa81f103ee40bc4488c950b4a00bc2f087850f16407c358823d250a0c2c0e881d703b2323c6468895809e428a448c2831122470480f9142912307dc0fa902f050644f40fa81f323b207440eb8890908f409434f47d99c5a174c6dc46ff80ba0f9a029c7d9050644f43ec8283228a0a0c01883c30e461ec465b8133011a014c02d8db480a732dc099808d00ba47640eb81d103ea07dc1178847050a225467f80530dfd22560f98894908f07cc09991d9011a07440eb805d108e22569218d34908f3fdc67f47d98b46315c01b87d9190a16fc39547d98f62320237fc3bd004d1bee2f490748dc707d40f885190a4e12ec0cd469f8b7e177a21ec1f503ee43a21e8c13508862682061c0c31ac9038e02c81d30115030e21e835706d20b1428c85270186038c1e882b30dc6011402084bd0df6029437f8ce31b8a1a7c6e08895026a268234fc4271b921a7c6de46ff8566111c5ba89a10fb204b409a8cbf0e82340a37dc5270a32011402084bd07a20acc37f844716ea1f6468286fb223633fa3ecc4a91ab51bfe0228d468d3f16ac13f85c108121a7a37dc3fd16d51b8e0718c5c8d6f35341ff8d6087a300a462b80450086010464e928d192a3234655827f0eca1b9c81090bd194d08ee1ff909e81c73244061843d00520d5c1b482c502661bfc37d805d01c60ad466f90d305960b7c6d482770b9e097c94b86ed0802407c6e4823b07a10ad602e859f050610348eb40e380ba0ed409982b3005202fc15a87d91b9201440278d891a12089413e823b0dbe1b8c373868f0d6e1ac4071816701151f6609984010b8d0ad62cf8283081a170415a46fb80521f6409982b31bc60a0c42386ed0df60bec16590d319aa41ac8928d9e908f167c29581f50a42146429381f71ff2407c11d90bb205e36f4223841907991f6615981f703e6174480c83f90846211c63c812705be31346e48d9b05061f6263cc2b319a231362238b78908f04cc2e38dc905061e4e89e910a8dff04cc1598081087a00a41ab8369058a1e4c22288951bf201441418f07044a470436f86e30dce1bf435882fb0596434c0a38cd900ae1bfc0d9479382660acc040835706d20b143c947d980b6170c94b4793829a268237fc02903e226844b487d9088a225406b804f0d1e059c68146b983ee07cc16f81268b8f111c7fd40c38b8e030c1418d6089471e4c81083cc87a301446c440c38b8e10f437f80c3078632bc67140c38dfe315c1598c4d06ae0da4162843d06be211c1738d6b005207ac0f881f703e6319c2d490eb088e1e4c5378abd0d7240841e8811f020204a407280c307360ddc2a782150daa1b2c38784a303f51bfe1ab8369058a10f41af884705ce0114021928d0dfe04fc44a8b788dff07dc0f9836906be211c08f82e68b8f0da41af884705ce0b2c21e8357058a07dc0f985c70dfe00a463c8d8b18ae01140218c9d251a32542d482fb20aa36b680f86fa9b170acc17d86fb0f1e407c875823b19c7338c028804518c1338e63380431afd31e66598c7d056601146e88447161e028c4d045c786d20d7c42382e305ce0b2c21e80290b8e4a3463c85ab20aa1b8c37e82fb06d20d7c94582e68b8f0da41af884705c60b9c21e81f703e6171c37fc129023d171e02681f703ea40bc165802903e6338c6c585c71b5a0acc17d86fb0dfe1e3c35890eb011633ec0e881d31a3b42cc68e4dad993a10046d645c783ee07d481785c70119362e1658cb31ba20acc70c841920d9338e0fb81f5205e338c6c580910b8f1ab43578ff90dfa0bec1598c9d191a16a42e34d8b80b207dc0fa902f03e607446c581c50bca323c68e82b3088e3fd26c5c05d236637aa671c05d07f236b46c58ce31bd536b61fc8ce31941362e15982fb0df61e3c8758dbd19c717548564c79805214ac29085190a4e4a3464a8d8f026631e417d86fb0dfe1e3c35890eb1afe013c67b8d0d23b2022c1fc805d19c534360fa81f303a2074c448c1c51a31211e42388911a79338e85690ba98f316ec2ea8d811b1201742cf840d235d22464488c7904fa32be13f8c7498f331e44238d6b251a08ec37186fd18b207dc0f98127198931e6448843d108e35ac9468c57192a16ac014827d20aa407c3c28cab0b7a17742108ca69123224464848b383ee07cc7134891887a01141ab8369058a211c6b585e5251a07dc0f98891116616ac11d86e30f221bf487585ff112a31647138cd098b30b4c09682fa916701140fb81f31afe111c59f8b0f05a6028c08e8cc8912301144488c791afd2246022827f18b2111c6e448479ad607dc0fa902f087a0134021835706d20b1444888b3193a315c64685a9108e))) (q (q (ReplayFast.packedGroup 6 0x35346ad8cf31a8e35d40338d029c2b029c21e90e29a1304ec02943d187a207d40f98d15111701b40e246e38a4214642b943d187a2010402286e28fab116466246e399e6351c28c8527097a356c25481d514890f466848e151a121b8c13780b307a204ec44581a503ea148429381f7045e009c1de84eb207209fc3ea4e1580de222a684c26f0b6a34241274e09897e46fa684c2bd1a111b8e37181411a13014c521c06f1c4d1b8e43681a504de148428c8527017602cc213806f09c61b8c25e8e0904f237246848de31486380a704c5270a3212f429081a509c636946cf8d9b19f2290e26684a903aa290a12ec02b221602fc12e86aa9bcf012c8404dcd86d20d5c0f881f701ee03ec02482c09a0b050401f80b6994b07d40fb822f00fa009a64ec5b1007a41c482a4c8580ee10c212ec2270d76188412f825d021a15ec0d7868e98fb09cc20f85c3236d316622c8d4c964f154410a4b1780ee434a4e6c00b024d22ce39483cc915b167c13d85dc911f31f48e38dc090eb0e143374823874a207e7d983b08fb701f48ce47d789ee06ac69347d599be208c6fc46eb84ee0a0c6d44177912236b417d40c385a243d48604009801205da054c5d121bd028e0298c91025a04cc662806b18b9014e051805307a2324409686ea8147030c02983d110da207c05180af01520da40fa835703ee1f54013822d057e223c3eb47d587a2014c05180c310da207c05783f904de0da41ab81f10faa324414582bf10ea03843ed48759a7a351c3a0c03d0b62273419346eb8e823312051c0c300a61bac1e8886d103e028c24446eb83ea07dc37585850b0e009a375c1f703ea21d4013859301861bac304487f9b1e118c66446eb992207dc0fa8875004e0ef421e80c300a60f44436881f04de0da41ab835f05460afc143887f0dd636f458b82e31ba222cc642487f86d20d7c43f83bd1bc60da41af82e31c3222cc2318cde8dd70ef41b4835f164e0b8c4599299115a0ffc6cf8cd51bd641ac3758c58964f10f458bc36906be21fe3a082e121bd21d6061836906ae08b42ca8de690db16cc022842907b1207e1e8805306d20d5c43f822d045e0afc445886d103e0abc3a0822f19320d7c93d8c89059e21c240fc1f1103e08b464a80e110e921fe029887f008200a46b08b171922351c67988910dce408485e8d5a962f010c69e487f9ac207dc0fa802710fe09e421e90e31a811f7635b8d4687a3014c3ee828907a127367f783cc90ef45ac44843d18fba09ac1e8482388b2378a1e8c0530fba0a246a980530fba08bc0fa81f707a2010c01383bd10ed0f4602987dd104608bc4b880c306d20d5c15f89cd00822c5c2ea919d05962c9c09a8c9d07a2029480c4c9d9b9235fc6528dcd1b5a2242593ccab193a10445934ca59b9209fc6bf4b179c2a2c5c22183d1014a2dac1fd84111bc52c5e7048dbc939b07d40fb8ff5004d208e1518823162e2732411c0431045323665582af1b112c5e58b8ff710dd2c9e64a8cab1966323413f85bd250d2c5e1ef8e15055e115c6c749cd994a0abc78349939c5a327243bcd531a9a115c6b547dd8fba21dc682488fa09e324243bc7dd1326014c43b8d4d110f10948ea487780a6354c43b835706d20afc4c98e231922351c6b08411111d21be29585210a32149c65082af21751f761ab836910ee0afc6a9805301861f74443888b11620abc4b388910dce4084437903b20a521be09a85b3008a25c43eb886f015e0f624b3ccdf059e36a2458cd7b059e3322443c7dd06be0da4170835710ee0afc0f88967110e209407088b0933f35ec445906b1b11259e6a987dd026a0d7c1b482e113260d5c43b82bf00a607d40fb897112ce388c013888b133e0abc6bf84111b11267e4cd80a3161925c60fa81f70776011401349679aa61f7409a835f06d20b844c9835710ee0afc02981f503e207dc71180271116259c4b880a316291f761af836905c2264c43b8d5300a6328464c8c89192a09c409882cf077a07d40fb899f087a009c80c8871015e1f724cfc99f135a263c23780a91355267e05280a3162a11bc58b49939ff60d5c1b48877057e354c0298c91202a223c20283fb1b91223e445813503e2223c4b3897101462c9c6a34971939a25c4070899e92cf02a40528967132603844c6488f911604d40fa81f7111e009a80ac88b026a07d40fb8045004e4054447c88f1a7a0abc43780af0fad223e447904f855e34f280ac4050806380a682c36906be34127fdc35706d221dc15f80c31feb16142c986089c5b0abc6bf48779aa607dc0fa822d00a6010c0138e23192207dc0fa822d0086009c8178d47026a110c1fd87e911ee02bc43b8e279a8209e46b04e23877a3532437c1f503ee21b443780269c2b328422b8cb29c13115c6e84dfd883a380a6f3c2bf0c1137368d48d7e9b7307646d24d8b882e380a69acdb11b3e118c6664d0585c6434a681c4a90d31338e4da8cb785da2692072d04f01c932be017802b1929014e0298d6098cf017483290e48117131c37f405381860da40fa835703ee014c0458c67205e0afc0494c6787f2446c6338c6b884210646e24c6798d60ffc6334c7d98fa106420f8dc098fb31bc2088c6698af108420f8df48117014c1fc808b18ae10842068ca718c2382412282831b0a336c15791c11b5a3162630c2830a56148428c85272176) (ReplayFast.packedGroup 6 0x1aec02e808d0d5a407c07e81eb05461d943b841eb86ca017404686ab0c421ab480f8ff91aca034c0f885190a4e07dc07e82a3057a1d940f5899f1afe16cc1ee8d03097d1aee1b28d6503e207dc6ed9081027a03f466a82a3057a015c6c0808d0dc21d9232fc26506ca04dc32f86ad011a01746a6465f826e034c1b28d650a5607c429085190a4e07dc7fc901f0cbe351c07e82a3057a1d940f590ba8cbf11b40408d650cbb10c488c426584ca0124023800b06ca0a8c077865d203e1d9469e465d8cba07d40f986ad0e5e0234047812f03a235342e083e7098e3f940e38cbf03a6330232ec1f703e6017402d80571b3e335416f811c84cb0124023804b01a60d940f881f301f604a413286ad011a024402e805903a242cc690426586ca407c1328cfb1afe1694230c23d061e3752132cff903d633fc3918dde83d7168c1d9836503d601742e0808d0d561ac482d878b07ce1d1c32e865f18a20894348425d83620974094852b0a421464293812f026e099423090272102002c7f244618b820d940f88461210203ec014804b00920a8c6bf85a522f111862e0805d01a60d940f581f3006243fc3c287831ff2416c1f3846108ba42048d5800b20fe313a132c36503e237ac8408de701f600a40248dbd0546360487f90250ec909760d8836503ea07cc12e822f04ca1aec6f585bd0f2643fc3c586b1011a024402a805903a20714690479386ca35940fa81f71b7a0eec02580270de201548db46bb86ca35940f881f700ba170404686ad0d561ac47fc901f20b61e2c1f387930fb21aec3b282a301f91d1e2a385c10b46466c3a383cc8fb331542a385c101a60d940f5804b009237446c785a32342466c3a3c4350e8d1e4e1b28d6508c6115c87f8c4d0ee2012c0248c788ee307c40fb86af01ee03f409e8769857a3c1a132c22f06ca35940fa81f103ee00a4018802f0d761bc423186af00ea009c1dd826518f11bc629581f10a42146429381f704ca42ea35dc1f103ee09946c746af83e207dc1328cc88aeb04f47f24265857a03f212ec25d036235ac02d836503e207dc86080c30de20a8c358808d005203f212ec1b106ca35940f881f71b3e31346bd82bd009203f20d8c25d1aca06c463089930d5e378a0d8c1b100a601cc03a825d00aa028c1b282650aea32846cf8d21005602343558621215e37c22bac3650146014c02a825d036201d4039826519220d94015808d0d56416c2ba8d3918ce349a2bac5c10ee109966f18da91a561da470f41b184ba06c41328de3194233542ba86af87f210648118dbc8aeb0d943c9426583620974029805501460d94132840d0b8215d403c86bb0056023435586af20b61bf43ec8cc1220e336a3ecc05300f235942da800b01460d9423187d91a6217a42e9861f0596098c12782a305f51f662e080550ee31d9c8838e108d77170420683651912323c70a86ab20b6441c65345758b82103402980550aea00ac6448c990ee61bc439983e7194e132c65d4575881a028c1b2857519d6319c66d4575881a014c02a80a306ca0234355862106be0da4170846306ca10346b2906b1a6a17a430f87d918ce3692132c05300aa028c1b28cab19be00ac4c9808d0d5618841328d2b00f236a416bc5cf0ee1099665580530146264c02a802b06ca0234355905b191906c612e805300aa028c1b28d6506d20d7c0f99077195e318404686ad0d56407c82d82d7076a099416582e100f2098c35d8d891956337c695822523be0abc05f86930aea2ab40d883e68d770ed4051805300aa0d94657808d0d561aec82d85c107ce21bc6648c951a3202fc08681b1036a21cc347486f81460d9462642d79bc621bc3b28d8084cb014c16b8081051a099405183651966339c626887e99cf437c6b24cb380a602041468079014601541b28caf1aca0974630808d0d56416c6958c8d8ece387a630d0771326378c65084191b7a024c6304993881a102c70142d786ca028c0408143132d0976051805301020d9403e807704ba0a3416b8147132d0b5e040805300fa0974146835f00ee0da4170805500160d946b280a918ae0b5c6d48d7b1932264c6cd4c5788463fa216bc05300aa0b5c70c8d8f196637444c9c41923b50b5e657907700a6015405190c10de21ac40468c5705ae2c344c98419191909761af805300ee0da403e82e100aa359412e80a91bfa0d946e48e2319ce337c666912b19a1388e70a86ab0d6218843c58db10ee6468c70c4db19b5236c487f8d9a9bfb108c8114dc987f2408c6358d8b9b16372262bccdf0832334212ec0530146097462b8dfd1bf1097603b807b00fa01541b28e23195634ac66f8da912ce0972711c07700f601f402a83651c4633346608c89005602343558621215e33aa711c07d06ca3854355862120d6350270ad10b19211bae7ff866e87a3368c1678cd886cb359413783d10dd638544b8805300fa09bc1e88e1512e2014c375807500360a0c66f8de30b6a0d9429384631c3217a431890749c2b0a0c13e8d889a2b0ce40e44971809225c21e8c3d118b9340e2d983bb1b0a1084117852b03ea148428c852703ee013c6528027217601e42e08d1903ae133488387310eae40b41ee4cf38ba6437a521c1e1016525c62da82bd049d1ea621580b687a309bc290852707a207440f381e51486389c117897109ca38543d487dd1a2a)) (q (ReplayFast.packedGroup 6 0x26460f1924292ff0e348f6497b8a6e47f24b3c27920d51d9e0338766843f07cc10f452b8b6a14aa4abc3bd19492556028917092a70ea47d8855104260694272494f87623f2c94148b1a046446415f48ab9f4e08240649002911f064c105487f8aa21ebc7d887bd042a21ce169924890e30ea433c486f82e21f661c281fa8faf15248fc47d58a8615a23d1c38d24511e4e07892468ee706a47d147718a7e15a23b4cca9194e14b2004c0bf006600223a3c54b0356084a391c4f50ad91bfe2b486f1a03a19e2374c4350a1d1aee1b1835304820b0235cc2e305ce032490946b79d461abe2658ea08cbb036c0fe4575875e4312295c049057a094a199c0310b461e8c2e085a3213e00c43c287831ff2416c1e784f10dfd0cc619983470661148601785a50f45146602d9160887b168c39590d887a3109c682436580da055c0f081ca86bf174430e4265861e08f212fc00b2031073e887825e81c701cc0e7409f80e6049a04dc5a3082a1e5204bc0e318ba026c04b806b1a11025e6b2809f04ca01c435b8d65013e099403880971bbe336c6e2886d08b237d204bcd650136027c132806f012e01b4038835f10da1f721afc5210a4e138c1af836905c20d9421e8ddb07a234942668b1a887b100c20d8de284cb0fe42ba8053087a146488c901904ca377c6ed840f1b7909961328dc508063702132c3fd07f637d204fc09b0aea0d940fa81f7013e014c28c8265198a354c2958027077a3162295ccc506be08bc93d88ab059e3502132c57503ea07dc0578265004e0ef4295426586be08bc93d88711a820b3c662409f86d214841af852703e601c404c806f00da025c04a82e109c62c5489886ba813715d404d908100a5026e04d857506ca1484293807100de027c04e806b00da138c132835f06d20b840f9898f12a625ec4ca81ab0d75026e1b2865d00a6028c1af806f06d201ac17086af00e21484293806d09c635940f989670d721aec4c8809b13a11aee68d82cf19811ae63ee886d07a2101420d8dde8d5f01c4290852700da138c0f989ab131e26c44bf809b0fae255232fc33b016909762d8825c8cbb42042bac00b007e014a12ec03d04b914ae6a987d51a9914660a0908088c300f42d8905484cb4204051425d879a3fbc82a41eb83b21ba20d8c1b112ae05c44b641b182ea05cc4a740e39aca06c407183f9223231ac07181b11aca0fe488c8d8a81c735840d88d6503e207dc0f5826501c600a4018802f005a097407e86af0ed1038e13281eb03623594230851901c615d428c83bd194a1ae402580470092334467d8d7f00ae04bc6e281d9239e3752071c1b103d609942308519077a0d942958ca50096011c02480e3025204bc7f28cd08a5706c40f5826508c214641b28d6503ea07dc295902f0d5e3c1c6ff8da30b4a1972295cd9b0a56016c668812f0cbe0232357c5b32359197e94c865e8a3335941b2800b00aa01f403b90810d5e04a462b808d1b3643c4668446183d606c41b28d6506d207c41af81f707861464230800b00aa01dc17080a9210203f409482a3057a023464e88b10cbd1abe35d8da288c3146413281eb0362359423085758aea368c02d86ae8aeb0da41af80a90aea0b82357c5c30d5d1aee66c812f25261dca357c3651aca0da41af80a9252e0b82230c5190b460f0c13281b106ca14ac94c846100ae197c355c12f0119197e35586b10c421e2c8b08db088c33334230865d80b61e52295c08102023f942308129027a16f46d1805b111d146613281eb077a06c403e8ca5008e14ac094812f0a323f9465f45198cba04a41de8ca5009201f42d18365025e118428c85bd0f0a1e2c843901f0d6212a4357808f1fca320232ec3bd194a0124023807d0d721974094836503e203ec151812f199245ec66d465d825e32fa295c1b103d60ef46528049008e168c1b286bb0a561a7c689452b86ca07ac0d882650a561ab47fc91350e463832295c3bd194a011c02485a30d7601f4046809100ae076464086b90a3343fc230c52b0a42146429390270aea37fa132c1b106ca1974132800b0096011c024865f026e118435c80e30b46178435dc00b03e61e143c58ff9203e1ac41e7808d012201640e886af216633ba357c6af1a19038e0f98d7f19f616946e885bd0bba1e2c358809101c6074468e4461809604dc024804706ca1aec6bf8cfb19a2169402b808d0d5a407c23046bb826e0124236808106ca07c40a580fb05461aec35686b1203e1e2c3b290450b7e365a35dc08d00ae3312357c1730479197e09b81b104ca011c32e83650cbe0234048805b1b7233e232fc1b104ca0124023804b0cba0d94358878b0cbe1abc02d8c7c8d5f1ab47fc8d9b19f244d46da465f9afe35ec2d191d284cb07ac1de8ca50cba06c41b281f103ee03f484082a3025209943b286e70d62023402d8d4084cb42040948d6503ee07c407e82bd077a32941b28d7b00b6023435586210ee609948b0465d83d60ef40d883651aca07c40fb8029005e329409b80fd05460af46bd913b20da099635782cb162d09766bf8cfb0b6a0af418f825283d706c40408d6504ba07ac0148031005e00b4378826508da07c40fb80fd057a19746bf426586ca35940f881f70ee203f415e8d7f19ee36146818d93133e419c3bd41eb83e207dc13281eb025203da0f5c65f04ca0d946b281f103ee) (q (ReplayFast.packedGroup 6 0xe5c196499b903e08524c7c51302c526364c6899b05ea263a8adc2f705e60be458649cf89f6273a335c01522b50e0e2fd83830cd5263617682f1131949fe29b897ea4fb005c00581a0a4f70e741cd8b06a3af0e143658fb513a219bc06991d6a4f31c2c196524f892e254a62cc53718b1490e04786e120a9047629b820881c704740714e11823a4242121c2431c2148e607981850405435600690d4a45307940d15223801a002c08f5213a2be38b2906c0430165047600e8017023946862a681052341482e29a84baa40b06d41a7488f8a6e0e34079888e8cfb0e8c33e52038ab642fa18ac2ff062947f602682bea3f30de433751a18c2e46828f6c1250bad47869289277033d1d767ed875ca263311c8988b8a9bab375467351df871e0dba8c0d18103f5476e15f85e923b316d4302431586fa0c548be51d78be60b0a8e8c0470331473e317849d061137fe1d48dfea2430e7489051c7884e02d28e1c2ff24f947068d4867aa373163c2ca861ca36f007400780f6a35f007407b4d979f621ef46cb4fe18c7605cc7f0467d8a9219f28d6c1fb02ca3eda8d5d17d1fb21d528d4c3851b79468e8298c50a34310d42398468862b05d418a519d807e03da8cdc1ad069d42e61da90b898130e5c1ce8c08a1a7152c61f50b980d242e44d8508ba1a61b3216dc36f05430b6c150434f8746194484587d6854b0a941a7518b8752339a8c1c175249d4606187912ca2fb0df40ba81faa2f705d491d51798e36379a7ebc3850d963ed47eb4d978752365a8b8c041033132ae1d08caa9faf27447eb866ea2d7125c853516180a245da7f5c6cd0e0a0c4218acfeb0629457e00780170165191600f801101ed19061e083bb097515de32285770c81333630c8ccca2a7002c0cd5145802a002c07c51438aa20ea4109513b87160672593c3a9164d178e31083f90bc544d68058fa69bff0ec47d98dfea26317ec615512b87d210c2893c61102020b92892c07905c944866de867aa23f08c411782e28daf1b5c195510fa4920ea42a8920aa21b01ac83f510b8b6a181a33ec6510cf9436e33390daa1eb09ac03c82e0a1e30e846734325874615444388325042533fe3328cfe84d70b9c13582e0a1d3394472382751c8943661d78cf8a1ab002c09042a1819a0a82869c6c703b9431629b8194a17b07740b29250832b06547db50a38082066a848c0730389421e03580b2a103156c11050779f7e44b2838c6a70f8d41ae29285170979419e0d281dca0cb127427150539f960ec2660c29705811b162f98cc083bf1b140ef504f8a9a480a822c377207f05c40fd42b7870e0c5c15b502d870e091c7084e23870e091c71150298a3a03ac0685027870a1972693c49b1a4d409630e86670bd2337a15bc2b706dd40560d68ef0a027068c0398fb89fff0e1c0c880f304053fee0598fef0082080a7fac7af0f7a1f5a7f7c03f01651ade35b8e9e9fcb00fc05a4fc38f821f5a6d1c54b07521f5c0da8da283b70e140ed81fa9d4301ac8864e2d80da072a713c70b0661388e01f82be9c3f01bc8714e1987f2177a70ac3ab1f81384607982be9c1b13c47e14cd18a6e33426ffc551208d37c6222866e9bd71a4486a4de7872e0ec26f1c1650641377e1bc866c9bb70ddc5524dd5a1ba19726e8c3770cb91a5e2a686969b93012c25e4dc19f6236926deccbb0f9136e67fb84e69b6b06fc6d8c3eb09cd36a67d88ce69b4b0e6c6734da39f5e084a6cfc2331a49366e1ce8fcc9b2f49248098b269b273f644e84d8f8be646426c5c66705360dba6c4c1bb224d361603580b69b0306dc9114d7f892e42926bdc1f5060a3f026b5c3851ad607ea698c11b1a6135ae7ec912c9aa7091c8414cf99f72032467c4d4182fe06440134d3d8a9e411a69cc1cb034534d67d883a49a370d8c1aa83691a3534c608c80269a5705ec0134d27860e18c249bc93b126e166a692c305004d3486131811b05c934361718d0d05cd347602584329a133e9c68482089a373f4c8a9836e9a330bdc5a24d1380ee10ba686c07521c5342602380f89a0708247d38047212533fe183836e994b32941904cdf870e337a67dc81f208d33e60d18fb900e60482642d091190a01ac8484cf780960f72677c4f11dcd33ae21991210855099e037826699cf040c2a7821499bf0b0466dc31706dd33663cc864299ab1844341c55d075e1a0a668c1950415332619b8cc8999b186c2cd4cc985f22cda662c317058d22ae29b88aa998311cc91c4cbf872e3f3265dc721076132de0b284c099670e6c10a4caf8dba1ba24bdc38912f532ae0da854b0425329e14b8fac994b0d8c1634ca18c661de264ec3891f4d326613e91de992b170c8c54c8f8cb640fa199c3ff066510f6210843c83d7105c0f548ad8b8622b2646c1f124f132261bc927e990309fc8ed4c7d807a460263cc5c123351eb620887ac98d710448504727882a1c9a633c5bd229131862d0869e84cb16bc1324c5d85e632da62cc49724b1315e23892388b8f04b42e34c558aa24832628c37d2409313e210915e989b09fc814406780ce45f201dc03b23052c6e0ae81ca962f018488f46f787721bda380c3b90e0112561dc8494860708ac181429584520a52556c381250521c62a888708faf0e8c3eb49d1870a07f21e8c07107a126c603491e0933f105c86c4995807644d24c9c5d12385) (ReplayFast.packedGroup 6 0x92e674836b06b2092c12885b5058913a66b192f507f233746858ce9008601c405c85170a4a16dc8b0922b09d137ee1688b1c99bb37ec66e8e011b9537ee66e83f90842408c6e34d0b99ba38046344cdd9a1610646fd83f9082a1044639822d0cca199c1de859b0ba2328467480431ed2093c15181291bee382c09f8cdd1b4e464e13c8061018537ee685841508320fe48c9807118e534ae1de8ce906d614a41ac822d07a202e406882c5004e05ec1254d0b87f24be463b8071232633a497c8c7707f201c40218f69077a08b465082511b56053c6fd840f1c09053e113830b017207441d9836b0a5204fc0a08ce1195a034403080271a56053c6858009095238128f6c5d500fa10cc80c51b58062453a650c6670cca0ef495a478f9ff2267c70345fd8f1e32842fe51598976129c60a40038bea000c3bc513d881231ca674c28519d143de02691b4a1c3369c6dd84190b4600c434f87851ff21ec46db4ce999d2350a687c52b029933a61458c5f19d218843c18d6304de40bc9738d0ea133168c20c90e0a05f1784700c3f92045343e2e185da99d3016c6b1826f19d2108420c840d21824bea674cd6319d2343c700805b04de358c674878b0d6200ac3c1905b2182259c28c82cb1ba6334c64f80c91bb242bc68f80730c4a36fc83d9159098e04a481a808d005a33f2312c6670cc61892700cd6319d2343c3c586b10a3200c417990ea9a1f4b9c13791d299d3016c6b185c304de43048f690991c0204dc674831f1c56343c2d0802d1a67177487b90ea99d3016c8608e2f00b643044b38ce925e242bc2eb8d3300ee40bc65a913d005540be02d852b0192389481788ad02ae1e2c68786b1005a023284ccd630a320b2c84c51ed9ac64bc498185d123d94c0e9788dfd0bad47b697885190596198c8f651378b8644da980c44707994bfe33392fd8cc60d7a97dcde11b8e382c2e892f0a5f3105c70252f78842378264ac06119294bd697a8dc7082237da97ac4150836370a979d2f307fe10246e352f39bc210546df46258ba21892978c6670cca08b41dd85b70b354bbe2d384a708820f2a976c2cb0c494bae2e085c31b41331e6a18967198d4ba66d3896719b94b9e2d185a11bad22ce22085a911661202972c2b120a94b8e3798966a5c3018413c82cf039d4b7e4f485fb13b108ee2d1823a8b5b129c2d68642a5bb132c2e58656839f170c0e752dba1d20a0413d8f00a5b31f5410ec21d1bcd4b5e0b8908b207d4b5608184772509490e158827d24853f061c38fc11b16187a262c06d0082131287dc129091100ae015827721f543ae02d8277011941ee2e7907a8947111c01b84a321d541e683c823ca2b7150c8ad9234a5a714bc25d52d1970217ec61049d38aa6486a23fc47f13a611e44ec447f88fe11f460846f18a861bc2134c06f04d1454e00b9152a59f14bc8ff52cd83520e8466d52cb8a66082a964c52f1f6d32961c38241194933161c3836319891ace94086050cce1aca86ec7d921ba084a8cdc2ff23354b1e2a18379073a15ac65dccbb0ee94b161d5855d2282068c0db8d3089671d5431d84b2a5870df40fd52598f42195a6c0c53724b114861408520848b47541224c6b84f231aa0bec17d1b011a5e1d3869684cb00e4132499380f6264a063c069018d1cb6034872ca2bb01cc8ae46b9a23e1ae2846c3a32119487e1c6921e9def01cc77b5225871235046cf832083070f4c0c18026a31f0ddc8c7487f873221fa7bec543244a15a2762d2c301f92e9e1ce8399072e2e9a732ce65082239da75ccf7d1d720b4476252c3803a066a960c38103f94afe00a800b01f9463e82981fc82f705ec8c752bd8a86151429f8b029317150c2a2898a9fb33f643b152bb87361d1a958d2b113314ae61cd905c9c6b04bc09681311c694ade3b6856a9c6304dc09a8e30a56b17542cd529d8a8a1b243658fb10eda0854098856a92b74a744ad5263a4c638ec09b8eac94af295c1eb43f58afe0fd28add15b0f8d1bc6378856aa44b48943b552b385e60bdc5a552b185ea0be44d452af803a003c07c52ad888e3a3a72ec27104fa397294fc22d253d354e1c382c11aa60b12955c5390ce54aa61ce8c8e819b03341b752a786c63432668c38919a1060e24c8182939f10647c1494f8702253a4adc9cf12b54a966a08fa6a547034c950c37703f94a7e11882c0a53b13fc27c895ca31f12748c74a6985ee0bcc5344ac186ea2b0294dc4fb17794a464d482ed136d295e028929087170e2c33946ff92a213ec4c346a98a861bfa182c0db14ad08462a286a90421060e1828182a533161c2ca860c855b16d4156518f860a463a94bc1c902c54a4e18f928aa4c704bc0988e4c9f233e447ce840d1ce548061c392009ef73d342e08f369ee316cc1ea4cf78b6633da695c0411a5602e253ac37706ea0de453a4f6980e2010c05b4cdb8a8a498c1094a5d81ba036452e431b8636336a72fcf711ed209d41408e5e9ed3396413d8f689ee33dc473b82731ef54a461c3804b009e3292719ce331d1e04cc7264e33826a04dc719528f86c60d54190528d837a138a4d0c9ad05da2682945d023098134961c481f11fa634941b7528980e2052a790c2d3059e3c828adc73d0ad53df616982cf1ef926368ad898ca50f151410a52858a8a0e6c2b5900504294a0e064803f01f126c613c89b0865b))))) (q (q (q (ReplayFast.packedGroup 6 0x145c58f8b2905ce334c3ed92e11b392ca609d80c9210602cc01381791f4d2c7e2f9836b06b20b1464f844505662de2274c4e925dd290e7fc87852291265670e814f1b96110428b85251c0a12ec1fac4a71841053e6b1800307ea053c6df92ff1ba5053e1fa8d57132a053a280c06d1485053e0a7850125fe31fa280c427223a35b20a7c14f0b3e000c1258c6d0a023fe43c285d90b7e37ca4cac003049602044ca8def0a2e14946f0842f22b126561fa8ce925fe38ac7fb8db30b8610f4705472b84f6016c0e744e99ff2319a1facd57029e17cc67487a90e56010c03884271ed204fc2748d2b07ea093a395cd570f5216f40a7859f04961cac63482830bba1e0c3108b15132a367258ac2d10a3126566748ff68e57355c3d485bd029e167c125899519061cac1258ce918e61ec400087951fee31924cac5bd1ae210f46af47cb85960b443ed8c648f53000c6a74501800636fc12585170a4a37bc4ca8d01097614020a7c003029e1c946f44333a0de43aa0a7c24b19d2199c332822d077a0ccc6e58e1712e216d46568ca10b3600dc6d585bb0ba2386c168878118ee010c03884271ed2053c128478184ee04cc02d919e8667199c331835f06651cc689c87b0866708b4199872f194216d480784270e611cbe13c8d4286670ccc1258ce906d60d841168dcf1ba616d46508d9d05c60b443c08b1500b6109c634433384960ccc87f8e2f18c238aa199c7851ff2092c67483331c4a25c465a80371c161ec47154333849633a42de8b2d084e1c943978e06800f199c330910a8007001c0018d56800f1f2c6748b1f0882110c0038e1712e232b2003cb290f962c7c2218ce90f520ccc4b8800686672ca43e58b1f08860cca58fc003163d0cce19987a908b217041258ce919ca2cbc2e991cd19da330c86387668f530ccc00183df19d21b0c6458049198e0a0c3d48c64998f09e419947a980d604ec3d44c8b84f2326a597cce104f2333a594c7cb08ae000c3928e2508822c7e1ef824b085630423e5cdcb0006370c1998ce908ae11646e98cd30d8609e46ce4333849633a41998b2c8f1f381c4b887688eb733a4714897119711d6601b93008e4b199c33091d88d3302343c786ac8667000c1ef842a800f116464540039ac6170400187cb07be092c67485170cc2149425d92e7000e375c2ef87830c42416c8838d1f066612ac67e8699085e0c7c58f43338a4a145c25d824b19d22ca4217804306d60d8484c916d027e331a003cd6300061f2c19985250a2e12ec2e0824b000e129c2548c831a221a648258d370f06416c88340078a4a145c25d800319d22cca001c0031b96001c63b87cb1c3a267c392905b21ca3882001c00700060a0c6344003800e17042d1824b19d2000c2da8d070506320c5978c5a80071f2c00385c1076a092c00182831905000e253843d0006321a398c28318f51cbe714843d18f5001e0038d628d3301b40218ce906b2145c0f0920d2092050410440078f96149428b84bb0086092c674836b06c2170497380071bae1a648838d37213209e46db469984961cbc7fc803b1a2214066748d07063e383c2da84e923c5001e00387cb0a4a145c25d87310a02129c2558d1f19fa079487b4501800e1cc428f83df0f96149427085170976010c1258ce9234a132c60985011a3e44f48b645018996092c280875b0eb23fe482d87b100024342280c51f07be1494270824b0a021a628d2c2791b751a66021824b19d2304c34c85028a031984331806d1a76132c2808dd98ac21a32398c51f07be1f2c29284e10b82145c25d824b099a441c39887570ec237642538c130a0246942b08099091537666ec8d9d0c4e0ca496e40078f9617042928517097633a40378007234a129c2558cfd1c3e15fc68351a5899a147c1ef852509c2010c1258ce922de1a6460940078a3e0f7c3e585250a2e12ec97384e100de010c1258ce906d60d8484c8d3b1a3e132c2538c13000e1a660e8913d0165001e26580070d3144f6330866309061a3284cc06f22da04fc13582668f971f2c7094b2f8e56265258fcb2f165218ec58f4e0f80860c7c0f3863da2be067a1e7c00f0016072a001c5a30c4e17643c28ff90f3642641e783cb0c7a000c63d4c678f0a319a6f5c45d0e251f2e70287cb1c16172c12586670cc6049430e82cb0ba637ac3c18e0f1b3a168c2ec4e0f84961dfa6f5c6211362369a683c04d23491f2e702861107be1f2c2eb85cb0496147c2928dc709c2168c2ec87850f063fe482d87671a5201e481a8d07132a383a3e5c5cb07be0ed41258ce90a3e14947028dc709c2168c3e585b51c0e383c2f286270bb21e143c1877920b6089c3b38da7239a34a23e5c5a30496199c33286610cc608b42cd87cb0c0a381a3e5c5e50f96252449486471bd5380630b8c1c89d30dac1ac8e00849713a41258d4f18be102c6af50b9a27a31b26eec40d25ed13a61258ce909d245846ee92f31bc938060a082c49bbb092c67484e922c237746fbc3ff1ac537769798dca89d3092c6ee83f909d1377612583f919d20dac1ac8339017605046a78d6307fe35244aa886d0589342e682813f01a1337611390b889d3408c2748cdd1bc20fec6fb4cdd881e0ff46ee44e99b7e370c2018dc684970fe466e8d0b19d2010c03880b91ed20ef41b58529045a13a41e8813f01a2009c125817b2191) (ReplayFast.packedGroup 6 0xb6a650c0f124fe067c1014c918abe2442645c7251da931ee2a781ef092632bc95d4c678722082a5d4c3af24d910062008e50922b156c94649118cc207c429c8fc491eb3f2c0fd48df86f2379a469c54108e24972461c1a509cd1fde23b87f690571db47da8754877f0efc1bc8de711dd0efe19c800307760f0438d8fb5077e20ac4698d810eaa2452415c3bf0e3e1cf438d8fb5067220ac1e090a5106e14fc489875511a120de661856890570de42cb86e3106e23d41e083bb10563604471871b06723ed43aa88c2906f1b8c1bc859707760f0441b8911108236044918de70e363ed43aa833911bd20de1bc859700060eec1e088371b0224546f3871b1f6a1d5419c88d29223150c1bc8de70e3e1cf4487ccad0ad5241e23e856a91eb379c1d8839d11e924162a1923491f740742b240038d16000c4a148a592221d8c452489f8aa6138242bc55309c520be2d592e4905b0eac93647e98a223e9a3f1c6e50f3a18fa3eec3bb0782482a371c559120d1a662a08712877f165c41e402187563ee2001c003077e0082223c4571ec90efe1de83bb0855008634c88fa8007243c33485970d3200842c985850c0a111c1dd85fb113e20f41c683bf06d6000c16044479ace0efa010c5930b0a004c1dd802103e2351c41686e3090603dc41786051922111c6b24699877a0eec3f187e90fba1a623f4c3bd1bee353a34cc3bf077a1a621dfc3bf078215bc2b8852c8fc733841de83bb0fc5165e2cb83bd07761fa47928f2b08123ca23f4c5970fd20ff41ff8f4c8fd3165c1de8f39082a3cda3f1cf2508063ca22d6c6270b591f467ec8aac8e0318a43808cd88cff08a411586b48b2f24142cb88fb0cfe0ef41dd8483085519fe63d867f19421f443f18ba912351f8e2b88f408fa3004c0fc802101ee19fc6508cfd19162ea436a8ca90fa21fa46af8d5b1f8a319c2ab89112316215a3e8d1ab0cfe036c22387e310ea1ee4353886f06721f4267ecc7b123532a61df83c10ed215bc74c4c7b98f632a2674c3ab034532a64828596920f0ef41e084e0885b02b42164905920a19fc483876d0d963ed44e8844710e9241e6508fa8920b3284482856b0a7a241a482c67f07761db46458ca91209241e1de83c10ad614fc27089068cff328467083bb0cfe32a43b68fa90b2d339606d91f28cff246c250867f194233840fc8669077614ec67285410ad61db43658fb50fb244b42558dc71b8a3f1233fcca103da196429e8ce50ad61dac3b686cb1f6a1f648968ce9094a12ac38985930b1a0ef41dd8f8108ba3e2c33f861c99d30eec29e8ca119ca15ac3b68ca912353396650859719c333841dd856f0ae235246a38fc499c30eec7934ca1994223ea669c6cd0ea212c2663c39d076132866568cc70b2e07e4012801318f6066c1dd890f123620546509056998f11b41dd83bd085a02b40fc86690b26161400980210c0a03dc4878ca1198d165e2c9858d0b0a165c49b4cc78776331c667c4451e59331e1dd8e8a998724a4276891a99730e143658fb51be22742656c471121d32a63658cb70fb13286221844118c1322e3658fb50fb212b48964c7b87760f049694c678cc615547e24c619b2621d25d4c4a7095235aa597c03f1a392ca62d59242963f05047f745ad8b5e00f483c85ac932b01bc87942618c42416c89982608f530794716478f9cee09fc72c475b9c9e04bc757474188861d023acc5a90eb11a6634c8f4d1e82101479b472b8e563b8c2678f3e8e5713342658ef08e4b1c9476784a71db51c9625584a91e611a6634c8f4308123cd234cc41b08063ce2312cce9000616dc68385170a4a3822274cc8718e6132c636443d870a3f3443a43cd8ae61a32199cded1c5e132c705424b884a408a0a7d0710d2d001e2658b348007053c236800301021ea48f680070f52000c0a7824b0666167c1e68d9d00b61cac3ca82cb0c4a374a1e6c14f000e092c0018333236a3fe43c288ad05064382199cdcb1b5600c42d48441026e0ccc1e640078006053c12587251b9e385c01885a3000e36bc1fac27b0b8604dc69940078e4a0fd47128e290006373c018814f049633a4361800719ca04dc02b869887eb1c946e78e17000616f4714843d1c0d001e00182830e4a385a001c0031a9e0fd427480070e4a31ea003c0070e4a199c97e8e24800f053c1258ce9045a1d6c6e789710b6a001c64f8ca10546367413c813505a241b23adc5bd029e092c2d185d90f0a3fe481d878f132a1d6a3c7cce90a52147c28b85250f1d265612585bd029e168c2ec87851ff240ec0388043077a33a411687b1000226544b885b51942026c64d499586b2145c6588b2908b63392274c3f5077a053c1258ce90cce0dac33283610a2e14941168e171b9631dc4b885b5195a32842cd84431b56174409a8e1b05c60b445d489ad07d202b47028baf143e13c425d8bac87eb13a46b18d492366053c220824b19d2145c2928995163e0fd46db4b1f84f22c7a521ca4325dd2c7e2e185d10b3e199c33185dd0f0a3fe48a7800125da073a4cacdb304f22cc21fac4bb07ea369a274c14f09d231a4220861119d20dac1b087cb176246cc17144e9829e0ef41258ce906b2145c116804300e226542cf8b1f0882128c5978b29195213a465c4b2f966218441b5836105ce1f6c5d882d3165d2c7e2cf80710c220ef41b5835906c2)) (q (ReplayFast.packedGroup 6 0x1c444292ff0f0a1e0c80f862112ce42bc30388350d3e1d9c4489055196a00048604767844e18946c88d9505a2179431388890ef1181e1b583590c4a0afc333866110da1d9c30391970afe42b4665476980e20f4419d87dc8ecf14a428f85170a4a1da420a8c9e8d3f18946978d8d03ca22443ee8cb087cf0dac1b082e30e5e18941468c7f0f962c72071c225079a038c1f3888521724bcc975872f0c4a011434f8d831b42176c3c28783203e188444889671946335c0a090928d3f4bcc02292eb0e5e1894294851f0a2e14942048d871b4e176c3c28783203e188444889b125d21da4165806b106d0f9e41f92f281c708941e692eb0e5e189428f83610a4a2214270886b0f0a1e0c80f862120b60f9c6438dbb1b32384c6f98967136222448838ced059632f469d813f19f2038a1f3c5250a3e138439783e70a4a147c270862510d61e143c1901f0c421a7c6c18da11122259c8578ca319ae348c0a0803f00d6079405a469fa0b618843b3869f1b4e4ba4694813f03ca457234fc62509964344595907b00aa0cec6be87dd0cab224464d43e78c4a0a344658c6d18e6132c5954225879a11b431288c11196403c34f8c63190e31b411285a50b7e0ed485c909f190631cc3c287830c4e132c82d879f0ef2195c32a83e70746018c3098437209d1a7e8078ddd079a230446586251a7e35e46a78d5f0b4a4394861869e9197189413f828318c523063128289132a230469f8d791abe33d46a4827f118716fc7f348c180060a244ca806f045e0dac294836106ce149402291732132342c8a848bd8c4a09ec1408d7c910b18942d285a11b2921ae8e985df0b7e36ea1e6c51f0a2e198433183cc90c722442e191689083189469f8d6d1ac6313464948378a3e0d8409d8836906b189442088351b19210615882af196120fe312836b06b20afc88c8d1c907b189469f4837816a48a484a45a98b5200f41589294906b0acc64b4833977e185c62148279c022eaa3eec1411fc91efe09681768e73010403681e101691b8e0ad8fc706a23e9a33cc4771f5119061cd8377253a07f223ac05112aa46448bb417784fe0abc0bb445d800603b43df442d800616d437d43bf801e42c21dec47518210eee79684ad1ec1004e0098e5104ee3c72009c28304f2391a001c01319b2000a00dc6971f5e0e92001c01308ba0efc3b580031276006c43583bd077610b42b5445d877e1dac001893b003621ac47b856a877f000c49d845d077a25247d883bf1f460694273801b10d619e43ee88a5106d11761de8003127625243de89051f620efc7d181a509ce19e43ee864108ba20d426a8f368cf3000c3464641877a000c49d8fb1077e3e8c0d284e7003632422cbc2250b6200f491b458d89a61c4a1dfc8630037165c00d80130b1a0efc3ee883e8b2f190400d458d8b2e250c3ee801a88bb20cc276883480371b8c00d883d000624ec0098915104e20dc3ba87211aca252200dc013077a000c49d891500360efc496891f09da117479b401b8026000c49d8915077a006c6618f368037004c001893b0036245492988270b1a24cc468839d06e632ec41b458d8026000c49d801b122a494c22e892311960e741b983b10e321ef4420445d8026006c48a88270b1a13b42498f511aba356422e91548cef1d4439c44d78a92196c24985650ed61ef43a986790cee135c1a48dea802734dc442883d0026190467047f78e32314a009c91300261fdc3ea481586f20ec23fbc7750e42239a009c543110a004c3fb876b1f621ef441e8911102a23bc3eb90471252156c43147f78fee15b245ac7bd0d2d22164428ce1003625243ea88a58eea1c846b248858fba34aa40ec11707564022402c3730761164e7d888c31f45161630b8f7c8abf0eac8fa44eb8e42314a012c55b0041004e69b80130b261f7400d886b004a243c3b58fb1077a139c0d284ea804b006c43585610abe24442c240138026144429e85930fba00942c2ccad0ad61db43658815107a411448d4025804a25fc2c291e08b27006c6ec4013804207cc00d80130cc224447e285350a82243c3b5876d0f7a1b2c402881d208a248c34b88b48027006c2c9876b0eda1ef47da88c1117a1a5c4a688a500260bc419b88849183230468845938a82243a2c2c5930b0a32826b2c377198d351e30282c29227006c4a448c18d2e2302483c0f1057d238e2a189069083248c48987d711c5209e2a1853f126520764208697104d201640e86971009128e2d484a2820b0e9c30b8105209d34761b58d1c9a8739747834d398c4a0afa69bc00312751b6621a86d891ef11c423a88f684bb0ac412e4021822e0082699c44308823a42695c5971285347e79392ad1e89347631282c087030e0415981fc9a2325342cb884090d7150c2a2886a8b1b164c2c686e30c39190629b86408dc7000c00d893a8783045c8a0401b8dc60f041d7855d19b2009400d8d3899fb4aec3a3cfb318a513ae7d1886287833364012801b0d0a07143a383bd0782156427547478a82218c40a88e71f661d1a473c8ef11be250a3a3c39b208e1d1c4734ce1902a13ec48d442d88da10b43fb4cd9877e1a144a148c1904e165c46041dfa07e05c40ef4caf87c211922b3c4f50ace4aea654c4710ad5130e28884c28acf40142b34ca18c120e2a48ac3bd07822452009c02500260e3465042db8612) (ReplayFast.packedGroup 6 0x20c64188c83124123962a980190046071490d48cf8b1e0064819485986e6233c42c892f1bfe2392467c37319fa217a424c84911b626c44674d7d87360e744334807873a1ff63aa8fbf10090c563458807102e1ff431d8315101120a60b88173105135e63958f371eaa135477347459dea1d147b64d6d8ab242fa6b5c1f10cc20e447e94821911a20040b788209ab3115c7554d4185660abc7864d3f918e18ec48041339c6a38c471e81331d0934ee96f89a49a6f11dc4af4d318ac2472c51e46fb85ce1bec1704d2b88e2279a692c2e7223e2302688c015001603da676d08b0fb1207e40f821299af00540058cec995b036c8c74c878cb21c3a286c44b0a1a12c2375c3ab0f651b6e1bb87c10f8e1b2c36d81fd025a2c9a226c6eb195a11343b68fb519ae2e8c8fc85f3190e271c37582f716ca0e347e84cd79a22321e3758c871462491c5e8925f17fa3f8c60587550f721cf4226c44d180e330e2a08cc30ad5321e3758cd717fa33445e88d2507220e346058b65190e2b8c69588051a5f0e741cc8c0d07822e8a695c71b1f6a1d8c5fc4c879a4a0e4460586eb19ae2ff46688bd106e614dc67e8c87180134963758cd7023a2ff266bc44d180e150427d85690ed61db47d887bd1f6a3494605875517a20e2469583a50d2e2b8c60683af19ad34ae2268c070a8213ec2b4876d1f6a3494605875517a20e245d18d2b15c60eac66bccd717f134ae2268c070a8213ec2b48d25181634a61bc84eb89d61dd2692c6eb1fc534860d584f519b533861d5811704311bae3758ae319c22e8c1d580d3089a301c0f888eb1a42271c23b82f705f22d94591838d052e2fe42458d570cf20dbc3b687371f6a315c2f986bb17a24aac605868d0eaa15746658bfc9a431bac5718ce117460eac2268c0711d603c41e0811700422d945fc8c0d0432144417a847116464aa430882e71a420d5422e8d2382ae3e9a670c2f305da271c0788b648dd71bac6708d1185e6271a670c0f116ca0bb4375cd110a72302c5fc8ce1138e03c45b285fb0dd53446688838d16ca0e44605839b17f2346e2fd8c889a232e8c6888d1b138e2fe45b28d23181a34943b68fb50ec61a146054d25889a301c2a28ca89a4711346038bf908e2113460380e70a8a0e6c475856b250a4aa43ba810105ea184439082e51646098c488880517a1346e17b8b649a231134603897f1a174b544e34ce1889a4b54603444d8a661a24606868b181611344e3839d11d60bcc17b8ba316ca0e3436880eb01e63e9c64d8ae319431d1c6734c9b875631b2608c9530e311d1e1bc8746889b33842268a3124422d9433a868b1816326c6008c1115c647dc8978ba3024a120c30b8bf317f2182c27b85fb1f41326e299868b181648845b2855317f21d8c3db873b1936321c5fe444da4422d942998ca117fa081c92f81890722034c5fc8c0b0ec617ec21a87b70e761134227846d0786461a650cca119c31a246064ca199c23282676c55711a2044c10d4ce1a4aa2f449108b650a661d543db873b19c2326c2ab8ae299c314cc9108b6524aa2f443aa87b70e7633b460087af19c22fe2676c553193533862a781ef0cb6124c9194cd9a316401433c4ca38e7a328a66bc8eb0eaa1d8c5e88b6512fe03c47ff851104063ee40d18003821e000a666c16503b9332e7dc90131111330e2388bf8997b12740e084e4996b13d43b84cad9fc6302a375c5330a72301c6058bf908e215041bc86ea885b0a5c1708fd1085a0afa651c543195123d61bb88f51ac9225625f8895097532863458c0a993f185c64748b5916a1c6264dc57308da120c5fc8bf3086a17ec64bc3c50891321e6438d7f146132467d88fa2990f074424b81f111d63edc25d8c87181a198c2ac852d09ca138403d88412016033c8a04c87892e07c41bc866911d619d41ce868d0762154c491871909ca254c03d8ae3108244bc64684231266038c8814c83873a31fe1b991a298f7189469f827f1ac531b62ab87b30006068a626c65b18f530463458c0b13630de467e494d892212fa4a4c39d0d51250e164842a814f029c04e802692770324023800292673ee4496c35104111aae03090c080af015c355492980ee0fc20d9c96720e606ca004c7d90012274226cc4930a7e1362491c5532251247e09e9092923733dc33949158bd6032e065843a8007000c7dd491380064b120c1c0030305244600192a4921f000c91248f78006367a477c0031a49239e0018d4091a3000c6c448cb80063332460c0031a6122ae0018d1a9113000c45546b980061ae237dc0030df51e8e00187a290d7000c93a486380064002420c003200520de0019230906b000c77b47cb800641f23cfc00320e9166e001859a804f000c0134769a032162421d4767827e3612397c07122451bce09b91bc8d3f124c2594655808a0f5a303c5bf0b7a38ba282c625099636621f3c7211bcd0f365f58b570bf62f6a071c0e31ac5089602e840b0a09038e11280e30e5e22141e684211bba384c6d392ff0b7e382c3798b14879b089431280e301020a343978b2c81c708941e680e325fe181c1f3876925fe2102303c36b06c20b8c397862518ca0a346fd8c7e87cf4bfc3978625110a0f9c3b48607197a36ec4318d988c0f4bfc442836b06c20b8c39786250b7e176c3c28607203e19546be46078b7e0dac1ac8625057e))) (q (q (ReplayFast.packedGroup 6 0xaac0fc80230b2a161c11686451a8d0bbe09a81768557008c2ca858705561f3441c4023846208b43fd8839045a08c43fd837705de0e6c62987190e361c7c7d886cb23ae1cf418a8817004615147d18fa503aa15a218ac231045a0c52177c2ef10bd076e44d880103b608b411887fb1071163e1d6836e83b720043e981db0ff20cec118822d11020c561c78809057d076e116823110020bbc117866923ae163c0ed86d506a20b8408088110ff20c52400c22d10020044410c83906ee24fc4d888ea90230ddc4d84801871a4a7c2ca8587055618123e9c2f90fe608c411687fb0fa60ddc41c47d385de217c118822f07361f4c1d682e10a9e04044cd47d38fa625123fdc38d120d1f4e11787d318a518364398b268bcf0de416ac1a905a9163e2ca85870bcd039601a80e520a90c56427928711d1007e17f920480330d44155801905de007c0fc839506a208c4116860d057e034c3fd401f90720aac2ca85870a72486418a401985561f9440880191216007c41c921901ea21ea00fc39506a208bc118822d06ee463c4a783b101a61c6415f8fb10f7a200200cc5950b1e18741178019003e049c45c881b9e423ad41688ea690230e541a882ab045e08c400c822d003e0eb4340812710363c84408860c90370e541a882ab045e08c41168eb51d4e18341688811a4320afc412880981a6463a400c845124a228a3fdd18f10711f96116822f20b10aae3f982ab0ff635ac1ca822f05e622e41d683ab0fca251442f9285224e323a3fdc12900210aae34582aa8afb0df432e40118022007c07b8231045a15f41c782be8fcb11f448547df8a624212011c02312790c761cd82d481831b2c3b68cb48047076c01188390d1203044088945073a1f9449b831d2592245a011c6890046076e19c80c08047030419b80230032072c41c87df070e076c478892b1296205c328901483b7030440087e5103624bc2ab88f3110606b440481db19da021404484f10ff623f42cc8920901308cc1168de2900308cc1168d7d0fca24bc479881b10ce06b42a58de321b91f7e0608337004600640e5883906ee1f7c4108d7d10020ec438c87bd0fae202467e884e9043155c060883903460d443f2880191460bd444147e5846608b46f188f48fbf030419b889905ea21e23e9c7191f621ef449247cf84ea319216ac545103d03d619d826f045e004400c8023045a007c16a87e501ea0cdc0cc828d016a0fe43e78edb1dae3b2c76e8e870b5e211c8d347cf90420bdc3e787df02de1f4a3f2c2d5066e1fe442c83b10e3620e440888d70d9631421ddcd410fd63a4216ac3370afa0b5429b80c110b21f941dd88a1102e24f44788de70e323ec43b9886505de0bb445f43bb85aa14dc3f283ba8fd70acc3f543bb91360eec64487f9872e34bc46747eb85623a223f2c5950b0e0e4418ac6090ce50b56117822d051a008c8f08011033e161c3f587e5015e0f6c94c831505aa205c48e88c919150b560088023033e08b416a43158046478418a88da8fd71fe43f582f711191fe617b88a08fd71fac1a382f710011fae17b8896868f1ff41a38fe08fcb1f7c3f587f90fca36261cb87fc9a7f0bfc7f04c67a0ee0ec249bc37720a64112492cb27224e4922480c5450762463c38c871f01a63ec439e82150ad60404472c46d028d233e1cd8397109d232646d81731239231e0b292c885df08bc11883ab05dd21661b98375111921260d4854f103d20a627d8568901b0e24965480b8e3e1cf433c47ef8a72319a2bec57d0fe5183645c82ed11351666241860e877724fc2fd890a85df045c17042ab8b2a163c2c38599126d0306060868b0b2a161c0088023045a1fbc177853311ae0aac0cf8fa7071a183416ac2d50776202c2fd880102e6225a405c80b02e624021ddcf0d061e3d8216aced91db618ec69f85fb112d0aae3f782ef0d120de416a80c1102225141558cfd18a6249438c8553249d0c5644685950b0e0044011819f1192231c1ee860d0bf60eec76c42ef8d1203044088839128a320c46b42ab8fe60aac42f91f705da22e216ac2ef018204a400c802305aa072c2ab8019003e43e40d183ab02410b5634482d50aae0c5216ac5870022423c297853305a90c56344831523fe03040088023003e067c41486231f4e0e3407c43158ae6161c00888cf12460f72177c68901821a2c2c3801110220bbc84783152152233c47283dc85df1a2c060868910220bbc094831501820044011801f01ee03e4299838d1f4e47fc0cf431590b2212216ac023018200440cc82d5062a2032177c68b0b2a161c1168d47045e04a400c801f023e1a248dc82e505dd20c6820852c9053008c06080110332161c16a880d07ba0c52406c83111910c564148c8a85ab030418a880c8183030417c82d49b034b6c8748f1d04e63c2a3f7c68b127d1f361c685e78c0a4a7a2bec2f711350bbe44d82ef11710306345893f01821fcc42f91f711720bc416ac33b10f50aae910889a81830304111c37918a503061bc87ef11ae1c6c3658d8113a21f647da8719073607bc1bc8659045e088c116843d230244b478086390c6a0c34344870d1e26179c06082ab0b9a46e478782d50f9a15f26c0c71b1f6a20e4910889b0ec6242a3f7c71b1f6a1c647d887df0fca32ac3f78d810fa61d546bf87ea9b031b2c8be87eb0a5e46b24d8d1d722f1) (ReplayFast.packedGroup 6 0x93c1288f6705460c2c2d085d90f0a1e0c3cd905b0aee190c033862b0c523bc48b681e502521e9479182791ae635dc83682cb07320de41338f23059a11542289116818f00e48118f12813700b401c824b1e2500b601c8f1301263adc7ae8edd1cae00b404d82af1e7e09847918e571eba0ad413280c70ba23d9215ace571e46016c7ae828305690abe1578e56856b3d2c09b91ba855f3d742068f5d1dba026c7918f55189e1ac43c5877e818f170c02d805105a21e543c0859f1d2a3d8c15e891e81373d741418edd018e3d8c2cf82af1eca16f404d8f3f081a01742ee878b0d6244247aa409b855e3d9401c8f1301263adc2ea826501363d2a157c0391e26024c75b82850d85099621190ac818f024c75b80c71eca0b7c67940c79eba0a0c01c8f13018e1ac43c5902e818f3d7414180391e263b7404d8f4b1bfa408c79f83f91eaa0174884409b88ae46cc79f403981263adc7ae8edd007209fc04d82d31ec6031c1328784818f395c7ae827f055e031c79f42af806a3c8c7ae827f0baa0abc15a85d505be437a169ce57006a3c8c7ae827f007220bc80f8785018e3cfc2ea82af22c616f48ab8f64855f0fe485640c7881a471204dc0351e463d7413f809b203e1e1406382af1e7d031e03a9188813709fc448876522ca3a52049c0c70126395c21284290135024e06383f901263c4c7ae827f1dba00e402b86ad04cb407c1328f66856b43f47b240c781263c4c01a8f231eba09fc76e8039018e3d8c417901f0f0a3d740d982af8b4a17042ed426188423d52063c0931e2600d47918f5d1dba00e406382d31eca174c16585b307b2002c80640c7806a3c8c3df8e95018e06ce8078f3e818f170413f85a522323d8c8b4882e8127040476e85b7012600cc0168e951cae031c79182cf03663cfc22c8f4b085243ba049c0931cae0984063c28700de3fdc06390e284c3024c72b81011e460b3c0d98f3f08b23d2c214902283673d7479182790e5e1744172828b1639024e7ae8edd1132024a063cf3f0ba6031a049c28320460fe404981319e7e108c3798f4a81270a0c0d98f23025e02042db8101056a118c22c8f631eca3d2c04985e90ba60af430e860502861a1c24540c788c63d9204dcf3f08b23d2a034c1e11db900d601a8f3f00d2395c04d8f331eba04c475b88871eca0b440638129027605dc74a40c781363ccc0348e57006a3cfc0988eb7110e3d940638f4b1eba011444d841b1ea904c60348e57006a3cfc04d8f331eba031c7a5842504e20b3c4b387bf02621bbc74a86fd22320bec1588f62818f3d742e185a504e2031c9718eb6818f01a472b80351e7e026c7998045084a01c43b3813f0cbd026e0348e5701363adc1308f4b027e031a130c09b1d6e01a472b80351e7e09c41308f6523aa0fe43a08f5d22fe3a52130c09b1d6e01a472b82710b9209843a08e9522ce3d72130c4111eb9031e04d8eb7007a01a472b80351e7e09c44128f5d1eca031c3b2901f0f0a43fc072c4151ea9031e15182af25063a5204dc0351e7e01a472b8061018e04c47a588251eca3d7404d8f54818f031c7a58c6b1eb9031e0348e57018e3a5403082cf02020f0c01a8f3f00e209c412a8427104a1f740a08f6505ca43044d586ed203e118415189ad01f60f144d78c592191031e03085b100d2395c01a8f3f04e20abc193812d017e1b7c0728621088643047a580a9904a3d92034cf5d018e3ccc2d8805b006a3cfc2e184190b5201a43ca8f63059602a47b240c7805e016c01a8f3f04e23d742d285c3018e43044b38f651d6e47541fc842307ea3d2a063c02f0dda188480f88b9112220bc1fc808f9d2a44647b1406984e2170c20c85190c4222e201ac0691eba169406382611cae00bc1fa8035011e3d2a130cf5d018e173c4518f4b10ee0982063c0c71eb909867ae808f018f10247aa408f9d2a16942e7806904e235cc6bb88ab1cae00bc45c862105ae146475b82cb027a032409080731de20984063808e9173169486748ab8b4a09c489f88a98c4246644b38eb69147173c13884591d6e3d742d28c7910ee1e0c8cc8e949143139c3958b2a913701c42128f5d016a16943ca81e500ca3bc244cc1d91ea91aae1378287057a3c8c85a86ab1d6d225e2e0823b1fce1e0c76e905b0a02441c778488d83b2075c76e893b1de1220e1c892aa9103086c10c8511125921de13f8876818303046284879873a150c8e0479f9fb61e7a439c3770e321c6c7d886cb1f4607540fd48678f26487a26cc4ed09b121961b98cfc877b11c41de485f83e63852015c05b0055216629a8fb68a030104280484f8ab632f2423c289132908ce1ae8232848b01dc1224845889a2a3241cc3591a392096213911c904318946c148178c4a318a400c6251b0d1fe63128d98818f09c406347f3870a46b23e9c37d23011f362a4908c8c8b3dc452b4595871224422c3c35b254d12f61b991c286370e148c142b78c4a0ada01ac03519310c56312831a84670dac45542318e322012001d0cb000645020edc4990979008e65d8568803334d43b540118022226c1168019253e0b0c1c7838d01a620e40118399231d008e41c822d00450066008889b046200640ed42318be6025c11882330556076e0ed88b905e61fca155c66123bd076e11682310ff62082011c8bf102222a2008c89b03b6008c15581f90022)) (q (ReplayFast.packedGroup 6 0x347c6998cce80af48443aa404387560aaa01ec863201500ee618865d155500e629b88411f6d00de7fb84e08057091c47b40019eba00ac79980e5000100d63f481a28003000472b802b1e6600d43c28ff91eaa267c7b34035807617847ae4001807600e47ae80011e96109c7aa8f3f006a1dec7b34035807200047a584271e7e3d7401e8f230b8600ec0158f330f06015c45480371d2900060008f63007a3c8c01a8f131eba170c01d802b1e661eb46358e951d6e0af485a40019eba00f479185c3007600e40158f330b46177497087850f063adc7fc806b0eb23a548cc813b01923cfc2138f4b229e000487381ce807b00ec01c8f5d00563ccc03780430b76170479f84271e9600f47b1844104ba3c4c14390e2807b3d7401c80430b823cfc2138f4b1eaa00ec0158f330bc21e147fc903b1d2a0174789803d0f623d9a02ec28712e1010e0158f3300763d7402e804280af00ac79980571eb9017601d80391eba00ac7998037007a3a54789828712e23d8c02e84411e96109c0a08f55112e3cfa02ec03b00563ccc7ae85a30bba1e147fc83cb1ece129c7aa40578076010e7b387311ea900ee021803b1cad010e1418f5c80773d7404d803b1ec60174791806f00ae3d941378d750b6a010c156825121c6175479f82b708c6099c16e8eb680bb09e47ae40579eba0a0c13c8e57222a3c8a01dc26f1eba00ac799828304f2395c791803b1d2a171c2518eb70d863d9201dcf6700de00e47ae802b1e6644547b285bd00763cfc213806080773d742de802b1e66115c7a58b1f1eaa07440f284a722de3bc201ccf5d0076395c14180390f161ac43c1862100ba3cfc0158f330076395c0188f5d00ae3adc8ea90ad1eca175458a8f2280bb00ac799803b1cae00c47ae805d04761e2c358808d02524144045403980563ccc7ae85a3213e177c79f8f5d0b8600e201dc03b1e460a247aa80931eba01a479f85c100563ccc45084c51fce3b72049cf5d0126026e13f8f12812709bc034803b1e4600ac0218f55231a211c39584c10e4a139c6094069807200ee7ae8279007501867a58a431ea900ee0158f331eba00ec8508eb6807700ec79f80611e9604fc24440619eba170c0158f330b4631e43c187ad11523a5201dc0351e26010c7ae85c300563ccc0308eb70076026c3b38e950f5a3d2a030c02b1e663d742d18c6b00c23d2c3ca80a8807701c401a8f1301263d8c0218f5d0b8600ac79985a323aa3d943ca90ff00ca1e143c18ef11ff218843558e950f5a3d2c7aa813f007601a405a4093806a3c4c7ae85c300563ccc2d185dd0f0a3fe43ac8e9501263cfc145809b9eba00ac7998f6907a204ec7a58c6b1d6d024e0158f331eba170c2d185dd0f0a3fe43ac8e9511521e0a047c5910c11022e2448f4a805b01cc0668e1080573d74047808b1e7e024c789802b0e661e2c2d283f90b821762015c09b01263c4c0158e57011e10a47a58f5507f2022c79f85c1005a441c22c8ef11d6e140409d80c68137024c789802b1cae023c2148f4b1eaa0fe40458f3f0b8200b404d878320b6441c22c8ef11d6e00d4791822f1276031e43b8e94813709bc0498f130b4a023c1fc808b213e3cfa049cf67011e0fe40458f3f0b823d540498ef1220e1ccc3c59112812700ac72b808f08523d2c0458f3f00da024c791828721c6174c22340938056395c047802d02ae07847b385a100da0fe40458f3f0e5a09bc028408b8056395c212808f1eb900ae7ae802d011e0fe40158f2301263cfc2e08f671eaa026c78982810a421dec0eb87831de2416c03c808b2069026e015809b1e4500ae01586b10f1609ec04783f9226e3d9a015c02b006a3c4a015c08f07f200ac74a822d005a0c7c2958f630b3e023c1fc92e11d6e24ec77888ad0f06416c13d85c31eaa22348838130812701f4049409b805a16dc1428d068127023c2118f4b01263d542ea83f905061bcc117802d009e075c77881571322009c136900d118249c2049c283011e108c7a58f550baa0fe401686f303ae3bc44c8899304da455c7dc408f812600b47b385a1011e3c4c11691b100a2128414582851eaa395c791842100b6474c3ca87830f121e2c7b286210eae1ac44b3802b1d6e3a548ea893b111a1cac281408f806a3c8c06382891cae00bc04d802d1eaa06cc778805903ae3204594808e8367055c4c881e300f2072c2ad8695096e403c270409b818e026c1448e57081a06ca063c24b1e46031c72b824f012600b40278f55042e3bc47fb8991239a01e42bf903507b6156c25b84e0849f07442908ff71e7d092e0638e57005e024c7b385a100b6092c0e88f55084242dc8e9424b818e395c01780931ece16847aa842123a61e1480f914d0479085e21081d71411031e0168847013700d47914093805a09bc0288f13050209d472b88471e4501462db8d068073403c791402d9eba024c75b80391e2600b404d8f3f00a2131c7aa80c708523d2c12582171e461b0c2234217881209e410b424b881209bc1438f23042f3dcc83d4051813600b401c8f1300a2024c75b80c708523d2c125828b1eba3cfc7aa84090b823b7410b8ef100ce1ccc3c591131ecd085e7ae824f22d9033609082170199093e7aa80ad0f4a3d9c79184ab04f22cca125cf5d005a031c2148f4b01363cfc7aa84090b82024c75b80391e2616dc02884a10516) (q (ReplayFast.packedGroup 6 0x15ec1db80050f5e1edc39d83431ade3cc47ad8713237e158c788887708950d0e27c865907660ee41da83b70c7612ac3928cf11da21c4c2b1844b1da6034c21192471189001625080050af615e43b1866d0eaa12ac39291bf1d9608fc80f87850bb23b5a189c659068a150c189892709da0d341a187411206171c80382f711251d06493834d0e66113e803925f01a6113c44e4733924e13b448c45c7920621543f3817d840e497c1a9835101da039c0be434d89ea204a1a1c3b9076e07bc38883a90b8d0cae3f884ed0fd90c4e3a08d7f0e820d1448c8313037a49b4937808b06a20eac2738077024203241048513214d0c4e18983390a8619641a1876b0f5e15ac3aa8732862713e4195831286870ee41db878086270ecc1da834303de352c6a28313084a214a1a1c5430cb20ee41db87130efd0cae0c3817b248e093c0df809503d10c4e1d983b906920d0c0f7834d10961d5431d87af0f6a1c243828751096a05940f4833b034a0c4c428884304e20caa3c0c71303de21823bfc7af0eaa2362045c08b24de06140bc86ba8ecb185c8904741868a204c27f84fb0e8224623acc4fb12311d062a1865907720edc3a081ef07521c4c387876b0f821b542f0856a8e831d041d188510eae23823a0c4970a6e150c3a0871f0e7a12fc0c98759195221523acc4970ab6480c3a68c8d01e91d064bd87410eae201446247578a6e3edc2ad84970302064c3a68c8d01ea009c1f584628e9b156c24b853703e2086c7dc893301ea0d848814741900a212a2f0c5e10cf51cd61c69216811706f4936926f01160d6c1a881131f4e263c12746f38ab61aec10d86f312651cce23b87e08e5f0e74402472d809e48bc441472b99ee220a0cac53903291bce07380f48ddf0e5c0114345820a24e42a083448ddb12740e0817f1edd1b8e2a084668dbf0e34101417d82fa1aec10b82188d871aec440444f87660edc22746bb8226043c01346ad9b521daa355c3ab036608621a2c3b9076e15a4355876b068a0d0c38946ab87720edc011834906964552343c0cd0df119de1c8853912363f8a32fc73720d1191608289388c571a144a3460da19a3f8c92882af228112c622586770961178622d8b268b4721843fa83a90b45177e8a091d50d05177636588c70fb1173e2a990be8b8f143c2e1c4cf10e116a6071852c820b24343448104895f0fbc1f8857f00160f62224c3d9259d04163458105128e21844a0865b0aa2170a082c55708920414307848908da0ed41db91f71176251c34b86170a9a4822224c10511f2112448c4265871a1b440758fa701e60992224c68b095e11244a085dd07660ee43aa863b20c1112622484af020a171c40985a90d16251c3fa894123ee488445d889d0c1604942fd86171f4116a609483b3076a021c7278f290a063cda257c4491232041425785cf0fea16a441d84ef891244ba257c105128e23e427e8813073a13bc8fb83b71176249c937810108de185c8274449928e12bc48c865b07720edc2ef886103de154438987350bc2488408283b3076e23e444e846f089217ec34589408bc3196c1db83b910c207bc2a8870f0daa1c4c39a8105076623e43fa847b164e04b422545df8cb604141dc83b711f2218441d84fd03de154440987130d9245f42eec33911b112be4a3865b020a0ecc1dc83b7123221840f785510e261b24257883b22fa2ab446c889d0c8a3ca2257c3b307720edc0f787130e9a12c40b284af0a66327492888d90c7625022d1c1030b4516a623d85a88b8f20ec40985c71231173e08288f88b8707bc1dc83b70b37495c1114503808a01c405a41058d12041424183b9076e170c2ab8021225e251c45d883b0cb6153434b81ed0e210416281846d0b86166c4868689128e16a441d8557076e041417b88bb113a0eac37581a30b9314cc1c686d1055e3e9a281c5c30fbe140c4a045c787660ee40b88cd32089140e3fa85c70b92140c430890d05ee036c6308919113a0bcc17c85f3235620e445d887d11b21aec42f45c98a5e140c84288608b8f140c41d912f10c1170e28188608b63231c47a444f8ec617ec3db873b089d16a61d983b719ca37422d1c3b5076e153c7de82148b4317cc441459b89061fd2281c68b0a05143e0f783b9076e143c36e82128b2b0e6c65045778736207a295c5330ae5140e4a0854f06f219640f783f5098b1c6c62944b38736128e1bb8dd488c7156c90d445d8366088222acfb10f7a1832228c8e3088f3fcc2be43f5876e0ee438743db89f61d5425987b90a121cf441443d186f232fc6ef4061849e452c068405d80ba01821e5c179049d0c9e2a1854515f50bae0f886e30a590b5e1d38477193d06661e7918c823b009c0cc819f01d60472169c38d04110b4617f923a857b0d6c17542b7875a3f7a15ac11705c900f609d8fee8023004401e4039802200e2001c01100050abe008893a8517004466b40a78022029a132c011193509860088c6c84bb0044665424f80221172125c0111225060e0088182847700442ca422f8022243a116c01111cd085e00888d0839f004446541b380222302098c011111103d6008886a81cb004443140cd80222102063c011106d02a600887a28137004441a40938022166a013c02700231f94008408b840608141a88511034501a629990a8802321ec07a82a3002101866998e8a80bb) (ReplayFast.packedGroup 6 0x3fa429c39d197521461ce85430045212e4f089db13aa0f1427c884a909b260c27c8986909711e47c148438faa210c3ba484992c613ec4f1484792c213ec4f048438e4221061ce88148477139c41b83eb04760b4a41dc4b305a520de2899194906b144c1694825a2c210ba40fc297057d204e1ee91bf0b6632123fec0eb0ff91ffe1bc8bee88bb0eac22e449b893613921edc17307b51ff607980f48feb14540684243852e090a3f8d00f23aa3f7a3f6c8830c06180431880928fd303cc02087ee8fcf1eb444147e197b61ff46104631893618c23dfc01d093a47c2121c38d04851ed61b98de68f4b06fc3d244b381d612ca362c38d0a2612741698fa701e6067a356c071238d01d696a80748c671514356856a80eb1ed403a8b0b073a18cc4bd8af111c61dd4390880515a918ce31985391fc62bc40698a0511c61efc3b68ad50e6e1b141c54633898e1f9c1ce85430c662bcc57683790fc118ce47187750e4218cc57c88df15b918ce23e92a911c61dac3de89050b8a1dd4390876d1f6a2c2446f91f91bbe17dc2fa86330cae1e8442686988f7f0e742a18373100a1c7c011873d09f61efa3f3ca031402281c471876d1f6a0be43aa89fb066e27fa03ac56100ea49dc3464075820a156c3ee8dd90a7249447f180eb01ea086c09281210db201dc03a8d270716180c30085d701251f9646f8b9a8fc313ec01147df86ba404c3e547dd8ab60eac7dc81a3038206ca3dfc8e315d91ed619c874b15e22c2c47187750e421cbc56a47b19b6a009a3d2c1b9004d1d8623889dc88c715042388056874f0e9c2314105871a14dc16981051f4d1d7e07580d10a2a0b4a11dc0eb04751d2e3c0926f037a139c42790a700ee144c01380c905a5197e32f8c568e670dbc047d1dd1106160c04746d9802e002c0cf463d808218f235cc4fb1869177e52484fb186505662f0868b02b113fe22782e082b3056461e44b381e6009a0acc9e50f4a056454f84771886150c2b5876d0d963744612415993ca1d8427f87a502b227943ca8c430e960ce461288e30eea1c844028be282b327943b08c3d13ca1d7c0ac8c43073a279461288e30eea1c84402833717c505664f285e102b212cc3d885de82b327942ef83ad052e17840f88477055630943068aff24a23f8c93b839b0a8a056435c86110e66040c36c44b3953e2bfc2598c248f6307cc14b83ab05561574866821f16351eb63018601012513fe27f87a58d0a17823d1c77506e60f9a3cdc6db10e117862f089e506761d7a3cac3ab052e0e343c080350d5606cc10b90291f7100d60db817900691e4671387c28f13344483f459b873a166a3c0c38d24711916322869a8eff15ac7f887628da71b4c3aa47798da60e922f0cc41149217844f2876185ee2e123afc2f916691d662a691208e830e741cb8c048d27169c321879d0d2517862f087408ea3058c013474b873a0e6c58147498c4e195c3b086928e830de425a8aff1092300225ac39b09691cce6738afe8bc315ec2f082650d121ccc4f242658a660992399cc2518862a7c396c0db073a463a2ffc5ff0f221caa004ccc51f81001600280088b2f00142cb45fd800a17f234ec0050d391a3e002868e8e5700143a4469b800a1d7a34cc0050ef11a4e002874a8d2300143484645800a1a6a320c0050d2518ae0028b588bc327942efc2f3177d017602e8d1e8b8f472434a87aa8af715ec61e45a391be11322cdc3991785072e6bd81ca8af7279462086790eea1c8446f8c008af346843a186968ac71b2c287cbe318a22a7a27fc9e5177e0b5c62144b5872e2b7a255c773180504b6320812d026a4a12246c3ab0dd6068c0db81b288c7185c2389206889f0574225c07903950fd6238861725510ee63b18ff119510ede55683b59fe632a2192c3a90cb607bc7d887bd064a1c321c0c6c90f5e0e0443a43b39f621ef42f043438752463a002c3430d0a250400288df11d900162258719000a19140f683b9076e196434c4345834a35b21a1c947121a19142a1800507720edc939876d19510cae38d8d6486270ddc0da854b103d08061cd918e830f125c2ae84e4826306f46b641058402064c3a682af026201dc2314005820a24e441d8345030e0d0c1a281870e6600140c3832b12820ed41898129020a0ecc23b848d1e4d0ed6002844f065625041da84770252168a1dad251037a3f8c93b926f02f203246d88026865700144a08187068a0d0c2278187068a0ed419585430cb61fd47f1925107660f2c33b83eb1a8a0fd41de92b6865714e41d9832b24321ddc9288fe3079619dc038807d0676478c7248f151e0609cc43e43b5830e0ecc1da86771e49113e4a3800508971a144a043138e5a1cac3f74187800a061c3158940830f00141a28941030e48f4409418789ea249c86285430cb6243446c8187195108c6103835124d900161a28313000a08c41a1c759102508c6118881309fe13d41a189270aba1d5c24b83498bbe13821a1c8ff0eae24c2118c97b0cb20ee41db834310d223740f7854507361c4c1184343868619641dc83b7069207bc2a2859a869b1c6411143498ffe13d442d43438cb235b40d2854110c20e6c287418787720edc3b587750e261c841a48804800b0014486844f123100160028165030e23641d983b90c761d5482f84b4800b0d14486837909f2128432c83b30772)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd2629291cf06dd0c8e01384b301a108fe14c875e8417108420a8e6283bb1b1c833412d90523fcc437407588560114218402d864600b409683df0ac21a3433481dd091607ac03a8f49047e0ce4096898b0ad61dac1ef8d2712b61bfc1058593034a0fa441b87ad071508fe18582a307561f749368029048e2124783915b0b5e189c3f1823e864700b41ef812d1a4e44440e782490546158424581eb00ea3d247838ca70b663c9c7a184a718f900b61ef8339005901d62b0848b03d63d02016c075005a04b41ef856103ba1a346b681a503d615042b5876b1f623e8c4c44075805a04b42b08123091607ac2a08f411d5a15ac37f83230ed613ec7d883a5135d00b61ef856100ea156c098802d0d1901d61a48075025a0f7c1c38561091607ac6ab8f410a76276442a88488a77156c0f99141219a1a0c34290d510c214ec409852d09ba10aa1a4c3df025a156c2b086df092e04c41a4868c8b3b125c270807b217d089e17982f916390776693913b0d0221643d6819707d2122c273833722da10c2098cd27092e44ec34087ad07d21382016c55b03e6125c1c38663026235b48a083af0d0613842e8802d19f2437c662412d83ba04b41134437873a0e5c573412d825a19e43b686cb1ba22bc20eec2270cf21db436592a101a6077414b83df070e1f7412382be83bb089c33c876d0d9637440ee422780ea211c33c876b0e7e1ef42a0847707be0c2c03a82a30ac2122c2e582271aa235543ee868d0052091c3348f071e9216bc11f86e50f3a18fc3138629120a1c4c21a8a96844f349c8a0911105be073c78c859d044e10dc7a445cb85e629fa1efc3df106a172c39c884d10d21db43ba86cb0e423e943da816510b227243da822313011ce642685cb106a0f7c434876d0eea1b2c3908c510f6a1ce2434c54119522762426c5cb0a8201d41ef896f0f6a1c7c39e8ca912e520d62e5807507be25dc41a807507be172c4bb85411952277c8be86cb0e361ed44e1484b82164a122e5c9bd07bf11dc03a85cb07be211c09686790eda1dd436587211ba21ed456d4847a5aa297a1efc5cb108e150433c876b0eda1dd439f86cb0e42374462887b5145e0f7c6b28bfa908f172c41dc6790c571dd439087b51089172e41d86790eda1b2c235cdd117b50f7e8a0810107bd10de263867522821a0c00081010c22189c234846b086e172c315483b80ea2a1a1efc1bd0d06139c30883df08d520d63b687750d961c848be87b513891ce64ac81311aca272a340c4970a6a0e3c42c91e90339163e27284e1037e446a0bac17511e9160e8d882c280870a5c021447f87a610ba200c0451fd1082e2a2856b19221daa0d8c1b104160ffc200420b9e72106472541b19e4a3cac2068e48823b011402781e881e706c44ba895d02de26ea03ac38d00ea04740798537111e062410580eb0f4a35b20f5c47113b1060633182970b1d03ce08e85610672122c08e807517521564331838d03e203cc6da81eb0fd206e425987810f961e943af8123075a40f430c84870c0a3f42079c11d00ea2ea407987810d0a06041eb884b08fe21342a2815d9a5215aa08ec075023a057211dc57f07b905760ae80f300ea156411d86de82bb03cc2c1815d0ac2122c43486de82bb15840f085130b0649441c68203091603cc03a81a50ab207c4270807b096641fc0ae86df07d21ce47578f410d02116c7a846818cc61a046c5904c8e73211c37f83790639121e2bf84868b0701d434181c303820ebc2ac866303e215842c1873910d6122c43b85d110f51ce607986df92b606022c1c7fd0dbd121e2c1858106124132169c073201506062b0848f08fe3d02079c075071a03cc29b888f1ada04740c487a501d6082a08ecd6d0ab2125c270807b0a6e4314447838d03c2060408e41e1871a3e9a079c38d0ac203cc16981bf03c10b4e03a80f309ce07ac03b807105a61584247926285a701d41c685611b6a07ac0f0c1b90966080c0dc84b303c2122c71941eb8ab220dc272849d107503ce03a8559071a158441a887d08ee121c7a0888105a6080c7d38ed301e647242898f2709c207ac03d80b51c990b4e2ac8739241e138428982d3055e498a440cf410002156441b84e509ce3b94169849d201e47242598f191e4e01c41948e4d03ae105c516487d80ea15641c6823b206221f41018fa70a26138403d84b320fe220421292629103000423b8433110209bc8af48819e823c9c76988c31e8521f62ac823b10d3402c1f5806d086108ee272823b0d8920d603a85590d0621f443487fd0386446c41a486990d2139a43ec075071a43343fe820300ea1a0c2ac83af0ac2433443585d10916070c427866303e221dc43dd03706323f0243bc84f075e198c21980410f9643b40cf486b8ffa20d641a84e090d31a0c8ea85748fd306fc0dc87e890c70bcc51248618bda216e067843a83bb0bcc5d8407580ea27ac03a8dd903ba065442d47e989663f8a0eec0751bb2077433b87e910b7150c2b089d910b61c7c39e8d2b0ad51fa629c838b0672349c4ad87ad07d210bc27383370fd245b20eec1dd00ea1f543ba872110b70e7440289bc83bb01d43ea876f0d8e1dac6ec8539071a0e2c19c8d270f5a216c7d382d302ca05fc25983ed09ce164c0d281dd12a1216e376839d1efa18444ec8855052e0eac8168d2490ab0fd44da40ff81a6) (ReplayFast.packedGroup 6 0x4444308861b0bda0404170887301a64a8452f48738292050c24280af1c3d21be435843714be1dd4390905c90d7151465485450ed61dd47d88721208e4ae442248699b2e0d447eb486186ee21cc629484b8a8a21046544847957e234c58448418ed61db47d886cb208e1a6241ccc5117a520d63b68640902b234c539480382020e9a3ffc5fb18951fd630b8f468fcb00b45c747e193d21d8c4d247a1a12e080a182c0dd06091d862a083b48ebf1db47da87308e93185c585473196121d8c55f47018ed61cfc2f646f3a08e113235eca170ec6294234cc8450ce32ab45b246578eda1b2c55f8aad14bd19062a08ca88c6f11f44af461f86ea0de45bd43238f960c8a189c3a1062506660f281988bfb196437445ef825220d22f6c4710ce1172e1c6875e83d711dc0f5458589da1dc221bc39b086d15b601681588a071094281403d80d600f2051c1290145159e1bb8c6689af13b426b44879072337a1edc54b0acd0a6620a8730818709e4061415d87320e5c5cd412d872e34ba001c003077a0a640ae812d176230b414dc747074904b6096815d15e10a660ae812d15e22ec400d8685185d069e1bc8022825b0574096800308ee2762096c29902ba000c09681a70a8234c424386ed0eae0f6c14d83730046448427d86171759121e2a083c7185e1d945d8412d9a6215045d88c2d073204b454986ed0eae1f82096cbb10732213c34186630ab607cc0968c21092e35b42ce8bf909c2237c1f485ed231e1c6c30f851501a61b2c2f78fa502ca13041e986bb01a2009a1e3c37906ee2a52175c4770ec10a660ae82eb05310a6e5eb8b9517be13ec2c242998a821a146178bb11526185c106c3772241069e1cc839d176906561bb802282bb11c4001c003098e0a6c14c8195041a05741e38545073615ac3b5876d0eea3ec47da8721208e201424392a922b617140d38b99114e2e548fc8ddf060717d42fb8748834f456c95485c50a8a15ac3b58fb1208e1db47da84c7218a069c5d988af175a47e46ef85e50c6e189c2fe9258834f456c95485c50cb60e6c2a2856b0ed63ec410981a70eea1c8440290470eda3ed40f784c717920de48fc8ddf0bea17dc31386570f420c0c34c82290e19121e2a2856b0eea1c841118bcc878f2b249638ac682bb289c51489fd0a860572106c20d0a8a15ac3ba87212572088c540420d959229642a18486832b0a6414d820d0ada28941cd85450ad61dd43908805172e0e6c2a2856b0ed63ec410981a7250a017c3b68539032a0e2c2f98bcb2552456c5d885c50cb61cdc0f78435020e48b430988b717761c3c31683c68adb08342a282990ad61dd439092b914fd121e452856a8793274443a80df01ae17d42fb8644878f0f241e38644853708342a28685053215ac3b587751f621c84512877304462e9214cc84b041b000c56280030a8215ac3ba872107320bc44028ab7066e2b52031c299053610ea001c0030fea018c5d985410ad61dd439087e480c7000c3fa8541073215ac3ba8721102a30b2001c0030fea018c2a08ca90eea1c84106877f0d7908365a48ba502a70dd46f3406380061fd4031820d06f20dd40e686ed05e6269a001c7f500c600b493f86ed00062e9c0a984870b961c7c39e856b0ada150c94d45cb900a2e4c46f8b98890f289c5108a1b1b1228720a9c6ed0a820fd465487750e4220143ff83b0800700b44bf8517071a03c410186ed03e60ebc86680030d06070402684870b95018e03184c70e02054c2a08ca90eea1c843208a8110822a0a320c54119521dd4390876d1f6a1b2c3b58435098e07b47d2904518a2059c3208d651799054e4f788031452289c0f68541086a196c954915b1952184c30a876b0eda1c4c3658fb50c5a3e948fc8ddf02a617dc25286f28e030e642a083f519521dd4390905d1551190632c91f91bbe1c4c2fb870080c7018c320854119521db43ba86cb0e42211c5568b490d7b237c59e464194ea08361cc8541197632a2086c2ed142d018e0168129041a150421a8ca90ed61db43ba873f0d961c84341861108ca19c40318861144a211c7d292a102da059c06b810d0d7a22dc320486187324174553885591be2112424c39920b9211e54088df14f11fd617586850fea2ec42a0856b0ed61ef434b8c2e8feb1a142a08ca90eda1b2c3fa8a2514fe3e94822816510b22eea3fac54119521db436583f514a62aa47d2904502ca216461d474d86ee379a379c6f70d350bae2ad866105d504f62ad84970de63234089813d0d0d1bce29b855b0e9a03b449946ed8ab61bb437980ed01ce1aec07a821a8de7156c37688490d8603d435d87f485d714e47f19277108e1bcc17589151105213647d869690930e240c88202908f211c0168ce2908f00b441a47f59f720d743fa89328bdb156c1f484dd0a5a1a0c2f6861e84cf0a24133483598ba0bdc5a3425384a6013402487ee904b07340114813808a0f723f1d02311620b02338c54124291806338860123e1028e04b80a30be637323afd08909650f6e1ed8c228e7314ec30243db97be30c41ed8a408dbf42cc68886de8dff3d3413c8f1a8dbf46bc0e242d785ae2eea362ca4514a228ac8d589f48d0327d48eb8a508c7f01c427345278afe3bca1a4c527069118a66458f53095a3ca22e5d1eb058516d6217882519ee0b0229dc2c50b6a0afa1efc4970d89)) (q (ReplayFast.packedGroup 6 0xddc54443038e820c0a2efc387052e34e442f430397ce31fc55141cf839e04a4471876d0d963744001815908fa456c3288844839f073c18184f50faa1db436589490ca21a62181c1cf0606000c39787e50e3e1cf44bd85de8fcb22445c2472f8e5e328c38f472f91222d8c3a68a708d531aa45a141cf8606000c39787e509ea252432889c709ea2524328839d1efa18440e7882915c620745d1482989ea252432882f1066e2c8a3f2c9e52432150c2e28c010e9a2a7a3dfc2f1177d1cbe18180030e5e056427a89490ca2271a397c72f09ea2524328844d0f7d1cbe39780f119a21f9438f873d0bbf177c3ea47e58e5e07e442a8c408e5f150c397871b0e3e1cf42b58c4119722a7a3dfc4f50faa1dd4390839d1efa18440e787e505e21efa3f2c4f5129219441ce8543034e0cdc59247bf873a35941d8837915022074530472f873a35941d8837915410c0e18188e30eea1c84397847d000604a40ac915b0ca22f42181c00306061efc3f289bd09ea20a4428837516ad20a690c882906ee2a1a414c54309ea0e7401147e597c61efe2a1872f0b8b1c7c39e8ca88607000c18184f50faa1dd4390872f10862faa181c4710a86456c2b592a90b8a1db43ba8fb50e421cbc4668be506f2237c33783030cd9136e32884da8def1a5c4da46f38ed61ef435cc7d708991aa63b18bc08d372d1c3b18bc88c63194435445f98ec62e1229bcc41153e1f445c244d784360d940a142d588e2194426b42c5822e43d467042a9a4ee425c92841cf87523482098c6b9180a4b3458140038006073c51e403987020de46cd8325055221d2001c131039e0b1401680030d0a187c0f5844d1bce1c7c39e8fa880070b140168131039e00e400182d50bf20dd429b45f9805a2de216ac3910a7219840f88497218a21640ce845309764a0430485eb0972156c34d82d48007073c01c82c5005a187c00185378c62150c6174003839e04c4162802d0bf2000c01cc39d072e2fea001c1cf058a00b430f83b10e3e1cf4001867913b9000e0e78131058a00b430f83b10e321ef400185430cf6184401c42c58262073c0018025058a1bcc34291110c3e18642a081c30c62156433181f10a6e1efa379c2c5000600940e786f316fa0dd416a46f38006073c09882c5004a150c379837508a62af486287e510522dd2379c1cf0262000c012869b889a37fc57845f98bf2187c1d887191f621bcc5784631804613ec61042d58bf22bd416a8bfa8bf30e741cd8af4858b000c01280030262073c90c829701e20e3416285f303863224616445386ea0dcc5a841c3872e0e6c56d4193873633ea01cc55b075614dc7db884f0b3a064c01c81b324e104c60e78131005a27640e0c2f716f104c60e78a93000622541d581172102156c0e7845303821a145fd8397126e31fc6118bdf026218c20e0c1c1185a2de4096918f056632220e0c3ab022e42040e181c1052e031c1358fc917b604b463f445386ee225400183ab022e42040e785431126114c31888a510523082229c54306ee22942b58829073a131c4848c2d16f22fe446f87190e3623d48908c890f7a059c2f285f9120a185422986490d361bdc9394895839e2a4c578886186ee15141cd88610045224e804861122411f963b587019f62411c5fc4637a012031c1c78fdd0859037606e8e8e839f18dc00181cf222218448a081010a821c0465446818a8232a43b686cb17a23144422463788e218dc34087e505ee27aa340c5430ad61dd4390868111230dd466346818a8615ac3ba87210e5e18dc016868105f22c4c19b8b5691031244389484b86ea0dcc4ce47a38eda1cdc2d08c568d0300b44d24637839e156c01080028c6319842ad81f3092e14d4296889509760e2c2d985eb0c1108762a08ca9043a212a30dc54104931e8c65441cf839e186c50241cf8c36073c31b802d049218c20e7c61b0c6234c40e782498d0a15142b5876d1f6a1af20e7c6310d0a000c30d86311a6215142b5876d2222186430288811a4e073c12486809103000c69891110c3218142a2856b0ed63ec47d181a51ada1b12318c61b0c6200b431b8881111b258c443c2f7143122062a2856b005a221a318c61b14a6186c4408631110f285c43ec37510a521ee4438a168c63186c440876b0f7a49243088fb1164e04048a181a50eea1c840018561052e40241ad835110f618c444680f10ff63f4443e87ad090a0fa4273488d9aca27d243dc8810ed63ec4593810100061ef4924861120120d443b68fb510f603c47e885f3111347e45284887955a27d2440c5451a6215aa43ecfb10f7a365c49282dd028e0a1c435487b8eea1c8411188a513ed210655f85fb1611186e420861b005a21de4c4887385ee2afa420c61b03d615142b5861b005a2102437cd3b1e8921ae3de8fb1228624940d28db89097303c3bf8b688fdf2594070897c8de71514379461b8c8221ac30d80030eea1c843f791110d0a11c430c86050a82212a302c38d01e23f4443786048fdf1dd4390876d1f6a11346f387ef06ea2afa3f7c437100a2b541c680f11fa21fec2f991f916120c7c3f7486f871a0a5c078853a8ff70a5c3fd484b9096237c5608de690972aec3bf8ae48f7f35b42ce87bf038904560888115004d195e29d86fa8c37186c42586570c81186e320886b00060a5c2b0876b0eda1cfc365886f075a) (ReplayFast.packedGroup 6 0x12ae7c28f9d082e39d21a1d019215a4a2212ec5d1201e0b920d3c363064105460d38a4e800b054400241a78d12069a120c38d04b9070e0f8838d0301069e52981c3147a293c226834312be0bdc50b838d034e281413285791449069e52882f7142e0de46cd82f3111228942f9829705f20b045058241034e43c21a1ca5106f20e749108fcd0d790c760d285ce838728f452981c312be1cb44fa41c38386294452789f514620e7418e8a4923521f5a18eca5113ea47dc51281ed0cb6153421a86970f821b2c7da85dd0e1e3e946ef84a51489070e51e8a05038628145298a311b4629220e1c1c314a2294c4fa83790fa20d0c00d8d9b142e034c5128d8f1111070e5298a4f13ea16c436241a79f621c643da8a2a832b06540988c2d0ac2000c0d3857b063a168c22641a782ba158c0988003063a069c33183af0aba026c8669013228219ac1e788ef05421a0a0d3c4ab0a7e13d40e184b5034e4b3457944b59a422b6a255cc2717ee2bbc25a85e6863b12ac0988cb50eea1c8418e85a30e9a2a522d1ccb50eea1c8446f431d82622fe20aec5630d0a000c0ae815909ea14fc098831d179e2f741bc86ee863b05645fc87b50e3e1cf465a415d82ba0656342856282bb158c001831d0aba168c0ca80210262000c2e2853f09ea057441245c596ee0bb45d7431d800604c418e84f50bde070c2e245f9835a06ac56d45ef979e4b3456745c589ea14fc1b98022863b309c5fb8aef17b20dfc0d4831c87cb4abc8a281c687c70f8c1f286448b47000c0988c25196a1db43658a9318a22f6a2b1c131185e04c40018c2517f213d41d1863089b71a5c5d844ab8262000c61243db8fae06b426d43c98bca1a4a1d2c29d004d06ce0238ec482630874001813103660e941ed860d079232d43b68fb50c1a15740fc84ab004221545c682f70fc112ae30685a3196a1db47da869b05da2e321e4c55d02b200841e4854119523fc42fc43db800604c41d283db09ea32d43b58fb125761a1442343db8c821db47da85f90d0a31021e4cb8705da2f021d2c1b30262000c1d283db0e3e1cf465a83c887b7000c09881b3074a0e340f883c90a7e13d42b4876b0e7e026c255829703020f6c0808cd50bd912ae30684ab0b462f22255c60d0b460bcc4f443c9813605621d2c1b3000608741e480f11fc60e921e4c0030ac2056424581eb07910e961d2853f09ea15a43b58fb1257607e442a8b08874b03c41c6854119521dac3b68fb11f6a0e945df8fd10be647e425543a58a8232a43b58fb10749143e55f82f5156d12ae2558b00889717bc67143a5874a2bfa04dc38d01e2026a0d9c1b30d0a04c210ec5410b8906ce0d980030a1e087427a844a843b29c410e8aa08a6f1ee439e86408a1f06cc0018537196a1db43658a750eea1c846f386708897205455341b382621a140d943db875e13fc2ba41cb875e198c14b8d7b022e15d422582e0836704c400181b30a7e13d42b487750e42072c55383771bce302a0e5c53f09ea15a43ba87210eda072c1ed83871fae21521edc53f09ea15a43ba872111be1a020e5c53f09ea15a43ba872111be21544248ba28367198c2f083db075e143c14b81170aea0b8403c81cb0365143e2a08ca90eda1b2c3df850f066e2cd21edca9f10c22bfa1e4c4f51e810cfe19f865c86073354234428787ca0f8c1e4421d8a820ee20e7d2d1187106ce2b18834813743348a083cf0136080a0cac0f1071a433493f83cf0f4100662a28019195104c60e78131032a0bdc5c741958262000c094815908fa1c8c3ba872105f20f6c0ca81f9039e054c10e8b0b10aa0e3414b81f1075633fc59d8c4b048609043308fad1af6180c0d986fa843b11f439187750e422fb40eec7b50899054e1798bca826306540e7800302620774621853f09ea15a43b5876f0eea3ec436387212576087414383031352054c4e54303875613d408b82191f7206942888ccd19390a1e561815315cd08765d3853f09ea15a43b786c700460dd41bc8b69172206b485e41dd83ba08740ac89cb0a7e13d4377421d850e0774181853f09ea008c2b484370ede1b1c67081a508e242f410e43038e8230141d887190e3e3ec439e87731606008429e8ca8850f07745d38c430a7e13d401141dd86ea0dcc5ad4131850e0c0c0ee89eb052e03c40988d211f922c2c27dc3ab0589077614381dd136e0bc419b899883bb0e3407881310a7e13d469085690ede1b1c5858fff040605940bf90670d8504c60788cd1071a301461a813109f648646228fff0406237c0b2817f0e3a0774361430386060a1e1ca8397174e10dc4e58297022e03c416282e10ff60a1c0a14303860614fc27a802306f20dcc5f7921913810c0e4f28be7243249fc6228347186906560e78003032a04a423e81590e461db43658dd1155106560e78aa9039e000c0ca8c430a7e13d42b4876d0d96073c5568b8e832b0c0c621853f09ea15a43b587751f621c2439092bb0e5e06544bc8a6315062a3c14b83ab022e0e5c0d682e11bce095492041958ad21db4365838706ee07f481f80d30fca06541ca8397174e10dc4e58bff052e045c0f9913b19fe195a3f2c3770ad21db41c38023072e2e9c7eb8c0e8e5f14fc27a872f06ee2aa2397c5690eea1c841cc83b086070c0c29f84f50ad21db4365872f072e20e4547472f8ad21dd439088050046))) (q (q (ReplayFast.packedGroup 6 0x8641858751062a06541c38297032e113c69885410ad61dac3b68fb1077203c430281c31f92162430c85868773000c1dc842c889f06540cb844e891f06540cb8685089f0e2c4248a04885b292c7eb89f28773210c5024315832a065c10c856d1a6e14fc502856b108e1daa14fc0031496000c2a08a3b0772285210cc197043206541c58a3d140a1af43d787b91f621a9c6558698845f06942bb4219832e000c0ca822f0d0a20d42268219140908be0ca8197071628143e688470d9108666d18a52839728bc50787631465065e185875104320a7c00183ab03e60a5c0cb81170396207417085d32049065e00181f3070e0a5c1d5842d0232046c18a82bf032e223c1174197a106065c1e7804b0346146c261442d866e219a14fc21912f60a7a1c5c195000629221b1c39714610ad60ca82b485d31f5c51842b58e86286210cc30b0ea2123c10c83ab03e60a5c1c38cff022e207421680ef0006072c17085d30c3a199c6c58d7b089e1aaa10cc33704310a7e2a0883884330c2c3a8848f09f60cdc1858751091e0f04247800306161d442b0868d0756045c119829f043219dc9288365085e0ba214fc11707560a7c2bf8fdb056a438c8e6800b22a608849478511248a0e2a14fc29f0c120d8c1c54743832a29043bf8742891f0cdc2474867852e21ea247c19500060c2c3a885611a6e0564449848f0176219c4448e7302360fc47c88f9d05062822449c00306161d441d585611126122c44a811b210e4834020928f112201d244ad2132209224e001830b0ea20eac2b088890916224c4488430912715840ca8d3709160b6421991bf1a86282a444c00306161d442b0848b112621ec0ca8297053a03e4444489387560f3c10c4891a02e4402444c13312bd101e2038f9491033f54482487b875643d410c486985ee2c4a433c4ed09e628d21d2c3a504d501be03780b290c309fc7a142339ffa08cc1724839832a34c42b588390ed921667c684d51df508ce1708fdd1fb6174411947e580f61f9242ac9eb155249a45c747518ea21efa424ca531b4628c2423cfb1108732ac51848398d961f32340c0a10d0120d60ca8a48905311c454947bf8f7e2e5a3eac4f90fa920960da8576902b117c389400580be00140fd43b38a8a0eca401cb5717b61d8c5f5462f900649ba1b7c55d075e198c01ac1f30f020e3401a90d90fbe080c1b786830b164772184c62f06111fee23b89bc8fcb451c34147cd90f628f22ffc5a70bfd1dbe3b78b970ede1f443e6465794d62d5491e84ed16a5145639a897f0f0205e428a86568fa30bc419d8b208f9b1dbc0aec15d14551dbe3b787bf8672065451247ad97961f5c5d147a185e2299a3b9c2ed14e51dbe19c8751832a0bc419b8a0a8e87065452a418b9526211454f82d5153505ee0bd818b02f606f405081e88e5f0ce44de472d94ee1f5c536472388fa2f6a38ec9e30fae2712388c5610cd21a322afc679139509ee05081e70ea109ce1398e5b1eea09ec7b542758416157a139c27304ea0a0473042739efe09cc740470d9d66116479d420b8e1a082c255470d881e106c20e8e668e0b3d3c72981d91db11b0e76a8ec903ae39022c8ce751f221024735455f9cca39ca22ec04f07b1071e03d81c686f700344e642a5854a0e3c33086c306f607cc2c882970abe045c1d58cff085a0b846bd80ef018e174c03c87ad08ba14441c545918e0a1b1a1bdc37b0d0a2c142c88c071892376c6ff4705866e1b0e2c8837b0d0a3024361406380c614b2361cbe918fe2a920bdd26f02f61aea1bdd21905490a3e1bd828f0d851bee95f86fa84bb097480c46fb81fa03946e446ef822249c2152c2a518551b162a890d28d4714e438c42a58b222e2c3518aa50d0a312432d839d180e0bd459b82a5066e2fa2152c1ed06ea05bc15246a3980e1bbc582860d189216443628c3d0ca2466c0d685490fae2fa43e1897b0d46383461b46c5804a1b12377cb8b06ea16443428c491bfe301a366c4f125ad14e67d88d3c84a70e4429c923f04a519f633e87430bdd0d8e2888020860f0d6c1b183070df5180e21a86028d87185c3e6469b81ca07a2322c2970c8a219a335c2970ddd195e07886bb0d8606ec1914645871a1e0407882030cd605e408a4637830a08122c8c5910cea1a342c881510d361b1c32b9219154a19d431b864516091b1e59b82f1178919c632d84930e2219f232bcb3705ea2e2a322c377180e368c6f38c3d10d61c62152c0e125821b3438286a705fe0a94188459182a219c43638c490c8a0f04582854f0b22195a322c64517891bbe67083ab022e06dc0dd82c5018e19aa32bc657154916461c687930c0a070c078859123ba080a363cb8b0d360bd459b46c597160bb45e2469b86760542340c095004d18de67083ab022e06dc0dd86368ce31a14624466b8156050a32bcc07188e195c19c8be88caf0ddc8d58577062630dc0d28d6d18791916178833b166d08ae7d88719257108a6114822b0e191296064812683ff12940ff421f892e14bc2ab821f0dd604643ee80cd1b921a1a318cff50ec5180e2a3925a8bdf151c21a846f195d179e50e86511445173e2a881ef0cb622044a945c58a5e12fa2d8c0c70585168e111871910d21c6a22ac4550d9115ee1aa829d1a1113fe1c48c9d02fe093c10444b59b7a48d2155c4ff05550546527868b02a1) (ReplayFast.packedGroup 6 0xf040be808a80af015c1e0802902fa0864045d0cd036e0ebc8a0866303e61a141c982db0d05015e388805716ca015c422808b05da2e8a045c0290042338408b851b0a2214740dd84bf0976059407283c31f4a0a7436780d10e7603fc5fc405780ae022c07081450e822e120a2c02902fa29c4012862f0289038602b808b01c20e8c2a1874105da463c4a788a501a62ebc2b58117062a2392070c05700520384176814481c305f4070414582fa45ac53e40e1804a2a7a045c0570052022c8b58b8881170bb410c805701161dbc0128be680af015c165876f076a015c165876f0a7e03841248b7c81c30bb402bc0570fae1f2439087b50fae1f1c39e87c10d9614fc10c876f028a03846548b5081c32a1c5568bda80af14fc02b8c0d011700a40458bb5179a2d2c91e8a83174e253a045c08b0c362df2045c1451552022c38d87b481171b2c5568c2e80af08643b78bdf16b605141db8a88805303840458ba900ae183401481590a7e07ac61c816b0efe2e020b5c9d705ee2dd202bc029031603840a2802916820bd419d8b18805300a4070808b228204045d4860d02d60564167876f00ae13b429f847706060b5a02bc4ed0a7e1dbc23b830300ae2eca167c08b175205ac0ac80292282040429f8303134105ae070808b0c1a2ea4014876f02d60b3c19d82ed05e22c42167cb9f175e2f045a182d10d5210d423885fb08c612a438b416b859e13b429f80e1011643340db91410d7602841d7855d2026093c014876f02021834181816b05af015c1768b7a859f14fc070808b219a06dc8a086bb01420ebc2ae9013049e00a43b781010c1a0c0c276853f1766015c0b5c46d029900a6070808b17520f040ac824b030a00a416585612282183424581eb0d060b7c16790cd034a13b429f85650ed61d4c341861109b21cfc30591410202086423484391e8a3b4c78c83cd02d60be466e42cf83d613b429f86330abd022e0458605059e0b5c61d408b8c0a0b3c04589af05da268a302c6a708ee0b3c045882d02b2086430286f30c6e0dfc7d4876b0eda1ef47da87d70cde2fd42fd8b608de7022c16780e104320b5461c46a781160b3c070821905aa20b40ac89a313ae27843b187af0f7a1c7231bc9bb05ee2d4a302c9e305ee2e0a167c08b08960b3c04580e1105a0564276854303d61bcc2b2455f843226744dc88d3137d0b3e04582cf02b220b42af42cf81160384167855fa5664a42167c4ed0a7e086416782d5875607cc330925124ee3f8c1c880f9053a1cca167c2cf05aa2e42167c2cf00ae11dc19d92b085ab0bdc4f642cf8432270417b8b5a811703840a2876f01162e9c16a855f17062d045bf8b7516c21a5c32883a705fe1f0c16792788abf05141768bba85ab0384045855f170a05143b7854109da0b5430286370d2e21343e084711f6a1d545bd46379722118c5be46058a823f8c0698b7908e21e8c2b242d596962cfc16a8b3c8abf03842af82ed028a022c5df455f85da05142268bcb05aa2ec20a2c02119c2045c288851d037606dc12780610c6e009a070c14501c20a864ef82f7170105162af8145228208641d786850d060e4c85382a10691157e2af80e102b214fc27685850eda1b2c302917d24d61a7e10c8b568c0b03840ac85850eea1c842af86050f6a0bdc53646058abe086417b8a6a8abf03844f285850eea1c843b686cb0432157c8be89bc8abf25b43da896e828b157c0a2860524d22e02302c14501c2277a2afca9b028b0514070855f02ea086434f858785ee2d5a2afc2190b0e1b2c38d876d0b361ed42af459b843227049348b5a8b0f45f44e091ef16b505160a280e114d225a4176896a8ad3202c3da414581c220b40ac882d0a82038430285690eea1c843b587bd04321cb40a287b505ee25ba0a2c2f712d903860a280e107822eec0c5c2ed17010516070814507821dbc8be86cb0e362ea43b685850b0d05160708ba9153e03841e086a681c3062c07081450b361cc43a0d26d06b606f493788f502ca493435e81e88e632ef41768b828b371dbc2cd8b7f05da2eda2cdcc3b076a2d841768b9c876b1f5c7d587b4828b062c54d40e183160864416831519c2045c0d283b50a82038460f8b7f0e82253a070c59b073a03842b5846d10120512070c76b0eda1ef436587d725422d840708bf48b372e0c5ff8c23072e253a1daca85153a2a2c3558a988317062c1da876f22fa1b2c38d837d0b3649b41ca83b08d7b028435d459b8ede45f4365876d0b0a1c6c1be859b0761161e3da8b9f05da2d8a1dac5870317062c4168541022e0c5410c87310d7a1d0c1da917c8e8708641db8b548e631af4614817517b11af62c2876d0d964a8c0a1418b905a062a353c54122820404353830389da11c421a85650ed61cfc18146a78d4e29ba355c2ff069d18be537862f14e11a9e1768a7a8317062c554469f843226f2319c05713d1181627681588b1713b434f42db8b160b6a2c3c77314fd13ee8fd8a9289871e443eb42e98ed61ef417441cb8ed61db43de8fb50fae072a247c7af0f723ec4353848e800b1b2c002448f842600167d8865903de08541148004885b10b42b4444f8eda3ed43988af0885b2bdc2768afe87671514429856b07360eca182c30514ba2af21dcc4770c650e960399124862b33840dd81b7022e0eac05080ab0749086619c8197891e)) (q (ReplayFast.packedGroup 6 0x3032063c3bd015a0e6c0e6801880af006401180570cd6031c089811b0eda3f5c1c38af723562b52089c1bb00461b2c7eb91d71f4a0ae415d816509820cec23a40c7804619ac58480230d0a00641bb866b02361dd439084370761015e02b80c7022504b611b856a82270064562839902360bc455b8335046e2b52063d141219a043c10b80a10032008c0d7837d0a8204b465d830280af008c02b830b035e031a02bc057018f2b143a48b0b04ae4aa202bc057015a006401181af06fa2e9c65d830880af00640fc802301c6015c2b08485077a031a02bd0a724de015c24e86bc818f04947a38827106613cc7a04057a14e49b4937855b22d605ac2898523093a0d441ae811300ae031c8fe43098a820c0e00c856b08da20240a640ef82960534087811301de085c34d425788e22bc211bc37d197505ae0de81e88213085c04f4005800a1c6a083c45f0212041c389869d09a618b424a402982860b0c05580a104a100660b58023200e48643228793046e095c1818019179200a45dd4303976230b461087790ea9095e3df801917b508de0b58023200e48643c9851515aa2c2411b8af682d70c0c12b816b14bd09261b9824884af0c24011866b14fe0c0c6ec90cd034a211425e82570676299a184ca9306121a145544309804619ac1fa8a7e86070ce454342df8ca2130a148c54907b5026e28a809a80c3005403042539a6e0542117cd3102a108762a286c4808707cc021416182c20c2210ac1d10ac506560e8819483eb198430041cd86ee2402030c01d00c106be335876e81bb11f4933902680ab11f493340298a6e1d52011c0dd043a008c02a8545005207343ba87210f6a06ba0e6c56b08fa26920d7c02916c903760148b78804703740148215004606bc10e81cd03ea08bc30d8b60845f2e3431d83d10899073610e81af0046085406e8055005235fc0e68b7316da18ec1e88b5c839b08640e6854508f2092210ec21900522d5a0d7c023042a0374014821916a22dec0d781f516ea18ec1e88b5e835f08640148b5100aa151406e8d7f16d606bc5ba4023843208540e680dd00aa15140148023045e08745c2422f815a062411781e8843b086410a81cd00aa1514014869f104a094a011c02900aa087434f854500462dbc23c856b0eea1c843da8b62804700a402a8215043207341cd8545104a008c2798b5c84a72d9c1158bfc843b086410a81cd00aa15140148b77104a2d7a10ac0dd00aa00a410c923d24a23f8c0b283cb01a608543428db5043a0a441b98252852308645a98291169d08762298b7516be2df45b584f925b1085610a847101ba00a402a839b043a0a4e1b98545049313ac2b5421d83f2086432b8b5519b606d45a6421581ba48f410c805507361514014845316ea09245bb41f58312316410a86f907a6039c3d2405583ea00a601480550432037417b89bd043a0772014c055052600a210ac189092e081c37c81e906a6039c04a827a8053015410a864100521d7a10ac055042a0a4e1ba8253843a314a10ac0dd24a23f8c1e58215247a0154014821904a50a4623c83c509f20a443b685650a16142425842918e6e1d3c2864253a4a2059433b83750d0a0cec21b8db507621c6c38f87030e7a0a44149847904a60c9c2b5429395b22abc17f924a85232b5c56887d51599094e23c8561078a13e42428f8280ab037410a8d7f00aa03740fc8303184230b411bc63b07a221120d7c75509f21a8202ac21901ba085412982df00aa4b544ec40558a8a0dd491e92511fc619dc1e58685067615dc62987190e361c0c02a844d24a205941ba82ff062208dc59840558f7a01541ba8bdf179e24142c983250652193c32481af07d6403c14882931e02165c78a42df80520cec17a8ab0842b085434283b307360b7c1ba83b30a8a03741dbc82508990ece10a80290d0a113c08d439387964942181c21917b5092e5848af704562b5210ac24b04290b7e6128d1b18810b6e6d18bf88497037491e8dd8842b092c06e821505ea0cec59a4215842a0b5e17a82cf86762cea125c029257a2c2c43e842c849313b4011422b9056161210acda3089907d60148abe83170e6c115821481ff11f407f40fb81f615aa070c6c90fe503760fa80dd049203845bc821d2571038616780e106ee0e6c2a28577129e06946b68c2481c3062c125839b01c2253c61742cf8626092e5fc87610d31092610c8a87152618ac32041f580522afc52f8af1155a1b2c0ddc76d023506de7d887bd0b86450a070c3770f6a0ecc38c40dd81ba03840c581b716f22e043b0917c836f0374070839b036e253c61041b781c2062c8be86cb0e361db43da8cc28317086407d864117b50386070816b8a8a18ac414856a828b1b2c26240fb86ee13aa06ec02904322b5407d80dc8237190457840fb95ee45f4365871b0f6a2b8a06ec02914bd015e0d081f5213900a602b844b01ba00a407d81890496497c02584c081f7015c0f58561091605140b5811b0052046407280dd01f6092c02284c081f7015c30580fb1c6621ba0b5c68501b905168a080dd8052037402b916b02b103fe223856a81bb00a42b080dd247a1a3206ec0dd00ae03fc0a240dd80ae07ac2b0848b12ee037442283b501c1037607d8a7701ba2a5a0a2c9c724d22d9207fc0ff076a215207fc2190b360e8c32887fb0de1038610c8a868117) (q (ReplayFast.packedGroup 6 0xd41858055014e112a02ac00300aa2f12053d12f0aae0e3405486d1200e1e040758489002e033405387df00ee0cec2da40c780062cda01ac035158a0bcc01a89888183000c5824035806a0dfc2a583b680c3000c4f34035806a2f2402ac2f313d200d601a868b0077000c5e240358d1600ce00182f313cd00b60018c368057000c624402386a2068a00cc297070e177c01582be80070864030800302ba008c01680190a7e000c391856b0eda1b2c001846a805b000c4de4023800600d4543400380c2008c001802d006611440ca8a3c8067000c08d402d832a072a011c023000700cc00180190a7e0e740ce400380660df400c853f000600b401d80dd037500ee01a802d186227b402a803a8067000c0cb8033038611dc9634033806a2a9a011c035032a00ca001c061004604c40608003018213d406340c180320ed40d7804308a22fe2021c3b5138d000e0018158804701840cb802318a21b2c38d876d0cf20732011c02d004600642b6888c8047065c01681fd0046258c0608886804704c4276853f032e0df4096802303ba010c0b080ff0a6a12fc0b281fb021a499a0fed2d50375041e3de8fb10cb60ea45939143249221c411481068263018409841eb9e120cec07d41cd805a1ed44e541c3806a25da098c1310385072e01a89f48387065c01a802d03862154060c0350ada030401941c3832e00643b8876d0d9600b40dd857d185d06be1da8844832f073401ac02d042a00d2086c02d05d500d60d78129032e056401a810d147a0ba4471410d839600d60d781c303d600d41ce812d00461e54086812d00461e5400c86f10ca20ce45654035803204b4011879502520ed401a41eb805a070c09680230f2a2c2a0e1c1af19b207bc00c802d077211dc081867906960e84108876b038610d45fd41c38e7e14fc38984d10dc506be030895f0e5e00640dd83b5089904c61b98850825b00b410a812d003204c45124019804600642b6412d80c206bc0e1853f02621dbc1ce81eb08ee04b453f41eb826226d20d7c13103d606bc51241eb83860184098853f03d615ac3b585610916196c6a88bbb0c062ec20e1c1c302630184016812503fa158424581eb0fe903fe0168c3a81bb03746174033805a00cc0cb89f91482258c09880fe83fb00b401982f3037507760168b0a839b00b455441cb805a294a0e1c02d179506ee01689ea82e70e342598fd0806b342c571402d8432018401689bd0b0e00b44de817317d615b429f8035150e03745ed4035805a26f401a92d515aa1e540ae417380c200b40cb81590a7e2f6c4de847d0ad61db43658dd1150e183496a8ad4806b1dbc016c195005a06ec1e08034805b00b40b9895f0cf20d8c11b41bb80c200b4431802d12bd05ce0b9802d8032008c2b6853f0d0a00b40dd81c301ba07ac2b58237072e2fe20e1c0230ada14fc4e38397033906ee4f48569181506760f5812c805b0064016883b12ed05ce01689f4806b018401a856d0046257c96a8172806b06ec29f80351312067406e8af0833b00b452f40358a7e34a40f5856a805b01840ca802d006a070c0ce802d006a046a0e1c02d006a15b40ca853f04a615ac3ba872103b906be8038022805b072c0168877004615140d7837310ca15dc1a28158805b072c185802d02b2065429f81cd131228141798ac5214a05840e141cd83d609220ddc68503762c220e5c19702b214fc0f586850ad61dac7d881cb04562bdc6d289de83970c2c12581bba5aa27a201ac3af0aba0c2c33180230f2a00d20d7c95f033b0bdc50b4197800600b40114173804628120b4c173153504c629f85431499036680d8a9301b22de208dc95f02622762086c47d15e103ee1be830b046a458465b8feb2585033610b821a817f43241f8808f80ee050a019c0190716065400c8a530066368c00c81951461018600c8197032a28ac00c8195045e0a4c019c019032a281401980bf004214444bf853d078200640cb8195045e018414f82b5039615aa030c1170042144428e806112fe33841e083ab03e20e4492882a9011e033205fc019032a00cc00180bf144a026c08640bf806606bc07d4033803206545028019032e065405f8a2b006600640ca87cd0d961c6c3da8a30818f0ed4518403386e6045c1d581f30032000c0ca881d0c2227d401985750a8208bc08d856b0ed61db439f86cb1f6a07ec0b48a3d1492203c528843508ca44b431a82868067006440e861106e600cc40e83ab022e0a5c17085d303e60064001838f0236088480885110ce502fe3b78019032a150411789f5032a28942b58399046d00ce0ca80c7006611c45208879147d00ce00181950a8215ac954876b0eda2904526881914aa1cfc3658fb5086a17b40fe81fb0cde44b423280bf006605a42fa85f70c6a0f8a063c9f9018e4aa207dc76f0032000c0ca8a49003206540ce8a3d01f6006400181950e6a03c44bf81650a2206ec08084d6837706ec2c58a47074e28820ddca27074e29520cec019000606547f1921901a629240ca81bb045e16842a0819d0cbd06ee50f82ed142106760ca84ed14420bb450940cd819a436c1d28fdb0c12067207dc19514a60654086819501f6287a0d7c01924fe06540868a2482370a5c15540fb800606545138a0d0bce22043b140c788e227c202bc7491589006602b80c70a8a03ec00c41138626) (ReplayFast.packedGroup 6 0x1a245f58bed01c3254c070417580062fa43448bed0d162fac29981cd12fe072c5ab8d7f17a205d45f141cd80062fa407789bc8397000c5f4868b17c206ee299868917da25fc0e5855317c606ec3de87d717a1072e0018be90ae62f6c40183cd08da120c21a87b717aa1cec64b41c38bba2f820d7c551073606a46ff904706821b5a0aacd2d1c0a13346f2411780d6344a089ce871d963b4c1778ed68213032409d919c820f0a5c8ed8fd081df14cc3bb815c81bf0d448ba40dd8a663272002c00300720a946238003007200145528c3d160a022e0018313180d00160018005007243343f28aa5187a000c5f48003180e43341e09141021e042405082ff1856037461b808b08fe121407740dd8a8e07b4249831b0e0e17f2002c00300720a946238003000a00e45528be9235630da002c0030072001461540c580062a92002c0390226001419d80c500061b1a062c3ab022e008418a866b058a050c28d8511053a1bea002c003054a311c001865924f60ddc0f6800515fa2b4c42e8b0715c2152421a86510c620bfc3eb86ab01ba1f043e187c5034a18d431c87031f6a1c3c35a870b0d4a0cec43a84d1065a2ad42fa82cd04b609c43958311052a059406281e908ce02b42378ae8800b12840e8821d000a000c21a821d0cb20ddc0f684a1257215dc8c785670e321c6c06f87130d963ed40aa87d90fa6041c18681eb099230fa089c003154a00e6344868b007103ee3018be0807303ec16b80fb035e044c620803915fe47dc0dfc2ed177d00e601c8c008227044c15181bf23ee0cec28741bf83da06fc5f58bc9051e302a0dfc2ed176218c45d141758c622f6a089c11305ea070a089c5490cb607b41c08fb10f7a450c59388712492134c40a40fb835e044c3458b851882310c5f1833b02ea300417f80fb102106de37a83f1219249f40f4419586ee2b545f5848f10e9044e34581af022606548fb8bcb06760bc459d4195832a47dc0df81b7039506fe8fb8bb105e20cec59841b78a92196c8fb855703da06dc5d187ad05fe1aac3e087c5086a45ec0d2870f0d4a2eec87c84d10c1e04042368466836f155c19d86170d2e1f043e28fb50d4a1d542f782f1165a166459941958a9247dc2ab81ed17b62f445cb8617086a19f43388bd50b322f82089c1af032a044c5854195835e06dc0ca85490cb60ddc0f681bf16122bc457182ff0ca21f5c8bd87c10f862bdc381870b067614bc1968ab704e20c4421a8165129a1c3a0dfc31318160c4c5b282970b4506de0ca81bf15e230b45d891ab036e30820dfc1bf03972f2417881c386762ce20dfc1bf158a0e748d48696837f15241ce865b06ee07b48d488711aca10f48c785770e3210fc2c641b790fe1154111912d0fa61f6438c830d036e07aa0cac19515a906be0d791f714fe0cec3d041af953e297c5438aa9003e21120cec077228d00161cd8377257215dc002871882eb2a7c0ba8c3282e706bc299803302b242a42368689015206740ae89bd037e1964425803502e610dc4ec89c71312277c21a87e105fe07bc31d87bb0e2a0a9c1c141bf833a05744f441af800605744f3419d82ba05863458060806b00cc01a815882bb00cc0ac815d0a6602a40b08035a4de00d4936416181520574345868902e605844394173806635fc0ac416185ee2e341508b8f16ae1b4c8c5415d815204b2098c275041604c425584131f0d04c620f89ce821b05e40dc81e8819b0e343e584b3057d02a601981590f0202a40198159021a057434687e924a23f8c2738179096604c4066415d806605640868795052e1e041c686850ab20eb488883490b1e13946da87a502ba08fa054c533215202a400a80170f621222086c03302b21d2c091803302b21e041c6823f0f4a139c93288371f4e04346da80710066056424490a924c601820aec297071a00cc0ac911120c641fc30c873902e504c60df807709cd04360c28179064503361f6807d019a0af43f640cd9fba1f9a019c339021a05840ce80cd0a6600cc2bd8689035e070c0ae813083870f343058bed1e9e06dc0ddc7af100506be08689bc833b03340198265021a2b540cbc68917da06566d18bd082c31a2c066413185ee2ae2086c0cd0a6600cc19d81950af604340c4820724be13041a891450096424c135410d819a14cc01981950af60cec0ae868b0d12065c0988161021904c60fc813082bb00cc263855707561bac0d1815d09de48a444881e3085e012c3d5419793d60be459d4195819a1a2c299803304ca0e348038fa702ca06540fc8131089a007c1688af6821b043435c4195819a14cc1c68fa702ca401c3458689189611341688c3a82c3113400f887282bb155c2464131908a007c584410d8f823ed43aa89de819b000c5f480cd00c200cc0868795025b0bdc08d410d80062c14001837f0219046e0018b8a819b04b433a868d025a00cc08d82d500c221cc00183730a92033208dc00300661e5408d8b04825b000c62386850055046e0018373021b152c066c825180d00ce066925500662e5c17980cd24aa00cc4de40ff8006311a06ecff50cd903360018033014e332403040a780062fa202ac003199100ce019844a806b0d446814033806a00cc18580a68067000c02a803313662e840668bc70fae0bdc3e08b451f6a401c3aa8bb8819b000c019830b136600d41b78d1880ab))))) (q (q (q (ReplayFast.packedGroup 6 0x702078c17303d603c493f838d040608fc0164175912208ca04ac09502e90a4e149829d052a0a7c7364223844617e45fb42a783822c4c2fd8b38843b110c81d8729043905be22492cf009e4b220b4c0a702de05a2152c5330b9234220d3c387034d091e1c38247034f069c15f42a1815a120c0a6429f853a101473b429d85260a5420d84031cdd0a5620f841d080d0a4e2c88f910842102c7c9429180ba0702070c0e11d690a2e7a88e5503ae3bb213dc513230909d67a682751f36133c77e42758996133477f4195a37e0c842d98194844717e40d48aee83a71b0c11181d303b23b9a111ce4f03aa390a10fc7db0861083635d90f880c70da403141fb906e42a20e0c1c1014e0834549828b185e07ec4bd8c2083f709d40a8821f184a13c41068249152507060e08bb1043e30940fd83730d1230bc2a4876483830584021820d152607ec1118af104ca0702111c28b185e087c16d8c24843f087c1458c2e843f09ec1068a9303f60e741118af112f6087c0538bb1116a2012111c27b092e07ec2a9868b185a3044111427b984207ec1068a930a6609d40a8827b185a0de43448347185e029c5fc8dff11be2bc438c87bd193a06443ee84da84f71a2c0fd420d83f609ec10686cb0e361d345fc420d841a09d40a881fb0fb241140b292c918410836612827502a2058402181fb0d121a2c6178c2d1906029c17b82f316f22ec41c38fd71f862fe20b0c1fb02c22bc48fb8bb1041a2a4c91082ed16f108361458c2f03f6058457891f71762072e30b854d041905861458c2f0a9a09d40a881611842072c1488a9283970a2c61781fb04ea05442a692210d16187c0c98bf882c30a2c61781fb0526309424b8553073a1a2c4a98c2d0e32072c402816115250a4e13a815103f64aec3a3827a8523411438086c885171a240fd42878672029a13ac1fb04f607ec3448339014e0dfc617839d07621c6438d8fb50eaa308413a8a931afe30941438bf884eb30bc19c80a7073a0dfc1d8871b1f6a1d546108bf9067209d405342878f7a07ec34487d7185d09ee3458c2c84eb0e5c0fd868b0d1230b461791a90f6a1f5c38d85dd184905a60b480a682e7000c07f416192f6029a030c39d0969010e021816113d1010e0b9898900c209d438d8fb5050e029c3aa89df04f625dc02189e5043e0414225404380c20a1c0538689008627aa13dc06104ea1c6c7da8287014e1d544ef852f0d961c643de87f313ca09ec4e3428784ea1c6c7da8669050e1f844ec4287938e09d438c87bd02e62624030828712ee1a2413286f713d50a1e13a871b0d961c643de80610672257c82289df0a5e1fcc4f2827b8fae0a1a13ac3791bce271a0b9c06102e61a2c4f4417382e609d44bb417384f6257c145830b015205cc4d2428f892e12740cf428b814e0ce44af827b80c2271c13d82878d1227aa13dc0610d1627a41bc8dfe84eb09d433480612356277c4e387b506261c6c2ee85e084eb0e1405382750d963ed44e887d90cde034c15981650be626948c88ca5136a0bc44cb42758e364ae20bec17d22d60ce401c42718516155c29983cb030a1aec499425b9ee2160a12bc5570b3103ee5b28b8502361a2c3448b8d01f62e3a129c7d707ce1f22125c339000909262498291089908fe0b282d08257394c748812b1d6508de5a385fb176108d65c787ff185d07fe4208af083f313ec53941cd835606b457141c39e7211647584197800a0cf20cac04f07b9022e06080c5011608420bac1e504f504f6209823481c3116479e406f851201ba053c0a701c21a2c5f540e197a2029c0708be30d122fb407dc7d71f56237a070c0a70d12029c0708ad502ea2a1c29990a901f62f84082821f027a112a07dc0a701c22b540ba8a8701f62f4429986690942065446f871b1f6a065c0ddc38d04ca1b447d387fd01d61b6409090f8832f19a440141958376029a0bacbed17a20e8c07d8a2b014e1d3449b81c30e3503ee0708ad502ea26f407d8be3105a0bcc5cb40fb814e05d44de80ef150e07b40ca865917b6374407d86c882eb05d40ca8be082eb065c0ba8a86832f0de405380e115aa2f448fb8b97073e19640f681f9000a2ea49378bed0202153430b8bdb0d2e10d43e0904f0d963ed43878df103fe44b2070c1cd014e03840cb8be28007000c152415180060542112c003044908d600188b28463000c898422f80061c9a115c0031269087600184808433000c283421580062fc2108c0031879082e0018ae8840f000c52741fd800628da0fdc003185507ae0018c0683bb000c60c41cd80062fa40e689bd0d1616545f541cd80062fa4299897f039a2fb434581dd17c6154c5ed88030f5e10d42e741dd80062fa4299897f16ae0dd40ba8cfd14550736001868917d1072e1d485510bba1b5418e821281c3000c5f48553150e1a2c3448beb17da072c5f0852f092e03820e5ca870736072c49b8a2a83972a1c1bb833b0fa22e5c43587f6832b06540ba81cc832b000c25081d117d223544de81dd15aa072c0ac854b00662a1c1cd83770d161a245f5819517da1e6c24786db0c9a191c89683c92491072e001849717d2154c0ee8ad5137a14bc0ae8a870d16072a0eec9bd03d608c40ee8a8683d705640198a87137a07765e88397195a2f6a0e6c1cd15aa45ac00241cd80062fa42978a87000a154c34584970397) (ReplayFast.packedGroup 6 0x10440104241883a008211fc4f7004108ce20680208463102c010422b8812008210ec40500410856201802084230ffc010420b87fa0082103c3fb0041080e210802083fb107c01041f588360082031c36b00c507ae208821c827b472412d4031806204f20bcc17904e103be09480ee83bb14cc3d580410c45071686481308337103c010416186f605840cd41bba0b20a9a0dac4fd004106c60399260810f021c01041afa11e42a203ec0090baa01f42a983f683330be417b8b0e830f0bc45dd415f822a0b920adc15b02be05ca0bed15301a905ce0f480d482e3245421d80cf0285015e02b81ab1065058600e8017024d04c609884330041000e345800282bb14c4004414f87c20082045c54d011502260448020826710c41498020825b06c40104119878a0082080d1b723a100e624b86b2804300ec60e8021008600e417b8b70807300e40808105866e029a01cc03905f22cb2080c101001200e401080ef152204b48d5811317e60ed43da81190e3504060808aeb073a201438c8fb1231600e2080c113183600840808159076a2fca080c30b00420e740048101020a2a4429981ba820b31fc8d58a3482030e740828a9118fe28e201cc04300430024345802115d600240b084350266154c60d85cf0699008609980090072058421a846d0cea47dc4138101004228e2080c39d24de040482741338012305c0a78aeb02ba0544345817d183604cc60a415d829e2bac00480218d1600248fb8bab0cea306c176869716e200843e092210d961f64548414f829e305a01cc039025b306c089c68b001100e60968113001209ec0ae852f2456429401c415d825a044c60b8c1502662bac0a7cda317e504ce2498549001219d48fb8bf3104e04940b087d7086a35a464387c08227002403490ab022504b651c8379025a2bac6ff8bf2825b0e7400485570c1e305440380a7025a305c3768937152104b600491f717560de427882491522053c81f408b873a0de463f808a8233305c60a85dd183500862ab802102ca0de45b88ba724420ec4548871b02e2475c9458c1482272a4460a91ab050d03fe18287ef130903560e9815080ab04a4077805502b902a6910809ba4aa02a201bd0a90011009604d80250012154c13d833b006d0096004809b004a035421884df022614ac0948079025a071400e900b2166046421983f901fe438c137900d05960534855814b2056054407e82dd05b2121c151816920da3b5a089c0ff004a026c0968079038a418c00490a90a661b7c09990e3050a42ac805900d05960cdc0798112825b035404d80ff00f240340968b2f0fb904b6012800900f203fc80691f71c66010a08dc39d1a3504660f990b312ad035601280d5201e0a4a06ad00f0012026c06a855b04f6138206ac0790076026c12a80d481ff009401d809b00f2095489585d5052603542ad84e10a2603fa083c27b001103fe2ad80f18ae6002206ac1c502be13842a9820b03ba07f40d78214804b026c1448025018f00dc062c5530011009603c82890136099c0f2815f038a009404d8497051247342bf82c900ea0f744a14025804a02ea04dcffd00760314218809b04aa069460b8bf305be3072062c1e505121ea413381c922be03068fb800881370fe414982890331022e2b389372242018421e86270bca193c349403b8d120022016c5510aed00ae24886e8801300240da820703d6022c01d802d0086026c060802b2336009410840c1811600ec01680430782026e004837303d606d410380c10352153c2bb402d801207ac1cb88050e323ec4119812d011600ec1d581b5040e00240f58397013608448cd802b0aba1a1407f8c7f1a7e0314120802c8137022c01d81eb072e00240da82070136031c07f8c7f1a7e1a0c062802d030e0e343fe8106818f1a1404dc00903d6022c01d8373061600ac346854d2242184404d80c511060a5c1d5838f0692156c0f981f50232402204dc3970405022e11f82f3008607ac1cb81b5040e002463f80f08013029c02a804302e60de40f58397000606d4103808b042200240158dff11be030438c871b0dda1ef47da80c510ea153434b867b0076184440e8230801301540218173013603142ac866303d606d410383970006031c06081f30d060ebc49b843d231e00b42f980d3092e1674270911b07d2002411840c7836a07ac02a8043040e1a8c063409b80aa010c37680c701361c62063c17311be07aa04dc1eb036a081c29c80c08117029c02a804302e60de4129808b098e0154021817306f207ac0da820711be33f438d80c11f6a026c0e087630235022e0538337018e07ac0da8207035a029c02a804302e60de406286cd04a6198c26383970456237c21e8567231e022c38c871b0b4e1c2436587d902da059c06a864b0ca6190c3cc86910bea070206ac0a703d60e5c115833105e20cbc12c803b05fa0c0442f864302361e6406a868e84a707ac129802a8467369406041b5836a08cc021423f85da046a0dac1eb0672029c17f817306f20a540da83c10182153c11f80c5000a46ac2bb8345005908fe19d80c70c8a0bd408d41b583d600ac11f8211036a0d3a078c0f1018906d60f581a5036a3384060429580760bc414a423f847e00aa14ac33b018d08fe0b98379105a03040f583a307621c6419d886a8467015409481eb072e05740628203995a)) (q (ReplayFast.packedGroup 6 0x127442b40ab8d2a0f6408484b8815302a40558df9040631ba055c24103ea31d2054c18118e10226025814c80f30e64411406b8112391413f8e50806b0a5c3f882e0804701ac00480a90aae14cc01a81790f563e9c07680e7042e008a035c009067a054406e868902fe064403580ab0dda1aec106811b1c5a01e40a58483047e079418f8e5e83cb030409280791d7206560608b1c80d70cf4897806b01ba06441c490d703ca037418f8319032205fc4bd838921ae155c25987df1f5a0654244842f022e01ec87c41e5931a424c37541a38a660d841ac82611f4d01ae035806d0a023fbc3d5406b8aae43e40d1806b06a23fea0efc96704f2178a046c02f04fa02320d8c5710b51046e299897f170a1a24621868b1882046c0e0419b88b635620ccc57f0212005480c41819bea07f470140ab8a6613fa014c0ab005105d60968fe9026d04e62a992c9092e078c2724137826e04e411582331cf104e673882031f2d04de73f8f9f04623e6208fc11f1cf239a412c8e7e823f047c7c482031f1d047e12d80211f3d03ee85480fa8213160421d40f786ee0dd453940cd9c9e08ac72540a39ca20a2472740a1a39219540a640878ae2066c050407380e6021c79582071e71021e124821d1e4901ce79a8f2704223d0a01ed12d10ea47bc2ff4031826e00c200cc009044e079c14b803d0032155c110401980e6034c01e8019044e079c14b80ef02a211b40f2827101ee028c0438e37027238fc35f81d51f6238e4107839521e9021e051808701de00240a8808501ba0a52051c08701de044c00c846d02a2089c0f38297007a01cc06981e504e203dc1c380a3063e0c640238fad1d4a060471d875b0a4e09f40eb9011052a3a741d2817f019903de04081391b821afa043c0ef067901ce01e80ef067a002411381e7052e0e1c8c8853b060e177c368829c807b002411381e7052e03bc19e8387007a0afc18b831f0bbe203414e403d810e002409480ef02a2079c1138297067a00f403980c9070e074c18f8319008e3eb407b822d12f601dc0ca842e80e703240898387052e01cc152811f1aa600ec1d585272022343200cc00901de04a4084817501663fbc00681991d42488c00c81e6833303bc084812902ea3fbc741416382c6066426784d51d7d06663578e9e82eb0424038806b01de04a48af81751c5a05640f3822703320a5c43d827103ca06ac35b4175821203bc094833d03ce089c14b8e23016645b431f4109810e04a493181750aa609ec71981b1165e04220bac17503cd066617c8a0a82eb0be409481590d12089c14b8287075605d409941639d823b1c2668ea2810f021c1298198810f088c135811302a2021c17c8163078e29940da81de833309ac14f90fb02a2021c72641638332058a111c26b067a002414f90fb24c605448978533010e38cc72680dd2152094c15782231c850666004826b067a0c2c29784a121f604a49498199215205620ccd0fb04d60544043829f047e0aac739825305520a8c0cc42ab847e1e3a154ce7b1cb216bc11c86e50f3a190c3138e7c84430eac87a82208033006419e429f825209ac05d41e585f22ada077c00903ca03bc14ec2f9052b07045918a67156e0e5c251426b852a43ec13581e502523f3c741429584d643ec719428984b23922135c00901de0794094878904d50a1e59d8b231b462ada135c00901de04a4135803f1a2202da135c26b03ca09c617c8103156d09ae00480ef1c7604a40f3822704d609c475d825b1d8509c601082031d7909ae14b87e31a220d4413540338066056210cc33b005107960f2833b044d0796004833b075649b40f241e785f221a20f2c12902b21a2419c82f91676029c1da8b2282c70be4599412186f60f62084c0c920fe1f7409040b1816200a206dc4a7133e3fb410c40d189060022050cf2b01423d3204ed0c91252052a034c6210f063862014c00903ca079c04e802921f2058c1388d8480530274014804507ae0ce4034800903ca079c96490c91af2065c0ac402983ce130401481e715ee02b63928628813b02b40f280090512056404e80690d1635e4213842501a243e408483f70a4e0a42068c00903ce0794056828902b235e421284c11fee000434480290672034476a8f531e521bfc2568ab281a31c942678add15a21aac57d402981b60a540f38009005209ec143402981b6122406d8295008a1d9c01480690012079c0a086552046171429184990d0203449478004852b00a406d90c904170a5479c8f4d04163caa0cdc19b049209647a0419b9e5207d479340a183363d0a014c1e50012139c7fb80710d160ce406d81fb22360fcc682857f0912149c050813f00520944172881b20b20eec586414f829e3cda14ac2950456096479242959e6e084479442939e9a133c77440db815a010c03482930102036c0e0429385f2299a144c55309ce1394213827a81b7036c081847302721afc3608fb10d960cfc6734287808a17141eb409590b23e02034c00900d2079c2998fa706a61eac0a080e704f60252034c00903ce1eac01f80a903ca00cc8a28159016e139c213806884e3079c0f2800902c6155c0d183ab21aa43e20b1c55703460d6c87c80a1027e1aec13d8162811b0fe4046426787f2176210cc3f9043102461fc80908043105c010425b8832008212cc4150041094e23d80208493) (ReplayFast.packedGroup 6 0x2860de81b9003e01ec01480a1201e40642bf80030676094412680490286037c01ac03506f502868079019051a15fc00183d5023e16c40504005803e0cec7fb802901b2001434a811f00c6011c16180a1822606ea002c0d90312063c09c800480c706dc0d080c502b61392025c123014204c200fc33b0226007c01482110266031c09e80f301ce018c04b8175026e063402586b3048e125c0024063827a03cc41f90230be60b0c877804b01d2042407a80d9096e12e403183570fc503d62f982c301d2078c3d292010009031e00f824b0052182c09b821101ea07fc00f81f903da0a9c811837703824164629839b0a9e031c390894f092217f45c640f5a4de03d40de811c803f00a41088163004605b40d1925f1afe48f488c811b026e07fc1e6844d0076007c11a41b187263f8a004c1b1001103ee07d80088237046c0044087810e002209cc13900110826964800883bb077400441fd8b8a00220b7c16f001107ee0fd800883eb14ac00441e5841a00220d7c1af0011075612b800883a30a8400440dd81ba00220d1c5c700110676132800882f3248c0044171a59e00220b6d2550011059e86b800882cb1ecc0044163a44200220aac7ab001105168978008824742ac0044101a11e002207fd085001103ce297800881df155400440eb8aae0022073c56f0011036e299800881b300a40f440d781ae3cd40fa8f3881af08541158f4280bf036c1bb80d906ee0e6c62987190a9e463c06980d7017e059c0b68377073607bc7d88cb30426411c02f81d51e6e35741148f7b00023d4c34e87a70f19036e00483772592059406cc1451f4902c60048483042205d48f39119001e074c84881428007000c293409b8bd605c204ac19d029502468808ffd05c901be44f800880af002428f85170a520db429281b10906015c0488d0308960d84333836b0cca198c170879f05cd015e28b80911f4e0824075805700de08b4004851f06da14a429281b1066e120c07384270a0205e411340578012145c0488fa70412011c07581a30a520db4292851f0362120c04d81510c4a0dac330809505821acc67b80570616357c41e8d71000231ec2d68d4880af18f484b851f0cc6049429284e50516015c68b40958cc2198c19b826f0246049415180470c4a0dac1b6851f0a2e149416085270d6633dc84b86d909ca40340ac83f702aa0ccc2de809481230364004851f06da14a429281b1016207442418339067604040f180f3014e0244270815901fe13a4077852101b62002077c6250a52147c28b8525217634041878dee81b7148411287f881230744333866308460d7c0488c7318ee31a41178c5a8123074406d88850c0e38643c586b101de024206dce051b96036c70e40f38012147c1b685290a4a06c4241862501e6108c7fb8e5f04e6079406d88bd1b9503ce28f852509c2056407f84e9050203cc41041018012147c1b685290a4a06c405881d109ca002428f836d0a5214940d8848302b235e42118d5f18be352406d8d7081ff38146f284cb1c4103ce282880081b3002428f836d0a52149428b81b101e610a406c84830c4a0d9c19b915f064212ec85140f381b2039e004830b0a3e0db429485250362357c62f883d1ae2039c1408d6281cf20f42d7802f047a1b9c80f90210f0a267c6a484231ac61dec6a740d9801214a41b685250a3e145c0a881b1090618941b5866101e6039c07f8cf5020202f435982c701b2324a07fcd5f03b2317a073c0090a520db4292851f02a206c424184270852039c83581fc81cf00240a8851f0a2e18941b5836d06c219842928101017a45c402086b3003a055c07382c704c205640b180ff03fe32c2079c0090a520db4292851f0a2e06c4241820f19ea12fc079420f8c4a0dac1b6851f0a2e19842928101017a1acc1638d3b1acd07f60b48cf482c706ac68b412f8966083a037c0092442026c037833c80ff00242a9900b044101be037820f0012154c03f82632442026c1c682650a6612cc24e913509c901be004807f2442026c1318243071a01bc142881f1982172c67b8ffd0421045e913800880ff00241c685331f4e0024299807f2442026c19e8163071a099410490a902a203ac0998131051a1df403b812e80ff0024910809b067a058c1c682650a6607f41468625041203ac08b91bf0efa12dc211807f05a6274c113407f8012488404d82650a6607c403f82e50392410c12441178012058c910809b067a0a341c68533041218940a8826503e2090408b82e5208604bc124c5530a5904be0ac81c9025d045e08b907e84830024910809b071a14cc104815102b60f7c25981590392045c097c00100861d6c09784cf1c85088614784e482c70024110826524420e342998209221a0b941118009244208840b182279af20562111c071228d088600481632442026c2998553042e010414784e30d5a42a210bc009071a489a0b1c0092442026c1c682650a66348c445409582b2072413a874502c6169470c87850f06407c3108461162e02547bc84cf1df10846217812c841f1b4400442078b7e0a4a0fec009244212220f2c8170f9e31da0c8c5d1011f4064038808e830301b40a1417980e201b4273402d86f200b2087cd0f051903d62ad810f0d7603d48324089808a0222006c00d001600fc343412f81021d6c0eb812f1d3903b62d9881281cf))) (q (q (ReplayFast.packedGroup 6 0x36c04581c92402023c6bc8016809f03cc06d80bd009e3a6c22c8ed080df002c212806e814700a40e080a31eae110479540a3800a002c21580290382017404c80af01463d3c7968eb3192a3c7c2ea90e28147002c2208ea903be3fdc78a40298016001402e8099015e001c7a08ead00523c9c7a18c951fee3c6202ec1c1000a00ec005813b014a02bc02e8425000e028c22b80a9024a3f6c23a810105860eec07d40a99ebe111474940a39e76111474640a19ca61104724409786b64a5a045c0970142057401d802702a2002c04580c1174e075404381cb154e2a6c4228d3f014e0bc419b8a668117030453f8bc9179622dc0458ba28143001407f4097800a051203ac005026501be002810700dd001e04b8005001604cc05780751e0e041c037800500023d04430800680eb002c0028133015e01d421580510b6e04040028107097e204a04ec1fd07b9026e0138150812f001479a408f800a041c0a480d301820b94012808f00de35e454f820115fd023e7fe807d09c901ce2d582b105f636b411c403f826a07aa007c00f007e0772004c00b02b200240a840658c4a45846bd8954806b086405d402980ca109402280b9004f0014014800b03a2052c01a813102662cbc03b8027011e01cc19d8339032e06e40fd408f801600140148035029604cc03b810701ca07f2031c0630145015e1ac8056811b04c40548132810f30ec49b8aa880e7001406d803700e501e6076902b19ee0dec0a3407384764402035c1cd0bc1017e0d681ab14b610dc49b8af680a7078407c8154809f05a40a8402f839a30040d48afe804309f400fc02f105e1b840464015800a1222005c00b002a432400280d7001600548648f37000a3d3410e8f40802b002c00a8655000a048a00bc1bf1709002e00a8005029a005c0058132802f03cc8e44015800a01cc043800b800a03c4062809c800b005c00280d1001601141ec803b1fb5002e002800b002a034409b80a10286005c04d815120460b0c089801f00d60a9a00fd1570519005e05b800b000900560688038801702840688190801308fc0a740058042001400f809b02a2034481180a1001201140278155002a002c00b83bb0fd602c200bcabf01ee153c0c98b6480170114005800f0136054406890230b6217cc058401581420084004804f02aa0344002801f01360544811804500d6002c0608015032a299c1cc82ed18fe2c4c0d380a6802b4034146400981420084002801f0016014c068902307b20f5c7f4858105860eec00a8abf01d603045a3801710b61aec24c8008802f030c40d401581a2008481180a11fd20b0c1dd83d7000a007c005809b02a200540b3868706a20dc43778079168d00560e080d100be29ca005c09b02a2034481180a100160f5c7f482c3002a125c25b8155002e0eec5c28abf01ee33f200bc00b002e079435d8180802b034400583d701e6005425f80e301ce02ac6b08d5b04563532010c005016e007e05080d1011d001600280d1201e15fc00f8021016e0f5422e83d902f2011404b40b781a2082a010c0d1000a403c2bf802107aa082a010c0d1201e007c0bc80210422117405f83d8804303cc07580d1027e086c1b28e2d001e0f640ed4005819a001409f881a800b0334165857f014203440a1800503e6048405b40058b1202840a1885b019a0b2c002857f01a2008410883d508ba0f6406780bf879e05ca010c0a10afe034401080be819f031424b80088043034401083d508ba0822002c57f0142034400f8029017e0fb40a1800502f60dec1ec8020819b033405080d1003e02fc1f683390009033600180a101a2033409f80b720460a341618d8107762c4a066c2e50afe028406885d7019a035405f857f019d035617280030afe070405080d102520f545dd81191d763e1c7c48f771f163a5c1599192819f03440b740cd82a203440da823f177605bc5df40cb97962b145df8c4d1775030e1368164814302840a080b781a20082050c0d101420504031814101a20284051ce511e9a08c479c40a1a1de1604065857f2232408c8e49019095e031424b800903e20d5c1b482c1257d026e068801e812f0efc0b940398072025c089852707e6025c2008072807300e4244409780721224099813101423dc2010c0a30042080c12d8f2880433d340108f2a80c7033410182331e6d00e608985f300c6026c05b8039003e0f3c0ba40398be6025c05b811300c600e47b8812c816f030c05b409b816e026c061c86d0226018c105409b822602dc03180e70be6025c8f2809b0012056c061849f018e12dc10840c781b20352061c11309ce018e2f980970c16058c29383f307de406401c800b00f605f40f4833900c502de0898527068601cc0448fe8815302dc25780e3092e031407980a90a5a066422e81fc816f0f5432a83d70afe097c09940a1824612bc0e24065808a01c421280b680970704239804280730314079803880930194061403583a203240a54005803e00a4025900f006a446c002901902c606c40868d7f051a000c12781a302aa047c0c282a702be0bc411b8bc8800b00d400f80c5005240642c48003000a06e40de84dd014216c40798049018e050c37d80cb03ee0022063c245013e033c004404984ba04441228769001100d600f8029201e40642bf8003067609441268049009a050c06f816b0069) (ReplayFast.packedGroup 6 0x1b74015401983ce001200bc005001e015400e8217000a055c10881c902f240dc19b8018801f01ec007821702ae04ba007c005000e01ec06d80f1002a108c00e80550052005c010800f2136006c0aa400f800a001c001805503e2036c0b884dd1062003a010c00500aa42ca00ec00500aa0544003800501b603c400a801d022607042bc802106f2008c6f3844c804700140018113038215e4010802300aa1c6438d87bd1f6a47e419b844d014e1f5c1a381590eae213c0e7838d001100860028bc9033a0bdc5c6401d8076001417b8b8f033a007200fc01f0042001400f837703823744365871b1bce00ec606401f804a044c5538007000a007c1798a7f19d2069401340298006012a013c00505e60de453f83ab05ee00645398297108a1d6430882e304aa12f4082401f803e009c52f8113000a462c3a38aa6804f007c012c0250d960caa012c00506ee19740e0402180762aa200fc113007600146258595161500760a980048037000c1f2400f81b61e5a006c00d001d005e02b8d568013045c0b38047033d001e0018009018a001c01980eb14be000c00480c502b203ac077853d16160ddc571865100c1002600180430012001c07782f9059d002600180430226000c06281591b460ea432d81ef000e040c673910f18aa1b5430986150c8e1b2c7da800906f219fc4228dd10079002600180c5006614f40c58aa6800f031407581c90036005c00385110a36002421184ba802f006c0a880c501d6005c010801d077e010400f4021800603ac00b8021003601f40a880c502b203bc68a8337003e0c7c6c08b3300be33ba010c0e701d6031400d80dd02fe071c004401d800601c419b80b2802f03140758021002e1b6484d80e70011005e00d8151018a14440f08205002e0072010c01b02a2031407580bd0392007e062801d83a6432421380088037000c06281591af2031407581c8802f000c06280eb07c9004e00e805280231844887400b800601aa004c00303f6012c0ac80011dca133c7a04007800e018c00180070432002c02280b500da139c004400b8416001e001800b06760054003850300e2000c7f280390521002e0018035000f000c244808c800b010c001c005000e002c7a18f590006115c79c400b802200ec00d40078076004400180750036000c00b82cb00260044045800b004e04a405780a5004204ec08a801f004a001c74681771e0a0ab403282a305ba072478b80491dc5001e0018457000d0096002800b0042007c08380a5002e045409d80af0596004c008808b004e04a474981771e1e4874032831f012d008600180070336038200fc003000e04ec00f84571e5e00fc74940038026000c00282230129000e00b80130122000c008401b8bd2000c30e40178016006c0578016803f3a3479c803f1e49006e002814b003e01dc0994017802e022c01d8ab71676006c58e401f811600140a584a50299005e00f80170022002c002814d043e25c4874401f80160294002810700260044001826919d641642d980510139004e00280c503ea048c008808b004e007c010814b002605840634021801602bc00f8011000609a40028123006e022c03c815d018a07d4013802120b225c40a48161015a061a010cb1d156e0a6c59c401f8022001401b815d003e00ec3ae401f8016004400f8013015e000c002803702ba182c0528e1f004e03140fa8123209203b40d2829702a2022c17182b7072a021c0568c39005a2bda00fc00503f5005e00f8017000a02040a6814b019200440058027026604c403b8cf70306043c19e401f81020044002814d001604cc0988b2f1ffa16cc0d7401781020044009c005020e052c0a682af001610cc0fe8cf68023001400880131c9e005c02c805b1dce009478d4017800a004c00b80111c9e3d3c0188f290112022c00580270252008478485b7035e07240098ee7000a005c0088e4f1e9e00c479480890b6e06bc013802902a1004e00880050266004c008809b003e075c00b8eeb00623b840e98005029a052c064808b001601dc0938ee90596167c141802f1ffa440476f85bb00d21462017c047004e0014062812303ea03f405e91bf194d007e0028011029a026c00981d3008e052c064808b004e390c00f8077024e00a4062812303ea03f405e831f194d00a6045802e803f004403a40138026004404d8005029a052c1578705003e076400b80a10381004e0088005013600940a6814b055e1c1400f81d91c8e009c04580010b9a032404f82cb0252004c728859f0bb61e1c37e82fb056207247228123237d007e0028011029605340458025055e005c005802702523904766803104ee016c767801f01123b2c2db81af0391005e0028011029a052c7a08e4d0136075c0ec8ee5055e3b4a008c02900160174051842503860174014800b014610943868005002e00dc04580270b3e00447558eaf0b82099c3c1905b00ce072474e401180ba00a400580a3084a1c340028017006e02640138151029202bc083808b0252013c81c895522c246fc07484bf0022060a027c27f156e013c0858072809f2adc4328b34802f002c04c80a3084a00a40e0802702a2001401d805d02920294057808b01b603cc08091bf0afe3f6c037804f002e06cc8718ca71036032a00bc02700ba002c01480a3084a013c037803b014a04047ed80f3237e)) (q (ReplayFast.packedGroup 2 0x17c408180108017000c002815900160a4c7218ee71dde3b841038083010a0a62007c003003e00342738226801b00740078005000601b402a800d01b6222c8058012801f001400181a500aa054400e803b0226003c00b860b0392006c38282d320164514095401b800e08d40ff865b0a9a07bc8a181c109c2) (q (ReplayFast.packedGroup 1 0x3c400a842703a6108c00e803b02260004005849b07d60fa40b884e524ca1274097860b00320cdc03f80092446013402383550b7204ac049823503fe) (ReplayFast.packedGroup 0 0x3e003c0038003000a01540a8800d01b6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31335 : (runProg 6 (evenMask 217) (s31335,get4 s31335 0) p31335).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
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
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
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
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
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
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3958 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z3959 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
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
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [12, 60] 1 0 (by decide))
  have Z5899 := (m.poolC false [17] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [12] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 54] [12] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 57] [12] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  intro h16 h24 h32 h39 h46 h56 h80 h91 h92 h102 h103 h108 h120 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u88 := (R u24 Z1201 24)
  have u28 := (R u92 Z1413 92)
  have u29 := Z1466
  have u93 := Z1467
  have u96 := (R u32 Z1606 32)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u123 := (R u128 (R u124 (R u92 Z3085 92) 124) 128)
  have u122 := (R u128 (R u124 (R u92 Z3091 92) 124) 128)
  have u116 := (R u128 (R u124 (R u92 Z3096 92) 124) 128)
  have u64 := (R u128 Z3264 128)
  have good : Claims4 f s31335 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4062,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z714,(R Z4928 u102 102),Z714,Z714⟩,⟨Z1822,(R (R (R Z5694 u56 56) u91 91) u120 120),Z1822,Z1822⟩,⟨Z2769,Z6616,Z2769,Z2769⟩⟩,⟨⟨Z141,Z4306,Z141,Z141⟩,⟨Z1005,Z5113,Z1005,Z1005⟩,⟨(R Z2056 u56 56),(R Z6018 u122 122),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u128 Z3246 128),(R (R Z6871 u116 116) u122 122),(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩,⟨⟨Z300,(R Z4594 u102 102),Z300,Z300⟩,⟨(R u29 Z1267 29),Z5301,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R Z2263 u60 60),Z6200,(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨Z3555,(R (R Z7398 u16 16) u80 80),Z3555,Z3555⟩⟩,⟨⟨Z492,(R Z4772 u91 91),Z492,Z492⟩,⟨(R u29 Z1508 29),(R (R Z5490 u56 56) u120 120),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2507 113),Z6366,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3774,(R Z7734 u108 108),Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4130,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z776,Z4972,Z776,Z776⟩,⟨Z1838,(R (R (R Z5798 u56 56) u102 102) u120 120),Z1838,Z1838⟩,⟨(R (R Z2837 u103 103) u120 120),(R (R Z6668 u116 116) u123 123),(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨Z178,Z4362,Z178,Z178⟩,⟨Z1091,Z5181,Z1091,Z1091⟩,⟨Z2136,Z6066,Z2136,Z2136⟩,⟨Z3331,(R Z7061 u108 108),Z3331,Z3331⟩⟩,⟨⟨(R Z349 u103 103),Z4670,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R Z1358 u122 122),(R (R Z5348 u56 56) u120 120),(R Z1358 u122 122),(R Z1358 u122 122)⟩,⟨(R u109 Z2321 109),Z6258,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3619,(R (R Z7419 u16 16) u80 80),Z3619,Z3619⟩⟩,⟨⟨Z510,(R Z4804 u102 102),Z510,Z510⟩,⟨(R u29 Z1565 29),(R Z5527 u91 91),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2524 49),Z6416,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3852,(R Z7823 u108 108),Z3852,Z3852⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4188,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z920,(R Z5028 u102 102),Z920,Z920⟩,⟨Z1936,(R (R Z5858 u56 56) u120 120),Z1936,Z1936⟩,⟨(R Z2969 u60 60),(R (R Z6749 u16 16) u80 80),(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨(R u1 Z200 1),Z4416,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1143 u88 88),Z5220,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R (R Z2186 u108 108) u122 122),Z6106,(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨Z3393,(R Z7143 u123 123),Z3393,Z3393⟩⟩,⟨⟨Z392,(R (R Z4715 u56 56) u120 120),Z392,Z392⟩,⟨(R u29 Z1469 29),Z5424,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 (R u39 Z2384 39) 45),(R (R Z6298 u16 16) u80 80),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨Z3682,(R (R (R Z7461 u16 16) u80 80) u108 108),Z3682,Z3682⟩⟩,⟨⟨Z551,Z4837,Z551,Z551⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5575,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2578 49),Z6538,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3882⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4239 u56 56) u120 120),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z960,Z5071,Z960,Z960⟩,⟨(R u39 Z1994 39),Z5974,(R u39 Z1994 39),(R u39 Z1994 39)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z6815 u122 122),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z267,(R Z4475 u91 91),Z267,Z267⟩,⟨(R Z1195 u88 88),(R Z5253 u91 91),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R (R Z2236 u108 108) u123 123),(R Z6148 u116 116),(R (R Z2236 u108 108) u123 123),(R (R Z2236 u108 108) u123 123)⟩,⟨Z3489,(R (R Z7297 u16 16) u80 80),Z3489,Z3489⟩⟩,⟨⟨(R u65 Z452 65),Z4749,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u93 Z1492 93),(R Z5447 u91 91),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2435,(R (R (R Z6326 u16 16) u80 80) u116 116),Z2435,Z2435⟩,⟨Z3735,(R (R (R Z7480 u16 16) u80 80) u122 122),Z3735,Z3735⟩⟩,⟨⟨Z593,Z4887,Z593,Z593⟩,⟨(R u39 Z1770 39),(R (R Z5634 u56 56) u120 120),(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R (R Z2653 u56 56) u60 60),(R Z6576 u108 108),(R (R Z2653 u56 56) u60 60),(R (R Z2653 u56 56) u60 60)⟩,Z3999⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4074 u91 91),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z721 u80 80),Z4942,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1826,(R Z5701 u91 91),Z1826,Z1826⟩,⟨(R (R Z2783 u102 102) u120 120),(R Z6638 u108 108),(R (R Z2783 u102 102) u120 120),(R (R Z2783 u102 102) u120 120)⟩⟩,⟨⟨Z161,Z4315,Z161,Z161⟩,⟨(R u92 Z1023 92),Z5126,(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨(R (R (R Z2079 u102 102) u103 103) u120 120),Z6030,(R (R (R Z2079 u102 102) u103 103) u120 120),(R (R (R Z2079 u102 102) u103 103) u120 120)⟩,⟨(R u128 (R u124 Z3296 124) 128),(R (R Z6932 u16 16) u80 80),(R u128 (R u124 Z3296 124) 128),(R u128 (R u124 Z3296 124) 128)⟩⟩,⟨⟨(R u39 Z318 39),(R (R (R Z4605 u56 56) u102 102) u120 120),(R u39 Z318 39),(R u39 Z318 39)⟩,⟨(R Z1304 u91 91),(R (R Z5308 u56 56) u120 120),(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨(R u45 Z2302 45),(R Z6210 u116 116),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3572,(R (R (R Z7404 u16 16) u80 80) u108 108),Z3572,Z3572⟩⟩,⟨⟨Z498,(R (R Z4780 u56 56) u120 120),Z498,Z498⟩,⟨(R u93 Z1532 93),Z5498,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2511 113),(R Z6378 u116 116),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3797,(R Z7749 u108 108),Z3797,Z3797⟩⟩⟩,⟨⟨⟨Z35,Z4138,Z35,Z35⟩,⟨(R u49 (R u1 Z849 1) 49),Z4978,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1857,(R Z5806 u102 102),Z1857,Z1857⟩,⟨(R u49 Z2901 49),(R Z6680 u122 122),(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨Z183,(R Z4374 u91 91),Z183,Z183⟩,⟨(R u24 Z1099 24),(R (R Z5189 u56 56) u120 120),(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨Z2151,(R Z6076 u108 108),Z2151,Z2151⟩,⟨Z3339,(R (R Z7072 u16 16) u80 80),Z3339,Z3339⟩⟩,⟨⟨Z353,(R (R Z4680 u56 56) u120 120),Z353,Z353⟩,⟨Z1380,Z5375,Z1380,Z1380⟩,⟨(R u109 Z2325 109),(R Z6268 u108 108),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3635,(R (R (R Z7446 u16 16) u80 80) u108 108),Z3635,Z3635⟩⟩,⟨⟨Z518,Z4812,Z518,Z518⟩,⟨(R u29 Z1569 29),(R Z5542 u102 102),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2528 49),(R Z6426 u116 116),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4202,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z927,(R (R Z5043 u56 56) u120 120),Z927,Z927⟩,⟨(R Z1945 u46 46),(R (R Z5865 u56 56) u120 120),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z3012,(R (R Z6783 u16 16) u80 80),Z3012,Z3012⟩⟩,⟨⟨(R u65 Z221 65),Z4442,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1147 u88 88),Z5234,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2193,Z6114,Z2193,Z2193⟩,⟨Z3451,(R (R Z7173 u16 16) u80 80),Z3451,Z3451⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),(R (R Z4720 u56 56) u120 120),(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨(R u29 Z1475 29),Z5429,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2394 45),(R (R Z6312 u16 16) u80 80),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3704,(R (R (R Z7465 u16 16) u80 80) u122 122),Z3704,Z3704⟩⟩,⟨⟨(R Z561 u91 91),(R Z4847 u91 91),(R Z561 u91 91),(R Z561 u91 91)⟩,⟨Z1730,(R (R Z5582 u56 56) u120 120),Z1730,Z1730⟩,⟨(R u49 Z2588 49),(R Z6546 u116 116),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3886⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4251,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z985,Z5088,Z985,Z985⟩,⟨(R u39 Z2001 39),Z5992,(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨Z3158,Z6843,Z3158,Z3158⟩⟩,⟨⟨Z276,(R Z4494 u91 91),Z276,Z276⟩,⟨(R Z1199 u88 88),Z5272,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R (R Z2240 u108 108) u123 123),Z6156,(R (R Z2240 u108 108) u123 123),(R (R Z2240 u108 108) u123 123)⟩,⟨Z3496,(R (R (R Z7301 u16 16) u80 80) u116 116),Z3496,Z3496⟩⟩,⟨⟨Z465,Z4753,Z465,Z465⟩,⟨(R u93 Z1496 93),(R Z5453 u91 91),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R Z6333 u16 16) u80 80),(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R (R Z2458 u16 16) u46 46) u64 64)⟩,⟨Z3756,(R Z7494 u108 108),Z3756,Z3756⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R (R Z4899 u56 56) u120 120),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨Z1799,(R (R Z5643 u56 56) u120 120),Z1799,Z1799⟩,⟨(R u113 Z2708 113),Z6584,(R u113 Z2708 113),(R u113 Z2708 113)⟩,(R Z4016 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4106 u56 56) u120 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z746 u16 16),(R Z4957 u102 102),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1830,(R (R (R Z5757 u56 56) u102 102) u120 120),Z1830,Z1830⟩,⟨Z2787,(R (R Z6646 u108 108) u123 123),Z2787,Z2787⟩⟩,⟨⟨Z166,Z4332,Z166,Z166⟩,⟨(R u29 Z1050 29),(R (R Z5153 u56 56) u120 120),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z2083,(R (R Z6042 u16 16) u80 80),Z2083,Z2083⟩,⟨Z3318,(R (R Z6941 u16 16) u80 80),Z3318,Z3318⟩⟩,⟨⟨Z329,(R Z4620 u102 102),Z329,Z329⟩,⟨(R Z1328 u28 28),Z5321,(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨(R u109 Z2313 109),(R Z6224 u122 122),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3594,(R (R (R Z7408 u16 16) u80 80) u122 122),Z3594,Z3594⟩⟩,⟨⟨Z502,Z4789,Z502,Z502⟩,⟨(R u93 Z1536 93),Z5508,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2515 113),Z6388,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3813,(R Z7769 u108 108),Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4162,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z4998 u56 56) u91 91) u120 120),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1869 u108 108) u116 116),(R Z5816 u102 102),(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨(R (R Z2942 u122 122) u123 123),Z6713,(R (R Z2942 u122 122) u123 123),(R (R Z2942 u122 122) u123 123)⟩⟩,⟨⟨Z187,(R Z4386 u102 102),Z187,Z187⟩,⟨(R u24 Z1108 24),(R Z5199 u102 102),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R Z2158 u46 46),Z6084,(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨Z3357,(R (R (R Z7076 u16 16) u80 80) u116 116),Z3357,Z3357⟩⟩,⟨⟨(R u24 Z363 24),Z4691,(R u24 Z363 24),(R u24 Z363 24)⟩,⟨(R Z1384 u28 28),(R (R (R Z5386 u56 56) u102 102) u120 120),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u109 Z2358 109),Z6278,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3647,(R (R (R Z7450 u16 16) u80 80) u122 122),Z3647,Z3647⟩⟩,⟨⟨Z525,Z4820,Z525,Z525⟩,⟨(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64),(R (R (R Z5555 u56 56) u102 102) u120 120),(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64),(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64)⟩,⟨(R u49 Z2532 49),Z6434,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4207 u91 91),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z933,(R (R Z5052 u56 56) u120 120),Z933,Z933⟩,⟨(R u39 Z1978 39),Z5899,(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨Z3018,(R (R (R Z6787 u16 16) u80 80) u116 116),Z3018,Z3018⟩⟩,⟨⟨Z244,Z4448,Z244,Z244⟩,⟨(R u24 Z1155 24),Z5240,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z2204,Z6130,Z2204,Z2204⟩,⟨Z3456,(R (R Z7193 u16 16) u80 80),Z3456,Z3456⟩⟩,⟨⟨(R u1 Z408 1),Z4734,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1484 93),(R Z5434 u102 102),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2398 45),(R (R Z6317 u16 16) u80 80),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3710,(R (R (R Z7470 u16 16) u80 80) u108 108),Z3710,Z3710⟩⟩,⟨⟨Z565,Z4862,Z565,Z565⟩,⟨Z1737,(R (R (R Z5594 u56 56) u91 91) u120 120),Z1737,Z1737⟩,⟨(R u113 Z2613 113),Z6554,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3976⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4258,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u24 Z990 24),Z5096,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R u39 Z2032 39),(R Z6002 u108 108),(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u128 Z3198 128),Z6851,(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩,⟨⟨Z287,(R Z4506 u91 91),Z287,Z287⟩,⟨(R u32 (R u24 Z1206 24) 32),(R (R (R Z5281 u56 56) u102 102) u120 120),(R u32 (R u24 Z1206 24) 32),(R u32 (R u24 Z1206 24) 32)⟩,⟨Z2246,(R (R Z6173 u16 16) u80 80),Z2246,Z2246⟩,⟨Z3505,(R (R (R Z7305 u16 16) u80 80) u123 123),Z3505,Z3505⟩⟩,⟨⟨Z472,Z4758,Z472,Z472⟩,⟨Z1500,(R (R Z5469 u56 56) u120 120),Z1500,Z1500⟩,⟨(R u128 Z2475 128),(R (R (R Z6340 u16 16) u80 80) u122 122),(R u128 Z2475 128),(R u128 Z2475 128)⟩,⟨Z3762,(R (R Z7546 u108 108) u116 116),Z3762,Z3762⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4912 u102 102),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R Z1813 u103 103),(R Z5667 u91 91),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2731,(R Z6594 u123 123),Z2731,Z2731⟩,Z4027⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4117,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z771 u80 80),Z4965,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1834,Z5782,Z1834,Z1834⟩,⟨Z2828,(R Z6658 u116 116),Z2828,Z2828⟩⟩,⟨⟨Z174,Z4346,Z174,Z174⟩,⟨(R u93 Z1076 93),Z5172,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u109 Z2116 109),Z6050,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z3324,(R Z7009 u108 108),Z3324,Z3324⟩⟩,⟨⟨Z340,(R (R Z4659 u56 56) u120 120),Z340,Z340⟩,⟨(R u92 Z1336 92),Z5333,(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨(R u109 Z2317 109),Z6238,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3614,(R (R Z7415 u16 16) u80 80),Z3614,Z3614⟩⟩,⟨⟨Z506,Z4798,Z506,Z506⟩,⟨(R u32 (R u29 Z1555 29) 32),Z5519,(R u32 (R u29 Z1555 29) 32),(R u32 (R u29 Z1555 29) 32)⟩,⟨(R u113 Z2519 113),(R Z6396 u123 123),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3842,(R Z7782 u116 116),Z3842,Z3842⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4174 u56 56) u120 120),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z905,(R (R Z5017 u56 56) u120 120),Z905,Z905⟩,⟨(R u45 (R u39 Z1886 39) 45),(R (R Z5848 u56 56) u120 120),(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨Z2964,Z6732,Z2964,Z2964⟩⟩,⟨⟨Z191,(R (R Z4406 u56 56) u120 120),Z191,Z191⟩,⟨Z1138,Z5209,Z1138,Z1138⟩,⟨Z2180,(R Z6092 u122 122),Z2180,Z2180⟩,⟨Z3378,(R Z7100 u108 108),Z3378,Z3378⟩⟩,⟨⟨(R Z375 u16 16),(R (R Z4695 u56 56) u120 120),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u124 (R u92 Z1455 92) 124),(R (R Z5413 u56 56) u120 120),(R u124 (R u92 Z1455 92) 124),(R u124 (R u92 Z1455 92) 124)⟩,⟨(R u109 Z2365 109),(R Z6286 u123 123),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3674,(R (R (R Z7455 u16 16) u80 80) u116 116),Z3674,Z3674⟩⟩,⟨⟨Z542,(R Z4829 u102 102),Z542,Z542⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5567,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2574 u116 116) u122 122),(R Z6442 u123 123),(R (R Z2574 u116 116) u122 122),(R (R Z2574 u116 116) u122 122)⟩,Z3878⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4230,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z944,Z5059,Z944,Z944⟩,⟨(R u39 Z1984 39),Z5962,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z6799 u108 108),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z261,(R (R Z4455 u56 56) u120 120),Z261,Z261⟩,⟨Z1186,(R Z5248 u91 91),Z1186,Z1186⟩,⟨Z2211,Z6138,Z2211,Z2211⟩,⟨Z3464,(R (R Z7197 u16 16) u80 80),Z3464,Z3464⟩⟩,⟨⟨(R u65 Z440 65),(R Z4739 u91 91),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1488 93),Z5441,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2420 109),(R (R (R Z6321 u16 16) u80 80) u108 108),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3725,(R (R (R Z7475 u16 16) u80 80) u116 116),Z3725,Z3725⟩⟩,⟨⟨Z580,(R (R (R Z4872 u56 56) u102 102) u120 120),Z580,Z580⟩,⟨(R Z1761 u102 102),(R Z5619 u102 102),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R (R Z2649 u56 56) u60 60),(R Z6564 u123 123),(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩,Z3991⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4290,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u24 Z996 24),(R Z5103 u91 91),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z2041,Z6010,Z2041,Z2041⟩,⟨(R Z3234 u64 64),(R Z6864 u108 108),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R Z296 u102 102),(R (R Z4575 u56 56) u120 120),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u32 (R u24 Z1218 24) 32),Z5296,(R u32 (R u24 Z1218 24) 32),(R u32 (R u24 Z1218 24) 32)⟩,⟨Z2253,Z6182,Z2253,Z2253⟩,⟨Z3545,Z7322,Z3545,Z3545⟩⟩,⟨⟨Z486,Z4767,Z486,Z486⟩,⟨(R u32 (R u29 Z1504 29) 32),(R (R (R Z5477 u56 56) u102 102) u120 120),(R u32 (R u29 Z1504 29) 32),(R u32 (R u29 Z1504 29) 32)⟩,⟨(R u49 Z2493 49),(R (R (R Z6344 u16 16) u80 80) u123 123),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3767,(R Z7595 u123 123),Z3767,Z3767⟩⟩,⟨⟨Z671,Z4920,Z671,Z671⟩,⟨Z1818,(R (R (R (R Z5676 u56 56) u91 91) u102 102) u120 120),Z1818,Z1818⟩,⟨Z2752,(R Z6606 u116 116),Z2752,Z2752⟩,Z4042⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4065,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z718 u80 80),Z4930,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1823,(R Z5696 u91 91),Z1823,Z1823⟩,⟨Z2778,(R (R Z6630 u108 108) u116 116),Z2778,Z2778⟩⟩,⟨⟨Z152,Z4310,Z152,Z152⟩,⟨(R u24 Z1008 24),Z5114,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z2074,(R Z6020 u122 122),Z2074,Z2074⟩,⟨(R Z3263 u123 123),(R (R Z6886 u16 16) u80 80),(R Z3263 u123 123),(R Z3263 u123 123)⟩⟩,⟨⟨(R u39 Z309 39),(R Z4595 u102 102),(R u39 Z309 39),(R u39 Z309 39)⟩,⟨Z1278,Z5302,Z1278,Z1278⟩,⟨(R Z2266 u60 60),Z6202,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3564,(R (R Z7401 u16 16) u80 80),Z3564,Z3564⟩⟩,⟨⟨Z495,Z4774,Z495,Z495⟩,⟨(R u29 Z1509 29),Z5493,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2508 113),Z6368,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3793,(R Z7741 u108 108),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4132,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z830,Z4973,Z830,Z830⟩,⟨Z1845,(R Z5801 u102 102),Z1845,Z1845⟩,⟨(R (R Z2838 u103 103) u120 120),Z6674,(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨Z179,Z4366,Z179,Z179⟩,⟨Z1095,Z5182,Z1095,Z1095⟩,⟨Z2145,Z6068,Z2145,Z2145⟩,⟨Z3333,(R Z7066 u123 123),Z3333,Z3333⟩⟩,⟨⟨(R Z350 u103 103),Z4672,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1374,(R (R (R Z5359 u56 56) u91 91) u120 120),Z1374,Z1374⟩,⟨(R u109 Z2322 109),Z6260,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3620,(R (R (R Z7421 u16 16) u80 80) u123 123),Z3620,Z3620⟩⟩,⟨⟨Z511,Z4806,Z511,Z511⟩,⟨(R u29 Z1566 29),(R (R (R Z5528 u56 56) u91 91) u120 120),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2525 49),Z6418,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4191,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z921,Z5036,Z921,Z921⟩,⟨Z1937,(R (R Z5859 u56 56) u120 120),Z1937,Z1937⟩,⟨(R Z2970 u60 60),(R (R Z6764 u16 16) u80 80),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u1 Z201 1),(R Z4424 u91 91),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1144 u88 88),Z5221,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R Z2187 u122 122),Z6108,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z3417,(R (R Z7152 u108 108) u116 116),Z3417,Z3417⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R (R Z4716 u56 56) u120 120),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R u29 Z1471 29),Z5425,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2385 45),(R (R Z6300 u16 16) u80 80),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3684,(R (R (R Z7462 u16 16) u80 80) u116 116),Z3684,Z3684⟩⟩,⟨⟨Z556,(R (R Z4840 u91 91) u102 102),Z556,Z556⟩,⟨Z1712,Z5576,Z1712,Z1712⟩,⟨(R u49 Z2579 49),Z6540,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3883⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4240 u56 56) u120 120),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z968,Z5072,Z968,Z968⟩,⟨(R u39 Z1996 39),Z5976,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6840,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z268,(R Z4488 u91 91),Z268,Z268⟩,⟨(R Z1196 u88 88),(R (R (R Z5254 u56 56) u91 91) u120 120),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R Z2237 u108 108),Z6150,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3491,(R (R Z7298 u16 16) u80 80),Z3491,Z3491⟩⟩,⟨⟨Z455,Z4750,Z455,Z455⟩,⟨(R u93 Z1493 93),(R Z5448 u91 91),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2440,(R (R (R Z6328 u16 16) u80 80) u116 116),Z2440,Z2440⟩,⟨Z3738,(R (R (R Z7481 u16 16) u80 80) u123 123),Z3738,Z3738⟩⟩,⟨⟨(R u92 Z594 92),Z4888,(R u92 Z594 92),(R u92 Z594 92)⟩,⟨(R u39 Z1782 39),(R (R Z5639 u56 56) u120 120),(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨(R (R Z2654 u56 56) u60 60),(R Z6578 u116 116),(R (R Z2654 u56 56) u60 60),(R (R Z2654 u56 56) u60 60)⟩,Z4000⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4086 u102 102),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z722,(R (R Z4948 u56 56) u120 120),Z722,Z722⟩,⟨Z1827,(R (R (R Z5703 u56 56) u91 91) u120 120),Z1827,Z1827⟩,⟨(R (R Z2784 u102 102) u120 120),(R Z6640 u108 108),(R (R Z2784 u102 102) u120 120),(R (R Z2784 u102 102) u120 120)⟩⟩,⟨⟨Z162,Z4316,Z162,Z162⟩,⟨(R u92 Z1029 92),(R Z5131 u91 91),(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨(R (R (R Z2080 u102 102) u103 103) u120 120),Z6032,(R (R (R Z2080 u102 102) u103 103) u120 120),(R (R (R Z2080 u102 102) u103 103) u120 120)⟩,⟨(R u128 (R u124 Z3302 124) 128),(R (R Z6936 u16 16) u80 80),(R u128 (R u124 Z3302 124) 128),(R u128 (R u124 Z3302 124) 128)⟩⟩,⟨⟨(R u39 Z320 39),(R (R (R Z4606 u56 56) u102 102) u120 120),(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1307,(R (R Z5309 u56 56) u120 120),Z1307,Z1307⟩,⟨(R u45 Z2303 45),(R Z6212 u116 116),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3575,(R (R (R Z7405 u16 16) u80 80) u116 116),Z3575,Z3575⟩⟩,⟨⟨Z499,Z4783,Z499,Z499⟩,⟨(R u93 Z1533 93),(R (R Z5499 u56 56) u120 120),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2512 113),Z6382,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3799,(R Z7750 u108 108),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4144 u91 91),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z4987 u56 56) u120 120),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R Z1865 u108 108) u116 116),(R (R (R Z5807 u56 56) u102 102) u120 120),(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,⟨(R u49 Z2902 49),(R Z6692 u122 122),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z184,Z4382,Z184,Z184⟩,⟨Z1105,Z5192,Z1105,Z1105⟩,⟨Z2152,(R Z6078 u116 116),Z2152,Z2152⟩,⟨Z3351,(R (R Z7073 u16 16) u80 80),Z3351,Z3351⟩⟩,⟨⟨Z354,Z4686,Z354,Z354⟩,⟨(R Z1381 u28 28),Z5376,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u109 Z2326 109),(R Z6270 u116 116),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3639,(R (R (R Z7447 u16 16) u80 80) u116 116),Z3639,Z3639⟩⟩,⟨⟨Z519,Z4816,Z519,Z519⟩,⟨(R u93 Z1593 93),(R (R Z5547 u56 56) u120 120),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2529 49),(R Z6428 u116 116),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4203,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z930,Z5045,Z930,Z930⟩,⟨(R Z1946 u46 46),(R (R Z5871 u56 56) u120 120),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z3015,(R (R Z6784 u16 16) u80 80),Z3015,Z3015⟩⟩,⟨⟨(R u65 Z227 65),Z4444,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1148,(R Z5235 u91 91),Z1148,Z1148⟩,⟨Z2197,Z6116,Z2197,Z2197⟩,⟨Z3452,(R (R Z7188 u16 16) u80 80),Z3452,Z3452⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z4730,(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨(R u29 Z1476 29),Z5430,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2395 45),(R (R Z6313 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3706,(R (R (R Z7466 u16 16) u80 80) u123 123),Z3706,Z3706⟩⟩,⟨⟨(R Z562 u91 91),(R Z4848 u91 91),(R Z562 u91 91),(R Z562 u91 91)⟩,⟨Z1733,(R (R Z5583 u56 56) u120 120),Z1733,Z1733⟩,⟨(R u49 Z2589 49),(R Z6548 u116 116),(R u49 Z2589 49),(R u49 Z2589 49)⟩,(R (R Z3958 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4252,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z986 u91 91),Z5089,(R Z986 u91 91),(R Z986 u91 91)⟩,⟨(R u39 Z2002 39),Z5994,(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨(R Z3180 u64 64),Z6848,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z281,(R (R (R Z4498 u56 56) u91 91) u120 120),Z281,Z281⟩,⟨Z1200,(R (R Z5273 u56 56) u120 120),Z1200,Z1200⟩,⟨(R Z2241 u123 123),(R Z6162 u123 123),(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨Z3498,(R (R Z7302 u16 16) u80 80),Z3498,Z3498⟩⟩,⟨⟨Z469,Z4754,Z469,Z469⟩,⟨(R u93 Z1497 93),(R Z5464 u102 102),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R Z6334 u16 16) u80 80),(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩,⟨Z3758,(R Z7498 u122 122),Z3758,Z3758⟩⟩,⟨⟨Z618,(R (R Z4900 u56 56) u120 120),Z618,Z618⟩,⟨Z1800,(R (R Z5648 u56 56) u120 120),Z1800,Z1800⟩,⟨(R u113 Z2713 113),Z6586,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z4022⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4107 u56 56) u120 120),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z747 u16 16),Z4959,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1831,Z5768,Z1831,Z1831⟩,⟨(R u39 Z2801 39),(R (R Z6648 u108 108) u123 123),(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨Z167,(R Z4335 u102 102),Z167,Z167⟩,⟨(R u29 Z1051 29),(R (R (R Z5161 u56 56) u102 102) u120 120),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R u45 Z2084 45),(R (R Z6044 u16 16) u80 80),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z3319,(R (R Z6942 u16 16) u80 80),Z3319,Z3319⟩⟩,⟨⟨Z331,Z4652,Z331,Z331⟩,⟨(R Z1329 u28 28),(R (R Z5323 u56 56) u120 120),(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨(R u109 Z2314 109),(R Z6226 u123 123),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3595,(R (R (R Z7409 u16 16) u80 80) u123 123),Z3595,Z3595⟩⟩,⟨⟨Z503,(R Z4790 u102 102),Z503,Z503⟩,⟨(R Z1552 u96 96),(R Z5509 u91 91),(R Z1552 u96 96),(R Z1552 u96 96)⟩,⟨(R u113 Z2516 113),(R Z6390 u122 122),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3816,(R Z7770 u116 116),Z3816,Z3816⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4164,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z5000 u91 91),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1870 u108 108) u116 116),(R (R Z5839 u56 56) u120 120),(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,⟨Z2952,(R (R Z6716 u16 16) u80 80),Z2952,Z2952⟩⟩,⟨⟨Z188,(R Z4388 u102 102),Z188,Z188⟩,⟨(R u24 Z1111 24),Z5201,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R Z2159 u46 46),Z6086,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3359,(R (R Z7077 u16 16) u80 80),Z3359,Z3359⟩⟩,⟨⟨(R u24 Z365 24),Z4692,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R Z1385 u28 28),(R (R Z5399 u56 56) u120 120),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u109 Z2359 109),Z6280,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3649,(R (R (R Z7451 u16 16) u80 80) u123 123),Z3649,Z3649⟩⟩,⟨⟨Z528,Z4821,Z528,Z528⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5557 u102 102),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2554 113),Z6436,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3875⟩⟩,⟨⟨⟨Z87,Z4215,Z87,Z87⟩,⟨Z934,(R (R Z5053 u56 56) u120 120),Z934,Z934⟩,⟨(R u39 Z1980 39),Z5935,(R u39 Z1980 39),(R u39 Z1980 39)⟩,⟨Z3019,(R (R Z6788 u16 16) u80 80),Z3019,Z3019⟩⟩,⟨⟨Z247,Z4452,Z247,Z247⟩,⟨(R u24 Z1158 24),Z5242,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z2205,Z6132,Z2205,Z2205⟩,⟨Z3460,(R (R Z7194 u16 16) u80 80),Z3460,Z3460⟩⟩,⟨⟨(R u1 Z415 1),Z4735,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u93 Z1485 93),Z5436,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2409 109),(R (R Z6318 u16 16) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3716,(R (R (R (R Z7471 u16 16) u80 80) u108 108) u122 122),Z3716,Z3716⟩⟩,⟨⟨Z567,(R (R Z4864 u56 56) u120 120),Z567,Z567⟩,⟨Z1753,(R Z5597 u91 91),Z1753,Z1753⟩,⟨(R u113 Z2614 113),Z6556,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3978⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4265 u91 91),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z992,(R (R Z5098 u56 56) u120 120),Z992,Z992⟩,⟨(R u39 Z2034 39),(R Z6004 u108 108),(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨(R Z3209 u122 122),(R Z6856 u108 108),(R Z3209 u122 122),(R Z3209 u122 122)⟩⟩,⟨⟨Z290,(R Z4510 u91 91),Z290,Z290⟩,⟨(R u32 (R u24 Z1209 24) 32),(R Z5283 u102 102),(R u32 (R u24 Z1209 24) 32),(R u32 (R u24 Z1209 24) 32)⟩,⟨Z2247,(R (R Z6174 u16 16) u80 80),Z2247,Z2247⟩,⟨Z3506,Z7311,Z3506,Z3506⟩⟩,⟨⟨Z475,(R Z4759 u102 102),Z475,Z475⟩,⟨(R u32 (R u29 Z1501 29) 32),Z5471,(R u32 (R u29 Z1501 29) 32),(R u32 (R u29 Z1501 29) 32)⟩,⟨(R (R Z2483 u80 80) u108 108),(R (R (R Z6341 u16 16) u80 80) u123 123),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,⟨Z3763,(R (R Z7550 u108 108) u123 123),Z3763,Z3763⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4915,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R Z1814 u103 103),(R (R (R Z5668 u56 56) u91 91) u120 120),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2734,(R Z6596 u123 123),Z2734,Z2734⟩,(R (R Z4034 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4118,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z772 u80 80),Z4966,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1835,(R (R Z5784 u56 56) u120 120),Z1835,Z1835⟩,⟨Z2831,(R Z6660 u116 116),Z2831,Z2831⟩⟩,⟨⟨Z175,(R (R Z4354 u56 56) u120 120),Z175,Z175⟩,⟨(R u93 Z1077 93),(R (R Z5174 u56 56) u120 120),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u109 Z2121 109),Z6052,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z3325,(R (R Z7038 u16 16) u80 80),Z3325,Z3325⟩⟩,⟨⟨Z343,(R (R Z4660 u56 56) u120 120),Z343,Z343⟩,⟨(R u92 Z1344 92),Z5334,(R u92 Z1344 92),(R u92 Z1344 92)⟩,⟨(R u109 Z2318 109),Z6242,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3615,(R (R (R Z7416 u16 16) u80 80) u108 108),Z3615,Z3615⟩⟩,⟨⟨Z507,Z4799,Z507,Z507⟩,⟨(R u32 (R u29 Z1556 29) 32),(R (R Z5523 u91 91) u102 102),(R u32 (R u29 Z1556 29) 32),(R u32 (R u29 Z1556 29) 32)⟩,⟨(R u113 Z2521 113),Z6410,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3843,(R (R Z7785 u116 116) u123 123),Z3843,Z3843⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4175 u56 56) u120 120),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z906,(R Z5023 u102 102),Z906,Z906⟩,⟨(R (R Z1920 u102 102) u103 103),(R (R Z5849 u56 56) u120 120),(R (R Z1920 u102 102) u103 103),(R (R Z1920 u102 102) u103 103)⟩,⟨Z2965,(R (R Z6733 u16 16) u80 80),Z2965,Z2965⟩⟩,⟨⟨Z192,(R (R Z4407 u56 56) u120 120),Z192,Z192⟩,⟨Z1139,(R Z5210 u91 91),Z1139,Z1139⟩,⟨(R (R Z2183 u108 108) u122 122),(R Z6094 u123 123),(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,⟨Z3382,(R Z7130 u108 108),Z3382,Z3382⟩⟩,⟨⟨Z380,(R (R Z4696 u56 56) u120 120),Z380,Z380⟩,⟨(R u124 (R u92 Z1459 92) 124),(R (R Z5414 u56 56) u120 120),(R u124 (R u92 Z1459 92) 124),(R u124 (R u92 Z1459 92) 124)⟩,⟨(R Z2381 u102 102),(R Z6288 u123 123),(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨Z3675,(R (R Z7456 u16 16) u80 80),Z3675,Z3675⟩⟩,⟨⟨Z543,Z4831,Z543,Z543⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5568 u56 56) u120 120),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2575,(R Z6444 u123 123),Z2575,Z2575⟩,Z3879⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4231,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z945,(R Z5061 u91 91),Z945,Z945⟩,⟨(R u39 Z1987 39),Z5964,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z6803 u122 122),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z262,Z4462,Z262,Z262⟩,⟨Z1190,(R (R Z5249 u91 91) u102 102),Z1190,Z1190⟩,⟨Z2212,(R Z6142 u108 108),Z2212,Z2212⟩,⟨Z3465,(R (R (R Z7199 u16 16) u80 80) u122 122),Z3465,Z3465⟩⟩,⟨⟨(R u65 Z441 65),Z4741,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1489 93),Z5442,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2421 109),(R (R (R Z6322 u16 16) u80 80) u108 108),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3726,(R (R (R (R Z7476 u16 16) u80 80) u116 116) u122 122),Z3726,Z3726⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),(R Z4874 u102 102),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨Z1762,(R (R (R Z5621 u56 56) u102 102) u120 120),Z1762,Z1762⟩,⟨(R (R Z2650 u56 56) u60 60),Z6570,(R (R Z2650 u56 56) u60 60),(R (R Z2650 u56 56) u60 60)⟩,Z3992⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4298 u56 56) u120 120),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z999,(R Z5106 u102 102),Z999,Z999⟩,⟨Z2043,Z6012,Z2043,Z2043⟩,⟨(R Z3235 u64 64),(R (R Z6866 u108 108) u122 122),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R Z297 u102 102),(R (R Z4576 u56 56) u120 120),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R (R u24 Z1224 24) u56 56),Z5297,(R (R u24 Z1224 24) u56 56),(R (R u24 Z1224 24) u56 56)⟩,⟨Z2255,Z6194,Z2255,Z2255⟩,⟨Z3546,(R Z7355 u108 108),Z3546,Z3546⟩⟩,⟨⟨Z488,Z4768,Z488,Z488⟩,⟨(R u29 Z1505 29),(R Z5479 u102 102),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2497 49),Z6350,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3769,(R (R Z7612 u108 108) u116 116),Z3769,Z3769⟩⟩,⟨⟨(R (R Z694 u16 16) u46 46),Z4921,(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,⟨Z1819,(R (R Z5679 u91 91) u102 102),Z1819,Z1819⟩,⟨Z2754,(R Z6608 u116 116),Z2754,Z2754⟩,Z4046⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4068,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z719 u80 80),(R (R Z4933 u56 56) u120 120),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1824,(R Z5697 u91 91),Z1824,Z1824⟩,⟨(R (R Z2781 u102 102) u120 120),(R (R Z6632 u108 108) u116 116),(R (R Z2781 u102 102) u120 120),(R (R Z2781 u102 102) u120 120)⟩⟩,⟨⟨Z158,Z4312,Z158,Z158⟩,⟨(R u92 Z1017 92),Z5120,(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨(R (R (R Z2077 u102 102) u103 103) u120 120),(R Z6022 u123 123),(R (R (R Z2077 u102 102) u103 103) u120 120),(R (R (R Z2077 u102 102) u103 103) u120 120)⟩,⟨(R u128 (R u124 Z3291 124) 128),Z6893,(R u128 (R u124 Z3291 124) 128),(R u128 (R u124 Z3291 124) 128)⟩⟩,⟨⟨(R u39 Z310 39),(R Z4596 u102 102),(R u39 Z310 39),(R u39 Z310 39)⟩,⟨(R u93 Z1286 93),(R (R Z5303 u56 56) u120 120),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2267 u60 60),(R Z6206 u108 108),(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨Z3566,(R (R Z7402 u16 16) u80 80),Z3566,Z3566⟩⟩,⟨⟨Z496,(R Z4775 u102 102),Z496,Z496⟩,⟨(R u29 Z1510 29),(R (R Z5495 u56 56) u120 120),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2509 113),(R Z6374 u108 108),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3794,(R Z7742 u116 116),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4134,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4975 u56 56) u120 120),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1848,(R (R (R Z5803 u56 56) u102 102) u120 120),Z1848,Z1848⟩,⟨(R Z2839 u103 103),Z6676,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z180,Z4368,Z180,Z180⟩,⟨(R u24 Z1096 24),(R (R Z5183 u56 56) u120 120),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z2146,Z6070,Z2146,Z2146⟩,⟨Z3335,(R (R Z7068 u16 16) u80 80),Z3335,Z3335⟩⟩,⟨⟨(R Z351 u103 103),(R (R Z4678 u56 56) u120 120),(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1376,(R Z5361 u91 91),Z1376,Z1376⟩,⟨(R u109 Z2323 109),Z6262,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3632,(R (R Z7444 u16 16) u80 80),Z3632,Z3632⟩⟩,⟨⟨Z512,(R (R Z4809 u56 56) u120 120),Z512,Z512⟩,⟨(R u29 Z1567 29),(R Z5530 u91 91),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2526 49),(R Z6422 u108 108),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3855⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4194,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z923,(R (R Z5038 u56 56) u120 120),Z923,Z923⟩,⟨Z1940,Z5862,Z1940,Z1940⟩,⟨(R Z2972 u60 60),(R (R Z6779 u16 16) u80 80),(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨(R u1 Z206 1),Z4431,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1145 u88 88),(R (R Z5231 u56 56) u120 120),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R (R Z2188 u108 108) u122 122),(R (R Z6110 u16 16) u80 80),(R (R Z2188 u108 108) u122 122),(R (R Z2188 u108 108) u122 122)⟩,⟨Z3433,(R Z7154 u108 108),Z3433,Z3433⟩⟩,⟨⟨(R Z401 u80 80),(R (R Z4718 u56 56) u120 120),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R u29 Z1472 29),Z5426,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2386 45),(R (R Z6309 u16 16) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3691,(R (R Z7463 u16 16) u80 80),Z3691,Z3691⟩⟩,⟨⟨(R Z559 u91 91),(R Z4842 u91 91),(R Z559 u91 91),(R Z559 u91 91)⟩,⟨Z1723,(R (R Z5577 u56 56) u120 120),Z1723,Z1723⟩,⟨(R u49 Z2586 49),(R Z6542 u108 108),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3884⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4246,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z972,(R Z5079 u102 102),Z972,Z972⟩,⟨(R u39 Z1998 39),Z5980,(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6841 u108 108),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z270,(R Z4490 u91 91),Z270,Z270⟩,⟨(R Z1197 u88 88),(R Z5256 u91 91),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R (R Z2238 u108 108) u123 123),Z6152,(R (R Z2238 u108 108) u123 123),(R (R Z2238 u108 108) u123 123)⟩,⟨Z3493,(R (R Z7299 u16 16) u80 80),Z3493,Z3493⟩⟩,⟨⟨Z459,Z4751,Z459,Z459⟩,⟨(R u93 Z1494 93),(R (R (R Z5450 u56 56) u91 91) u120 120),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R (R Z2456 u46 46) u64 64),(R (R Z6330 u16 16) u80 80),(R (R Z2456 u46 46) u64 64),(R (R Z2456 u46 46) u64 64)⟩,⟨Z3739,(R (R (R Z7484 u16 16) u80 80) u123 123),Z3739,Z3739⟩⟩,⟨⟨(R u92 Z599 92),(R (R Z4890 u56 56) u120 120),(R u92 Z599 92),(R u92 Z599 92)⟩,⟨(R u39 Z1783 39),Z5641,(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨(R u49 Z2682 49),(R Z6580 u116 116),(R u49 Z2682 49),(R u49 Z2682 49)⟩,(R Z4002 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4094,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z724,Z4952,Z724,Z724⟩,⟨Z1828,(R (R (R Z5704 u56 56) u91 91) u120 120),Z1828,Z1828⟩,⟨(R Z2785 u102 102),(R (R Z6642 u108 108) u122 122),(R Z2785 u102 102),(R Z2785 u102 102)⟩⟩,⟨⟨Z164,Z4318,Z164,Z164⟩,⟨(R (R Z1038 u88 88) u116 116),(R (R (R Z5134 u56 56) u91 91) u120 120),(R (R Z1038 u88 88) u116 116),(R (R Z1038 u88 88) u116 116)⟩,⟨(R (R Z2081 u103 103) u120 120),Z6034,(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨(R u128 (R (R Z3314 u96 96) u120 120) 128),(R (R Z6937 u16 16) u80 80),(R u128 (R (R Z3314 u96 96) u120 120) 128),(R u128 (R (R Z3314 u96 96) u120 120) 128)⟩⟩,⟨⟨Z321,(R (R (R Z4607 u56 56) u102 102) u120 120),Z321,Z321⟩,⟨Z1317,Z5313,Z1317,Z1317⟩,⟨(R u45 Z2306 45),Z6214,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3589,(R (R Z7406 u16 16) u80 80),Z3589,Z3589⟩⟩,⟨⟨Z500,Z4784,Z500,Z500⟩,⟨(R u93 Z1534 93),(R (R Z5504 u56 56) u120 120),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2513 113),Z6384,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3800,(R (R Z7752 u108 108) u123 123),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4152,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4992 u91 91),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1866 u108 108),(R (R (R Z5812 u56 56) u102 102) u120 120),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u49 Z2907 49),(R Z6694 u123 123),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z185,Z4384,Z185,Z185⟩,⟨(R u24 Z1106 24),Z5193,(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨Z2156,(R Z6080 u116 116),Z2156,Z2156⟩,⟨Z3352,(R (R Z7074 u16 16) u80 80),Z3352,Z3352⟩⟩,⟨⟨(R u24 Z356 24),Z4688,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R Z1382 u28 28),(R (R Z5378 u56 56) u120 120),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u109 Z2328 109),(R Z6272 u116 116),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3642,(R (R Z7448 u16 16) u80 80),Z3642,Z3642⟩⟩,⟨⟨Z522,(R Z4817 u102 102),Z522,Z522⟩,⟨(R u93 Z1594 93),(R Z5552 u102 102),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2530 49),Z6430,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4205 u91 91),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z931,Z5046,Z931,Z931⟩,⟨(R Z1948 u46 46),Z5875,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z3016,(R (R Z6785 u16 16) u80 80),Z3016,Z3016⟩⟩,⟨⟨(R u65 Z232 65),Z4445,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u24 Z1149 24),Z5237,(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z2198,Z6118,Z2198,Z2198⟩,⟨Z3454,(R (R Z7189 u16 16) u80 80),Z3454,Z3454⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z4732,(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨(R u29 Z1478 29),(R Z5431 u91 91),(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u45 (R u39 Z2396 39) 45),(R (R Z6314 u16 16) u80 80),(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,⟨Z3707,(R (R (R (R Z7468 u16 16) u80 80) u108 108) u116 116),Z3707,Z3707⟩⟩,⟨⟨(R Z563 u91 91),(R Z4859 u102 102),(R Z563 u91 91),(R Z563 u91 91)⟩,⟨Z1735,Z5586,Z1735,Z1735⟩,⟨(R u49 Z2590 49),Z6550,(R u49 Z2590 49),(R u49 Z2590 49)⟩,(R (R Z3959 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4254,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z988 u91 91),(R Z5090 u91 91),(R Z988 u91 91),(R Z988 u91 91)⟩,⟨Z2030,Z5996,Z2030,Z2030⟩,⟨(R (R Z3181 u46 46) u64 64),(R Z6849 u108 108),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨Z284,(R (R (R Z4499 u56 56) u91 91) u120 120),Z284,Z284⟩,⟨(R u32 (R u24 Z1203 24) 32),(R Z5278 u102 102),(R u32 (R u24 Z1203 24) 32),(R u32 (R u24 Z1203 24) 32)⟩,⟨Z2243,(R Z6164 u123 123),Z2243,Z2243⟩,⟨Z3500,(R (R Z7303 u16 16) u80 80),Z3500,Z3500⟩⟩,⟨⟨Z470,Z4755,Z470,Z470⟩,⟨(R u93 Z1498 93),Z5466,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R (R (R Z2461 u16 16) u46 46) u64 64),(R (R Z6336 u16 16) u80 80),(R (R (R Z2461 u16 16) u46 46) u64 64),(R (R (R Z2461 u16 16) u46 46) u64 64)⟩,⟨Z3759,(R Z7532 u108 108),Z3759,Z3759⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4903,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1811,(R (R Z5649 u56 56) u120 120),Z1811,Z1811⟩,⟨(R u113 Z2719 113),Z6588,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z4023⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4108 u56 56) u120 120),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z748 u16 16),Z4960,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1832,(R (R Z5770 u56 56) u120 120),Z1832,Z1832⟩,⟨(R u39 Z2804 39),(R Z6654 u116 116),(R u39 Z2804 39),(R u39 Z2804 39)⟩⟩,⟨⟨Z172,(R Z4336 u102 102),Z172,Z172⟩,⟨Z1065,(R Z5163 u102 102),Z1065,Z1065⟩,⟨Z2107,Z6046,Z2107,Z2107⟩,⟨Z3320,(R (R (R Z6944 u16 16) u80 80) u123 123),Z3320,Z3320⟩⟩,⟨⟨Z332,Z4656,Z332,Z332⟩,⟨(R Z1330 u28 28),Z5330,(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u109 Z2315 109),(R (R Z6234 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3596,(R (R Z7413 u16 16) u80 80),Z3596,Z3596⟩⟩,⟨⟨Z504,Z4793,Z504,Z504⟩,⟨Z1553,(R Z5512 u102 102),Z1553,Z1553⟩,⟨(R u113 Z2517 113),(R Z6392 u122 122),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3823,(R (R Z7776 u108 108) u116 116),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4168,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z883,Z5014,Z883,Z883⟩,⟨(R u45 (R u39 Z1873 39) 45),Z5842,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨Z2953,Z6723,Z2953,Z2953⟩⟩,⟨⟨Z189,Z4396,Z189,Z189⟩,⟨Z1114,Z5203,Z1114,Z1114⟩,⟨(R Z2161 u46 46),Z6088,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3366,(R (R Z7078 u16 16) u80 80),Z3366,Z3366⟩⟩,⟨⟨(R u24 Z369 24),(R (R Z4693 u56 56) u120 120),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R u92 Z1453 92),(R (R Z5404 u56 56) u120 120),(R u92 Z1453 92),(R u92 Z1453 92)⟩,⟨(R u109 Z2361 109),(R Z6282 u122 122),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3671,(R (R Z7453 u16 16) u80 80),Z3671,Z3671⟩⟩,⟨⟨Z531,(R (R Z4822 u56 56) u120 120),Z531,Z531⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5558 u102 102),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2555 113),(R Z6438 u122 122),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3876⟩⟩,⟨⟨⟨Z88,(R Z4219 u102 102),Z88,Z88⟩,⟨Z936,Z5056,Z936,Z936⟩,⟨(R u39 Z1982 39),Z5939,(R u39 Z1982 39),(R u39 Z1982 39)⟩,⟨(R Z3020 u60 60),(R (R Z6789 u16 16) u80 80),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z255,(R (R Z4453 u56 56) u120 120),Z255,Z255⟩,⟨Z1161,(R (R Z5243 u56 56) u120 120),Z1161,Z1161⟩,⟨Z2209,Z6134,Z2209,Z2209⟩,⟨Z3462,(R (R (R Z7195 u16 16) u80 80) u108 108),Z3462,Z3462⟩⟩,⟨⟨(R u1 Z421 1),Z4737,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u93 Z1486 93),Z5437,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2411 109),(R (R Z6319 u16 16) u80 80),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3719,(R (R (R (R Z7472 u16 16) u80 80) u108 108) u123 123),Z3719,Z3719⟩⟩,⟨⟨Z569,Z4866,Z569,Z569⟩,⟨(R Z1759 u102 102),(R (R Z5613 u56 56) u120 120),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u113 Z2617 113),(R Z6558 u122 122),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3980⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4278 u102 102),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z993,Z5100,Z993,Z993⟩,⟨(R u39 Z2035 39),(R Z6006 u116 116),(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨Z3211,(R Z6857 u116 116),Z3211,Z3211⟩⟩,⟨⟨Z294,(R Z4512 u91 91),Z294,Z294⟩,⟨(R u32 (R u24 Z1212 24) 32),(R Z5284 u102 102),(R u32 (R u24 Z1212 24) 32),(R u32 (R u24 Z1212 24) 32)⟩,⟨Z2249,(R (R Z6176 u16 16) u80 80),Z2249,Z2249⟩,⟨Z3521,(R Z7313 u108 108),Z3521,Z3521⟩⟩,⟨⟨Z478,Z4761,Z478,Z478⟩,⟨(R u32 (R u29 Z1502 29) 32),(R Z5474 u102 102),(R u32 (R u29 Z1502 29) 32),(R u32 (R u29 Z1502 29) 32)⟩,⟨(R u49 Z2490 49),(R (R (R Z6342 u16 16) u80 80) u123 123),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3764,(R (R Z7554 u116 116) u122 122),Z3764,Z3764⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4917 u56 56) u120 120),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1815,(R (R Z5673 u91 91) u102 102),Z1815,Z1815⟩,⟨Z2742,(R Z6602 u108 108),Z2742,Z2742⟩,(R (R Z4035 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4120,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z773 u80 80),(R Z4967 u91 91),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1836,(R (R Z5785 u56 56) u120 120),Z1836,Z1836⟩,⟨(R (R Z2834 u103 103) u120 120),(R (R Z6664 u116 116) u122 122),(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨Z176,(R (R Z4355 u56 56) u120 120),Z176,Z176⟩,⟨(R u93 Z1082 93),Z5177,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u109 Z2122 109),Z6062,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3327,(R (R Z7053 u16 16) u80 80),Z3327,Z3327⟩⟩,⟨⟨Z347,Z4666,Z347,Z347⟩,⟨(R u92 Z1345 92),(R (R Z5336 u56 56) u120 120),(R u92 Z1345 92),(R u92 Z1345 92)⟩,⟨(R u109 Z2319 109),Z6254,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3616,(R (R (R Z7417 u16 16) u80 80) u116 116),Z3616,Z3616⟩⟩,⟨⟨Z508,Z4800,Z508,Z508⟩,⟨(R u32 (R u29 Z1557 29) 32),(R Z5525 u91 91),(R u32 (R u29 Z1557 29) 32),(R u32 (R u29 Z1557 29) 32)⟩,⟨Z2522,Z6412,Z2522,Z2522⟩,⟨Z3847,(R (R Z7797 u108 108) u116 116),Z3847,Z3847⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4176 u56 56) u120 120),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z907,(R (R (R Z5025 u56 56) u102 102) u120 120),Z907,Z907⟩,⟨Z1931,(R (R Z5853 u56 56) u120 120),Z1931,Z1931⟩,⟨(R Z2967 u60 60),Z6740,(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨Z193,(R (R Z4408 u56 56) u120 120),Z193,Z193⟩,⟨Z1140,(R Z5213 u102 102),Z1140,Z1140⟩,⟨(R Z2184 u108 108),(R Z6096 u123 123),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3384,(R Z7131 u116 116),Z3384,Z3384⟩⟩,⟨⟨Z383,Z4702,Z383,Z383⟩,⟨(R (R u92 (R Z1460 u91 91) 92) u96 96),(R Z5419 u91 91),(R (R u92 (R Z1460 u91 91) 92) u96 96),(R (R u92 (R Z1460 u91 91) 92) u96 96)⟩,⟨Z2382,(R (R Z6294 u16 16) u80 80),Z2382,Z2382⟩,⟨Z3677,(R (R Z7457 u16 16) u80 80),Z3677,Z3677⟩⟩,⟨⟨Z545,(R (R Z4834 u56 56) u120 120),Z545,Z545⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5571,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2576 49),Z6534,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3880⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4233,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z957,(R Z5064 u102 102),Z957,Z957⟩,⟨(R u39 Z1989 39),(R (R Z5970 u16 16) u80 80),(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R u45 (R u29 Z3124 29) 45),Z6810,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨Z263,Z4467,Z263,Z263⟩,⟨Z1191,(R Z5251 u91 91),Z1191,Z1191⟩,⟨Z2230,(R Z6144 u108 108),Z2230,Z2230⟩,⟨Z3467,(R (R (R Z7200 u16 16) u80 80) u123 123),Z3467,Z3467⟩⟩,⟨⟨(R u65 Z446 65),Z4744,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1490 93),(R Z5444 u91 91),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2424 109),(R (R (R Z6323 u16 16) u80 80) u108 108),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3729,(R (R (R (R Z7477 u16 16) u80 80) u116 116) u123 123),Z3729,Z3729⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R Z4875 u102 102),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨(R Z1763 u102 102),(R Z5623 u102 102),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R Z2651 u56 56),Z6572,(R Z2651 u56 56),(R Z2651 u56 56)⟩,Z3994⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4299 u56 56) u120 120),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u24 Z1001 24),Z5109,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z2045,Z6014,Z2045,Z2045⟩,⟨Z3237,(R (R Z6867 u108 108) u123 123),Z3237,Z3237⟩⟩,⟨⟨(R Z298 u102 102),Z4586,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1254,Z5298,Z1254,Z1254⟩,⟨Z2257,Z6196,Z2257,Z2257⟩,⟨Z3547,(R Z7364 u116 116),Z3547,Z3547⟩⟩,⟨⟨Z489,Z4769,Z489,Z489⟩,⟨(R u29 Z1506 29),(R Z5480 u102 102),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2505 49),Z6352,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3771,(R Z7614 u108 108),Z3771,Z3771⟩⟩,⟨⟨(R (R Z695 u16 16) u46 46),Z4923,(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,⟨Z1820,(R (R (R Z5689 u56 56) u91 91) u120 120),Z1820,Z1820⟩,⟨(R Z2755 u56 56),Z6610,(R Z2755 u56 56),(R Z2755 u56 56)⟩,Z4050⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4070,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z720 u80 80),Z4935,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1825,(R (R (R Z5698 u56 56) u91 91) u120 120),Z1825,Z1825⟩,⟨(R Z2782 u120 120),(R Z6636 u108 108),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z159,Z4314,Z159,Z159⟩,⟨Z1018,(R (R Z5123 u56 56) u120 120),Z1018,Z1018⟩,⟨(R (R Z2078 u102 102) u103 103),(R Z6024 u123 123),(R (R Z2078 u102 102) u103 103),(R (R Z2078 u102 102) u103 103)⟩,⟨(R u128 Z3293 128),(R (R Z6902 u16 16) u80 80),(R u128 Z3293 128),(R u128 Z3293 128)⟩⟩,⟨⟨(R u39 Z315 39),(R Z4600 u102 102),(R u39 Z315 39),(R u39 Z315 39)⟩,⟨(R u93 Z1287 93),Z5306,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2268 u60 60),(R Z6208 u108 108),(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨Z3570,(R (R Z7403 u16 16) u80 80),Z3570,Z3570⟩⟩,⟨⟨Z497,Z4777,Z497,Z497⟩,⟨(R u93 Z1531 93),Z5497,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2510 113),(R Z6376 u108 108),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3795,(R (R Z7748 u108 108) u116 116),Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4136,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4977,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1851,(R Z5805 u102 102),Z1851,Z1851⟩,⟨(R u49 Z2895 49),(R Z6678 u122 122),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z182,Z4369,Z182,Z182⟩,⟨(R u24 Z1098 24),(R (R Z5188 u56 56) u120 120),(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨Z2150,(R Z6074 u108 108),Z2150,Z2150⟩,⟨Z3337,(R (R Z7069 u16 16) u80 80),Z3337,Z3337⟩⟩,⟨⟨(R Z352 u103 103),(R (R Z4679 u56 56) u120 120),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1377,(R Z5373 u102 102),Z1377,Z1377⟩,⟨(R u109 Z2324 109),(R Z6266 u108 108),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3633,(R (R Z7445 u16 16) u80 80),Z3633,Z3633⟩⟩,⟨⟨Z513,Z4811,Z513,Z513⟩,⟨(R u29 Z1568 29),(R Z5531 u91 91),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2527 49),(R Z6424 u108 108),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3857⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4196,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z926,Z5041,Z926,Z926⟩,⟨Z1943,(R (R Z5864 u56 56) u120 120),Z1943,Z1943⟩,⟨Z3011,(R (R Z6780 u16 16) u80 80),Z3011,Z3011⟩⟩,⟨⟨Z218,(R Z4434 u102 102),Z218,Z218⟩,⟨Z1146,Z5233,Z1146,Z1146⟩,⟨Z2189,(R (R Z6112 u16 16) u80 80),Z2189,Z2189⟩,⟨Z3434,(R (R Z7156 u108 108) u123 123),Z3434,Z3434⟩⟩,⟨⟨(R Z402 u88 88),(R (R Z4719 u56 56) u120 120),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u29 Z1473 29),(R (R Z5427 u56 56) u120 120),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 (R u39 Z2393 39) 45),(R (R Z6310 u16 16) u80 80),(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,⟨Z3697,(R (R Z7464 u16 16) u80 80),Z3697,Z3697⟩⟩,⟨⟨Z560,(R (R (R Z4845 u56 56) u91 91) u120 120),Z560,Z560⟩,⟨Z1729,Z5580,Z1729,Z1729⟩,⟨(R u49 Z2587 49),(R Z6544 u108 108),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3885⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4250,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z983 u91 91),(R (R Z5084 u56 56) u120 120),(R Z983 u91 91),(R Z983 u91 91)⟩,⟨(R u39 Z1999 39),Z5990,(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6842 u116 116),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z275,(R Z4492 u91 91),Z275,Z275⟩,⟨(R Z1198 u88 88),(R Z5257 u91 91),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R (R Z2239 u108 108) u123 123),Z6154,(R (R Z2239 u108 108) u123 123),(R (R Z2239 u108 108) u123 123)⟩,⟨Z3495,(R (R (R Z7300 u16 16) u80 80) u108 108),Z3495,Z3495⟩⟩,⟨⟨Z460,Z4752,Z460,Z460⟩,⟨(R u93 Z1495 93),(R Z5452 u91 91),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R (R Z2457 u16 16) u46 46),(R (R Z6332 u16 16) u80 80),(R (R Z2457 u16 16) u46 46),(R (R Z2457 u16 16) u46 46)⟩,⟨Z3741,(R (R (R (R Z7486 u16 16) u80 80) u122 122) u123 123),Z3741,Z3741⟩⟩,⟨⟨(R u92 Z605 92),(R (R Z4894 u56 56) u120 120),(R u92 Z605 92),(R u92 Z605 92)⟩,⟨Z1789,Z5642,Z1789,Z1789⟩,⟨(R u49 Z2688 49),Z6582,(R u49 Z2688 49),(R u49 Z2688 49)⟩,(R Z4015 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4105 u56 56) u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z745 u16 16),(R Z4954 u91 91),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1829,(R Z5707 u91 91),Z1829,Z1829⟩,⟨(R (R Z2786 u102 102) u120 120),(R (R Z6644 u108 108) u122 122),(R (R Z2786 u102 102) u120 120),(R (R Z2786 u102 102) u120 120)⟩⟩,⟨⟨Z165,Z4330,Z165,Z165⟩,⟨(R u29 Z1044 29),(R Z5137 u91 91),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R (R Z2082 u102 102) u120 120),Z6038,(R (R Z2082 u102 102) u120 120),(R (R Z2082 u102 102) u120 120)⟩,⟨Z3317,(R (R Z6938 u16 16) u80 80),Z3317,Z3317⟩⟩,⟨⟨Z328,(R (R (R Z4608 u56 56) u102 102) u120 120),Z328,Z328⟩,⟨Z1327,(R Z5318 u102 102),Z1327,Z1327⟩,⟨(R (R u45 Z2312 45) u46 46),Z6220,(R (R u45 Z2312 45) u46 46),(R (R u45 Z2312 45) u46 46)⟩,⟨Z3591,(R (R Z7407 u16 16) u80 80),Z3591,Z3591⟩⟩,⟨⟨Z501,Z4785,Z501,Z501⟩,⟨(R u93 Z1535 93),(R (R Z5505 u56 56) u120 120),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2514 113),Z6386,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3811,(R Z7754 u116 116),Z3811,Z3811⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4156 u102 102),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4993 u91 91) u102 102),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1868 u108 108) u116 116),(R (R (R Z5813 u56 56) u102 102) u120 120),(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨(R u113 Z2939 113),(R Z6696 u123 123),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z186,(R Z4385 u102 102),Z186,Z186⟩,⟨(R u24 Z1107 24),Z5198,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R Z2157 u46 46),Z6082,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3353,(R (R (R Z7075 u16 16) u80 80) u108 108),Z3353,Z3353⟩⟩,⟨⟨(R u24 Z359 24),Z4690,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R Z1383 u28 28),Z5380,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u109 Z2356 109),Z6276,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3644,(R (R Z7449 u16 16) u80 80),Z3644,Z3644⟩⟩,⟨⟨Z524,Z4819,Z524,Z524⟩,⟨(R u93 Z1595 93),(R Z5553 u102 102),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2531 49),Z6432,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4206 u91 91),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z932,(R (R Z5047 u56 56) u120 120),Z932,Z932⟩,⟨(R Z1949 u46 46),Z5883,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z3017,(R (R (R Z6786 u16 16) u80 80) u108 108),Z3017,Z3017⟩⟩,⟨⟨(R u65 Z233 65),Z4446,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u24 Z1154 24),(R Z5238 u102 102),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z2199,Z6120,Z2199,Z2199⟩,⟨Z3455,(R (R Z7192 u16 16) u80 80),Z3455,Z3455⟩⟩,⟨⟨Z406,Z4733,Z406,Z406⟩,⟨(R u29 Z1483 29),Z5433,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 (R u39 Z2397 39) 45),(R (R Z6316 u16 16) u80 80),(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,⟨Z3708,(R (R (R Z7469 u16 16) u80 80) u108 108),Z3708,Z3708⟩⟩,⟨⟨(R Z564 u91 91),Z4861,(R Z564 u91 91),(R Z564 u91 91)⟩,⟨Z1736,(R (R Z5589 u91 91) u102 102),Z1736,Z1736⟩,⟨(R u49 Z2591 49),Z6552,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3974⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4256,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z989,(R Z5093 u102 102),Z989,Z989⟩,⟨(R u39 Z2031 39),Z5998,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R (R Z3182 u46 46) u64 64),(R Z6850 u116 116),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨Z285,(R (R (R Z4500 u56 56) u91 91) u120 120),Z285,Z285⟩,⟨(R u24 Z1204 24),(R Z5279 u102 102),(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨Z2244,Z6170,Z2244,Z2244⟩,⟨Z3501,(R (R (R Z7304 u16 16) u80 80) u122 122),Z3501,Z3501⟩⟩,⟨⟨Z471,(R Z4756 u91 91),Z471,Z471⟩,⟨(R u93 Z1499 93),Z5467,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u128 Z2469 128),(R (R (R Z6337 u16 16) u80 80) u122 122),(R u128 Z2469 128),(R u128 Z2469 128)⟩,⟨Z3760,(R Z7537 u123 123),Z3760,Z3760⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4907,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R Z1812 u103 103),Z5652,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2720 113),(R Z6592 u122 122),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z4026⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4114,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z767,(R (R Z4962 u56 56) u120 120),Z767,Z767⟩,⟨Z1833,(R (R Z5775 u56 56) u120 120),Z1833,Z1833⟩,⟨(R u39 Z2807 39),(R Z6656 u116 116),(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨Z173,Z4342,Z173,Z173⟩,⟨(R u93 Z1070 93),(R Z5164 u102 102),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u109 Z2110 109),Z6048,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z3323,(R Z6994 u108 108),Z3323,Z3323⟩⟩,⟨⟨Z334,(R (R Z4658 u56 56) u120 120),Z334,Z334⟩,⟨(R u92 Z1335 92),(R Z5331 u102 102),(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨(R u109 Z2316 109),(R (R Z6236 u16 16) u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3613,(R (R Z7414 u16 16) u80 80),Z3613,Z3613⟩⟩,⟨⟨Z505,(R (R Z4795 u56 56) u120 120),Z505,Z505⟩,⟨(R u32 (R u29 Z1554 29) 32),(R (R Z5517 u56 56) u120 120),(R u32 (R u29 Z1554 29) 32),(R u32 (R u29 Z1554 29) 32)⟩,⟨(R u113 Z2518 113),(R Z6394 u123 123),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3830,(R Z7777 u108 108),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4172,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z894,Z5016,Z894,Z894⟩,⟨(R u45 (R u39 Z1885 39) 45),(R (R Z5843 u56 56) u120 120),(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,⟨Z2963,Z6731,Z2963,Z2963⟩⟩,⟨⟨Z190,(R (R Z4405 u56 56) u120 120),Z190,Z190⟩,⟨Z1128,(R (R Z5204 u56 56) u120 120),Z1128,Z1128⟩,⟨Z2171,(R Z6090 u122 122),Z2171,Z2171⟩,⟨Z3375,(R (R (R Z7080 u16 16) u80 80) u123 123),Z3375,Z3375⟩⟩,⟨⟨(R u24 Z372 24),(R (R Z4694 u56 56) u120 120),(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R u124 (R u92 Z1454 92) 124),(R (R Z5408 u56 56) u120 120),(R u124 (R u92 Z1454 92) 124),(R u124 (R u92 Z1454 92) 124)⟩,⟨(R u109 Z2362 109),(R Z6284 u122 122),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3672,(R (R (R Z7454 u16 16) u80 80) u108 108),Z3672,Z3672⟩⟩,⟨⟨Z539,Z4825,Z539,Z539⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5566,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2558 113),(R Z6440 u122 122),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3877⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4220 u102 102),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z941,Z5058,Z941,Z941⟩,⟨(R u39 Z1983 39),Z5954,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R Z3023 u60 60),(R (R (R Z6791 u16 16) u80 80) u123 123),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z256,(R (R Z4454 u56 56) u120 120),Z256,Z256⟩,⟨Z1167,Z5246,Z1167,Z1167⟩,⟨Z2210,Z6136,Z2210,Z2210⟩,⟨Z3463,(R (R (R Z7196 u16 16) u80 80) u116 116),Z3463,Z3463⟩⟩,⟨⟨(R u65 Z434 65),Z4738,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1487 93),(R (R Z5439 u56 56) u120 120),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2412 109),(R (R Z6320 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3722,(R (R (R Z7474 u16 16) u80 80) u116 116),Z3722,Z3722⟩⟩,⟨⟨Z574,(R Z4869 u102 102),Z574,Z574⟩,⟨(R Z1760 u102 102),(R Z5618 u102 102),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R (R Z2626 u116 116) u123 123),(R Z6560 u122 122),(R (R Z2626 u116 116) u123 123),(R (R Z2626 u116 116) u123 123)⟩,Z3990⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4280 u102 102),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u24 Z995 24),Z5101,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R u39 Z2039 39),(R Z6008 u116 116),(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨(R Z3232 u64 64),(R (R Z6863 u108 108) u116 116),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R Z295 u102 102),(R Z4556 u102 102),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u32 (R u24 Z1215 24) 32),(R (R Z5294 u56 56) u120 120),(R u32 (R u24 Z1215 24) 32),(R u32 (R u24 Z1215 24) 32)⟩,⟨Z2251,Z6178,Z2251,Z2251⟩,⟨Z3525,(R Z7318 u123 123),Z3525,Z3525⟩⟩,⟨⟨Z483,(R (R Z4764 u56 56) u120 120),Z483,Z483⟩,⟨(R u32 (R u29 Z1503 29) 32),(R Z5475 u102 102),(R u32 (R u29 Z1503 29) 32),(R u32 (R u29 Z1503 29) 32)⟩,⟨(R u49 Z2492 49),(R (R (R Z6343 u16 16) u80 80) u123 123),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3765,(R Z7590 u108 108),Z3765,Z3765⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4919,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1817 u103 103),(R (R Z5674 u91 91) u102 102),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2751,(R Z6604 u108 108),Z2751,Z2751⟩,(R (R Z4036 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4126,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z774 u80 80),(R Z4970 u102 102),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1837,(R Z5796 u102 102),Z1837,Z1837⟩,⟨(R (R Z2836 u103 103) u120 120),(R (R Z6666 u116 116) u123 123),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z177,(R (R Z4356 u56 56) u120 120),Z177,Z177⟩,⟨(R u93 Z1083 93),(R (R Z5179 u56 56) u120 120),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2133,Z6064,Z2133,Z2133⟩,⟨Z3328,Z7059,Z3328,Z3328⟩⟩,⟨⟨(R Z348 u103 103),Z4668,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨(R u92 Z1347 92),Z5342,(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨(R u109 Z2320 109),Z6256,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3618,(R (R Z7418 u16 16) u80 80),Z3618,Z3618⟩⟩,⟨⟨Z509,Z4803,Z509,Z509⟩,⟨(R u29 Z1564 29),(R Z5526 u91 91),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2523 49),Z6414,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3850,(R (R Z7818 u108 108) u116 116),Z3850,Z3850⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4184,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z908,(R Z5027 u102 102),Z908,Z908⟩,⟨Z1934,Z5856,Z1934,Z1934⟩,⟨(R Z2968 u60 60),(R Z6741 u108 108),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R u1 Z195 1),Z4414,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1142 u88 88),(R (R Z5218 u56 56) u120 120),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R (R Z2185 u108 108) u122 122),Z6102,(R (R Z2185 u108 108) u122 122),(R (R Z2185 u108 108) u122 122)⟩,⟨Z3392,(R Z7138 u108 108),Z3392,Z3392⟩⟩,⟨⟨Z386,(R (R Z4714 u56 56) u120 120),Z386,Z386⟩,⟨(R u29 Z1468 29),(R Z5422 u102 102),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2383 45),(R (R Z6296 u16 16) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3680,(R (R (R Z7459 u16 16) u80 80) u123 123),Z3680,Z3680⟩⟩,⟨⟨Z547,Z4836,Z547,Z547⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5573 u56 56) u120 120),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2577 49),Z6536,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4238 u56 56) u120 120),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z959,(R (R Z5069 u56 56) u120 120),Z959,Z959⟩,⟨(R u39 Z1993 39),(R (R Z5972 u16 16) u80 80),(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R Z6811 u108 108),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨Z265,Z4468,Z265,Z265⟩,⟨Z1193,(R Z5252 u91 91),Z1193,Z1193⟩,⟨Z2233,(R Z6146 u116 116),Z2233,Z2233⟩,⟨Z3488,(R (R Z7294 u16 16) u80 80),Z3488,Z3488⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4747 u56 56) u120 120),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1491 93),(R (R Z5445 u91 91) u102 102),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R Z2433 u103 103),(R (R (R Z6324 u16 16) u80 80) u108 108),(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3733,(R (R Z7479 u16 16) u80 80),Z3733,Z3733⟩⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R (R Z4885 u56 56) u120 120),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨Z1765,(R Z5624 u102 102),Z1765,Z1765⟩,⟨(R Z2652 u60 60),(R Z6574 u108 108),(R Z2652 u60 60),(R Z2652 u60 60)⟩,Z3998⟩⟩,⟨⟨⟨Z139,(R (R Z4300 u56 56) u120 120),Z139,Z139⟩,⟨(R u24 Z1002 24),(R (R Z5111 u56 56) u120 120),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z2048,Z6016,Z2048,Z2048⟩,⟨(R u128 Z3245 128),(R Z6869 u116 116),(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩,⟨⟨(R Z299 u102 102),Z4587,(R Z299 u102 102),(R Z299 u102 102)⟩,⟨(R u29 Z1255 29),(R (R Z5299 u56 56) u120 120),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2260,Z6198,Z2260,Z2260⟩,⟨Z3550,(R (R Z7386 u116 116) u123 123),Z3550,Z3550⟩⟩,⟨⟨Z491,Z4770,Z491,Z491⟩,⟨(R u29 Z1507 29),Z5488,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2506 113),Z6362,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3773,(R (R Z7620 u116 116) u122 122),Z3773,Z3773⟩⟩,⟨⟨(R Z696 u46 46),Z4924,(R Z696 u46 46),(R Z696 u46 46)⟩,⟨Z1821,(R Z5692 u91 91),Z1821,Z1821⟩,⟨(R Z2757 u56 56),Z6614,(R Z2757 u56 56),(R Z2757 u56 56)⟩,Z4055⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31335 ok31335)
