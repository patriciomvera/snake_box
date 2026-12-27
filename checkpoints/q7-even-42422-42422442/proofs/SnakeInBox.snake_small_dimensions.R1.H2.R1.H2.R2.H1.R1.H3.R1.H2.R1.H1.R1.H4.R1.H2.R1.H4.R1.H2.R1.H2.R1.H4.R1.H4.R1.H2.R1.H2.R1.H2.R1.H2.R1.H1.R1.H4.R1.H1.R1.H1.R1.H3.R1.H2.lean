import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1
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
private def s32309 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 139648916652158) (lf 140751984590916) (lf 57349)) (node (lf 16308936883) (lf 819754098428919860) (lf 16308936883) (lf 16308936883)) (node (lf 135804116066455) (lf 16844980232) (lf 135804116066455) (lf 135804116066455)) (node (lf 7986896951) (lf 91264834125832) (lf 7986896951) (lf 7986896951))) (node (node (lf 5167489035) (lf 98966985932852) (lf 1153056760912593012) (lf 5167489035)) (node (lf 106115288719513) (lf 9297969755648862617644) (lf 106115288719513) (lf 106115288719513)) (node (lf 141302345474265) (lf 1130494776001740822) (lf 141302345474265) (lf 141302345474265)) (node (lf 141304358887647) (lf 1071933684510752780) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 118209782145159) (lf 1135019269370642508) (lf 118209782145159) (lf 118209782145159)) (node (lf 680003) (lf 1135012671294242868) (lf 680003) (lf 680003)) (node (lf 16577781927) (lf 138001057775664) (lf 16577781927) (lf 16577781927)) (node (lf 3375405) (lf 9076897045045469675542) (lf 3375405) (lf 3375405))) (node (node (lf 15570763940) (lf 1135006071808557108) (lf 15570763940) (lf 15570763940)) (node (lf 44535388921925) (lf 1080981571198910550) (lf 44535388921925) (lf 44535388921925)) (node (lf 16175194347) (lf 1130537660177088582) (lf 16175194347) (lf 16175194347)) (node (lf 3359067) (lf 1098987168514752560) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1597579) (lf 10939990100) (lf 1107994367903793222) (lf 1597579)) (node (lf 93091568025198314593337364) (lf 1135007171857055798) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 123709622395033) (lf 698139315498287116) (lf 123709622395033) (lf 123709622395033)) (node (lf 1112522164304265398) (lf 118753161936904) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 3154239495) (lf 123158390030390) (lf 3154239495) (lf 3154239495)) (node (lf 1564843) (lf 8855355984270085161004) (lf 1564843) (lf 1564843)) (node (lf 1876163) (lf 90170355744804) (lf 1876163) (lf 1876163)) (node (lf 1157564759124345056) (lf 9076861011850404134926) (lf 1157564759124345056) (lf 1157564759124345056))) (node (node (lf 118759605084308) (lf 138553498501187) (lf 118759605084308) (lf 118759605084308)) (node (lf 98531217821732469624815622) (lf 1080987067951743028) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15906726091) (lf 138005084799024) (lf 15906726091) (lf 15906726091)) (node (lf 3522869) (lf 90165322743844) (lf 3522869) (lf 3522869))) (node (node (lf 59926403915789) (lf 139650862809214) (lf 59926403915789) (lf 59926403915789)) (node (lf 129757137707148) (lf 9371909869724328706120) (lf 129757137707148) (lf 129757137707148)) (node (lf 1974385) (lf 138005219033168) (lf 1974385) (lf 1974385)) (node (lf 3244397) (lf 1108015258624950320) (lf 3244397) (lf 3244397)))) (node (node (node (lf 11074183301) (lf 878297596391964716) (lf 1098997064119550032) (lf 11074183301)) (node (lf 1499191) (lf 112160387268684) (lf 1499191) (lf 1499191)) (node (lf 1827027) (lf 140747891376140) (lf 1827027) (lf 1827027)) (node (lf 1693417238545760312) (lf 127550328799240) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 1543675923) (lf 117660629778499) (lf 1543675923) (lf 1543675923)) (node (lf 1024061) (lf 7896026214343152943150) (lf 1024061) (lf 1024061)) (node (lf 7047258149) (lf 1071946881670430756) (lf 7047258149) (lf 7047258149)) (node (lf 3547567) (lf 1044916484390387732) (lf 3547567) (lf 3547567))) (node (node (lf 10773348927598900822020) (lf 109961364504648) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 57730333745223) (lf 8855337975369133785142) (lf 57730333745223) (lf 57730333745223)) (node (lf 139104396091627) (lf 1130534360702631992) (lf 139104396091627) (lf 139104396091627)) (node (lf 3178821) (lf 91264834207782) (lf 3178821) (lf 3178821))) (node (node (lf 26941189349415) (lf 123159664787542) (lf 26941189349415) (lf 26941189349415)) (node (lf 1728595) (lf 9372081008709192351820) (lf 1728595) (lf 1728595)) (node (lf 141303419363561) (lf 1130538761970434152) (lf 141303419363561) (lf 141303419363561)) (node (lf 3219847) (lf 1071957873766563896) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13355901063) (lf 1135014320024813612) (lf 9003074076237361938520) (lf 13355901063)) (node (lf 135801968418983) (lf 138553498730620) (lf 135801968418983) (lf 135801968418983)) (node (lf 1024093) (lf 1098963530759962638) (lf 1024093) (lf 1024093)) (node (lf 141304224719069) (lf 1071986461069115400) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 83572884127876) (lf 918844288233209928) (lf 83572884127876) (lf 83572884127876)) (node (lf 17114341567) (lf 8855355985369596788782) (lf 17114341567) (lf 17114341567)) (node (lf 7047274567) (lf 972868789379727398) (lf 7047274567) (lf 7047274567)) (node (lf 3490077) (lf 1107967979624464406) (lf 3490077) (lf 3490077))) (node (node (lf 88859811120685952352403462) (lf 1080958478233501740) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 127557845983430) (lf 123158725656648) (lf 127557845983430) (lf 127557845983430)) (node (lf 8855504637150434525356) (lf 134150821412932) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 3457357) (lf 1153055656166457382) (lf 3457357) (lf 3457357))) (node (node (lf 131403384938639) (lf 963864888458526764) (lf 131403384938639) (lf 131403384938639)) (node (lf 102762974726248130400518164) (lf 85222083428360) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 9224480056519836713138) (lf 891794094777597960) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 107213927612460) (lf 1071965570347876420) (lf 107213927612460) (lf 107213927612460))))) (node (node (node (node (lf 77978150488493595035746308) (lf 107213927677996) (lf 1108013059601662020) (lf 77978150488493595035746308)) (node (lf 8929043885775664726162) (lf 963869286505037876) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 9076770979996205891734) (lf 138004279394312) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 7986667575) (lf 5369102344) (lf 7986667575) (lf 7986667575))) (node (node (lf 112709673787531) (lf 123158390014004) (lf 112709673787531) (lf 112709673787531)) (node (lf 12416622745) (lf 918839888643194924) (lf 12416622745) (lf 12416622745)) (node (lf 140752589668572) (lf 85222218039318) (lf 140752589668572) (lf 140752589668572)) (node (lf 9445881521099197104318) (lf 8707836057283482812428) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 7896026202252887867526) (lf 15033073731) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 46734412161093) (lf 1008916279773954100) (lf 46734412161093) (lf 46734412161093)) (node (lf 7584161865) (lf 138001997414448) (lf 7584161865) (lf 7584161865)) (node (lf 3359023) (lf 828752495148138532) (lf 3359023) (lf 3359023))) (node (node (lf 11611234443) (lf 918834389206007862) (lf 11611234443) (lf 11611234443)) (node (lf 59928820162573) (lf 138553499058300) (lf 59928820162573) (lf 59928820162573)) (node (lf 132507192058031) (lf 140754334302278) (lf 132507192058031) (lf 132507192058031)) (node (lf 3318163) (lf 129749620490288) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1089541) (lf 15033720984) (lf 8781623065464292442182) (lf 1089541)) (node (lf 134702322573461) (lf 12886147156) (lf 134702322573461) (lf 134702322573461)) (node (lf 123159866572952) (lf 85221546786828) (lf 123159866572952) (lf 123159866572952)) (node (lf 7986913337) (lf 134148203773960) (lf 7986913337) (lf 7986913337))) (node (node (lf 96216999387271) (lf 1144021519950659638) (lf 96216999387271) (lf 96216999387271)) (node (lf 1466523) (lf 1135001672419541036) (lf 1466523) (lf 1466523)) (node (lf 1892547) (lf 137999715696676) (lf 1892547) (lf 1892547)) (node (lf 1157563658807279808) (lf 9002758786880050085908) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 1279072875734794252) (lf 139653010710654) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 118210990497927) (lf 9372026952319524274228) (lf 118210990497927) (lf 118210990497927)) (node (lf 15772246187) (lf 101165472186424) (lf 15772246187) (lf 15772246187)) (node (lf 3506487) (lf 1062939679261327396) (lf 3506487) (lf 3506487))) (node (node (lf 90673421238057828838834188) (lf 1135017066924834888) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14966907023) (lf 9298239987019668127816) (lf 14966907023) (lf 14966907023)) (node (lf 62129856913489) (lf 1062968269717995608) (lf 62129856913489) (lf 62129856913489)) (node (lf 3375473) (lf 140753461166128) (lf 3375473) (lf 3375473)))) (node (node (node (lf 1543577607) (lf 107215270019116) (lf 1071984262045827152) (lf 1543577607)) (node (lf 31339772698647) (lf 1135019266484961356) (lf 31339772698647) (lf 31339772698647)) (node (lf 1728715) (lf 85221681004558) (lf 1728715) (lf 1728715)) (node (lf 1007723) (lf 135247849717768) (lf 1007723) (lf 1007723))) (node (node (lf 14161191059) (lf 15033983168) (lf 14161191059) (lf 14161191059)) (node (lf 12685058221) (lf 900825490267897902) (lf 12685058221) (lf 12685058221)) (node (lf 7852564517) (lf 1107975678689460260) (lf 7852564517) (lf 7852564517)) (node (lf 3260681) (lf 9003056024455457079316) (lf 3260681) (lf 3260681))) (node (node (lf 12148056197) (lf 15033630864) (lf 12148056197) (lf 12148056197)) (node (lf 57729796874309) (lf 8855355989767643299894) (lf 57729796874309) (lf 57729796874309)) (node (lf 139104127639725) (lf 108862053597252) (lf 139104127639725) (lf 139104127639725)) (node (lf 3293509) (lf 891803990382641190) (lf 3293509) (lf 3293509))) (node (node (lf 61026184060967) (lf 131956428898416) (lf 61026184060967) (lf 61026184060967)) (node (lf 16309215443) (lf 1135039055815114836) (lf 16309215443) (lf 16309215443)) (node (lf 140753663541484) (lf 1130537662727225452) (lf 140753663541484) (lf 140753663541484)) (node (lf 3441021) (lf 1153049060304551992) (lf 3441021) (lf 3441021)))) (node (node (node (lf 1188989884648439812) (lf 819750794189783086) (lf 8781713156148537688168) (lf 1188989884648439812)) (node (lf 9076653869361651925158) (lf 1144052854018785404) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 138553499295948) (lf 747682760227078164) (lf 138553499295948) (lf 138553499295948)) (node (lf 9445872513900345131228) (lf 140753863868424) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1237015) (lf 123158725681224) (lf 1237015) (lf 1237015)) (node (lf 1144019871287656622) (lf 1008923975952810030) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 7449927719) (lf 1062940781927301158) (lf 7449927719) (lf 7449927719)) (node (lf 3440927) (lf 82468741349398) (lf 3440927) (lf 3440927))) (node (node (lf 15503646887) (lf 918829991159496750) (lf 15503646887) (lf 15503646887)) (node (lf 15571026121) (lf 112163071623244) (lf 15571026121) (lf 15571026121)) (node (lf 1957999) (lf 17181139012) (lf 1957999) (lf 1957999)) (node (lf 3244369) (lf 1098979471933243440) (lf 3244369) (lf 3244369))) (node (node (lf 1071961176664260750) (lf 1144008873553674284) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 65426780905495) (lf 137999715434504) (lf 65426780905495) (lf 65426780905495)) (node (lf 8389566517) (lf 747680004065902600) (lf 8389566517) (lf 8389566517)) (node (lf 109964250185800) (lf 118753162035268) (lf 109964250185800) (lf 109964250185800))))) (node (node (node (node (lf 1335429) (lf 100066498117686) (lf 140753326932036) (lf 1335429)) (node (lf 29140480991253) (lf 1144013271600185396) (lf 29140480991253) (lf 29140480991253)) (node (lf 48934106603593) (lf 138004682096648) (lf 48934106603593) (lf 48934106603593)) (node (lf 135805995245751) (lf 134148203610120) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 112711552835717) (lf 105565331415094) (lf 112711552835717) (lf 112711552835717)) (node (lf 417835) (lf 7527172396562072010796) (lf 417835) (lf 417835)) (node (lf 876645) (lf 137998776270870) (lf 876645) (lf 876645)) (node (lf 141304359002305) (lf 738668407435853838) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 119307280507029) (lf 138546787287107) (lf 119307280507029) (lf 119307280507029)) (node (lf 46734412128261) (lf 1008918478797242420) (lf 46734412128261) (lf 46734412128261)) (node (lf 16175145189) (lf 138003205521456) (lf 16175145189) (lf 16175145189)) (node (lf 3178801) (lf 972867685371478052) (lf 3178801) (lf 3178801))) (node (node (lf 15771984011) (lf 1144014370574942262) (lf 15771984011) (lf 15771984011)) (node (lf 100344827885064449117683724) (lf 1008918480139419720) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 17114718443) (lf 138004279394384) (lf 17114718443) (lf 17114718443)) (node (lf 3228003) (lf 17180524592) (lf 3228003) (lf 3228003)))) (node (node (node (lf 4630585349) (lf 131954482806896) (lf 1153049061244076102) (lf 4630585349)) (node (lf 134702859460757) (lf 138551351246972) (lf 134702859460757) (lf 134702859460757)) (node (lf 778323) (lf 1130512367516958732) (lf 778323) (lf 778323)) (node (lf 7852597337) (lf 972886377069330440) (lf 7852597337) (lf 7852597337))) (node (node (lf 11745222791) (lf 109964250579016) (lf 11745222791) (lf 11745222791)) (node (lf 2056347) (lf 1144037462198173740) (lf 2056347) (lf 2056347)) (node (lf 1925283) (lf 90168208523300) (lf 1925283) (lf 1925283)) (node (lf 3219847) (lf 140747420860436) (lf 3219847) (lf 3219847))) (node (node (lf 319523) (lf 1144046257687216240) (lf 319523) (lf 319523)) (node (lf 1646665) (lf 105565330767926) (lf 1646665) (lf 1646665)) (node (lf 62129722712109) (lf 101165472284728) (lf 62129722712109) (lf 62129722712109)) (node (lf 3309881) (lf 140748494864420) (lf 3309881) (lf 3309881))) (node (node (lf 130303739076749) (lf 1080976070419546188) (lf 130303739076749) (lf 130303739076749)) (node (lf 130855441318030) (lf 1080976068271833164) (lf 130855441318030) (lf 130855441318030)) (node (lf 62129722695729) (lf 140751985139800) (lf 62129722695729) (lf 62129722695729)) (node (lf 3391859) (lf 891813885987291192) (lf 3391859) (lf 3391859)))) (node (node (node (lf 4764852231) (lf 918841537910636588) (lf 1071986461069115472) (lf 4764852231)) (node (lf 93694038668630720082395158) (lf 131951596798036) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1663131) (lf 137998239301646) (lf 1663131) (lf 1663131)) (node (lf 2056427) (lf 1071975465952673800) (lf 2056427) (lf 2056427))) (node (node (lf 1220629) (lf 138551351337084) (lf 1220629) (lf 1220629)) (node (lf 4228309039) (lf 123158188638254) (lf 4228309039) (lf 4228309039)) (node (lf 15638241445) (lf 137999849750566) (lf 15638241445) (lf 15638241445)) (node (lf 3244303) (lf 9076897043945958047764) (lf 3244303) (lf 3244303))) (node (node (lf 125906229502117) (lf 783720902826508332) (lf 125906229502117) (lf 125906229502117)) (node (lf 57729259970569) (lf 9371909859828724056118) (lf 57729259970569) (lf 57729259970569)) (node (lf 139104396091597) (lf 118757658394692) (lf 139104396091597) (lf 139104396091597)) (node (lf 3227975) (lf 1044926379995037734) (lf 3227975) (lf 3227975))) (node (node (lf 34637770711055) (lf 1144046256412147824) (lf 34637770711055) (lf 34637770711055)) (node (lf 64327403610181) (lf 9372026971011221946454) (lf 64327403610181) (lf 64327403610181)) (node (lf 7986913395) (lf 1130538762373087342) (lf 7986913395) (lf 7986913395)) (node (lf 3359103) (lf 9003083065844430651448) (lf 3359103) (lf 3359103)))) (node (node (node (lf 1006739467) (lf 918841538044854318) (lf 1153056760107286632) (lf 1006739467)) (node (lf 9076653868811560468630) (lf 8855220876281263800364) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1040479) (lf 891797948303196180) (lf 1040479) (lf 1040479)) (node (lf 9335178535360133824700) (lf 76971183046668) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 5838921751) (lf 1144024264971190339) (lf 5838921751) (lf 5838921751)) (node (lf 1153027620231151800) (lf 1008906384169156660) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16040927463) (lf 1098969578946330662) (lf 16040927463) (lf 16040927463)) (node (lf 3260709) (lf 8707754997987748134934) (lf 3260709) (lf 3260709))) (node (node (lf 12416508069) (lf 1144009972528431150) (lf 12416508069) (lf 12416508069)) (node (lf 12175328511995280900106) (lf 1135019269169315916) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 69826438324271) (lf 1130522267014070342) (lf 69826438324271) (lf 69826438324271)) (node (lf 3391829) (lf 5369266224) (lf 3391829) (lf 3391829))) (node (node (lf 1369155862660497452) (lf 900815593186852910) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 119311441748167) (lf 16844718088) (lf 119311441748167) (lf 119311441748167)) (node (lf 139104664461493) (lf 1044917583901540360) (lf 139104664461493) (lf 139104664461493)) (node (lf 117660831580246) (lf 134148203872324) (lf 117660831580246) (lf 117660831580246))))) (node (node (node (node (lf 1335431) (lf 13087801496) (lf 1044943972181082182) (lf 1335431)) (node (lf 64325255864341) (lf 100065759363126) (lf 64325255864341) (lf 64325255864341)) (node (lf 1549287205854937160) (lf 138005219033096) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 135805189939383) (lf 101160438923272) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 918828891447050372) (lf 963870386754863158) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1548459) (lf 9298059827641410191404) (lf 1548459) (lf 1548459)) (node (lf 106994141370981130044981282) (lf 1130534358420930582) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 141304224686305) (lf 1062927584633323534) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 118757524684948) (lf 1135024762163740739) (lf 118757524684948) (lf 118757524684948)) (node (lf 97926681115943859833552900) (lf 1080962874132299828) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1925227) (lf 138004547862576) (lf 1925227) (lf 1925227)) (node (lf 3375413) (lf 1107975676205858852) (lf 3375413) (lf 3375413))) (node (node (lf 24741897609229) (lf 117660630253654) (lf 24741897609229) (lf 24741897609229)) (node (lf 120960038027404) (lf 1135017065582329928) (lf 120960038027404) (lf 120960038027404)) (node (lf 140203773452463) (lf 138004682096720) (lf 140203773452463) (lf 140203773452463)) (node (lf 3211625) (lf 1071984262045827120) (lf 3211625) (lf 3211625)))) (node (node (node (lf 4630683653) (lf 139648916717694) (lf 1153055658313941062) (lf 4630683653)) (node (lf 9002857885867424759956) (lf 123158725328968) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1810643) (lf 1062934733606715404) (lf 1810643) (lf 1810643)) (node (lf 1693418338862825560) (lf 1098987168514752520) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 9731948684) (lf 12886237268) (lf 9731948684) (lf 9731948684)) (node (lf 499765) (lf 7379508373079091216430) (lf 499765) (lf 499765)) (node (lf 1876069) (lf 1044925283906158628) (lf 1876069) (lf 1876069)) (node (lf 3416479) (lf 1044916484390289428) (lf 3416479) (lf 3416479))) (node (node (lf 1466531) (lf 95667713343534) (lf 1466531) (lf 1466531)) (node (lf 40136939708425) (lf 1135012671428460598) (lf 40136939708425) (lf 40136939708425)) (node (lf 68727060930605) (lf 1130531062167699512) (lf 68727060930605) (lf 68727060930605)) (node (lf 3473723) (lf 9076861023945032040484) (lf 3473723) (lf 3473723))) (node (node (lf 1062944631225090188) (lf 15033565268) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 184723389907016) (lf 1135030265090900044) (lf 184723389907016) (lf 184723389907016)) (node (lf 13577312605488242360368) (lf 1130534363923857512) (lf 13577312605488242360368) (lf 13577312605488242360368)) (node (lf 3408249) (lf 1107986671322300472) (lf 3408249) (lf 3408249)))) (node (node (node (lf 10134610055) (lf 123158389948460) (lf 1099009158747635792) (lf 10134610055)) (node (lf 93696104730989123407757334) (lf 1080981568514555990) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8389369941) (lf 1130531059349127182) (lf 8389369941) (lf 8389369941)) (node (lf 14020088513050675216444) (lf 1071984262045827080) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 10182981059645083369476) (lf 139650862661699) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 8523341871) (lf 1008916279371300910) (lf 8523341871) (lf 8523341871)) (node (lf 1099008067021611172) (lf 891803996086911014) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 3375389) (lf 7305658333195195957270) (lf 3375389) (lf 3375389))) (node (node (lf 10846928735012479320070) (lf 900814493138354220) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 57730333745161) (lf 9372026953419035902006) (lf 57730333745161) (lf 57730333745161)) (node (lf 139104127590573) (lf 129752774836292) (lf 139104127590573) (lf 139104127590573)) (node (lf 3424585) (lf 9003074048749571244070) (lf 3424585) (lf 3424585))) (node (node (lf 91277957943850287122169870) (lf 105564660236332) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 102762089264516544363790356) (lf 9372081028500401651824) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16443662515) (lf 76971182751752) (lf 16443662515) (lf 16443662515)) (node (lf 3473791) (lf 108857020432452) (lf 3473791) (lf 3473791)))) (node (node (node (lf 11476787339) (lf 1080971124630487086) (lf 1153055660864077932) (lf 11476787339)) (node (lf 106115288719541) (lf 7527082324569524437036) (lf 106115288719541) (lf 106115288719541)) (node (lf 1827031) (lf 1071941933398343700) (lf 1827031) (lf 1827031)) (node (lf 14093884496544365527102) (lf 8707691942095406694412) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 100615582834823) (lf 963882483530252364) (lf 100615582834823) (lf 100615582834823)) (node (lf 140750441906360) (lf 105565196550196) (lf 140750441906360) (lf 140750441906360)) (node (lf 16577847527) (lf 140748629696550) (lf 16577847527) (lf 16577847527)) (node (lf 3211559) (lf 1107967979624726550) (lf 3211559) (lf 3211559))) (node (node (lf 12349391012) (lf 918833289694380084) (lf 12349391012) (lf 12349391012)) (node (lf 1925323) (lf 131954281152596) (lf 1925323) (lf 1925323)) (node (lf 13503521126143666995246) (lf 1130533262130511942) (lf 13503521126143666995246) (lf 13503521126143666995246)) (node (lf 3408215) (lf 134148203774000) (lf 3408215) (lf 3408215))) (node (node (lf 3691421747) (lf 123156980498478) (lf 3691421747) (lf 3691421747)) (node (lf 119311441649815) (lf 16844881928) (lf 119311441649815) (lf 119311441649815)) (node (lf 134706416615604) (lf 891802890870751240) (lf 134706416615604) (lf 134706416615604)) (node (lf 131951059927107) (lf 1062968266563715140) (lf 131951059927107) (lf 131951059927107)))))) (node (node (node (node (node (lf 155659) (lf 139647641436227) (lf 1062977062656868420) (lf 155659)) (node (lf 12282388627) (lf 105565197107252) (lf 12282388627) (lf 12282388627)) (node (lf 9076798002144061571270) (lf 118757658394632) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8523800679) (lf 1044926379994693640) (lf 8523800679) (lf 8523800679))) (node (node (lf 5167489029) (lf 963869282075697204) (lf 5167489029) (lf 5167489029)) (node (lf 12416639129) (lf 7379517379178834346028) (lf 12416639129) (lf 12416639129)) (node (lf 1153045214564942040) (lf 85222217875478) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 9445881521099734106334) (lf 1098955282677628940) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 819738705199775878) (lf 1144026463994478659) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 1630403) (lf 1144019870549000244) (lf 1630403) (lf 1630403)) (node (lf 15503777959) (lf 10402431024) (lf 15503777959) (lf 15503777959)) (node (lf 3391789) (lf 1153056754604359702) (lf 3391789) (lf 3391789))) (node (node (lf 1400875) (lf 1144013271063314484) (lf 1400875) (lf 1400875)) (node (lf 59928551710789) (lf 1135024766727454806) (lf 59928551710789) (lf 59928551710789)) (node (lf 132507192090799) (lf 1107994370387132486) (lf 132507192090799) (lf 132507192090799)) (node (lf 3391835) (lf 140750776483888) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1335443) (lf 10201235523) (lf 140750776565830) (lf 1335443)) (node (lf 93091568007182266614972436) (lf 1144014371111813174) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 123159866687688) (lf 698140415009931276) (lf 123159866687688) (lf 123159866687688)) (node (lf 1144050110474928310) (lf 127550328700936) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 1215997189164187654) (lf 1135007172595253302) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 1564827) (lf 9371864818334892130348) (lf 1564827) (lf 1564827)) (node (lf 1876131) (lf 137999715532836) (lf 1876131) (lf 1876131)) (node (lf 1157564759124345024) (lf 738671705970737172) (lf 1157564759124345024) (lf 1157564759124345024))) (node (node (lf 1269907) (lf 138553499082876) (lf 1269907) (lf 1269907)) (node (lf 12027736550504384708614) (lf 1135030263480287284) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15906726059) (lf 135250333057072) (lf 15906726059) (lf 15906726059)) (node (lf 3359031) (lf 891802891542118436) (lf 3359031) (lf 3359031))) (node (node (lf 90671650296583557193433100) (lf 963880281084444744) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 16040681671) (lf 1080987069293920328) (lf 16040681671) (lf 16040681671)) (node (lf 62129856946281) (lf 17181139024) (lf 62129856946281) (lf 62129856946281)) (node (lf 3162479) (lf 140753326932016) (lf 3162479) (lf 3162479)))) (node (node (node (lf 90169886736517) (lf 810742501865848876) (lf 1108004263508508752) (lf 90169886736517)) (node (lf 31339772796967) (lf 963882480644571212) (lf 31339772796967) (lf 31339772796967)) (node (lf 1827019) (lf 698140415144149006) (lf 1827019) (lf 1827019)) (node (lf 1024123) (lf 129749620490248) (lf 1024123) (lf 1024123))) (node (node (lf 3422740499) (lf 117660831973462) (lf 3422740499) (lf 3422740499)) (node (lf 12953559221) (lf 1008906383766503470) (lf 12953559221) (lf 12953559221)) (node (lf 7315693637) (lf 1130534359360454692) (lf 7315693637) (lf 7315693637)) (node (lf 3178761) (lf 1062930883168305172) (lf 3178761) (lf 3178761))) (node (node (lf 12148121765) (lf 112160387760204) (lf 12148121765) (lf 12148121765)) (node (lf 48933166964745) (lf 9298059833138968330294) (lf 48933166964745) (lf 48933166964745)) (node (lf 132507057873101) (lf 1130537659237564472) (lf 132507057873101) (lf 132507057873101)) (node (lf 3195205) (lf 1098969576328527910) (lf 3195205) (lf 3195205))) (node (node (lf 61026184060971) (lf 1080981567977685078) (lf 61026184060971) (lf 61026184060971)) (node (lf 5839167571) (lf 131956428636244) (lf 5839167571) (lf 5839167571)) (node (lf 141303419347177) (lf 140753058881640) (lf 141303419347177) (lf 141303419347177)) (node (lf 3375485) (lf 1098979471933440056) (lf 3375485) (lf 3375485)))) (node (node (node (lf 13356032135) (lf 1144008874291871788) (lf 9076861052532334362712) (lf 13356032135)) (node (lf 135802505322663) (lf 139653010358398) (lf 135802505322663) (lf 135802505322663)) (node (lf 15101305037) (lf 1107970730014720014) (lf 15101305037) (lf 15101305037)) (node (lf 141304224719037) (lf 1099008059235991560) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 98966248267922) (lf 109956800512067) (lf 98966248267922) (lf 98966248267922)) (node (lf 12819292335) (lf 9298077843139431333934) (lf 12819292335) (lf 12819292335)) (node (lf 7047274535) (lf 1130522264866586662) (lf 7047274535) (lf 7047274535)) (node (lf 3522845) (lf 140747555078166) (lf 3522845) (lf 3522845))) (node (node (lf 12282355879) (lf 1135001673762045996) (lf 12282355879) (lf 12282355879)) (node (lf 14497161414) (lf 1080973874617516104) (lf 14497161414) (lf 14497161414)) (node (lf 9298240007368015970476) (lf 138005084799044) (lf 9298240007368015970476) (lf 9298240007368015970476)) (node (lf 3490125) (lf 101160438923312) (lf 3490125) (lf 3490125))) (node (node (lf 855780147877691534) (lf 123156846280748) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1761367) (lf 85222217662472) (lf 1761367) (lf 1761367)) (node (lf 2007157) (lf 81369229328392) (lf 2007157) (lf 2007157)) (node (lf 95668451541038) (lf 1098987168514752580) (lf 95668451541038) (lf 95668451541038))))) (node (node (node (node (lf 1106053) (lf 95668451606574) (lf 140753058463812) (lf 1106053)) (node (lf 1482805) (lf 123157383151668) (lf 1482805) (lf 1482805)) (node (lf 9076798002144061472918) (lf 129752774836232) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 69826975031351) (lf 118753161773064) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 95117487743109) (lf 1080962877555081268) (lf 95117487743109) (lf 95117487743109)) (node (lf 12953526425) (lf 123158188621868) (lf 12953526425) (lf 12953526425)) (node (lf 140752589668568) (lf 137998776172566) (lf 140752589668568) (lf 140752589668568)) (node (lf 9408965512754617893054) (lf 9003074034455920082956) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 963870386017198214) (lf 15033983060) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 42336097181701) (lf 8855337974269622157364) (lf 42336097181701) (lf 42336097181701)) (node (lf 13282160193960349040712) (lf 10402529328) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3408175) (lf 90164517273636) (lf 3408175) (lf 3408175))) (node (node (lf 15772000427) (lf 963870385479794742) (lf 15772000427) (lf 15772000427)) (node (lf 59928551661581) (lf 139653010686078) (lf 59928551661581) (lf 59928551661581)) (node (lf 17114734831) (lf 118757658394704) (lf 17114734831) (lf 17114734831)) (node (lf 3514795) (lf 130849266335792) (lf 3514795) (lf 3514795)))) (node (node (node (lf 872488965) (lf 15033630787) (lf 9002983994349209714758) (lf 872488965)) (node (lf 101716973625493) (lf 117660630319190) (lf 101716973625493) (lf 101716973625493)) (node (lf 778333) (lf 828747552983023628) (lf 778333) (lf 778333)) (node (lf 7986815065) (lf 135247849619464) (lf 7986815065) (lf 7986815065))) (node (node (lf 9731956871) (lf 109964048269347) (lf 9731956871) (lf 9731956871)) (node (lf 2056371) (lf 1008923975818592300) (lf 2056371) (lf 2056371)) (node (lf 1892515) (lf 891802896575283236) (lf 1892515) (lf 1892515)) (node (lf 3162371) (lf 81369229557780) (lf 3162371) (lf 3162371))) (node (node (lf 188431) (lf 1135039058432458864) (lf 188431) (lf 188431)) (node (lf 15503909063) (lf 9372080995515052818484) (lf 15503909063) (lf 15503909063)) (node (lf 9224444023324234301610) (lf 138001057873976) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3178809) (lf 1071946878650286116) (lf 3178809) (lf 3178809))) (node (node (lf 95119232770189) (lf 1144024266179592264) (lf 95119232770189) (lf 95119232770189)) (node (lf 16040648847) (lf 9372026963314640552008) (lf 16040648847) (lf 16040648847)) (node (lf 62129856913457) (lf 1130533263338471512) (lf 62129856913457) (lf 62129856913457)) (node (lf 3408241) (lf 1108019656671526960) (lf 3408241) (lf 3408241)))) (node (node (node (lf 2617319431) (lf 900814494413422636) (lf 1099005860212703312) (lf 2617319431)) (node (lf 65424767508519) (lf 1144026465739718732) (lf 65424767508519) (lf 65424767508519)) (node (lf 2056403) (lf 137998239137806) (lf 2056403) (lf 2056403)) (node (lf 2072827) (lf 17180524552) (lf 2072827) (lf 2072827))) (node (node (lf 14161207443) (lf 131954281570416) (lf 14161207443) (lf 14161207443)) (node (lf 16980091061) (lf 918839888777412654) (lf 16980091061) (lf 16980091061)) (node (lf 6778560549) (lf 1130538757407031332) (lf 6778560549) (lf 6778560549)) (node (lf 3293449) (lf 9003074038853966594068) (lf 3293449) (lf 3293449))) (node (node (lf 15369412773) (lf 131951597060208) (lf 15369412773) (lf 15369412773)) (node (lf 44535120437257) (lf 123157516812342) (lf 44535120437257) (lf 44535120437257)) (node (lf 139104396091621) (lf 138001997414468) (lf 139104396091621) (lf 139104396091621)) (node (lf 3342661) (lf 91264834371622) (lf 3342661) (lf 3342661))) (node (node (lf 61027123601455) (lf 138553498665084) (lf 61027123601455) (lf 61027123601455)) (node (lf 14430134419) (lf 1080987070233444438) (lf 14430134419) (lf 14430134419)) (node (lf 140753663541480) (lf 1108015258960576620) (lf 140753663541480) (lf 140753663541480)) (node (lf 3473789) (lf 9003074058645175894072) (lf 3473789) (lf 3473789)))) (node (node (node (lf 1188989884648439812) (lf 105564794544174) (lf 9076861061328427384936) (lf 1188989884648439812)) (node (lf 9076653869361651925142) (lf 7379481350381815316524) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1826911) (lf 85222083657748) (lf 1826911) (lf 1826911)) (node (lf 9445872513900345131196) (lf 140753998102536) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 3691175955) (lf 1080973874818842696) (lf 3691175955) (lf 3691175955)) (node (lf 141300197744825) (lf 1080987067549089838) (lf 141300197744825) (lf 141300197744825)) (node (lf 7986798663) (lf 1130533259983028262) (lf 7986798663) (lf 7986798663)) (node (lf 3490079) (lf 1044917583901917206) (lf 3490079) (lf 3490079))) (node (node (lf 100617059360903) (lf 963865987433283630) (lf 100617059360903) (lf 100617059360903)) (node (lf 1663051) (lf 963882483328925772) (lf 1663051) (lf 1663051)) (node (lf 69826572574827) (lf 17181925444) (lf 69826572574827) (lf 69826572574827)) (node (lf 3293521) (lf 1107986671322202160) (lf 3293521) (lf 3293521))) (node (node (lf 1071961176664227982) (lf 810743600639279150) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 103367511432038939215151174) (lf 91269867290632) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7852433461) (lf 82467935666184) (lf 7852433461) (lf 7852433461)) (node (lf 112159850332195) (lf 127550328799300) (lf 112159850332195) (lf 112159850332195))))) (node (node (node (node (lf 1597573) (lf 12886147107) (lf 1099009158747635780) (lf 1597573)) (node (lf 33538930286629) (lf 105565331324982) (lf 33538930286629) (lf 33538930286629)) (node (lf 5973401685) (lf 134150821412872) (lf 5973401685) (lf 5973401685)) (node (lf 140204310323415) (lf 17180262408) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 774698310208405636) (lf 900819985864613942) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11585104751533025017898) (lf 900814489111822380) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 827427) (lf 1044920335768289302) (lf 827427) (lf 827427)) (node (lf 141304358904033) (lf 738668409583337486) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 119309428007063) (lf 139646433132611) (lf 119309428007063) (lf 119309428007063)) (node (lf 97926090784102505085681668) (lf 8855355988668131672116) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15638241481) (lf 127553751547952) (lf 15638241481) (lf 15638241481)) (node (lf 3211569) (lf 1044925280483147812) (lf 3211569) (lf 3211569))) (node (node (lf 8633859947400709554314) (lf 109964048859208) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 100344827939107644646129676) (lf 8855355999663247949896) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 140203773485231) (lf 129752774836304) (lf 140203773485231) (lf 140203773485231)) (node (lf 3309923) (lf 1062968266563715120) (lf 3309923) (lf 3309923)))) (node (node (node (lf 2483134469) (lf 138549405089916) (lf 9003074066341757288518) (lf 2483134469)) (node (lf 134702322458773) (lf 139650862874750) (lf 134702322458773) (lf 134702322458773)) (node (lf 680011) (lf 85221547048972) (lf 680011) (lf 680011)) (node (lf 7852597305) (lf 1044943972181000200) (lf 7852597305) (lf 7852597305))) (node (node (lf 783705509597364358) (lf 112163072270412) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 9224227824150015983770) (lf 9372026947921477763116) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1990851) (lf 137999715794980) (lf 1990851) (lf 1990851)) (node (lf 3227907) (lf 828743700665794580) (lf 3227907) (lf 3227907))) (node (node (lf 1351843) (lf 1144046255204073539) (lf 1351843) (lf 1351843)) (node (lf 44535120453701) (lf 963875885588070454) (lf 44535120453701) (lf 44535120453701)) (node (lf 68726792478797) (lf 138001057972280) (lf 68726792478797) (lf 68726792478797)) (node (lf 3359035) (lf 8707836070477622345764) (lf 3359035) (lf 3359035))) (node (node (lf 130304812884109) (lf 1135019265948090444) (lf 130304812884109) (lf 130304812884109)) (node (lf 130856783528078) (lf 1008923977966075980) (lf 130856783528078) (lf 130856783528078)) (node (lf 62129722499121) (lf 1062977065811017832) (lf 62129722499121) (lf 62129722499121)) (node (lf 3506547) (lf 101160439021624) (lf 3506547) (lf 3506547)))) (node (node (node (lf 2617434119) (lf 94568939421740) (lf 1099008059235991632) (lf 2617434119)) (node (lf 93696104730989123407855654) (lf 138548666662996) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9224371956932425629850) (lf 85221681266702) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 2072701) (lf 1098997064119549960) (lf 2072701) (lf 2072701))) (node (node (lf 5704425491) (lf 138551351017539) (lf 5704425491) (lf 5704425491)) (node (lf 516151) (lf 1135012670891589678) (lf 516151) (lf 516151)) (node (lf 16443613413) (lf 1130504672680280102) (lf 16443613413) (lf 16443613413)) (node (lf 3277077) (lf 1153055654958497812) (lf 3277077) (lf 3277077))) (node (node (lf 125905692565637) (lf 810742500590780460) (lf 125905692565637) (lf 125905692565637)) (node (lf 57730333810761) (lf 1080987068085960758) (lf 57730333810761) (lf 57730333810761)) (node (lf 139104396091565) (lf 138003205521476) (lf 139104396091565) (lf 139104396091565)) (node (lf 3293511) (lf 1071947978161913894) (lf 3293511) (lf 3293511))) (node (node (lf 61026049777679) (lf 783720903363379244) (lf 61026049777679) (lf 61026049777679)) (node (lf 48933972254741) (lf 1135039062526099568) (lf 48933972254741) (lf 48933972254741)) (node (lf 111830139851395719213236274) (lf 140754334679156) (lf 111830139851395719213236274) (lf 111830139851395719213236274)) (node (lf 3383707) (lf 9076897063737167347768) (lf 3383707) (lf 3383707)))) (node (node (node (lf 2885804043) (lf 123156980588590) (lf 9003083094431732973676) (lf 2885804043)) (node (lf 1515577) (lf 9297942734051098345516) (lf 1515577) (lf 1515577)) (node (lf 15101321431) (lf 85222083919892) (lf 15101321431) (lf 15101321431)) (node (lf 2089087) (lf 972854491231944716) (lf 2089087) (lf 2089087))) (node (node (lf 10256777044238822162438) (lf 1144024269602144328) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1153027620231151800) (lf 8855256909476329340980) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16577798375) (lf 1130537658029604902) (lf 16577798375) (lf 16577798375)) (node (lf 3309861) (lf 1044917583902015510) (lf 3309861) (lf 3309861))) (node (node (lf 15637733541) (lf 819754097892048948) (lf 15637733541) (lf 15637733541)) (node (lf 1679563) (lf 1144026468424073292) (lf 1679563) (lf 1679563)) (node (lf 69826438291503) (lf 1044943975603830854) (lf 69826438291503) (lf 69826438291503)) (node (lf 3424597) (lf 118753161936944) (lf 3424597) (lf 3424597))) (node (node (lf 167133284016174) (lf 918829991696367662) (lf 167133284016174) (lf 167133284016174)) (node (lf 119311441748119) (lf 101165472088072) (lf 119311441748119) (lf 119311441748119)) (node (lf 138554908754148) (lf 1062931982679457800) (lf 138554908754148) (lf 138554908754148)) (node (lf 15033983120) (lf 135247849717828) (lf 15033983120) (lf 15033983120))))) (node (node (node (node (lf 1597575) (lf 109962102767688) (lf 1062958370958999622) (lf 1597575)) (node (lf 64324987297813) (lf 963870386016665654) (lf 64324987297813) (lf 64324987297813)) (node (lf 123709622509769) (lf 17181138952) (lf 123709622509769) (lf 123709622509769)) (node (lf 1144050111280365782) (lf 1107986671322202120) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 918828891648401540) (lf 963877534855512118) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1548443) (lf 9371846803936382615596) (lf 1548443) (lf 1548443)) (node (lf 1892581) (lf 1130538756467507222) (lf 1892581) (lf 1892581)) (node (lf 141304224686273) (lf 972855590743834638) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 972878684850667668) (lf 1144031961552699459) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1630279) (lf 1135006070466052148) (lf 1630279) (lf 1630279)) (node (lf 7449976939) (lf 130852286480432) (lf 7449976939) (lf 7449976939)) (node (lf 3391797) (lf 140748494602276) (lf 3391797) (lf 3391797))) (node (node (lf 26941055082509) (lf 15033958544) (lf 26941055082509) (lf 26941055082509)) (node (lf 129756131049612) (lf 1144024264971288648) (lf 129756131049612) (lf 129756131049612)) (node (lf 16040911023) (lf 134150821412944) (lf 16040911023) (lf 16040911023)) (node (lf 3309929) (lf 140753058463792) (lf 3309929) (lf 3309929)))) (node (node (node (lf 4630814725) (lf 139648178307139) (lf 1044953867785797712) (lf 4630814725)) (node (lf 9002839869819446395028) (lf 1080973871933161544) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1810635) (lf 1071941932861472780) (lf 1810635) (lf 1810635)) (node (lf 1693418338862825528) (lf 1107994367903711240) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 1187982) (lf 12885590083) (lf 1187982) (lf 1187982)) (node (lf 8389107765) (lf 7527082325669036064814) (lf 8389107765) (lf 8389107765)) (node (lf 7315726437) (lf 1130531060825522212) (lf 7315726437) (lf 7315726437)) (node (lf 3449251) (lf 1098959680724041748) (lf 3449251) (lf 3449251))) (node (node (lf 1351717) (lf 98966248226868) (lf 1351717) (lf 1351717)) (node (lf 48933703852103) (lf 1144019870683217974) (lf 48933703852103) (lf 48933703852103)) (node (lf 62129722466349) (lf 1062950677531951160) (lf 62129722466349) (lf 62129722466349)) (node (lf 3522875) (lf 1153051257985663012) (lf 3522875) (lf 3522875))) (node (node (lf 1062952877763674252) (lf 131951059927124) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1513271052884082760) (lf 1144037464345657420) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 13577312604388730732592) (lf 1099005862830047336) (lf 13577312604388730732592) (lf 13577312604388730732592)) (node (lf 3424633) (lf 891813886658396216) (lf 3424633) (lf 3424633)))) (node (node (node (lf 11208351879) (lf 1080958479508570156) (lf 1108019656671526992) (lf 11208351879)) (node (lf 101717107859607) (lf 1135024764043100246) (lf 101717107859607) (lf 101717107859607)) (node (lf 761941) (lf 1062934733740933134) (lf 761941) (lf 761941)) (node (lf 14020088513050138345532) (lf 1099005860212703240) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 99516071190675) (lf 139651064529022) (lf 99516071190675) (lf 99516071190675)) (node (lf 1040447) (lf 9298059828740921819182) (lf 1040447) (lf 1040447)) (node (lf 1892455) (lf 1130512369261789222) (lf 1892455) (lf 1892455)) (node (lf 3391773) (lf 747680006884605974) (lf 3391773) (lf 3391773))) (node (node (lf 10847144912193109418018) (lf 918828891647868972) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 99135754527527676485877828) (lf 918844288031883336) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 139104127393965) (lf 138004547862596) (lf 139104127393965) (lf 139104127393965)) (node (lf 3244363) (lf 9076861025044543668262) (lf 3244363) (lf 3244363))) (node (node (lf 91277957943849737030778894) (lf 900814493675225132) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 102762974726248130400632852) (lf 10402881584) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16577880275) (lf 78070694395912) (lf 16577880275) (lf 16577880275)) (node (lf 3506559) (lf 972886377069330500) (lf 3506559) (lf 3506559)))) (node (node (node (lf 7453250302387237781643) (lf 1144009973803499566) (lf 1153056760375722092) (lf 7453250302387237781643)) (node (lf 12416639157) (lf 810742496564248620) (lf 12416639157) (lf 12416639157)) (node (lf 17114587351) (lf 140747891441684) (lf 17114587351) (lf 17114587351)) (node (lf 115457101795695841518534718) (lf 891789697402585100) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 118207768879239) (lf 123158994116684) (lf 118207768879239) (lf 118207768879239)) (node (lf 565315) (lf 963875885453852724) (lf 565315) (lf 565315)) (node (lf 16040911047) (lf 140754334040102) (lf 16040911047) (lf 16040911047)) (node (lf 3227943) (lf 9076861016248450646038) (lf 3227943) (lf 3227943))) (node (node (lf 127555698213028) (lf 98965710864436) (lf 127555698213028) (lf 127555698213028)) (node (lf 1663115) (lf 138551351017556) (lf 1663115) (lf 1663115)) (node (lf 13503584177088541573166) (lf 1071965573368102982) (lf 13503584177088541573166) (lf 13503584177088541573166)) (node (lf 3424599) (lf 17180426288) (lf 3424599) (lf 3424599))) (node (node (lf 7717969971) (lf 1080959578282000430) (lf 7717969971) (lf 7717969971)) (node (lf 135804250415255) (lf 108862053597192) (lf 135804250415255) (lf 135804250415255)) (node (lf 138554908639412) (lf 90165322481672) (lf 138554908639412) (lf 138554908639412)) (node (lf 131954482741360) (lf 1071975465952673860) (lf 131954482741360) (lf 131954482741360)))))) (node (node (node (node (node (lf 286739) (lf 139651064135806) (lf 1071984262045827140) (lf 286739)) (node (lf 16308953267) (lf 900818891721736244) (lf 16308953267) (lf 16308953267)) (node (lf 8191327264458147414166) (lf 138003205521416) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8523800663) (lf 4563795976) (lf 8523800663) (lf 8523800663))) (node (node (lf 5167751181) (lf 123157383241780) (lf 5167751181) (lf 5167751181)) (node (lf 12953526453) (lf 1008906383632285740) (lf 12953526453) (lf 12953526453)) (node (lf 123709958095064) (lf 137998776008726) (lf 123709958095064) (lf 123709958095064)) (node (lf 9445881521099734106302) (lf 1107962482066587660) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 963853893275631750) (lf 1144026468625399884) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1663171) (lf 7527172400960118521908) (lf 1663171) (lf 1663171)) (node (lf 1908841) (lf 16844881968) (lf 1908841) (lf 1908841)) (node (lf 3457325) (lf 747687701318516772) (lf 3457325) (lf 3457325))) (node (node (lf 3154485291) (lf 105565331259446) (lf 3154485291) (lf 3154485291)) (node (lf 59928820162629) (lf 1144031965982212182) (lf 59928820162629) (lf 59928820162629)) (node (lf 140203907735783) (lf 1130538759688732742) (lf 140203907735783) (lf 140203907735783)) (node (lf 3440987) (lf 118753162035248) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1597587) (lf 13087473748) (lf 8560262136579375169606) (lf 1597587)) (node (lf 93091568025198314593222676) (lf 109964048924744) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 123159866687640) (lf 738675560435449868) (lf 123159866687640) (lf 123159866687640)) (node (lf 7986913385) (lf 129749620391944) (lf 7986913385) (lf 7986913385))) (node (node (lf 96216999387275) (lf 1144014371850010678) (lf 96216999387275) (lf 96216999387275)) (node (lf 2056383) (lf 123156845723692) (lf 2056383) (lf 2056383)) (node (lf 1925351) (lf 828752501791981604) (lf 1925351) (lf 1925351)) (node (lf 1157564759124213952) (lf 738671708118220820) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 1269899) (lf 139653010448510) (lf 1269899) (lf 1269899)) (node (lf 14430052551) (lf 1144037462735044660) (lf 14430052551) (lf 14430052551)) (node (lf 16040943819) (lf 138005219033136) (lf 16040943819) (lf 16040943819)) (node (lf 3408183) (lf 972867685371740196) (lf 3408183) (lf 3408183))) (node (node (lf 90673421238059478307651620) (lf 123158725263432) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 13624729743) (lf 1135030264822464584) (lf 13624729743) (lf 13624729743)) (node (lf 62129856946257) (lf 17181925456) (lf 62129856946257) (lf 62129856946257)) (node (lf 3285391) (lf 1099009158747635760) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1105927) (lf 819749701120606252) (lf 140751984590928) (lf 1105927)) (node (lf 31339772796951) (lf 123158993764428) (lf 31339772796951) (lf 31339772796951)) (node (lf 2056415) (lf 738675560569667598) (lf 2056415) (lf 2056415)) (node (lf 1040507) (lf 130849266335752) (lf 1040507) (lf 1040507))) (node (node (lf 5570224147) (lf 15033958563) (lf 5570224147) (lf 5570224147)) (node (lf 12953559213) (lf 8855256906177794457646) (lf 12953559213) (lf 12953559213)) (node (lf 7315693605) (lf 1098968479434702884) (lf 7315693605) (lf 7315693605)) (node (lf 3211529) (lf 1098959680724140052) (lf 3211529) (lf 3211529))) (node (node (lf 11611185285) (lf 10201727060) (lf 11611185285) (lf 11611185285)) (node (lf 57729259986953) (lf 9371846809433940754486) (lf 57729259986953) (lf 57729259986953)) (node (lf 132507057873069) (lf 1130538758749208632) (lf 132507057873069) (lf 132507057873069)) (node (lf 3227973) (lf 140748628820006) (lf 3227973) (lf 3227973))) (node (node (lf 34637904994343) (lf 1135024763506229334) (lf 34637904994343) (lf 34637904994343)) (node (lf 7718215763) (lf 138553498501204) (lf 7718215763) (lf 7718215763)) (node (lf 1153054011731837160) (lf 1071986464089030764) (lf 1153054011731837160) (lf 1153054011731837160)) (node (lf 3391869) (lf 1107986671322398776) (lf 3391869) (lf 3391869)))) (node (node (node (lf 145136138895364) (lf 810743601377476654) (lf 9003083083436616695896) (lf 145136138895364)) (node (lf 135801968320663) (lf 1135039057694261360) (lf 135801968320663) (lf 135801968320663)) (node (lf 16980386013) (lf 738675560972320788) (lf 16980386013) (lf 16980386013)) (node (lf 141304224653501) (lf 1108015258624950280) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 98966046916740) (lf 963880277192015939) (lf 98966046916740) (lf 98966046916740)) (node (lf 17114325175) (lf 123156979941422) (lf 17114325175) (lf 17114325175)) (node (lf 7986864231) (lf 1044926383417786406) (lf 7986864231) (lf 7986864231)) (node (lf 3359007) (lf 828744800177422358) (lf 3359007) (lf 3359007))) (node (node (lf 11745419399) (lf 1144008873016803372) (lf 11745419399) (lf 11745419399)) (node (lf 15570903238) (lf 1135017070146060360) (lf 15570903238) (lf 15570903238)) (node (lf 9298226494919463764140) (lf 135250333057092) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 3178833) (lf 1062950674377408560) (lf 3178833) (lf 3178833))) (node (node (lf 1071961176664260774) (lf 1080958478770372652) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 65426915254343) (lf 137998775795720) (lf 65426915254343) (lf 65426915254343)) (node (lf 7852679253) (lf 1044916484389896200) (lf 7852679253) (lf 7852679253)) (node (lf 100066498052150) (lf 1107994367903711300) (lf 100066498052150) (lf 100066498052150))))) (node (node (node (node (lf 1138821) (lf 98966986489908) (lf 1099008059235991620) (lf 1138821)) (node (lf 31339638579237) (lf 1080962876816883764) (lf 31339638579237) (lf 31339638579237)) (node (lf 9076798001593970114710) (lf 138004547862536) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 140204310421719) (lf 127550328537096) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 112709673787525) (lf 1135006073083625524) (lf 112709673787525) (lf 112709673787525)) (node (lf 499755) (lf 1080969475228827692) (lf 499755) (lf 499755)) (node (lf 140752589652184) (lf 891797948437413910) (lf 140752589652184) (lf 140752589652184)) (node (lf 141304359002353) (lf 9076861010750892507148) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 963870385950048390) (lf 131948912214083) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 46734143692805) (lf 9298059832039456702516) (lf 46734143692805) (lf 46734143692805)) (node (lf 16175145191) (lf 16844980272) (lf 16175145191) (lf 16175145191)) (node (lf 3457327) (lf 891802890870849572) (lf 3457327) (lf 3457327))) (node (node (lf 11745452171) (lf 123157517303862) (lf 11745452171) (lf 11745452171)) (node (lf 100344827939109294114947140) (lf 1135039060378615920) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 140203907735727) (lf 138003205521488) (lf 140203907735727) (lf 140203907735727)) (node (lf 3162467) (lf 134148203872304) (lf 3162467) (lf 3162467)))) (node (node (node (lf 1409359877) (lf 15033983128) (lf 1153040265150922822) (lf 1409359877)) (node (lf 134702591025317) (lf 15033958552) (lf 134702591025317) (lf 134702591025317)) (node (lf 761939) (lf 85221546950668) (lf 761939) (lf 761939)) (node (lf 7986815033) (lf 17180426248) (lf 7986815033) (lf 7986815033))) (node (node (lf 11745239183) (lf 109964049014856) (lf 11745239183) (lf 11745239183)) (node (lf 1400987) (lf 1080987067414872108) (lf 1400987) (lf 1400987)) (node (lf 1990891) (lf 1130512369127571492) (lf 1990891) (lf 1990891)) (node (lf 3187075) (lf 1071938082557001748) (lf 3187075) (lf 3187075))) (node (node (lf 1288081174635397134) (lf 1135039055815114819) (lf 1288081174635397134) (lf 1288081174635397134)) (node (lf 14430036103) (lf 900825490804768822) (lf 14430036103) (lf 14430036103)) (node (lf 1941613) (lf 891813891691561016) (lf 1941613) (lf 1941613)) (node (lf 3227961) (lf 1098968476817162276) (lf 3227961) (lf 3227961))) (node (node (lf 130303739125925) (lf 112159850397772) (lf 130303739125925) (lf 130303739125925)) (node (lf 130856783528134) (lf 9372081006510169096264) (lf 130856783528134) (lf 130856783528134)) (node (lf 62129856716849) (lf 1071975468972752984) (lf 62129856716849) (lf 62129856716849)) (node (lf 3457393) (lf 140753863868464) (lf 3457393) (lf 3457393)))) (node (node (node (lf 4764803079) (lf 900814488306475052) (lf 1108013059601662032) (lf 4764803079)) (node (lf 65424767508503) (lf 117657945423956) (lf 65424767508503) (lf 65424767508503)) (node (lf 1728667) (lf 828747553117241358) (lf 1728667) (lf 1728667)) (node (lf 2089211) (lf 1044953867785797640) (lf 2089211) (lf 2089211))) (node (node (lf 14161436819) (lf 131954281152579) (lf 14161436819) (lf 14161436819)) (node (lf 16980091053) (lf 105564793897006) (lf 16980091053) (lf 16980091053)) (node (lf 15906709733) (lf 140748495478820) (lf 15906709733) (lf 15906709733)) (node (lf 3326217) (lf 9076861015148939018260) (lf 3326217) (lf 3326217))) (node (node (lf 15369281669) (lf 138548666826876) (lf 15369281669) (lf 15369281669)) (node (lf 57730333745221) (lf 1008923976489680950) (lf 57730333745221) (lf 57730333745221)) (node (lf 132507057823949) (lf 10402529348) (lf 132507057823949) (lf 132507057823949)) (node (lf 3162439) (lf 891803991053746214) (lf 3162439) (lf 3162439))) (node (node (lf 61026184060943) (lf 139653010292862) (lf 61026184060943) (lf 61026184060943)) (node (lf 16309182611) (lf 1135030265761988694) (lf 16309182611) (lf 16309182611)) (node (lf 140753663525096) (lf 1099009161364930670) (lf 140753663525096) (lf 140753663525096)) (node (lf 3506557) (lf 9076861034940148318264) (lf 3506557) (lf 3506557)))) (node (node (node (lf 145140366778374) (lf 900815593925050414) (lf 1153051262549065832) (lf 145140366778374)) (node (lf 9076626847213796245654) (lf 7527055302971760164908) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8523604055) (lf 1130504671472320532) (lf 8523604055) (lf 8523604055)) (node (lf 9445872513900345000124) (lf 7969732107153134878732) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 5838659603) (lf 1135017065582231619) (lf 5838659603) (lf 5838659603)) (node (lf 141300197728441) (lf 1135030263077634094) (lf 141300197728441) (lf 141300197728441)) (node (lf 7986798631) (lf 1071947981182058534) (lf 7986798631) (lf 7986798631)) (node (lf 3178789) (lf 1062931982679834646) (lf 3178789) (lf 3178789))) (node (node (lf 127005875364007) (lf 123156980432942) (lf 127005875364007) (lf 127005875364007)) (node (lf 7181279307) (lf 123158994092108) (lf 7181279307) (lf 7181279307)) (node (lf 69826572574823) (lf 108862053679174) (lf 69826572574823) (lf 69826572574823)) (node (lf 3342673) (lf 140749836845104) (lf 3342673) (lf 3342673))) (node (node (lf 62125695688749) (lf 819750799894036526) (lf 62125695688749) (lf 62125695688749)) (node (lf 103366625961301253300994070) (lf 137999849668616) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 68727329169461) (lf 891795194289242120) (lf 68727329169461) (lf 68727329169461)) (node (lf 112163273441356) (lf 129749620490308) (lf 112163273441356) (lf 112163273441356))))) (node (node (node (node (lf 1138823) (lf 12886237336) (lf 140753863868484) (lf 1138823)) (node (lf 31339638464533) (lf 900819991233364022) (lf 31339638464533) (lf 31339638464533)) (node (lf 5973401673) (lf 138005084798984) (lf 5973401673) (lf 5973401673)) (node (lf 140204310323383) (lf 101159633616904) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 918813498284261508) (lf 900827140072210486) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1564861) (lf 1008916279237083180) (lf 1564861) (lf 1564861)) (node (lf 876647) (lf 1130531059885998102) (lf 876647) (lf 876647)) (node (lf 141304358904001) (lf 828740402130911246) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 119309428007061) (lf 123159665205334) (lf 119309428007061) (lf 119309428007061)) (node (lf 97926681079912863791333380) (lf 9298077846437966217268) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16175145161) (lf 138004279394352) (lf 16175145161) (lf 16175145161)) (node (lf 3244337) (lf 1071946878650023972) (lf 3244337) (lf 3244337))) (node (node (lf 1417261) (lf 112163072114764) (lf 1417261) (lf 1417261)) (node (lf 100344827939109294114897932) (lf 123158724771912) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16040943791) (lf 138004547862608) (lf 16040943791) (lf 16040943791)) (node (lf 3342691) (lf 1098997064119550000) (lf 3342691) (lf 3342691)))) (node (node (node (lf 4630618117) (lf 138548666662979) (lf 9076861042636729712710) (lf 4630618117)) (node (lf 6936804533563976614036) (lf 918844285347528776) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12765696389844770111562) (lf 972862741059141644) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 7852466233) (lf 1062958370958917640) (lf 7852466233) (lf 7852466233))) (node (node (lf 9731948684) (lf 112163071557699) (lf 9731948684) (lf 9731948684)) (node (lf 1548349) (lf 9372080991117006307372) (lf 1548349) (lf 1548349)) (node (lf 1990819) (lf 972867689868099620) (lf 1990819) (lf 1990819)) (node (lf 3293443) (lf 891794094777991188) (lf 3293443) (lf 3293443))) (node (node (lf 1368227) (lf 1144052852273938499) (lf 1368227) (lf 1368227)) (node (lf 48933166964805) (lf 123158188703798) (lf 48933166964805) (lf 48933166964805)) (node (lf 62129722662989) (lf 972878684984377400) (lf 62129722662989) (lf 62129722662989)) (node (lf 3391803) (lf 8781695104366632828964) (lf 3391803) (lf 3391803))) (node (node (lf 846771849111306380) (lf 1144026465202847820) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 130856783495310) (lf 8855401037858544992332) (lf 130856783495310) (lf 130856783495310)) (node (lf 62129454063665) (lf 1130533264412213352) (lf 62129454063665) (lf 62129454063665)) (node (lf 3252619) (lf 1062950674377506872) (lf 3252619) (lf 3252619)))) (node (node (node (lf 4764917767) (lf 123156845396003) (lf 1108015258624950352) (lf 4764917767)) (node (lf 93696104730989123407855638) (lf 139648178307156) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1810525) (lf 137998239399950) (lf 1810525) (lf 1810525)) (node (lf 14020088513050675347548) (lf 140751984590856) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 5704425477) (lf 138551552901244) (lf 5704425477) (lf 5704425477)) (node (lf 8523341879) (lf 900815588623450158) (lf 8523341879) (lf 8523341879)) (node (lf 15906676901) (lf 91269867536422) (lf 15906676901) (lf 15906676901)) (node (lf 3162391) (lf 738672805482364950) (lf 3162391) (lf 3162391))) (node (node (lf 8412526040113556504708) (lf 819749699845537836) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 48933703852041) (lf 1135030263614505014) (lf 48933703852041) (lf 48933703852041)) (node (lf 132507057627309) (lf 127553751547972) (lf 132507057627309) (lf 132507057627309)) (node (lf 3342663) (lf 1098969576328790054) (lf 3342663) (lf 3342663))) (node (node (lf 91276186993368266130636814) (lf 810742501127651372) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 64327135043605) (lf 1144046261780856944) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577896691) (lf 140754334695542) (lf 16577896691) (lf 16577896691)) (node (lf 3408255) (lf 1153055657374416952) (lf 3408255) (lf 3408255)))) (node (node (node (lf 9597722763) (lf 123158389964846) (lf 9076870070726705397868) (lf 9597722763)) (node (lf 3825655861) (lf 864790096044785708) (lf 3825655861) (lf 3825655861)) (node (lf 1843423) (lf 1044920335634071572) (lf 1843423) (lf 1843423)) (node (lf 14093884496544902529086) (lf 828739301813977100) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 100615582834835) (lf 112155823800387) (lf 100615582834835) (lf 100615582834835)) (node (lf 140750441922748) (lf 900825490670551092) (lf 140750441922748) (lf 140750441922748)) (node (lf 15638257863) (lf 1107976778201088038) (lf 15638257863) (lf 15638257863)) (node (lf 3326245) (lf 1062931982679932950) (lf 3326245) (lf 3326245))) (node (node (lf 15637880999) (lf 105565197041716) (lf 15637880999) (lf 15637880999)) (node (lf 15772262603) (lf 117660629778516) (lf 15772262603) (lf 15772262603)) (node (lf 13503584177088541573222) (lf 1130531063107223622) (lf 13503584177088541573222) (lf 13503584177088541573222)) (node (lf 3539285) (lf 127550328700976) (lf 3539285) (lf 3539285))) (node (node (lf 167133284016172) (lf 95667712852014) (lf 167133284016172) (lf 167133284016172)) (node (lf 122610110881991) (lf 138001057775624) (lf 122610110881991) (lf 122610110881991)) (node (lf 1135041812513980596) (lf 90163174998024) (lf 1135041812513980596) (lf 1135041812513980596)) (node (lf 131951059927075) (lf 17180524612) (lf 131951059927075) (lf 131951059927075))))) (node (node (node (node (lf 1204363) (lf 109964250251336) (lf 1071965570347958342) (lf 1204363)) (node (lf 93089501971846011145191444) (lf 123157517369398) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 123709622509721) (lf 17181925384) (lf 123709622509721) (lf 123709622509721)) (node (lf 1144050111280365750) (lf 108856349327368) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 1171471) (lf 123157517459510) (lf 1171471) (lf 1171471)) (node (lf 2056381) (lf 918828887621337132) (lf 2056381) (lf 2056381)) (node (lf 1925349) (lf 747687708499165220) (lf 1925349) (lf 1925349)) (node (lf 141304224555201) (lf 1044913185855504398) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 972878684850667668) (lf 131956429054064) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 12027664485213765386246) (lf 1008923976355463220) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 109412288176133265261412394) (lf 138004682096688) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3424565) (lf 828752496758816804) (lf 3424565) (lf 3424565))) (node (node (lf 59926672416805) (lf 131954281414768) (lf 59926672416805) (lf 59926672416805)) (node (lf 1062970472097464460) (lf 1008923977697640520) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 17114718383) (lf 138005084799056) (lf 17114718383) (lf 17114718383)) (node (lf 3342697) (lf 1071986461069115440) (lf 3342697) (lf 3342697)))) (node (node (node (lf 10000375941) (lf 139651064201342) (lf 1062968266563715152) (lf 10000375941)) (node (lf 9002857884217955877012) (lf 1135017067461705800) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 2056413) (lf 1098963530625744908) (lf 2056413) (lf 2056413)) (node (lf 1693418338862694456) (lf 140750776483848) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 1187980) (lf 13087801428) (lf 1187980) (lf 1187980)) (node (lf 499757) (lf 1008905284254859310) (lf 499757) (lf 499757)) (node (lf 7852597349) (lf 1062939682415673380) (lf 7852597349) (lf 7852597349)) (node (lf 3482023) (lf 891794095449096212) (lf 3482023) (lf 3482023))) (node (node (lf 10773132750418740527108) (lf 100065759854646) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 57729796874311) (lf 7896107283534492270646) (lf 57729796874311) (lf 57729796874311)) (node (lf 68726792233005) (lf 1130533261190987832) (lf 68726792233005) (lf 68726792233005)) (node (lf 3350935) (lf 9003083054849314373668) (lf 3350935) (lf 3350935))) (node (node (lf 1062952877763625100) (lf 138548129792084) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 184725470322764) (lf 9298239989218691383372) (lf 184725470322764) (lf 184725470322764)) (node (lf 132507192107241) (lf 1130537662458789992) (lf 132507192107241) (lf 132507192107241)) (node (lf 3449251) (lf 972878680488017976) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13355835527) (lf 1080971124496269356) (lf 140753863868496) (lf 13355835527)) (node (lf 135802102669479) (lf 1144031963297857622) (lf 135802102669479) (lf 135802102669479)) (node (lf 8389369933) (lf 1071941932995690510) (lf 8389369933) (lf 8389369933)) (node (lf 114852565098911132447113276) (lf 1108013059601661960) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 99516071190661) (lf 918844280247222307) (lf 99516071190661) (lf 99516071190661)) (node (lf 12953575607) (lf 9371846805035894243374) (lf 12953575607) (lf 12953575607)) (node (lf 7449944167) (lf 91269867634726) (lf 7449944167) (lf 7449944167)) (node (lf 3440925) (lf 82468741185558) (lf 3440925) (lf 3440925))) (node (node (lf 10847144907794593103878) (lf 94567664353324) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 99135754527527676485861384) (lf 109964048367688) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 9298240007368016167116) (lf 130852286480452) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3391821) (lf 1153051258119880742) (lf 3391821) (lf 3391821))) (node (node (lf 96218744414351) (lf 918828892184739884) (lf 96218744414351) (lf 96218744414351)) (node (lf 102762974708232082422267924) (lf 85221546491912) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16577880243) (lf 1062927584632881160) (lf 16577880243) (lf 16577880243)) (node (lf 3539327) (lf 1044943972181000260) (lf 3539327) (lf 3539327)))) (node (node (node (lf 1155085) (lf 819754099167117364) (lf 9076897093423981297774) (lf 1155085)) (node (lf 101717107974297) (lf 1008905284120641580) (lf 101717107974297) (lf 101717107974297)) (node (lf 2089183) (lf 1130493676490096662) (lf 2089183) (lf 2089183)) (node (lf 141304358953199) (lf 1044912086343876620) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 118209782161559) (lf 1080976073842098252) (lf 118209782161559) (lf 118209782161559)) (node (lf 581699) (lf 123158188687412) (lf 581699) (lf 581699)) (node (lf 16040911015) (lf 101165472088112) (lf 16040911015) (lf 16040911015)) (node (lf 3309863) (lf 9076870023447705403414) (lf 3309863) (lf 3309863))) (node (node (lf 15570616484) (lf 963869285968166964) (lf 15570616484) (lf 15570616484)) (node (lf 15772246155) (lf 139650862661716) (lf 15772246155) (lf 15772246155)) (node (lf 13503584177088541540398) (lf 1130534361642156102) (lf 13503584177088541540398) (lf 13503584177088541540398)) (node (lf 3490135) (lf 108857020432432) (lf 3490135) (lf 3490135))) (node (node (lf 12282405043) (lf 1135002773810544686) (lf 12282405043) (lf 12282405043)) (node (lf 135804116164807) (lf 138001997414408) (lf 135804116164807) (lf 135804116164807)) (node (lf 2023543) (lf 91264028819464) (lf 2023543) (lf 2023543)) (node (lf 138549405024380) (lf 1098997064119550020) (lf 138549405024380) (lf 138549405024380)))))) (node (node (node (node (node (lf 548883) (lf 94568939978796) (lf 1099005860212703300) (lf 548883)) (node (lf 16308920467) (lf 918833290231250996) (lf 16308920467) (lf 16308920467)) (node (lf 9076798002144061571222) (lf 127553751547912) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8523800631) (lf 108856349163528) (lf 8523800631) (lf 8523800631))) (node (node (lf 95117487743115) (lf 123157382455348) (lf 95117487743115) (lf 95117487743115)) (node (lf 106115288703129) (lf 900825490133680172) (lf 106115288703129) (lf 106115288703129)) (node (lf 1153045214564942040) (lf 1130504671606538262) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 9445881521099733975230) (lf 140746884251660) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 963870386017198226) (lf 117653516222531) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 1728707) (lf 900818887158333492) (lf 1728707) (lf 1728707)) (node (lf 7584161895) (lf 108862053597232) (lf 7584161895) (lf 7584161895)) (node (lf 3506477) (lf 747687703466000420) (lf 3506477) (lf 3506477))) (node (node (lf 11745468587) (lf 900819990696493110) (lf 11745468587) (lf 11745468587)) (node (lf 44535388872717) (lf 131956429291632) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175194343) (lf 140750777180230) (lf 16175194343) (lf 16175194343)) (node (lf 3490139) (lf 127550328799280) (lf 3490139) (lf 3490139)))) (node (node (node (lf 7158066364012550996100) (lf 117657945423939) (lf 8707836089169320017990) (lf 7158066364012550996100)) (node (lf 134702322573477) (lf 112163072180300) (lf 134702322573477) (lf 134702322573477)) (node (lf 119311374549144) (lf 747682759690207244) (lf 119311374549144) (lf 119311374549144)) (node (lf 7986913369) (lf 130849266237448) (lf 7986913369) (lf 7986913369))) (node (node (lf 9731956875) (lf 1144014369366499382) (lf 9731956875) (lf 9731956875)) (node (lf 1466539) (lf 1080958476085788716) (lf 1466539) (lf 1466539)) (node (lf 1990887) (lf 90170355908644) (lf 1990887) (lf 1990887)) (node (lf 1157564758318907584) (lf 9002749779680795328532) (lf 1157564758318907584) (lf 1157564758318907584))) (node (node (lf 172045) (lf 139653010145347) (lf 172045) (lf 172045)) (node (lf 13490512007) (lf 9298239976024551850036) (lf 13490512007) (lf 13490512007)) (node (lf 16040943787) (lf 17181138992) (lf 16040943787) (lf 16040943787)) (node (lf 3424567) (lf 1044925280483409956) (lf 3424567) (lf 3424567))) (node (node (lf 90673421238059478307651596) (lf 1080973871396290632) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 16040681615) (lf 1144037464077221960) (lf 16040681615) (lf 16040681615)) (node (lf 62129856946225) (lf 1044953871208480856) (lf 62129856946225) (lf 62129856946225)) (node (lf 3342703) (lf 1108016358136594480) (lf 3342703) (lf 3342703)))) (node (node (node (lf 1006706695) (lf 105564660326444) (lf 1062977062656868432) (lf 1006706695)) (node (lf 65424767508531) (lf 1080976070956417100) (lf 65424767508531) (lf 65424767508531)) (node (lf 1826971) (lf 747682759824424974) (lf 1826971) (lf 1826971)) (node (lf 1007731) (lf 134148203872264) (lf 1007731) (lf 1007731))) (node (node (lf 10134659219) (lf 15033958467) (lf 10134659219) (lf 10134659219)) (node (lf 16980123837) (lf 9371765740242601426990) (lf 16980123837) (lf 16980123837)) (node (lf 7852564549) (lf 1130537657895387172) (lf 7852564549) (lf 7852564549)) (node (lf 3227913) (lf 9002983966861419020308) (lf 3227913) (lf 3227913))) (node (node (lf 15369347237) (lf 117657945899094) (lf 15369347237) (lf 15369347237)) (node (lf 48933703852101) (lf 1008918478931460150) (lf 48933703852101) (lf 48933703852101)) (node (lf 139104127639757) (lf 140754334187576) (lf 139104127639757) (lf 139104127639757)) (node (lf 3260741) (lf 9002839861568947552294) (lf 3260741) (lf 3260741))) (node (node (lf 26941189316623) (lf 1144031962760986710) (lf 26941189316623) (lf 26941189316623)) (node (lf 5704933395) (lf 139653010145364) (lf 5704933395) (lf 5704933395)) (node (lf 132507124990184) (lf 1130534364192292972) (lf 132507124990184) (lf 132507124990184)) (node (lf 3416479) (lf 140749837041720) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1188989884648439812) (lf 819750800632234030) (lf 1153056759033544792) (lf 1188989884648439812)) (node (lf 7010591510958326464662) (lf 1144046256949018736) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16980353229) (lf 1130493676355878932) (lf 16980353229) (lf 16980353229)) (node (lf 139104664527037) (lf 140753326931976) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 98966248267908) (lf 963880284506996808) (lf 98966248267908) (lf 98966248267908)) (node (lf 17114325167) (lf 1080959575597416494) (lf 17114325167) (lf 17114325167)) (node (lf 7449927751) (lf 1130531060959739942) (lf 7449927751) (lf 7449927751)) (node (lf 3408159) (lf 891795194289618966) (lf 3408159) (lf 3408159))) (node (node (lf 12282290311) (lf 900815592649981998) (lf 12282290311) (lf 12282290311)) (node (lf 127557845983430) (lf 1144024269400817736) (lf 127557845983430) (lf 127557845983430)) (node (lf 9298240007367613317292) (lf 138005219033156) (lf 9298240007367613317292) (lf 9298240007367613317292)) (node (lf 3211601) (lf 1071957873766367280) (lf 3211601) (lf 3211601))) (node (node (lf 1071952929991475342) (lf 1135001674298916908) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 48934106488855) (lf 90170355646472) (lf 48934106488855) (lf 48934106488855)) (node (lf 8389566549) (lf 1098959680723648520) (lf 8389566549) (lf 8389566549)) (node (lf 12886237328) (lf 140750776483908) (lf 12886237328) (lf 12886237328))))) (node (node (node (node (lf 1204357) (lf 98966247596084) (lf 1108015258624950340) (lf 1204357)) (node (lf 64325255864371) (lf 1135006072345428020) (lf 64325255864371) (lf 64325255864371)) (node (lf 1777753) (lf 130852286480392) (lf 1777753) (lf 1777753)) (node (lf 140204310421687) (lf 130849266073608) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 112711552868493) (lf 1135006070465912884) (lf 112711552868493) (lf 112711552868493)) (node (lf 516147) (lf 1135012670757371948) (lf 516147) (lf 516147)) (node (lf 843877) (lf 85222218137622) (lf 843877) (lf 843877)) (node (lf 141304359002337) (lf 1153051256375050252) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 101715094462613) (lf 138549404860500) (lf 101715094462613) (lf 101715094462613)) (node (lf 55531042086981) (lf 9371846808334429126708) (lf 55531042086981) (lf 55531042086981)) (node (lf 15638257865) (lf 118757658394672) (lf 15638257865) (lf 15638257865)) (node (lf 3506479) (lf 90165322580004) (lf 3506479) (lf 3506479))) (node (node (lf 15772016811) (lf 1080963975791640630) (lf 15772016811) (lf 15772016811)) (node (lf 100344237589254090412032012) (lf 1144052856703139964) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16175194287) (lf 127553751547984) (lf 16175194287) (lf 16175194287)) (node (lf 3195235) (lf 135247849717808) (lf 3195235) (lf 3195235)))) (node (node (node (lf 2483101701) (lf 131952335323248) (lf 9076843028238220197958) (lf 2483101701)) (node (lf 134702591025301) (lf 131954281480304) (lf 134702591025301) (lf 134702591025301)) (node (lf 761931) (lf 891797947766325260) (lf 761931) (lf 761931)) (node (lf 7986683961) (lf 108857020432392) (lf 7986683961) (lf 7986683961))) (node (node (lf 11745222795) (lf 109964048269379) (lf 11745222795) (lf 11745222795)) (node (lf 2056363) (lf 1135030262943416364) (lf 2056363) (lf 2056363)) (node (lf 1925315) (lf 90170356006948) (lf 1925315) (lf 1925315)) (node (lf 3195139) (lf 1098959680723877908) (lf 3195139) (lf 3195139))) (node (node (lf 303139) (lf 1135039060579942512) (lf 303139) (lf 303139)) (node (lf 8486466154191170060422) (lf 918839889314283574) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 62129722712141) (lf 1130512370469748792) (lf 62129722712141) (lf 62129722712141)) (node (lf 3277113) (lf 1107975676206120996) (lf 3277113) (lf 3277113))) (node (node (lf 103915460010125) (lf 123158993698892) (lf 103915460010125) (lf 103915460010125)) (node (lf 122059348295822) (lf 123158993207372) (lf 122059348295822) (lf 122059348295822)) (node (lf 62129722695761) (lf 1130534362850115672) (lf 62129722695761) (lf 62129722695761)) (node (lf 3482023) (lf 140753998102576) (lf 3482023) (lf 3482023)))) (node (node (node (lf 2617368583) (lf 918828892922937388) (lf 140753058463824) (lf 2617368583)) (node (lf 65424633159703) (lf 15033630804) (lf 65424633159703) (lf 65424633159703)) (node (lf 2056395) (lf 85221681168398) (lf 2056395) (lf 2056395)) (node (lf 2056435) (lf 1062968266563715080) (lf 2056435) (lf 2056435))) (node (node (lf 7748434236364146507923) (lf 131954483134576) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1564735) (lf 963875885051199534) (lf 1564735) (lf 1564735)) (node (lf 16443580645) (lf 91269867372582) (lf 16443580645) (lf 16443580645)) (node (lf 3162383) (lf 9003083046053221351444) (lf 3162383) (lf 3162383))) (node (node (lf 99517413499013) (lf 139648178454654) (lf 99517413499013) (lf 99517413499013)) (node (lf 48933166948361) (lf 8855401025763917086774) (lf 48933166948361) (lf 48933166948361)) (node (lf 132507057823917) (lf 16844980292) (lf 132507057823917) (lf 132507057823917)) (node (lf 3211591) (lf 972868784883367974) (lf 3211591) (lf 3211591))) (node (node (lf 25841409253391) (lf 1135039057157390448) (lf 25841409253391) (lf 25841409253391)) (node (lf 1089988771729391762) (lf 1144037465016746070) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 1990771) (lf 1108016360619688046) (lf 1990771) (lf 1990771)) (node (lf 3539325) (lf 1153051259327840312) (lf 3539325) (lf 3539325)))) (node (node (node (lf 145140366778372) (lf 900827139535339566) (lf 1153055660595642472) (lf 145140366778372)) (node (lf 9076653869361651826838) (lf 1008901985585709100) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 778327) (lf 85222083821588) (lf 778327) (lf 778327)) (node (lf 9445872513899808129212) (lf 828739301008605196) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 5838659591) (lf 1144024267454660680) (lf 5838659591) (lf 5838659591)) (node (lf 106115624304824) (lf 1144037462332391470) (lf 106115624304824) (lf 106115624304824)) (node (lf 6912794663) (lf 1130534359494672422) (lf 6912794663) (lf 6912794663)) (node (lf 3195173) (lf 891795194960723990) (lf 3195173) (lf 3195173))) (node (node (lf 8486322024707295297670) (lf 1080959577745129518) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5167996939) (lf 1080976073640771660) (lf 5167996939) (lf 5167996939)) (node (lf 69826572574767) (lf 138001997496390) (lf 69826572574767) (lf 69826572574767)) (node (lf 3375445) (lf 108856349327408) (lf 3375445) (lf 3375445))) (node (node (lf 167129056133164) (lf 105564794454062) (lf 167129056133164) (lf 167129056133164)) (node (lf 103367511432038939215151126) (lf 10402267144) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 139104664576181) (lf 82468740972552) (lf 139104664576181) (lf 139104664576181)) (node (lf 13087408212) (lf 130849266335812) (lf 13087408212) (lf 13087408212))))) (node (node (node (node (lf 1204359) (lf 12886147139) (lf 972886377069412422) (lf 1204359)) (node (lf 64325255864357) (lf 918834389742878774) (lf 64325255864357) (lf 64325255864357)) (node (lf 5973385289) (lf 135250333057032) (lf 5973385289) (lf 5973385289)) (node (lf 140204310192311) (lf 891813885987192840) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 918828891648401546) (lf 918841538581725238) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 1548467) (lf 8855337969871575646252) (lf 1548467) (lf 1548467)) (node (lf 843843) (lf 1062934734277804054) (lf 843843) (lf 843843)) (node (lf 141304358772929) (lf 78070694838286) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 101165338640532) (lf 1080981565829988419) (lf 101165338640532) (lf 101165338640532)) (node (lf 97926681115941660810297348) (lf 123157382594612) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1080992019110461640) (lf 129752774836272) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3309873) (lf 1098968476816900132) (lf 3309873) (lf 3309873))) (node (node (lf 26941055131685) (lf 12886081620) (lf 26941055131685) (lf 26941055131685)) (node (lf 129757137707210) (lf 1080973869248577608) (lf 129757137707210) (lf 129757137707210)) (node (lf 17114718439) (lf 130852286480464) (lf 17114718439) (lf 17114718439)) (node (lf 3178857) (lf 1062977062656868400) (lf 3178857) (lf 3178857)))) (node (node (node (lf 2483200005) (lf 138551552573564) (lf 1153051260267364422) (lf 2483200005)) (node (lf 9002857885867424759972) (lf 109961364013128) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1827037) (lf 1044920335097200652) (lf 1827037) (lf 1827037)) (node (lf 7047159865) (lf 1071965570347876360) (lf 7047159865) (lf 7047159865))) (node (node (lf 9731948684) (lf 112163273834572) (lf 9731948684) (lf 9731948684)) (node (lf 4094074925) (lf 864790096179003438) (lf 4094074925) (lf 4094074925)) (node (lf 8929278100447367282850) (lf 1130522264732368932) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3350935) (lf 81369229721620) (lf 3350935) (lf 3350935))) (node (node (lf 1400995) (lf 94568201715756) (lf 1400995) (lf 1400995)) (node (lf 57729259987013) (lf 1080969475899916342) (lf 57729259987013) (lf 57729259987013)) (node (lf 68727060930637) (lf 1044936279022436408) (lf 68727060930637) (lf 68727060930637)) (node (lf 3440955) (lf 9003074047650059616292) (lf 3440955) (lf 3440955))) (node (node (lf 1062952877763674276) (lf 117657408553044) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 62127843418185) (lf 1080987069562355788) (lf 62127843418185) (lf 62127843418185)) (node (lf 13577312605488510992464) (lf 1071984265065775208) (lf 13577312605488510992464) (lf 13577312605488510992464)) (node (lf 3375481) (lf 1098979471933341752) (lf 3375481) (lf 3375481)))) (node (node (node (lf 4765048839) (lf 123156846370860) (lf 140753326932048) (lf 4765048839)) (node (lf 93696104703966975552176150) (lf 123159664853078) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 6241820749) (lf 1044920335231418382) (lf 6241820749) (lf 6241820749)) (node (lf 14020088513050675347516) (lf 1062977062656868360) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 5704687637) (lf 139650862964862) (lf 5704687637) (lf 5704687637)) (node (lf 516143) (lf 7896107279136445759534) (lf 516143) (lf 516143)) (node (lf 16443547813) (lf 137999849914406) (lf 16443547813) (lf 16443547813)) (node (lf 3277079) (lf 738672807629848598) (lf 3277079) (lf 3277079))) (node (node (lf 1368103) (lf 105564660170796) (lf 1368103) (lf 1368103)) (node (lf 57729796874249) (lf 1144037462869262390) (lf 57729796874249) (lf 57729796874249)) (node (lf 139104127590605) (lf 138004279394372) (lf 139104127590605) (lf 139104127590605)) (node (lf 3408201) (lf 8707908129171172032550) (lf 3408201) (lf 3408201))) (node (node (lf 91277957943850287122169894) (lf 819749700382408748) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 102762974726248130400632900) (lf 1144052858850623612) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16443662547) (lf 76970377445384) (lf 16443662547) (lf 16443662547)) (node (lf 3441023) (lf 1153056756886061112) (lf 3441023) (lf 3441023)))) (node (node (node (lf 11476770955) (lf 1080959579020197934) (lf 9076897092324469669996) (lf 11476770955)) (node (lf 171527639580724) (lf 7379508371979579588652) (lf 171527639580724) (lf 171527639580724)) (node (lf 17114603743) (lf 1062934734143586324) (lf 17114603743) (lf 17114603743)) (node (lf 14093884496544902398014) (lf 828739302619283468) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 118207768879251) (lf 963882476215304259) (lf 118207768879251) (lf 118207768879251)) (node (lf 140750441922744) (lf 918839889180065844) (lf 140750441922744) (lf 140750441922744)) (node (lf 15638257831) (lf 1130538757541249062) (lf 15638257831) (lf 15638257831)) (node (lf 3162407) (lf 1098960780235767830) (lf 3162407) (lf 3162407))) (node (node (lf 15637880997) (lf 900818891184865332) (lf 15637880997) (lf 15637880997)) (node (lf 13758980235) (lf 15033958484) (lf 13758980235) (lf 13758980235)) (node (lf 110621361578709332567834670) (lf 1062958374113345606) (lf 110621361578709332567834670) (lf 110621361578709332567834670)) (node (lf 3359063) (lf 130849266237488) (lf 3359063) (lf 3359063))) (node (node (lf 1466419) (lf 963865987970154542) (lf 1466419) (lf 1466419)) (node (lf 135804250415303) (lf 10402430984) (lf 135804250415303) (lf 135804250415303)) (node (lf 138554908754100) (lf 90164517175304) (lf 138554908754100) (lf 138554908754100)) (node (lf 131952335257712) (lf 1044953867785797700) (lf 131952335257712) (lf 131952335257712))))) (node (node (node (node (lf 1335435) (lf 112163273506892) (lf 1098987168514834502) (lf 1335435)) (node (lf 93091568025198314593337380) (lf 1080963976328511542) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 119311441666201) (lf 698136016963354636) (lf 119311441666201) (lf 119311441666201)) (node (lf 1144050111280234678) (lf 5369266184) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 3154239499) (lf 123157516673078) (lf 3154239499) (lf 3154239499)) (node (lf 1564851) (lf 1008918478260371500) (lf 1564851) (lf 1564851)) (node (lf 1990885) (lf 1130494776941264932) (lf 1990885) (lf 1990885)) (node (lf 141303419248833) (lf 1062927584633421838) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 118759605084310) (lf 131956429316208) (lf 118759605084310) (lf 118759605084310)) (node (lf 12027736542807803314182) (lf 8855401024664405458996) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16040960235) (lf 134150821412912) (lf 16040960235) (lf 16040960235)) (node (lf 3506485) (lf 891802890871013412) (lf 3506485) (lf 3506485))) (node (node (lf 59926672416781) (lf 138551351181436) (lf 59926672416781) (lf 59926672416781)) (node (lf 1062970472097464460) (lf 9298122893429356281928) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 9372026984762366017710) (lf 135250333057104) (lf 9372026984762366017710) (lf 9372026984762366017710)) (node (lf 3391851) (lf 1099008059235991600) (lf 3391851) (lf 3391851)))) (node (node (node (lf 11074117765) (lf 783720904101576748) (lf 1071975465952673872) (lf 11074117765)) (node (lf 9002857885867424645268) (lf 1144024266716463176) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1810587) (lf 1107970729880502284) (lf 1810587) (lf 1810587)) (node (lf 1693418338057388088) (lf 118753162035208) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 1204243) (lf 117660630409302) (lf 1204243) (lf 1204243)) (node (lf 8389107757) (lf 7379517380278345973806) (lf 8389107757) (lf 8389107757)) (node (lf 7047258181) (lf 1130533259848810532) (lf 7047258181) (lf 7047258181)) (node (lf 3514795) (lf 9002902902068126203924) (lf 3514795) (lf 3514795))) (node (node (lf 10773348923200854310916) (lf 12886147216) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 44535120453641) (lf 1008916279908171830) (lf 44535120453641) (lf 44535120453641)) (node (lf 110016382146554406048989228) (lf 1071957876786708536) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3547567) (lf 1153055656032239652) (lf 3547567) (lf 3547567))) (node (node (lf 1433647) (lf 139647641436244) (lf 1433647) (lf 1433647)) (node (lf 184725470322760) (lf 9372026965513663807564) (lf 184725470322760) (lf 184725470322760)) (node (lf 141303419363565) (lf 1108013062084804712) (lf 141303419363565) (lf 141303419363565)) (node (lf 3187075) (lf 1062950674377605176) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11208417415) (lf 1135001675037114412) (lf 140753998102608) (lf 11208417415)) (node (lf 135802102669463) (lf 131956428963952) (lf 135802102669463) (lf 135802102669463)) (node (lf 761933) (lf 1130534357884059662) (lf 761933) (lf 761933)) (node (lf 141304224719085) (lf 140753058463752) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 810731505810817156) (lf 918844286085726280) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12953575599) (lf 1008918478394589230) (lf 12953575599) (lf 12953575599)) (node (lf 7986815079) (lf 137999850012710) (lf 7986815079) (lf 7986815079)) (node (lf 3473693) (lf 1098960780235505686) (lf 3473693) (lf 3473693))) (node (node (lf 10847144912192639614982) (lf 123156846215212) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 128107668906183) (lf 963880284305670216) (lf 128107668906183) (lf 128107668906183)) (node (lf 9298240007368016167084) (lf 138004682096708) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3440973) (lf 9076897053841562697766) (lf 3440973) (lf 3440973))) (node (node (lf 105015105872015) (lf 94568201224236) (lf 105015105872015) (lf 105015105872015)) (node (lf 102762974726246480931749908) (lf 85221680726024) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16309182643) (lf 81368424022024) (lf 16309182643) (lf 16309182643)) (node (lf 13087473808) (lf 1062958370958917700) (lf 13087473808) (lf 13087473808)))) (node (node (node (lf 3020005387) (lf 105565197197364) (lf 1153056760509939822) (lf 3020005387)) (node (lf 12953526455) (lf 8855247897879028072492) (lf 12953526455) (lf 12953526455)) (node (lf 141302345490649) (lf 747682760361295894) (lf 141302345490649) (lf 141302345490649)) (node (lf 141304358953183) (lf 1062926485121794060) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 118209782145171) (lf 1135019264605519939) (lf 118209782145171) (lf 118209782145171)) (node (lf 614467) (lf 1080969475765698612) (lf 614467) (lf 614467)) (node (lf 16577781959) (lf 101163324604464) (lf 16577781959) (lf 16577781959)) (node (lf 3326247) (lf 1153052356557783062) (lf 3326247) (lf 3326247))) (node (node (lf 15570763942) (lf 123157383086132) (lf 15570763942) (lf 15570763942)) (node (lf 1679437) (lf 123159665180758) (lf 1679437) (lf 1679437)) (node (lf 140203907735787) (lf 1098987171132375110) (lf 140203907735787) (lf 140203907735787)) (node (lf 3277145) (lf 972886377069330480) (lf 3277145) (lf 3277145))) (node (node (lf 12148170899) (lf 1144009973065302062) (lf 12148170899) (lf 12148170899)) (node (lf 135804653068487) (lf 10402529288) (lf 135804653068487) (lf 135804653068487)) (node (lf 8523800691) (lf 891803990382395400) (lf 8523800691) (lf 8523800691)) (node (lf 138551552508028) (lf 1108004263508508740) (lf 138551552508028) (lf 138551552508028)))))))
set_option maxRecDepth 524288 in
private def p32309 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d0c3c786c30f7e44b28ead1571e0d44b617e91d51e5e13ac8968f0709ee04d4787816f037e07cc0f7853b062a3c828eac2fd09e647441fd8f070c3e188409884ef0b9e126428d8f2b0cfa3cc28e9c4f7026a0bf40b781bf1e1e3cc48e984e71e5619f430f83e30639474e17e832107c6187c339867d1e56146c2d38576a3a313dc09a826507f605bc30f81bf0ce63c3c798867d1e56146c2d384e70aed473e03491c580623c828a3c1310492451c03651bf9e463c948df8f1d238a05d478351c5a38a3c8a8e6c5c11e61472e0e3815ca37f013417e862f0c6a01b47988f2f1e5a1b3436584f30baa1cf43c487550dfa471c78391c904ca46fc76b51c985fa18848b483e31e56139c19051c785fa04c4277815f064209041f18620a38b01348e1c06d0d9a470639e875522ad46fe1f3831c87cb0bf427583e5064146f630f862109f20e528ddc7890df946e627c867d236f45a48dac4ad0b3d46ce8928796a36307240ae51af8abe46b625685f288170bec26383d1062d10262048441081546ae1e98316a353093c11f51a789d60fa419051a58f3601ac137c7890d9509b6136829f04dd08fe098823ea3470b8484246d18f6a1b428d0c4b3094e467e1fc832ea33b003c0058102a33704c40ae9199a28a01aa11fc4e300a6057a11dc23f052e08ea8cbc479064a100a8cac4730909464e23a8488a1d311f42c586828bf70b9c874410b887a10dc1728686820f042c00b81068bef0dcc1d745678bf6127c2fb45638ace12742b1519188ca1a64244518f8f961c163d78704a31b17a42f58b7aa31706140ec518980ea024a8c3c569075946161718266a30712d40135181818e04128bfc49b093a167a8bec445075d424e0ec8645212545ee39e879ca2f301d4059517788f2114a7c5c64d0c961a92311c5d50bf1187e30f84a70c45168e7c48f8b0b463e1a894c29322521f0a8bac13522e714040b7517188c6175a8b7c2df21dd123621b843b0759122e246843709151f763ee873b85261cfc39d516d84aa45ae3eb87278f7a1c9a8b4c4f90cfa18728b3c2df0b3d459603a8094a2c7049404a5161826e06240135137809a44da8afc24b02bd457616f82eea2b702ac05d5159809a00bc89b46ad8d861ab43a69154a2af13bc8aac2fd063d454e22383aea2a30bf402b8320a29f07f4159514d85360ab40da514b826a13f425b51498262093c032914782be451684b86c2a287032c1f983ce930311d41d7497ba28626042f3897aa28717a42f589bca28301a4377c6ef227f1f0436247158f6a1c5289ec50b02ba44ee84b87968ed71e243b551398f7e1c4289bc2fd063e44d6034874d0f7e1b0a3e8c7d10fa61dba899c18703c544c63e487738f7a1dca897c4b70c9e176c229512d85fa04c437b874d02be1824190512b827606d22ecc5d90be544a63e987328f771f2431e86bb8d761eea893c2fb062944963df874ca24710fc2288398827f04bc09f46578c86195a32ac6430ca944862068426a23f016c88d511d89e2145a88dc063075d026e327809aa2330bec25f83490629445e26985f28baf11d4242409b8bae114a04bc0c701c1003604b800d01354456326847b0c2e1a1a337c2bf0a7a196a217c64d05c211dc34b868709f20b1c232866f0a3e039a1cac47722290e461c8842f07294456326869722270b8434446b1a1ae1ba217cc4670cdd039e325866d0cde175426984b681c7038c00780e685ef0be414a82f68d5f002435886aea2231004882510f85ce1a2a886c77f0d91442e260813ea2130b94342510787ee0cba882c2650de9440e03c81dd016544062ea825f0c4143fe10282b298bf07f4134468b8c9a1a2a397c7a50e5d1e8e3df87a298bb317c62e84528e931e243a450fd8f821bba37ac5d50c411ade35b86f480f7049403d477f8f4a1dfa87dc46321f30dcc1cc50f7828a009a87ac13502dd43ce0638102a1e312b42fa50ef830e07a2876c59d076543ae14590bca1d3193423e859d0d11439e09a850302dd439634686951711438e16382f4a1c3438434b869316dd43865db869516d9437e3a386d38f4a1b4a3d0c7b50f411c862ea85f28d831b0439050dd8c9619ba86dc7c10e851dde3e987768e071f1c38150d98eee1f4c3e1477d8f161df286bc6bb0ef543563a487890de5434e233839ea1a31c743de86dc8d0b193434250cf8e861f043cc50cd8bd20aec32c50cb8a3e157a864c71d0f7a1f22863c18703c943162798516a187133c2fa84a70a2d1f1635f87cc8f5b13e430e46b98f8a14e435c87ab0b751ea63e887d30f511af635e87aca1470af485150c1a1161f0a85fc7d5211e42c285ec2c505dd42c615c90b0a1770a2c1775085850e421285cc13702720aca85bc187037542d61bb8452a1670a640f2509b8c86426a858c64308c217a432c46db8f8e1b6a857c143059206d238dc7c70e3542b6182830708a542ae20990a987860f6a853c3c307dd429629c81a6a147118429c865aa1430f3c229509f83f2095284ec283023d426e2308658a1331bb484bc7bf0ded1e36356878d0931424e8498678a12b0764849c7d90e1b1ebc38647098fa61c22848c0c7004d423e3e387c48dcb1f4c372508d8fb61bae3c586eaa1171f4c3e85089852e09a2843c285210b0b0c17746e1859206da35fc6bf0dc13a0673f8e710b4e3a02841c3790759) (ReplayFast.packedGroup 6 0x4714181832f07c605bc74980650d861efc36786d501e6000c05181cd239905be00283311e4e001c27a8f1d00c6467c28c8f2f06060cbc1f88479196632bc1d283ab08a6478c09a8cb3195e0ed40b781df03ba443c79884810cc2159c2ec86a505860aca1dacf31090219842ec826b05ba0b9435243b18762110c1da51f78f7e1b3a8fad13903e1474608991d0a3c304c48f04007800e3c8a2bcc5790dfe1cf43d351f38d26473e23b8488a387133c8f147338fa61ccc14946cb8dae1e943644007800a37ec19c8f20800b3c9c00291c323e601747498dfb00c23b5c0318f07008a3c3c8e78f2523e201b412786c50d963cbc3e087890e861bf48e5848f000d473e787835f026213d40e391cf0d961e2437e91cb02b213b427482411e5e3cac1fb861f0c42162c24f8516a3e701840318dfb008a01747498f071e3a3b5c1248f0f23e304c40e3806d228a05628f7c2e10d2a0bd28e1cf27238600128e5c1312395470e6fd91c5008a01ac366873d0eaa470a8eac5d50c35470e0228f2323aa05d48e151ed899a147c2de8560843308641ea80d8a3d7123c8aa431d85fa0c728e1cf23008a47ac02f8f07238637ea8f5cf23008a3c7476b8dfb238a01ac36587890dfa47b48f58f06a3db09248e951eb9dae016c0958e92800b00146fd51e985c2421a8e0c05723a6470437f51e7858a06d23a8c32107c6109a368c0a30da21d428f2c4490886100a8f1c6291e5907be3a187c100ae07ba8f0c15d03e644e689c86f6a3bf0a640f151cda39a3caa8eec7bf0da947461fd825f020d47261b983b2a25b04c4896453f8a3614fa8dfc22f01c546ee01e9090a33f13d4181835f233d441e25484ab004d199e17e824f234e474c331d1bb0ea515d61fe84528a330c0c279835f220d098e2739154800b3c9c1318004892711942eb43e5809a0f92131c493091e47442ba82631e5e12e48e491d10a3246fc7924263891e474424982630aeb3c1c025866284c701b436287c10e8604d425c91c923a2146479284f5060632cc6578f21098e3cb42ea84b70a3e148c333826121ce15d430e83ff05ce19fc344426184c2098c15946678972199c2f9451989ea0d7c28c51d9891e44da8e8cf23091e47628e4cf2909863c828dfc1750c5e3c723c7c7c10f1e12620f7c74f22ad01be00e8098800b3c9c00281ef237e3cbc0378f1d02ea3c1c098804b09da198e8e786cb0f121bf4331515f8262012c896c4ed22bd01be8968f25237e18bc797406d80da000403751bfa25a3c948e48f070096473c36287c10e8646fc0038f1ca39347448968f25237f133431a8f310cfe3cb289fc2fb00620c5a896c4f506be133428c41ef9e4e07bc00245198a32145a850c1950ac11ec603e80bc83df3c8c0f78f1d02ea3c1c8e2873189de44da0f7c04d238a01a4366873d0eaa475402691c500d21b2c3c487170e621b3439e87550d8a1f043a182fd099a04d427b87b1048205bc0df8f0f03de07cc0ca85a11e420c541bf8561095a147c79584e706423cc430491c91e5d1ec68e282fd099a1464790831506fe1ec479786291e5a3cc432f8cb1a35a15723d8d1c505fa133479083171e6219fc79685eb04ed19fe2ea865f0be514662e18f30800b3c9c794912d237e3c940028f070096146478e91cf0d961e2437e86c50f821d0c0258131000e3cbc276866382ba198c79581c91e1d001e79082fb00620c5c20583d3000e3cb41178ea48cc70eac74981c71e1d14668df8f25009601b436287c10e861b2c3c486fd009618bc31a8f311e5e3cb42ea84cf0a320904124857508023b5a28cc13109ea057c2748f2b0b8219f428b83250c3500168e881351e52001428c90e68c4702b405d457589ea18842ea8f2101863cb228ccf29237e3c9427a8303196618bc31a8f311e5e3cb426785d522d212dc0c783790a55072e1d580ba818b44fc3a140c38062102a003c03108163cb42678622800b09048df8f25026a13d4181862f0c6a3cc47978f2d04ca098413184cf0baa3b5c25b80491e1e01b436286cd0d861f0439e87bf0f1e1d0c3d386d5000a125c00380f3238a4772003c5d5196632bc05f80c11d4a478400383fd07fe114c29482b30462198c2fa40078baa0c0c30d867f06f24282002c5191e5e3cb42ea84cf1e6213d46598caf23be0f8c1fe83ff01e6001406280c323c2114c2928f2b000e169c65884990ba61ec43e387d50af215d40e584710ced478633085f2a3bf186c339867d1e56169c2ba51dd88260c5c79051bf89ea0c0c1af832f07f20fdc76b8f2f0092473c36286cd0d961b0c3e0873d0f121efc3c787a70dfa1b548df8f0723b704c4276824f02bd46fe27a830306be0cbc1fb8f2f07f23b5c8df824d23a146fe27a830306be0cbc1fb8f2f07f23b5c1f191bf23a305d478e51bf809218a40798f2d1e62001c00284cf0a2e16842e08f2b0a3613942ba85ff093144b67948f271e4646fc793804d238a01a436587890dfa44b412091d31e0e13dc366873d0eaa0bf48e88ed7234e3cbc8ec84e71e563cc433e85c102c60bf42cf84ad063a0f8c30d51d9a38a44da8e8c04d238a01a436587890dfa44b412091d31e0e1b3439e87a723a23cbc8ebc4eb226d474e09884ef02bd44b602691c500d21b3439e87a70eaa0bf48968ed7234e3cbc8e991d4a25b1b2c3c487170d9a1cf43d386c50f82)) (q (ReplayFast.packedGroup 6 0x47562e08516a3a713cc8ea51cd931e03c44e151c7826a009a8e2c48f224d470e2218484a3671da43a2474f8e9e45528d8ccab195a114a8d7c387224d46ae8f59126a34f433c8bd513ba27645ea8d0d17b097e00e43cc90db062d1c460278710a33f138c0ae517b897e142a8b9c4fb065d3cd62da85ad1e69455e331910ea2930e1c88c514380a24292851d0a321cd442e2208449075d439634f82f6a19b118c24450a5a1ce13bc0e390a38eaa1bfc0ae4f0f8bae11d47934ed788ea17da3e9c24102191f1e26685168f7f140c19747bd89ea0cba3dac09f0d5d1ece2eb84751e1d1ebe02b91c68f3f01248a4479d8096466a3cac4e31dad0ed625d83b48aef13e42bb4793857e42923c8c0470e211e2e02591ca8ccf015c3334789825e442a337c6430cdd10be21783948f0f1a4c872465d8c86197209ec12f02790506097814086270bec189431985f60c620b0c13102c10566098815886430bf4190415d826205720adc13102b519d632286748cf7191433d46778c8a19da3c2c64321451d8e32190cc8cb3190c32c432385fa0c8a32dc6430cb519e632286788e7f0d343ce46e38e7e1b8a39cc78b0e711cf63c587628d9b1cf436646b58f121ad23a9c7890ea51d863d787608eb31ef43ac471d8f7a1c7228ec7c70a391cde3e387368d671f1c359475d8f8e1d723adc7d30eb51c8e3e9872286e31ed41b847698f6a1da2355c7bf0d55174e3d985d28a3b1e7c28e44998f2a12623c1c79309311e063c88498886b1e1421a475b8f0210d239cc78708691cde3c1843486e31d6c1b842938e6e0a4a39ac73905251ace39a829280131acc00446ab8d56002235ac6b5001144f632f84d3235d4456256855e84c70144131511380c24682887c05723a50f961a183e4a2070c1c8a150e98c9a43a2873c05722ad0be632582f8a1370b7c85e4f318c9a444a797c05b2205033e09180ce8bc3193c2f04193826e064a341c64d0d051a1e32686868d131934344415582660552295c6510a5519b6325866c8cd7192c33546698c9619a2197c303065d082609c8208879f0c1c1e746718c9619c2796c2c121351d3623e874c83bf13fc0ef4f2b85ca4452794c06321cd08a615382a104d106f611482b2837306e414c81bc9e4f10ec1d9411b81a2046a3cec0390f393c9600e80929e4702b405c4f218a3e157278ec4371e1f10ec1d746ff8e7a1bfa783c3730739124627c84909daf04c40e485ab22793a4e28f90829bf746cc285474f8d5e1d3a657c44908191f061b983ac8f4f0fe421347718f8e1dc23cec2fb097e46aa36bc50104ba1bd233fc0c908a515de8da861a862f0bec18b415f8262057a248c67d0c350c7e02f813504ca45ca001c0031e1d0016269867e80071f046fd8005063e000c282817d00060d6403680031d260f8c36b8f2300c6000c1ac86cd0e7a32bc87381bf0f4e1e7428180030c623cb479885d522d21874795867309ba16ac2bb84910a1532be65780028daf000c1ac82fd09c2013436b8320995f0974749431f8f820c7c0018dfb000a1414657817c9d4b00b40354caf80c6000c1ac806d0d9a1cf46578e938c563cba657c7a7195d02be0578026863f37ec0028f23009a000c27082fd06b20c7a3e0c003000a18dc78e477b826246c23a8c3eb0e8710d43bd87bd0f091c4627191ca862b12fc26e85ab0a15001679280030a0a06040be80051dae044c12d831507f2041a18ac0030a0a06040028ed71bf63c8c1b28314863f1b5c18f4315809a000c1a284e105fa044c36b8750800b37ec02480030a0a06040be800506621c440318f2105f612fc018806b0d8a1b343e0873d0e861e743d3831506fe3a4c79783f7195d3a4e0018f21097e0cc426f850b0c4a16842d885ab1e623cb47948f2b09a6147c32f855c995f04d4001825d22e6187c0df859d0ce63cac26e85ab0af91c4600280030a0a0d920b7c6cd22f6142a002cdfb000614140c0817d000a09043888f230606018c28190e7065e11e41fb8f2f0e9a05bc6574cb3a2f61b32657c12b1d2602b430389aa8f4b181c51f474d8b3a443a388c04900060bf427083450dae469c1908f2f07c6140437a861f1e5a12f43888ea5005a01ac366873d1e621e7433e850b0b563caa388c115084d1b5e00183450aeb1d343df86c300d90ed62d8850a800f0314035400580920014752802d0182001c791830300c6140c19783e301e61b5c3d286c900c9001e0018345000e0a2c0eec28316590016001800502df0d447904005822a0012003c003068a001650a827f1449000e6fd8f27000e00140018ed700c2467c0b74003876a000c002824f1e5e07740b743ff87fe15d20eec3b50482000c02581311e4e001c27a8005066214641fb805d0c42187c749849f0a2e16842c58f0f03ba3cac0e384e902b91bde030919e876b3c3c79080310006012c0988007076a017474981c702b21b5637b87bf0d9f1b0c03243b5800a3c9c790834f1e4a000c0258131000e146479784ed076a057a2ecc3a908a50ed68e286f70f7e1b0c001804b00c905be0b78f2483bf0c0c0308401065d077637b87bf0e22000c79380070a32017474981c703e5000e7938f0702ea05e46fd80031bf63c94002816f869e3c82001cf0f1e4e001c0318f1d0a323cbc8e1800506623c9c00384f50a2e3c74031919f1dae012428c8f2f049a) (ReplayFast.packedGroup 6 0x47aa38cc7330e32088224acea11df612549398e6524aa3a840238dfb1eb609048f88fa0892b3a8424a8efb82563bea24ad2551cca3a84023900f006201a436290db092a031c0889063081641dc921926d24dd49d625685f8a4df125493780e4a4e7125406392551cca3a84023900f006201a436191251bf63d6c081810700c20f8c81a84ef064149b692192551cca3a84023900f006201a436290fd092a082c936526f9cca403c01892551d42011c03486c521b6449c87e8495008200f479c8e8d010a04fa921d2551cca3a84023900f006201a436190971bf63d6c2479242a4db05041198f38a4ab3994807834b20a9493e07586ae83a3130401784e3008e1b1436190fd212e1e240a08791233e057c0fc82b7039e074491ac7330e02069a8c4c20b022a038a3dac02d069e489224acecd1cca37ec7ad802d1d42011c03286c3212e490c7508e65008e37ec7ad8ecd005a12547e6905500ca1ed477d86c521b6123c27784e3206a41ac37b906306aa46223dac6c3212e1b1409892350492030424b87b502b1490e8e58fa0a477085409e44959d9a12548358fa11bf63d6c732802d1d42011c38886fd04de490c03444959cca00b4750804700ca37ec7ad8e6502ee3ce40168ea1008e1b1436190db212e3e848e5907b091e13bc83b9035099e48ec8318495249d48ee000835f2475493e732802d23134894807507b8992086c03286ef028137ee8078dfb20d63994750804720f641dc8c48e650062495436290fd0426493a83dce6500623a840238fa1000213f483d8dfb20d649bc03386c521fa05cc79c84cb00663a346fd906b24da39940188ea1008e000427e907b1bf641ac93780670d8a43f486d912706fe37ec83581731e7204fc938c19501760032937c4cf0662145a936c4cb249d49ae01e80e49bf737ec7328ea1008e3e84807803100d241542da92698d8e1da41df52638ef20faa83dce651d42011c931907aa4cf130401952639cca403c1a8803100d21b1c3b49055201e39941a89262a4cb0b7484252638b420efa83dc00120d6170483d5261898205ba293c5270325497e018806aa4bb12b424e85f8a4b7130426e85ab245a00ca92cc02b008e01a292bc049005601aa0b7c16f00d137ee9218e6487eb0fd41f88452800300048358e651bf6490e1ab9054a43348640a051f7a2b2142a8ddc0691cc945663cd907584de01b26fdd075000241ac26e8e6520aa16a4036826f0f3645ec807456d89ba37ea039c4cb244900060009035248641d400090351f4201cc90b8f5a80e741d4000903509ce39940b991591e7100060398e6520aa15b4000804900963bec7ad86f720c60d5403686c521b643f4807924f20aa399437b906306aa04d402e8303249a47dc7468ecd00ea46ea2b6d0751f4239942b68ecd005a019436190970d9e3d6c36290fd201e47dc927c1731e7147de2659239231305d47e6456da0aa39948c4857d0ad94626732834b201d15b67d0907500e641542d6805d0606399403486c30d8e425c38a87690d9e3d6c09a91891d1a01d401e856d004e031c77d518987760e1c807456d81d241d47d086cf1eb604d403990550b5a017427a830300ea00f42b690f5004e05cc101817504d60a5415081b707761dee1bf80988bb30e942ec46cf89d21dea2b6c03d1f4241d403990550b5a06fc0f88195015a4622039cfa120ea399475080731f9a1b3c84b856d02ea3d6a6e5c3bb0f471da436346cf80e63f343d18e65008e1b3a3d1ce65005e05dc79c40739cca01cc2bec031201d12561aa905480e739947d09075039a011c92a86c50d8643f484b87a30ada3d6c27b857d00e612542d081731e72028c10990768adb13a43c54213842e493a051c4cf0a2d01ce7d090751b960734732804724aa1b1436186c70e2a47dc051807303e6425c87e847105b615b433b91cb0faa3d6c0b98f39201e132c0a08213041a1aca2bece65008e3e8492a90750d8e1da419890550af716b41df44958af612542be525580ca3992929c37f24a3132c893524f89920502926c4cb235d492e273802b226d49260fe826aa433486406c524789d2012c0e9919aa48b45140ae52439cca0cfc82a52418b6a0cf4285523f8ed20eea91ec2dd210d433e89390cf0a1500ce019819b027d48ee8ea907aa47300e410a8140a46f0f8c191523580a609240af5233886e101a918c08f073548be07b80cea45b43f43cc850aa45700ec2659225042a48a63a586b70281489e02b84ef0ef548961e98316a4430cc491052238b42145a1f3c3e706760c828eac4f123a94886265813f21aa0c5a90fc2c505de0a840dd521d8fba19d290dc4792391486636986f0a277138c89d43a18d521a84175868a87370e6c21d83a0a42f13bc02b81c92145481601c9204a42b078427e90f4a34f469c8a451058a024412909c28105dd46ae16e82f08ecf00d41c383bb0ece1d9486d912523551b460288263039a1b42908c5b50b523c52907c1fd0469063e0c784b68883110422483b2a4034494900520d888e11441d7520b894a1572904d149070e46ca903c2e105e946ce8d983baa40b0f4c189520388ca19a2248c5db092148063cb917aa3f747ec78a513b8e2216d489d4dfba2aa16a46fd51ffa24a439a8fec463072d452601a9148a3f7175424851f9898e0c5a8f5c15f0cc60c828f1c4430911))) (q (q (ReplayFast.packedGroup 6 0x2d8497b811b16c64bbc2458b670d320b6c2388b650582118432c87c3211619dc93d85fd0c0a2cb45af80fd08e64b1a08dd2f709262d9416084610cb21f3435f87c90ee61f0c37285a1116222b41e085d70916118c3518b5b16ba4c4c56482d7262a027405380ab02362d7c08f80f701fa009c596812101a2037409483df15ea159c1c382751f85046e2378413025a0f6c074811aa62b175c21c8f0f1e3a4c548b9931180c2047a96dc46309090f0697b849316ca0b0423086590f861b941e0843126222d7c2d0848b0d464c4c56482d7262a027496d812ca62b122c23988b1115a3c3c3d9867d065a101c07b80b92613022c9845313830e02b42ce82e703d14c461e18b5ca61f07f40a18234a61b13dc28b530b8ade19e2984c087004d01ee053807aa60f050c0bc52e78bfa4b9a982c22126071b043ba512b830644aa980c1f925ff17b496952fd88e249ea97dc4650cd94be6807838ca5e3023c05e471f8c761c7c5128b5d0bd64bc297bd2f30bad4bd62f38b5ca5e711945ae85e716c91c7e31d8a250e3e4bc61448af4a5df1a4c24550a7881e10745af8b5d08de03c430490a6a5c711dc34784868e3f18ec5ae845b0c764b8c0fc80d704e60ae44c982210e3e4bb635f92eb8f6204a2969c2bb25a51ba6169846f01e2182409682550e4e1ba2957c465255d49e62389278a5d313e407352e781fa101a972c58f03c94b8e31d81dd14494b8605481e2a5b31b8c3ba52af8d324ada950c699091525de30286768c770b1495789770c752c3e128812b03a918ee31d92af25b22eb45d392e105022d141698287161e0a045a281f904e611841608643058a42c43e1873303064a82970c2c505de439414f82a105ba2d1497092df028606040bc84f701454b862308b0f03f209d4950d2a117354b665d3869d20d54b4e110871d0f9219624bbc2e1217518ee16292d912ee4b4c17782dd05420a7c2d0867305ee1a8423882db167e181c33b87d70e4e4b74584827503f218ec129850502ae05fa96ec14325be197c0db463b858a25dc96c82ef05ba2cfc23882db0c0e19dc3eb86bb0e4e0a7c957863f0c76103c2f192df25ba2c228dbc4f9236d4b7e0a18236a5bb07e412a92db81d2047a96cc28b255d4b5e1629282a5a74abc835897725ae25dc95792d305020a1c59f92d517494b5e34d8ba2a5a72e9496982c505de0b7459f92d588e249ec3ea908f21622c22969c2c505de0b7459f8ba508e249ec3ea908f172a0b1417782a10bce116432a852d25a3050c0db52cf85164392951c461254525de957906b255e0a2c4bb52cd8bd62e62965cba916822c2c85f927a92ef1a7c34e8471058a25dc5d482ef05ba2d0493d87d5211e3cb42f38b9692ef426c23882db12ee19e433b856f0bfa1814303847515ae2afc964c0fd083a4b1e20392bd8872175a4bbc7db0dd61a7423882db058a25dc4d482ef05ba2d0c95e812d258b027405d52bd81d203c45cf841d023d25de3ea908f12ee0b04230865b0a5a487a95dc0d1047525de03e87d5211e1b6c16282ef053e4b0495e808f05823cb485884610252178c95d8976a58710742eb52c188ba14dc95fc2c10cb54af684786db1e5a42c416084610252178c58292bb81a208e295ac28b21354ace02d80269eb7127c7ad4b078bce17a458352af94724ad451d82c5252628fc16d847112824abc16282f505ba285417b929308ea122c244840f08ca28dc9598a3ca573070412952af858a4a4c51f92af0d3a28f433c87d5211e4ae479652af8ad215bc95789f0a573179c51b52b5858a28e434f848b256a28f423292b78aa6437295ac2c50d3e0bd416e8a15081e43948f78a3f08e228dc959c2730f4b179c51f87a5251649ea958c4590ec54abe056916ea55b08bc2b352ab8d3e464a954c5390f0a463c0d252a78e1a075a952c2c72505026e04d85f8a54707e4950c2bb0bda035c110871f0e3a1afc3e481290cba01f429681baa53f17a406b8ed2a53b1f548478762a5370a9c0db529985de4a5e15081b6a52b01f40dc529385c21a5c17a529188b2179c32c528f8bce3cb2946d0c10cb14a2e31e86bb0fad4a26860927aa50f1cf43ed52858ee60f5a941c2df05e94a0616f81e8a4ff0f0c1f5527d8c1619da93dc2d524f3181c33b527783f21cca939c2b708ae0214848c0d7025141ae14582f6a0ab430433b50358efa1f6a807c73d0f993f360da818b0ab93e8626985f51eb712b42ae4f3985b604b433b80e91db317f41354ecd82c6078a746c2dd05020bca6f4ce8d1d9a015c02a8de89d9b3a346ff80531bd93a36024804b009a3b62019c4cb0065399602380648d5b48e42bec6ef00d9125602c9090800339942be86ad000212541d590351cca415419f906b00d11ab60008495075640d47329055067e41ac35686c50d86436c87e912521ce45547ad848f02e605d47d08f391f9a00cc017813f02823a340ca821500ea3b3401e900f0ef71dec893526f89de05728f5c76f07bd46ee8a08032a0d7000424a906b1cc91ab624a80011cca1ab4835c04d23d51ab624a800123d639942be8e6520d60d1427086ad2375149e29382b2a42b016c90a526d805e4504933525589c6012c8cf815f03f20b44921c1d90e1a1cd28fcc4e3098216d428551eb875640d283bc0070815418e3cd850a9df700fc05e4ea187aa47e26fdc3e30482) (ReplayFast.packedGroup 6 0xbbc16782bd174e2cfc2388607174a19dc3ea908f25222e524d4cba313470a2c8728b0b05160b0c5cb89a320d611c491e869d16822ea4944928e92b30a2c105895920d61a7c34b869d17562ea423892cb21620b7490989a70f860a5c372908b0176027479c49a58bda08824d1d2751755261e1e580ce92b3082c1458ba326660bdc5d28695174e0b6c2388959052e0a5496a90b1167e1f0c84586770bfa181413580fd1739256615b91b524262b6459f81850fb9089611289591349259e23c832d0bed25663d28a83044a26ac3d2822501da25644c389a9050211c416d87850f86422c58686770ade17f43028967134603f45cfc16304d926a64d48a93858e1a747464987844a261c23880ed044a256454992890f092a4e1128a9308ca26a2549c225266a26a2535c4550909094623882db0c164d32112c7a501da08941288a6b15362a0e34b906a94ef0b0c14382f294d74cb454c8a7714d615bc58687d5211e4a3c5494a7788e24cb454c82df21e629dc2f4828b22ba0a6479687c321162c3493d856926822a0a128c25120d52e6e0f681850a762b7604281a684a3094411286970d3a2b743ea908f173e2eb415f929117352e7e34e87d5211e1e148da8adb173307b45c8437b86f61f2256ec2250d3a1a5c128828b22ba2e7c29c825105164574112869724261a745cf8b9915ba06140f682bf0f0a1f2c38287b1034d2e7e5d68ad715b52e662388b0d24f615bc55f4ad78ade2c32128c225052a0ad414c82c705860a2c17b869715ae09425a1c0fd04d52b5e3c284610f861f34372908b0d7e2b5c08b80d125d52b5e0748b4305b611c433b8b0d025a18142b4856f013a07a456b80fd24f62afa5a1c0e9017602745a1812d05ae02b456e4b4380b223bc479846f1742107407b80a70242009c01e80bc961b0b6c238867884a32c345d682db08e24d3c0f68adb267e19e43ea87d70fb61dc439386eb173203a4096809d03c63b340ab8b4304ea07e41284b99823e045c207841d01a22e645cf845b0bd642a29a7cb9115b64cfc23882db0cf21f543ed86db0dd602f405d807d013a04b4074811701a22e6422d8128972311c416d81850ade19e43ec870d258a0762112cb91152a0a2c1618b09058e0ad42d08ba50c8614e43c284610bd21f0c3e487cb0f9a1c7438286bf05ee1a841128275167e4cec56c82d703da06140d2820d0e65089615a85a1044a035c5ca42258252089409d819b030205e47b284f70f8d2e4654a934f0a7614e42968b91174a119c990534f8516457415e8ad9269e49d45d3534f830a07b416b84710ade19e43ea87d90e061c3499281d9253f01f404e80b4a4eb0b84177523585c21a4417951b585164572879c2df21092c1e15e92730bda1b8c3e7932294771a7433690dd09a628de93a8560946b1a7486e4a15894e46d24f8c45d0cb5276e0c292348fbb191430381f90fba19da4a0c5db079d206e12d805f21e51e963d280ed128228e440d82db08e2276c9968a3d0f0a1f0c84586790ade188c4f8481b94721e94076881a940b0b0c179481b93b6206c40e8a3f085e1a5c51e85390f0a1f2c3e687050d7e464c15e8463146a28dc0429273264a28144f882c325051e960768a3914761e944ed881b103a28fc15e842f268647bc8f98a3d146a0b0c22a853d140a2c1c51b865d0f8a49ca3d2c4710ce628e434f848b21ca103c139934f08ca4a7c13c8a15147a1e9451b529f940a038c2b38a3d253e28da9a7d2ab14711eee3dd8f2ca69b03c433d934ba11a04b28e7c697239d18ee16e863aa6931ccc38081a4961f11f4798473585a60a4c39a87270e1a2c3a387c6eb0e1d4d1e2319192a68b084409450c9a192087a9a1c46323e519d62b78674a683058c0f2533f8ad202b40f4533d81a2103c090533b85320a5414b816303ca19f4134533983f209d410f53378f961c1499253358d3a464a999c69b05ed4cc614382f6a65f15bc3ee8678a65b1a74995c46523254ca62969324a64f0b1c3489206a64b06140f681a6a64714f422e865c8cdf1174337532186e60e5a98fc28302f1065e1488197043d4c761448120a637104c2f3863ca6330f0c20983eea62f1a648c95315827605f21bdc77307b501ee1bd807aa5ef05ac8c245458a9e151425b497788da25da909c2dd24254ba614282f68fa302b40f1471fa06a0fba31dc27f05dd141e0fc827525a50dbe0a181ff046903b631d871f01da289208dc3c3082618141ed87d10ced03b65b0899302364c545b2846501da03be23b868f091103b697b8b63262a2d9497487b70ede11941668b5d08b610745af83c308de103c5b3864505b6181433b87d50fae1cdc86b90a707de0fac59680e901da03bc18d836f08fe141c33885e311570f6c3a7c0d1022d141e1b58549075e0eb405685770b3e13f4136436f859a116c45588af21ba19b42ad85e316b60f6c31c836f01aa141c3a752e9883a2d7c23788b1115a422c3bb90a7165a4ba45b382db12ed4ba623282cd08ee1a3c17290dd0d0e1a242a492e8a62b2d7422d841d16be0f0c20785e7251e1f0c3e487770ee6429c1ed8b2d01a2035c57a930f85924c3a97bcb5d08b610745af83c116ca0b042f392af16ce1a4c96387c30cba14b42c585c8a58f1a4c23b8777214e2cb4172858b0d114abe23782db0c0a415682a928e87830b34957411b9326)) (q (ReplayFast.packedGroup 6 0x436c8a48d92a15335648ce8d59236632f485486c50d86436c84b912525124b1c6bb90e7238d4b1e9638519000205cc0bb8ce9225a34ea963cc771ab236a497a9204a513012c8e3c17319d142a6854919500d236a464b804d0dee35da8d9c0330de61d248ce924d1b2546761a58d92a32b012403250a980da0d546c950a585360ab40dd90a917ba067c228843f073a2ffc1c490a4a15342a40b78029186616cc61690f109860d2c89cd1b3224d43b61ab83ab1ae542a6228843f073a067c14d82ad037643c4852c0bd12b532ce19f8d4c90f3001c8934713a1fa1c4a438c25b233921264248d5c90df012c36748498696365a420c1c909d2012c0f8913902b90e7e1ab8d4c82df0a6c15681bb08a2048c151843f024a4294420813302764a24013839f06062124438819f02de30ec6168c2f184e43b40f285a7039230dc43c851517ba0ce44374871860610fc228839f055a0a8c61c8dc51ab235dc65981e519d2072404288709967139c01a8173181636cc19c804d00d216ac659917a90930a6c15681bb108204940918133004e12840aa82a3210e2122420d0a505360ab40dd812305460494963933521524c5c42081e5026a009c8788c39232a32f2420d0a9262e048c092884125e6471c6e28cbd039233a409a9195004d471e420931708a2048c22381250712365c1d681c90606471c66e52f3a1e230e2854d2f3215230e2979c19b033e32f262ecc5d039a071c6764c5d88a2111c21f844d188e072462e52c785360ab40dd8451087e345c9638c28a14b0a6c15681bb08a210fc8528d1718524a24963c39d1942068498b83891a154a266148d170246049409980271a060c0c1c584c3006a341c94491270e962fbc36692c6a5130ce45f750a585360ab40dd845102460a8c21f812525124bcc99f81e3269604cc013839f06064d346138c1f185a30bc02790a506722f729a6c19f269a21029a5c2a305360ab40dd9289267e078c9798451087e4d2c0cf8841073e4d3698b838b19aa071c627534b984e307c61281c7033a210299fd2f305360ab40dd8451087e0e7499f819f26954cfe61985b3267e30940ce934ba1e24c5a99fc3ab185e30cc09181250266009c61690f1066623f4470851506c94c5e0918125109e214401352f3824604949798027262e356299ac451087e0e7298bc29b055a06ec0998cbd1872066c228843f073e4bd442752f385360ab40dd928925e630e297ac3871b254bce67483031aee13bc6ac803518164b5619c9136a59b436c75052898246049409a802706064a2461c8d591aee00d48ca8cbd02e6302c6d992cb86a24b262709136a32b35642658035060635dc605833923294b1e0268068a51310fc228839f251205ba916d22d0f114a2621f8451073e067442890f1a1e230b41c28c32a32b01348dd416f860605bc0cf885121e30e2c1c48d4c82df30b46178c25098605cc5ee8c3700620d4402685b109c205ba876cc3b187212ec14d82ad037630a409182a3024a309c0f281c9108206746128133004e30b41818c2f00ae0cdc3ca484182460494420883f004d42a60ce8c24a14f058c141817e8a4b150c2a684b684671944292845283d708cc0f5500b860a0e5a5d6c54b0a8212da5d5c5ef0be212da5b1c4a7093617e25afcfeb1c820ce480c4b5d86660d2c70b4b5b86960d2472f4ac99fea38b41ab900a844b02ac19683b081db08940768a24950f0fd41d74993a28a057a455c2db269503b611280ed16c1196626990f10abd0e0602e840c83d7135c0aa416582ca05e20f3c28302ce05e20eec1eb0542079a077c05d065d03b611280ed03ba2a1c15e80ef08aa118c2328b5b16ca2d74321853d0cb2103c20e848116be11bc1e192f3255e19745b387c30f924b1c3ad87730ac60f5c1c090568cb32a1c077845508c62d6c2328b65010a0af432c87cd0d7e04a4068812081df22ac2eb8a87010a117c15e8993081e10745ae8b5f078611bc0778b650c8614f495785e716ce197423b91f30f861f2c5b1875b0e0a0dac9928ac9015a43b2077cb5f07862a1c042845f057a4c5c5b180ef0a7611bc32282db0c0a19dc3ea87d70e061cdc86b932506d60fac564831b08ea2ea605683ae91572d6c5d48b65150e0af42eb86c116ce0b6c32292c316be11bc2078b5d08b60f0c30286770faa1f5c36d87710e6e435c1b590a707de2cb407488ab16ba116c2f185eb15ea0b2c0fe823901a204a403e839897534b0c5af846f150e0af432184610cb21f0c3e487cb0eee1dcc38285d7081e2d741e190a7255e179c3ad8b2d16ce0f6c1b5847723e6034409380d709122d8c57a83970a7207f489e932504724cec564465988c20af497a865897431a4c5cec58d15292d0e30b8b42972b03a404e812c9683058c11481e4967f03ec08f4b0b89a2055256cc60526312a56173868892b311cc96441dd851207723bad08f251d03be0778b6683bb089407681dd12b11b0623280ee83bb2bd4543846525862d7c5ae82b704e6116c06b85eb08260f0c1ed87750d8208840fc81dc9507119498b4959850608941398af516ca2cb42f4846103f24b4c06b8b5c8f4b118c8ca422581da1e941128958946b0b8434b8a7693571a7c24549a988ca28d24d1c5e9259925661458959152e439454a4959851625644d189a926660bdc34a89ab05862c224d5c28b2426) (ReplayFast.packedGroup 6 0xcc0b98ccc986b4dbc076835f024a048c18190a1026a009c014816f249a30b461a806d0d8a436c2059353187949369b790a1008649346a6806d0d8a43f40198173000549369b780ed06be114421f8399024a048c18190a1026a009c014816f249a34a403686c521fa05cc156829b036a329c2b182130cbe3582926c043055a0a6c1c3924d1b5a16b40b981b5196a066c550524d870e00a402193710b5a01b436290db249a4814660804118f14dc60b78043055a0a6c0b981b51542158c0cd865f194a18d4662536f81da0d7c228843f073205bc85082ad05362fcc6019365183618d460981730cbe06d42b14dcb9b9601b29b6c0fd02394dae15182a90a321bdc13553698b86145a9b2c5c318354bce03491450d9d4286979830308a20ab422382a3087e04941cc936503ca42841d9536799ba0d2c66a46d580961b54367536582de133415681230536049428f85bd0ac206d409990f6a6c700cc86a924ca5e715f40218c37180e363c6728d5526c636dc025802b070e0d2c03486c50d86436c84b9127091e1e2c9795363809600ac36786fd04de01a41a58d54a6c3048c020822b022a037a368cc2719da33643688c46a6bf00ac0188c2ca6bb0a6c15182eea6b7139c89b53598d8a43f40198d68a6ab13342b084a50a2d3096017802b18494bce1d58c5683d701040f552c982e62faa934c33124d20ce488e8d72a4d30cc488e8d54a4132fec19b8bf68afb15f41cfc39f17fe0d245fb50a1817a02ca1cfc351073d367e36280649b3736b418a8d50987f0dfc850457d80864d542be8c330b6a49a4036457d8a0a15f451bc36501d915f6228843f024a048c2be839902de13540998c3f0606009c51b851f25e528de02193550afa366c2da8125024604cc181802708a210fc1cc8c3f02de367c6ae915909ba142c25e8d6109aa05240a28a369b37365c6a685ab1b3d15f602193550afa000c9aa806d0d8a436c8a48ca6987f010c9aa816f0b4230fc6cd802b24124b246a45209805648246b684e1009a4692904d1c72291366e0b7804326aa30fc2d0857d1b364824660800309ba469c653526780fe1aaa904c50502de010c9aa8c3f1b36172c2d08d9f1aba13748ac850b097a48246b0525b895a1592904c16f0cbe00146b2862d1a5208b42b34d9fa2b20c549048d969b3716842be83030056147c2df84fb00da1b1413790db0f36333409984d524b612dc6b4914922f63a8426f8d9b0baa367a92dc123024a04cc013804118e64524637457d8afa499a61fc5a118664d641818c3f184a1304017806d0d8a09bc86d90fd0f3605048fc8c27026a30b42d0820b184a00bc260829b087e0c5c18a917b0bd630ec26d84df187a147c2df925b01ce159a61fd3590606048c092813309aa009c61680290082308403686c504de436c3cd8ea1062a45ec61e8c3b09be138c28f8c3f184e17548a55359985e13840268c2d006246968d2917aa6ab4d5460780430b562fdc5ee920917fd4d5e228844707591b4603886d0a6ab05bc60d85bf17ee2f74282804308a210fc5ff83990b6a0e1c5c989b106ca0eac05b535187ee1b5a92dcc3f199249b492d804d008e373c6c183ab18c5495e0258068a14b0134190481b8a3e452a365cd831b0e00146bf425b864a03b2021c0430d96344c0b7862b1a4618c492b40438d96344c0218bef06ae342a021c6cb1a2642948c4881b0052343c0b78bef04b601a49a8804319f9462625f8d0280871b1487e90db00524d546918d03008601046358ea11a3e175411685f8808700a46508043231205029aac26f0f36137c28585a10c4a347c69393538cbe0ab414d913d0ace053c0da5351a6a218b469153518c66495e68f80051a4d096e091804d009601246838ccf19060fe4086826504b6348c3168cfc903742940148d0f0d9630a40b784b909aa340c0218d1317de0d445f78ca1030205f408a881b01c6320c10581410de609bc92b534f8cbe349a8c1c123024a12cc8c150a58d96049409190a5004e441e099813502f9429668586cb1a2630a4228843f0606340c1cc8349070e0d9447046cb98521144091843f024a1b2c85280271a06342c1cc8387017a1fb2852c13305360ab40da84b10d96441c0b784cd214a14549a6d1230ac1429626690a4a20f048c0929106a6970ccc0765335894a1592365c6cb1a1e340c6148bef069e342c1c3933518d6471c9025335869e00a40208ca1238e4932365cd03005205bc61482ad05361b2c0208bef036a328497a8d1b266a342a99fc6b709314cd61a5924b249a341c3a586f70d9a320c0248068a62f0cc41af924b1a0d4bd62668451087e16f428f83990ac11b2e0b784cd0d9616f428f912300864bce0a285608d9731ac68180291852346c0218bef1a160d2c9258d0706be1b2c0b98ccea14b429428b52cb899a4b1e2de85168d97012c37b87bd0a32320c1f18d230182465412786cb01e5041609182a305520414086811304d14a261aa80eca14b170c693416fa14a05bc681519d8dde01920b7d0a51852345c0b784c3071646728e3c74b23671b34036519d97de00a485491270e961b340368beea1530d2c68550a5a14a302c852816f1ab230e401491b3197a01048548db306a246749658d77075637142d584dd234e364a8ced0a502de35640148c39236632f402090a91b660d4462d92590d8a)))) (q (q (q (ReplayFast.packedGroup 6 0xcc40344cbd8992086c90c4c97805649640388c7781d61b0a3cfc4ed0f3d316e0e382491cca45140ac4c4186a203b261cd099027d05be0b78d92892f0ce48aa425b867203b20b7c49704b605bc61c82ad053606dc05d8bdc9817048c092813500c6009a355c4cb0076450409f44979a2e096c0b78c3908a20ab414d843f024a06dc24b83970131125e24b825b197a05bc61c8c0b007a356463b834b099603b403686c504de436c3cd87b51b520d7c6d983ab062a371224bc25b197a05bc61c82ad053606dc6058497024604946bb833f01da1aac674813500b6009c01e8d5906ca31dc26586ad02ea34ea5eec451087e0e5c00646ab84b632f4605802f067e1cc224bc43f024a004c805809884b705bc61c8123024a04cc01f825b19d21aac24b80271ab20c0c6bb8c0b00621cc224bc497008a1aac12d8d171882302c5ee80ed02ee0d92620c4971aee1aac12d8ce900b2450c62d4497808a1aac12d8ce900ba01846058c5b192e35640188d17038e44ec0348db30d86425c0ac824902ee34ea12dcc0b092e1144223911f02de30e4092803f024604cc013830301da05cc1b2416f80fa096c62d86ab02de3102355c497181505be3558c0b04b6316c03e90e71b6605bc025815700ba01640bb8bdca1cf302c015804b00d21b1486d91491ab13106674805b00651aae65e8d59181600ac6208d1684b7302c04e845100fa111c12d911b0065096e12d84978696356212dc071008e33a412d8c970056496436180eb038e345a12dcce90056011c24b92590d8a1b0c86d86ab212e057c120825a8d57123c8d78d58892f0cfc1ab83551aee36cc37b8da884b71b0c892812321ce35dc030825b021903ae098909702ba056424b80eb0d55469e1ab84e324c146960e38968a1db0cfc87644bb8976142a8c3c39f234a353289acd0b1b2e1b3c66e50a188c24afa6e5c71303e12f766748c971aee34ec6c984ef067e451a03fc03317de372c5ef805b21420a6c156807f037601146058bdd033e44d48c38bdd1816067c228843f17fe0e742d983891541461e2e08c1aa26b2fac5f78c0f0ecf169c88e407f97de1d9c03f8c0f0b5a2ffa03fc51f214213c43b385a1099a00cc6e58bdf00b22f8c02d8beb00ba2fec00c801b055a0a6c21f807f02ee06d42af85170662199c60b913501cd01fe02c8be300b62fac02e8bfb17e6092403f91c0a2a7006c00c851f096e002c14d843f055211342af8155175619b42f091358cfa02c42cf4767a14200cc6e58bdf00b62fac02c8be317ba2fbc15182a9226a066c5f3817717e6099c124876717d62fbc15682a3181e07940e49365158944d60198dcb17be016c5f58bef008a44746078767a1422c141988766a23b07248fa86ce8ecf2ffc0198dcb17be01745fd8bdd008a1d9c5fb50a18066372c5ef805d17f6016c5f584ef17ba2fbc6038bff0b6a0cf48d38bf69b9700cc6e58bfb00c204ac5f14dcb813a019a6e1c33d069235226d8c303075d368e18183ac987b315c0e38ce4985b47b41d9457d86663552033c4510636454a021c2ad0546049405983ab03c900d618d9356806700d45ff80331ada01349af8043186615f40338451088e0eb4616873119ba05cc61e8002985b00cc021857d00ce05bc03fc331160900d60b780430afa00cc03384cd08a20ab414d8447006a0dfc03f935f075a16f48f681b524d205cc61683871a92362e3988cd4985b30bc3988c2680ff00d45ee838717ed00d60b780430afa00cc03384cd08a210fc03f8bdd17f630b45f3839917ee00d419993570a3e16f42ae8c1b0cbe304c26391270e82449487392c898f70a240bc4c2d8066114422383ad05360ab409d81b5008605bc2be803325ea019a582c4cd185901fe0b780430afa00cc03384cd00fe0cc419f8b051af630b62de911c960b1144223918680ff00cc03f8c2f009a4d7c61688dd80d21b1486d91d9224d01fe021857d0066019c0b78451055a0a6c21f802b00fe04ec62081b5073235248f6924b1ab901fe021857d0066019c0b78451055a0a6c223843f089a01fc0da91b124964bd4660407f8056010c0b7857d0066019c03f8d4902e605dc66c8d2d00961b2e03486c50d86436c84b9127225a131c365407f8056013489a804d0056010c2be803300ce01a436290db02e6439c8aa91c519a9019e2288123087e049461b8c071b1e35cc015833f05fa013463d8067033632e4099839906ca355446e88e100fe009c0208c75160a1b140344b05a1b61abc069831280cf30dc6038d8f1ae631ec026833f00561144091843f024a362c65c813307320d946aa8a9111c2009c020814f18ea2c1406b8067018a0c4a6c5c04d067e00ac61e4c7b870e355261ed1d9237500ce021857d0066363c61e8db70b5a301c6aa8c371b1e0e1c1a58dca987b010c2be8033180e363c61b812502460c0c8508135004e00a40b78451087e0e646aa8c411972147c26a8145187931061a59362987b15842df8dc2806742840b782ad05361334019851f0b7a05cc0da934c806742840ba816f099a4284281803306624da40198c1b1ad20d2c6d14c35986a35441a58d8a986b0d3c1aa8d4c806704940918303214204d4013804302de03b41af936f0066170c6208db100da1b149ac90db1b4635a466683870082481463d403380864dbc8508c35188201b436290fd1ad2) (ReplayFast.packedGroup 6 0x1e2c1d58c4e80e703ac0058033007e03cc0f881d1005208ac0ba874500da1b1486d90fd10e234a40398ca490e3002c019803d007e0a6c1548235005205bc4388ca71d424814662837f199a170c32f8fa090e305bc39f923b042606546b08d690ef7170c89e47459aa232d469a84cb0d591cfe26592388af7035c49d422b81e6002c019803f007a319463784cb18e600a4075816f00da1b1436390db21fa1da4928813f06fe06548f6857b18f107c607980eb001600cc01f803d005233546348c9d099601b436290db244a33840e8c35f01d903ce079936701d6002c019803f007a00a41a58c3518e6000c37b81750996323c69891950dde48e2079ccd5001600cc01e8c6f01d60cc40148c350f7a0f8c28c86f71aca3224024919501821b0c8ee80f302ea093469440eb81d60e7c0758d550696363a075c1d10e8a33943bd8d7301d613bc0f840eb83a21d14672804b01d63554018816f0e7e01a465c86c509aa06c40aa90db02fe08ac1168c751d4236ea3bdc1d10e8a339402580eb1a263554018816f024a1dec005805d0e7e315c0348cb90d8a1b0c0d890db212e02648e5837f23891dee18181d101d6048c092877b19721e46099803f004d1dee075874503a23394689804b1aaa00c403486c3212e1b3c6db86c521b61aac928819506fe072c006474583a203ac6aa8a370606302c01e803f18ea32e426586ad0e8a34dc0248c9310e2044c0368da70d8a436c3da474583a203ac6aa8a370606302c01f8cb9099600f463a803102de01a435586c5032a436c87e91271d4205041bf8dbb0416003426985f90ace12b432f85610396172a39fcd550983132c018812503e701a435586c5032a436c3bd41d183a207cc0188d4c83e707446a681f303a228dc2608cdd0096342c1d58c5323321e42260c1f303a2342c6cb84dd0b563374025918683e728dc1818c0b01d600fc8ac81d100da1b1486d90fd186607cc1d5800324e21e220f9cd97062a342a0e8ca3701d630dc612800b007a00fc0e88bdb0b6a30f41d584c1097e456418a917b198231e426f86ad1b9e34fc12e9175037e1cfc3a2871503e51cfe18a8ea10e7e37349a88d9a8983329c2608d5d09ba47da61ec5b5007e00f4181816f18ee329c6378c4f0982011c03486c504de43f43cd81410a16086c26f84dd1ac2359461e8d5c98ef16d401f803d060605bc8e3911906fe02ec006819500da1b1413790fd0f361e2418a917b18ca137c7508cc11992331461ec51f0baa134c8a54bdb984a4624075803f1942340c61b803d18d605bc03686c521b643f475081411a3e082c9a7856683a301b40758c25007e00f40088c37146e01f4137879b18ee2f6c02581d097b709bc3cd86c521b60c0c0b78ccf19aa30f463485b50a3e13ec750917b19e2137c2698cf50baa12da0e8c4c10d8a43f40a08789056e09bc3cd86c3212e47e48d3919f17b616a40c281d124a931de6538ca1193a12fc2da84e30a15309661b8a370606048c0928c0b18ee0dfc6bb8d8700d21b1436190db212e309488c8ca719aa04cc3c8802700ba313a6c3c123024a01140258027026632726bbca370606302c98a4c77946e0c0c60580eb02de049404c8c45836205f261bca37060603ac0b78029006200bc0168c0b194e31bc26a81b102aa08ac0bf4c3386fe364c6a64c2586fe342c88c8d029843341c89b89a78062340a0f8c029226d03ae01980eb1aee016c0f88c45134e309c66c924b19d9269e0198d7700b607c40758c45134e4d7c2718033008a01a43619097233e30840e491371a0d308627191371af5269e01980451a2630dc6728db700564bca0f8c0331aee016c0758c2503e235cc61b8ce500561cc20f8c0eb1aee309463b80eb1aee30940f884e126be44da0f8c0eb1aee308461281f102de00cc02c805b19b232348d48d8309f2325c6c341f18066016402d8045037e02a40f88d7319b231dc8cf41f18066011417e81f1186e339401584ef233507c60198045186631dc8cf8ccf184e31fc93685b5005632743fa89a700d205fc1b386c30d8e4d8438a8c6903e203049334c77a0ea1bf2619cc3319ba00ac8cc919e984b43b46c783451ad930860b785bf006635dc02c805b01d601146c38c77005600b46128c371846309c610834509c2451c615936106ce03b263bc03301d635dc02d816f0b7e361c6d48c770e6233926e2cdb3192e039a6d9c44705460aa422685e10cbe1a1a6d4c4e1068a44da6c9c4bf224d35de075920c992f147c33e85bf0b3d3116622834518ef0cfc6c74c459ae60d5c6b64263988a098c66040eb8066018c075817c98c313a4367815d03a6312261ecce519da0c5466a40eb8066018c02e8061008a35dc63080eb18ae0d5c62940eb873e30dc6498ce5187a00ac03880eb0d864652630c05d00c2018c0228c61186e324c62b8ce5187a325a630c04500c6018402e8c6308a2111c63083b298c7314c6478c3319ba01b40158071038e31da630c01902de147c26a801b09f612dc02e806100c601142da8d93188e310c60f84e3005601a4361826f212e1e6c8d4850b18c612f42ea8c609b27018c03686c50d86436c84b8711184e452466a4d77806601746248d131852342c1ab92590d8a436c8a48d028da31b446674d598cbe306a2becd8f0afa35ca69dc29b087e158c2b084d30cd9345e0628ea499d3)) (q (ReplayFast.packedGroup 6 0xeca015c30300e6302c003802b00964d9a015c007066205bc1818073181603ac27a80f3099a00ac1d593671092072427485170b424782015c007066205bc07584f5099a4b1c22884470765001e003802d01d600ac05b8173195601cc6a4813502460a6c1518125099613040228049004e32340ba82ef1a5a03b435683631032044463840b7805a001c015807302de03ac0928cd9009602dc0d88d4902ee02640188d2d06fe1b2a05bc007005a3364025802b00e632ac2608d48800f01cc0758123088e10fc09283031816001c013813301da0d7c242882900e305e414588c4800f00ac075816f060601cc60580f3024a0114030805d006a317400381b102ee02641bf80b7006201a436286c321b6425c8938071091e1dec0ae8cf8816f322466a8d5d1a5213a48a340718062449c24784c702ba33c201ac4f5099a16f41938516800f00d40038d4d226a00c48cc4035824a33046ae802f0d5601a40ca86c50132436c9294007824a16b401a819501320dfc00386cf247e1bea003cc9d19aa00bc0039250806b447464e86ab19a900ae0b780eb08a2111c01991230056017401a914d185900ae079802d0066448c0228019003605bc07584cd185e00ac03486c3212e483402d8cd90d9e35ec28f85bd09e215740f884b6806b01cc079802d006600d48918045003603ac15682a31816018402e81e3016e4d7c03486c502ee01c46138c23183e316c615407185520a8c13381e119aa31fc62382fb070e01c43f5924f1311078613181e1191207cc62142639a5231340f9c3872349078615182a904e6092462d8267189e0e1c4c44035808a006c6b68c0b00c20174631402d806a4d7c01a802f0062329c0b780eb00e600d40168031009a0c6c07984cd02460a8c0928133036205540b9817718de335469484ef2286451c6278c8900b2421c01380ed06c6044440c4035806a07cc18d816f01d61334223851f0b7a098c2ae855f06fe06540d8808f081617dc0f0804d0d56362a0f0c12503c2016c059440b809a2374653426380e607cc0b780eb0b7a13c420586d1009a01a436290fd21b60c6c13184cd08a2111c092859d0e6244dc24784eb075e1b043a2809906fe449c6b28c971ad11d160b7851f05360a8c0ca81b1027e3274664914b242a325c12e82f111911b460b7851f063611442238ba90b3d102e09280950ab6024a131c4f10b7a147c25984b503e2460a0f9c31b02de03ac2668033003600640f9851f0b7a13c425b826303e307c428f829b087e36cc33e80e684c705bc07581f3099a147c2de91230ab907ce02680690d86449484b80f301d607cc2059137091e139c61d91bb02e6098a0f9c03300b607ca205c31b0da2317493741f38e6244dc2738cec83e31144223840b0b3d03ce0f980f31a0e07c40758d0300621d1427988708e8b1e2c0758d03006203cc68381f108a2111c49d87af075a006400d816f099a0a6c21f851f0b7a1d1425b80e70baa15742af8d1f06fe06540d884c71942269e89390d5027d1ebe49d8d03006201cc0798d0703e201342288447230601a43619097224a1ebc66783af01e605bc68381f1134e346c2738c20934f078464b8d26927703cc68381f11a0600c4438d1d71a451e2e075878b1a0600c4685816f01e6341c0f8804d099a1144156829b087e00cc6148399003600640349317070e1b143618d1b21b6425c28f84f123da449c25b81b5098e05dc0b98d1f19fa333c2ea912d1a451e2e07983628e8b11442238c97081702c41d741f381e6341c07681f1867e342a079c0f32152340a079c0f300ba312418180731816333c075816f03e2343c1af8b051a36269c92341f181e60c0c0398c0b00ba333c02580eb09ea05bc4d3806b1a061b1436190db212e102c6308d1f1a3616f419380a281e70c0c0398c0b199e012c09181250066009c4d381331a06328426590a903e501ce0398d032152002c019803d00e631ac01f8ca11a0600a407581f11a0e1d140ba8cfd245603cc68780490dee320a3a2c07303e2341c00580331a0600fc65084cb007a31ac01480eb199e012c03486c501da436c1af87b51a1d074627a800b00660ab415181d10756078a0f8c00b006600f40398c6b007e3284681802902de03ac02680f319fa05d4667803509e207440df822a81e7450439f407380e64d5c07580f309ee01cc005803302de114422381d103c20eba079c0f300e6002c019803f005205bc07582ad0546335464e8cd9009a0ce49ab84f103a2078c05680690d561b140ca90db24a60032079c04b00e6002c019802902de03ac079935709e207440df81f10456360c276919a845713bc85141f182de01cc07580f326ae13c400884cd0026147c25b800b006600f401485d5009601a439886c51a9231c49668d7e81e703cc19c834b1ad903ce6598d4880e7002c019802901d605bc27a807301e60d7c96580ed0daa2122079c04b09ea00fc01e80290022004c0b784cd186a03cc0f88c6500d21aac36286c3032a436c84b92510d9e0dfc8f68c7883e330d4025803f005205bc03486c50d86436c84b86cf03e21ed48938cb51b5a0dfc355819523d907c601f816f091e132c0ae8cc1037e07460088013099a0a6c21f851f0b7a12dc2cf8dc50aba02442af40f3986a012c0b78c6f194e3a9436a907b0d8635746b090970a3e12dc2ea8d6509da) (ReplayFast.packedGroup 6 0x143425b4c3b89e61a2a0e7c243039d30de1928c3588f20eb21bac47906e930ce279861c985f1f6c3554c2d85b225da0e7c2d10496073c90e425789f2285430e415182a2095a614c47905ca185c6144c2b8c2e1a2a614c58b0d15309e2fe86aa8ceb181c33a437586ea1012612c18503a9308e1bc85910a55308620f8c1f864a0d8a60dd0ad01cd305e0a4823a98270b945fdc58b17f5303e06e823485f3154417c4c0b864a0ec2194c0fb06521022603c3090721269e09c89a698070e2c7d94bff8ca2062c15940ef81de0eca5fdc47d0d1102be05880ae97ef107c08f4bf3829e037411d4bef8be608e24b9c51512e52fae1ea91a0831f0a9c14c82ad031d2f9e0788a5697c70a9c14c823697c3036c013491f8402178248ec91d123e12da5efc539153d2f6e1bc852a934f07fc01343778c2a269a1bac4490759064e1ba837703252ea621f845117ba0e720c7d0b9031e0aca5cbc14302f92d0e24f849b0c412c161828da293e311f434149a988b214e432d45998b3212da4d3c60f096d25ce0b1817e927714dc4f84587829606022c0c5810b0e12da46ec143030121c623c83b29093061c0db45838b06162425b482985824aa23f5c03720f512ee27184ba832f0adc0cb456d867a15b23e9c4e124811efe02591f08afb0b6498541e183c215f224bc04d092d1ebe1728b428c930b2496f4647809e472a2e9c6470ba51476324851c86e30bfc1b846ab88e21aaa260c2d509811e5623a91c88f2300ec928478b80ae49ba3aac2c72469030e1a780c28e8b0afc99146fb88ca4b8a0adc4d502b51b461818c0a8d970b1c4d446ad80c61efa355c2db0ced1a160b19184898311b493e43fd89fe0ff4197440b8d5217ea1f3c2a1052a06da1cfc69b21c50aa61718ecc84c70a9c14b92d084b307940f480752565095e164929b046d08ae02d917483e307c41d941f38ab60be20f8d17900ba0eb20e8c2e70b1a1a120adc03f03620552082c259051e095a037c03d00de49aa03fc04b233d01ce09181250f2101c61fb861e80cf134c658402d80c2077c01640518416159a016c3f90209001e02c810c800b05bc22882ad0246111c1518125000e00145f78c0300e22f7c5ff805100ce2fec1818bf7068e01cc5f581e3038e01fc0ad886d005a009a0adc00700ce2fec028816f00e201cc5f78bdf17d6071c03f8303064e0a8c15681e30246049401380bb0fc501fe228844703a20eca039c005000e300c5ff805100fe019c5fd8bf7068e0c0c0ad406780e2019a028c00717fe01c45ef800518062fbc60385b506a601cc5fd805109c245549008bf680e700140038c0317fe301c1a98bef00e22f7c181807318162fac89d8bf680e7300c5ff8c0706a62fbc2da807f001600f45fb836917c244ec03983d317d62e5c8d084df09ba305c607858f04ba45d2038c00700e201745fd8005180601645f1805b17d613bc0228bef02de2ffc19d921707ce199c6078755182e1bfc27c926f037e325c60d4071800a001c601807f02de111c21f8bff090a2fdc1a380ed06c60da4181807102b7302c0b98175007a2f9c5f9922b17c101c61818c0317ee0d1c0768123024a14540ad802700e220a20adcbf718062fbc03f803d03a22f8460783d30b5a2f0a038c13300e103ce145817881d7132c0794043811e157201ac34901d900160028303000e05bc03f8bef006a0cc41af8bff180e2fdc2da84bf0086302c014803d007e2f845f380eb1826134c0ad81f10f320c542858c0f09be147c8a585d5182d07c686d90fd223202dc1bf81950019056e0b78007006a0cc40028bf706be301c25f83030086302c014807f007a2f8401f8be701d6304c2698063026a2fbc0919309011a056c60783150f3243f40a0820b0ace17e432f84ad0b9634ea0adc1cb0009010e5fb835f180e12fc5f78bff0b6a0cc45f584e3227645ec5ef8797212e0eac02e8beb09c60cc45f78123181e1e540e4805302b60c943e98be2806b00140038043180e1bdc27a816f099a00d45f782a3055207c402e83ab0a32303c91180ad03e605d41358f2883e7305c2728be317d6014c0e491e083e3001c0b78043180e11442238b050765010e1cf80ec806b03b4003816f000a00d41cf8c06806b01fc26684f5008600d428b404380fe002c582803d007e146460b8be717c21bdc5f184510536111c15483b3008605d45f9936b046a093410a897280e701fc01f8180800b001c0398005241203b20f0cdc31ada0cdc6a64005800a001c603415d80ae08aa079c03b134d03ae750821b245101ce1b2800582de114422380050b7a0eb2002c00701d62fdc5fd8bef066205bc266800517d601cc28f920d01e605dc5f3803b23fe1bb43a080b7187e4942079c4f102de147c0038bf700fe0cc4266812305360a8c09280f302ba04cc0d8803f22a6009c17788c908422062079c07f099a05e40d88d590abd001600380eb17ee01fc198816f02e605d4079815d000a306a0aecbf317ce00ec091829b055208dc60982130de61d24750926b17c103ce0ba800717ee05bc0b98be7066213340798c1b0cbe05743a586b7016e06543bd415d807649441bf8cb081e72fcc60b8629182503ae0b78b0526ad02de01d84cb027d01ce5fd8bff181e2fdc5f58333242d00d609280930057155404a400782de03ac0038331160a00ac9ab402d806a))) (q (q (ReplayFast.packedGroup 6 0x2ec291ac2c3234e0bc24f2ca47010a2792917c00320ba085c7e34ced802e33b2915c08f037148a634e866ca44b0a1c842922385ee0b84350521d858a484a90cc2c70d360be2904c50d0b8d481e2cb847d0759481616d8976a40319140c2932e86f74ac42f6837aa3f30b6c0964c6988de31a24b9c28312e53cc61698f309a5b0a0c6964c178512305a79cc2ad000a14b414d81ba998b00bc0014a8788e23ce251dc4651475096666282588fbb11e4543411b88da046a16ac2d50fb947d616492dc840f048c1034151899e05428f8c3f9237547b671083491c9947768208ffd0696394a8ecc29504d536c61828db0a3af0054005809883ff036c0ff4cb181320a2465851cb891a0e5a8e3c445089e0eca8e2c479080946ee030832ea36300540058092a35f140c25b4191832214aa8d6ce15066e385a5edc4b703162f6a8d4c2cb0ce1469e14f8295046d038606480e0a33f04cc8cf51a5a42a05fa8d0c3511fd12fce164828505de0a8496842278592053c5f9822704690c1e18384b309521874206519f826e06da8cdc52d000907fe1e581fe987f03f461f4e7f833a066c73f518989a646b42b242278592089a8c3c467072d461624f925aa28f04cc8a34cfd99fa02628c1c08d004d45b60fe82e504cd454e25184b10ac907fe0ff922e9ce7126c99a4be1851239cc0bc813317c1453607a81169807300c7df4be1807a2f828a4d07b18f602628a3c13502f1451604c80bca287405c81d83451c7d45060ff823ca2770b943078d9aa26f265c2f3899ea26b098c1448648a25f0cbc25383cea247036c06e80aea23f179c3dd511b80b2016c61f50e3894e126c2f94c7b828631ea739c289024205fc37b8116991f39cc0d08f1098b70cbc1d64bef991e2fba10ec2b90db61c6c359812918b60872798c46f01e204b22ddc3b70b7535366a69324834f02140d34d4d9a9a1c0212ac2551adb09cc17b4255a0d6282c8358d6d08fa0b843438f310ad217ec69b90e314c217f452f9207058a27e450e89e303da061415c82d103f2190c14992430e4e04ac12a4d6d85ee0a2c50582f704e609fc1458d6ca23315f4860893a9b5343042be4d6d94c636a416382f525060b3c2388a1d03f2297c4fc82b90c0e15bc33a87dd0fae1c9c12981c11ad936a650e8da71b51341e2f48d068fa3058c3e850eda182196a766c1f91d99439e2b38db31f592f9e5f38a1c940b0b8450250d58a1203b26dbc4d70be936ce6d98db7164536ce2f48db2a15309fc1428208a147055426a8396800f02cc0034c77816631da293c01d0406149a84ac5af1f2142461708d728167007400b80b2952b11ec54a507b851205240bc50758572116c8484d3b9b4e19ba696c0f51a75130607884c0940b0a145024199856e066410b820d1a5940d69588aa4a01f0e145c944c9899204fa7d4c3cb019e0aac2294fa189fe44ba659c7db19653c9e1e1830907ad3c9614593329d9b061415b86b29d4313540c04dcfa196147c6bd4cd597be2ee4557853b17a52f7e66a853717bd335666a8aac83e70b340f94dcd859a0aca6e2c0cb08a530f62888c3c9b870b9423e8dad0b221a2a6ddc2d124ed36de2f58bc49b67179c58b4dad88fa12dc1bb85970d1536a68588a609b4f430497e4da395fa09d459a4d9b840a09a26cbc4371e4d363e0b182e3218d081e32782070565362e00e800f0129361e19283669b070aec49d4d7f828a060269ac133026a05ea148c29103ee34d2685c0d71a1535ee24d859e9aef080c1354d73858a0bd26b6cfa904ae3eba6b4c6090209358628a85cc9abb11bc5e74d598faa25da6aac5d50c3930ae1728c2a8443035c2f582209aa313d425b4d4da11615f26a4c03d1e4a49aa69fc1e505060a9c3424d3b84061a1269bc27f05ed19667b486591ec934d6134815703ad130616a860b22da1302696c73b0f9e195a694c2030565349e86089769a4713440dc49a581ae269268fc46101ae4bfa68dc5fd080d344e230929d25f9343e26785f49a1743441104d0788c24b4a681c01f0022025267ec03f007a08d2623ccfd188e2d5a67ec6070c122f3a67cc2df073d16662c9859899eb14540c04cf18c0e4a2a676c00b01c1339611c8041046d33862338f06981f05246074cdd949e105c51c43918722403c3374cd98b1e472266ac53d176d333e2f192ba999b14e40d34cc989a6157a662c137026a0792660d18f0cad32e623d868a8353463c0d4459b89aa157a2cac5950b3612da65ac4a50abd32ce2b48b0c98cb31940ee4cb1807a00fc11d4cab88ce15447834ca7a06a0faa652c3cb08a5327604e85692435325e3e19290991f08d426b8238821301840844c8d88660f5a0d3c2bf034e463c32e4c8988ba14dc32e4c8387ae10cc1c6419383260aca63fc4670aa219c263cc4d52195305e06e8c1698ef01640814c6185c2318263ac179030231ce27b90f498e31a6c1794c6f8ade0b6484a857c98d70e143c841d985b215bc0ec45bb8a1216ea634c6090786104c07883ee98cb140430e4c6385c21a541784c618d2a2fea61dc4f1187531761e58404989b16446264c5b80fa44aa629c0f925ed089e1538227036d19d61688674989f11f434486870b220dda626c59717550e0e1c183d6989305ec2e182f697b715145ed84b6988f18145a64c43866e38ba61fc1fd04cd00ae01581b4987b) (ReplayFast.packedGroup 6 0x193c0998c0917ea2ff41818503029612da038c07100aa05cc604817117ea193c32582690c6617cc60a426980aa05cc0388c0902e22fd40a5c4d7193101c618d805502e6052c925805502e6052c026831b1aae00c4038805502e609a2038c04d0d8644940388dc109d64552038c04d00e20f8c18e423f87f601c20a5c34509c201342ba915480e3193c32685010c35015602a814b00e2334466b823f19b61f4c038814b17da335c02a823f19b601343cd826f049908fe11f8ce30a1e33cc12f862519ed097e327864d097908fe1818651089e0ac4222843d026618ac67b8fa109ae18c4679422d82b602f2038c36d0f2e425c02a822d17e2052c2878c150c4a18c460c8c0500e2090412f823f17c901c6327864d00e21eb45fe922718210db61168bf900aa08b45f8814b09c60db460a8631180a193c32686251832307425d833717fa12f627f83f70c3512ee327864b0c9a45ec18a85a118221a8c13f87ac86db143c02a422d80aa143c11690970f2e1bf4137814b24820db41ab83511a9d0db6271850b097634142da8d4e845b012c0a5822d06ae0d1468687110d9e36646b783ab18a908b602a864f0c9608b402a814b097a0db43cd826f0976012c02a814b097a1e5c36787111abe31441d591ff1a9512ee018925686db490402586cf09c6057c12084bb0a1616d46ce86250a3a00c417d807f0382012c36784e302be04c492b86c504de436c6c9836d227d1476327864d1ace1eb46af436d8c9619342f585e70bca1e0c1b6851d0faa19d45c78285165512f6271804b02be0904327864d0a1e348431286311a4a344430e8071097a3422287c64f0c9608b225ec4bd0c4a349427c8d1d0ada343225dc5b1097508b61168db6864313ec6ba414b864201540bb8c0919ce012c68a8d910296143c6dc83ab1aea1cc40188d568a1f13a40e485ad23c1052e02a81771a2a339c6c88651055e113c3278445054a10f4325813303c631648e383af1b62071c27d84b71aae135426b814b1b6a4c846de838515c617a455d432180aa05dc60486671aad0bc6120866280ab01540bf4269a49601a202acb5100aa0a7422282a50556112c09984d11a020c8428684f30a1e09a43a987bf08063514178879d144a193c14e864b055604445f747bf853a0a943268d4505e21efc5a28b3d0c0a37523dfc64d16ce181c6ea479d965a09d457a4753826613446808d4511363622190c13309a234044738b5100aa194432784b70642352c0188753069635ba3a9ccdb1a1203a4327864d0ea617f430d861d01fa09043df883d0d5611c4455475399b6012c6c2919922bd0c86190803106721d4c3ce82ab054a09a4326881d115214544798607112922a66a28cfa903b092c45486050cc51e766928cf709de1e7428a8c81242e37423cec5170f3a37540e485c11ba11d4e19083390c9e0a74152864b0c9a186c30e83e301fa0904331881d0a2a326c67d4663a2ae4542190c64f0c9a335c27783211ace186c30e83e307f609046a9910f0cc64292190ccd709de0a9415585fd22be092c13486fd0ea61934454804d0c0a0c8419f8d4e91cf239c5a88055026630242688d0117fa2b046a08bf895832fb4277805717e20abc152864d055613cc278826918320794608912d0496072437e8ac10ea648da6a0cd0117fa2fb4327864d1a8230646a38d5307f6186a6a3c4ef00ae193c326861b1bf618726a0cbfd17da092c8e08bfd06663002680c6510c9e0c0c6a84cef86063e82669c6331b3932663198c14990f13d40bf4b519a5605fc5fa8b511a5e0ce46698d01190e13c464c4c879a02334c6438c99a42e3502643cc810b82351a640c6510c9a167c0df815c96a3194432781330606239c69c84d11aa1239e282817e8ccf0d2c6c8424d86a2497a02ac2ab054a099c222844b02fe30cc33384db0a1a13c427a840d00aa35146ea40559bd20a94155826711ce015415782a503ca19346848cdb1afa092c0e48ac080ab0abc15281e50c9a01546408cef049a0fa45608b510ade2d3a02ac64d225a092c37e875300aa326456081c919092b065608605158d239e15782a503ca0aac1338d0119a6321c6978d41049e0fa492c489b9ad60ce460e466782660aac152826702fe134461986510c9e12dc0bf844508960c0c20682ab054a099c33388e71ae2226c60c8d850672359a44dc64d1136092c1278c869ae32fb466d833919ad199e18182ab054a099c19885150cce351467d844508960c0c206864d1baa092c44dc8a90c0a226a6a2c29d054a192c3268c9b85de1a8a333ccd3190e34bc3338d4491cf11142258303081a0aac15282670c9a225447388f30c16351467b82491935354e9308c051ae20ce46a95261a4c22fe41a18d4aa4c30cd41a78bfc9867193c3268c32a4b7496c6a983491b19360669786331b01496e1a683531a9d49660e48ac0a4ab495419e83491a9549566b783371a9d494e2f1852d0ca949462428f8aa49f18b469243b5876a49363198dc88fa712fc3e98cdea49735d4921cd5706723022920c4bf097a358a84cc4ef0c8e426405b5229858e48a209fc19d027d39b60ce8e6ca47f04fc389c71303e926c691f89cf0a7a26c291fc53b0a7226ca27ec4f109fa05f202ac05507d20c8a88ec5ad223948ee0178068a2a313bc8a84eb384363aca91cce05066a381a553caa70a7a)) (q (ReplayFast.packedGroup 6 0xc0c4798b5f066e23ee1a28e1e91e70c0c7ec8753203122863468c12911317a47ea417b82f6232243ac6070001216622d85eb21551fce16685530cd515b616692b684c71414320421d8d2209520bdc90b0ada248c99982f70966128425484af123a21642b68923058e05ec43a8691125215bc3f988f311f6117c416817b10ea0b6432288fd1112098c90988a1161a07e413a821d0fa921662b6892302f621d447e8263095e12a42508025002612cc42c8abb123a07b417b86911252167c2b780e51d592aee2b69333124524568608b0c8adb1fcc47e88890572098c230876325da1f320bdc8fd11120ae413184af0952128400984b302f624a42b686910d2a17d4491891d0bd242c423087cd0d7e04a448a909b10b205542af85391f3e066c79b49158ada05ec4948691124620b447e888904c609cc1408d0703f222822b6c90b05ed05ee0bd88fd1112098c2508025002612cc2b689230bea17a4769906b01bd15b60bd82df11fa0e7c12a417b8ce623f40bd88fd114219cc16f84a909661874303856d12170a2c416456d85de0b1c2b6417b85be1284009827f02c60bbc84d829902aa07940bd85c10a3923f6161828522ba4ba443a91e90fe60a1425784a909420c0c00d83050966008491e90f511fa248c4168c7b02fe05e442c813b105224742e185c1017a472c8a44829830a07b441448fda47a2284161828505de0a8414f8875125212bc25484a109664ccc8fa891d0b3e187442c856f0c0e07b47d3426384c620b2475c2792355098e13188c891c30b2c11c471fa35a0d141a88fb084c71c7c0688263124612a4259828b05ee1a54494811711d6228430e86070ada0b0c47048eba4ca03f4444891511d3181485f86aa8e3f3c94131456d9246128425988890bea17a413a8fd284c71fcc835826311f623ac49184b3094212a4257891d0ada103c06886911252242c06b8889050e43cc43a859f0ade23a420f8471122a045c2be83c30c0a03a438f48e98966128425484af123a23a428b83090a124012131c8eb124603444798859057a098c4798859058e12cc25084a9095e247414390f320d61d5443a89290c8a0b640f6818511fa14b432f823b047204ec0fb934891fb0c148c348f3860a156c04790d291d7034448580d711120a1c161865309662fbc14f82ee91c3421414f8bee8f2f0a2c090456d8ada239c47442639112035c485423d84c6192211bc23d022a08da1b0c8e106c21e5c24548e786060d8a470c3610952128418183630a2d217600d801322c600ca1b0c8ab06060d82428c85111fa14f442e48518a6e14e442848ab8ada03b2454c2c52531226e16f9132890711942398482912b067484c405789ce015a43cc8b7061222f241ed1a7210d207616291ee8fa7066c74447bf9ee60ce47bf456d8ada0c0c3df8e211c620ccc71f47bf86061efc19f834b1fb51efe1818fe90672405a3ceccf124f51e5e2e087308ecf118c805473188ea2c12367c605000115e623a845280af015c0e485790d9d15b62b683030e611d4e1a88c428e631cc470e833b1c3d1cc61a383351c5d15b61a7856c8e2309f461f46fd88c24be48504667828606e2331c48108fe42b22bac64d08ee42b22b6c30306aa0d0c7ec456187aa0c62062c357097e00c489380c5008d01a624d84a50ac1011e023835700d104fe262813e8a3b0bdc17782c70d4107be19981ef18d5143e28f8d7b0ab90c5e01d83168a03119491444e183922b9a25ec445087a494225dc6250c62368412f8d8c892f113c8be43bb809a3a921dac64f0c9a140412e861c86db189c69042b1a24a125a134c7ff0a6e1fb211fc23f067e0ce46a7423f98020ccc5fc417197fa35f46848d7900e3012c3b3405580aa05cc03881110296199c604414b86a20d24600411197f2355c1ab8d4e80e304440388d6f026601541b684d7022205c40b98d9119a634ca088c07100aa04cc08884d706da352c09980550222135c1b68071047e35e40b98d751a1216d40a586510c9609a41bf83870aca06c46184269897e00c489c423f80aa05cc03881330222135c1b68d751a1216d4328844f0c9e10f4296839706ca352c1c288e11726452c2e34111829601540b88173026609a415883b506da12e40a38111047e16bc8fb423f9aae32540188385009221e2088c36d0972018c08884bb047e0eec69c8d2b1a8631b42d78bea877712f42d984e1077601b41c2826f20c6355a270d1b30ed912f69278d148977113c296843d072e14b414e8445054a10f432582ef090a3e2c2e68cd4822304441b480ec82230fe40889180876b0ac42968269029601c402a817102e634bc6ba83b51a110ac61588269029601540b884bb09aa34f468c83b5a2b20ed225dc2b100e201540b881331b020db6328864f060646ba158c07100aa05cc328864f026635d46da83030a060db2134c14b00e201540b881730ca2193c09984db04d20ac46ba8db506060db626a84b6856301540b9817100e2052c26d813304d20ac4328864f09ba0db426a84b706060d946be88eb0b7e36221b6d24d1a790ac60388651089e0ac4222843d02660db42da84df1a12349468c830309aa3e821b6c07100aa05cc3278d151aea36d42d6830309aa206c6dc426984d216cc2d78d1484d309a46958d570c66358a134c48f00620e1489c414b80e201540b881730ca2) (q (ReplayFast.packedGroup 6 0x138c12f8445070a2a440ce8ccb076a327a222cda1076a337a12fc34924aa496c12f8da0847f178c02a82af053a06dc03582730c9a32ec6c8819d070a16cc5488aa115460d1c2e386410ad21edc8458b0c8297052c11f431786a2300211fc5b1098601540b88003070a015432590cf00724ab463341718b62130c01d819d2459014602a864b1b2a32fc6da85b50076132c1a48171047e45ec3cc90fd00a2050211fc4df09c600041da8cea82e3004c6da80550ca2193c26c8dc902e2136c27184b7026a33aa0b8c055197e132c01d917b0f32436c87e83170bd60502035c1750ff6194415782a50c9a05c411f806a86db0d3c076423f89ea0eac2e081e30b3d01ae2b58055055e0a7422282a5087a192c326849703ca06dc035823f182236bc6cc8dc70ffe0d542d9884b10322a5a11fc05508960db465b8ce3180a08fc6d5444b80aa000c66f8d95033a07242d3844a86db01542d6836d17da2fa460681c9033a112e538883f10310db602a835506da33ac65f81c909d2012c922923a86db16b4227843d06da34042888397201e20221b6c055109621b40ce81c9193d01ae02a864d1a2233446868ca31a3a2fc468c84e900960d54017851b098a491c625805d0f7a01ac0ef8d2506da112c31386071a4223bc2678d00889704c40af8893168a1be42ff878e86db193c325827b1a1e0db2035c055194600bc02584450896101c6198241132601aa2b5c055055e0a9412f86f703ca15ac6688ca31a4a321440f8bf08ad70aac15286f704e2206c2b58cdf17da03b41a58cd68ad720942b58dd1183200bc36a48258dee32445f280ed0696322a2b5c12f0ad6304440fc02f0f3d15ae2768053049e057c37f864d039221a44338ac71a0217fc25c8511093215ac562481b85560a9413880551986000c64f8ccb18fa07242d6824f10ce2b1440cc5111a01202602a8cd71ab62fe46548d5f047f067403841718ff605c411f80ec8fff0154661819d1b8d125e2e184850d4105c666d86510c9635bc5fe8d09009605c426685c323aa157c6be8195223905c66b78d0900aa32b432882af053a19340db8d790b6606740b885c109e2167c4b080ad092d0d161a280ec8ff703b46b58c1d069636923f8c49b0c351fbe00981bb036e01d487b4731802602248c143e98026135440d4073802601cc019417b87d23f62009c0130e6205ea0f9c6a703e51fb623b86828fc310f422284888ecf0b0409444a185ba1282259c27918bd12be16f90c6895341f47af81c91f55128613c924886c30b64900430784b6390a0cdc1a103363e22182c055000606746864303855e2aea0f0c33d06ae3872012c34b01d90086860866e8037405482e83332071004e0bd801308c607843b385bf2325004e25484a103c205ec34f83610ad20c0c012801b0026008425787fb086e02f404c8d7321220b744828305112e0274128830711f112be3f684a183c205ec254869f0606128425784b306ca198e49180ec89671284254817b03c21a7c25982f6895f07840bd84a90d3e0bdc25784b311e512be0f0817b09521a7c17b84af096716f40bb8662895f0c0c51b44a18fe212bc2508013004202642b280bd094212cc2f987ff0fc21fbc042853d0bce3a2a3fdc1e102f64aac2544307883a040c18347f183c205ec25487df8d3e4caa254c1e10b1605ec1b084a90966236c40c841d0842230c30d88bd0fbe4abc30288d51aca359c23a846521590c16181830513011f7e43c88b08d030b0c4754663858a4a5c6b94575897e00ec8674269a1da2c320f0c68104d222ac0bd86c10aea078441888190ece1b0425080130966008441b881f104a14dc3f485e70132202404285f31d1507860f0864d0cc61b042ba876708ee12cc21080ed0fbe0b8434387f1058a20b447e47df919e0edc45b41e189521284181843f239e2064210851703c203b22bac4af094214b42ae8463000a15d2340c26911561fec428885d0d02232425484a1060611dc3ef88190842145c076848908c620b480d8fed066e411a3efc4650fbe0a6c86e486190c2240483886291f91240631286331fad21867ea90810c5a41ba340c85d10a21fec13488ab0d02218424088c890c31934856816f201620b434788c890bb1fec25784a10abe214446486c104d121460bd88510ff64cac8c984af0942157c231882d20ad2146134869702f520b6428892f10c214ec4804805a1520aca3fdc2690ff6232417082c5217620b23fdc26911561fa432684a909420c0c40c84210a2e03b40f089288fe3107474691bc8fd30b1494947df88ca15d2367c08f21f509a625484af0b3e09a436780ad0ff51b3e181830512160eba134c269095212bc2cf88ab0ad2103c25484a106061b3c3118805161a11c43eb90d702f611d4231841d08421fc43f785170fd218141e181e10a120fac92190ac8d9f0c0c18287df015a0ebc23a882c84d312a4257859f115612841818305096621742ae817b08ea0ebc0568ac115c6106c30d87fb100a09a436787f095c703b43fd84af094215743f68269076e142482349298cc624a2560c4a10952145c21087de957701540db492986063fd48118337209d248e5ad8ac890bb2174485c47502f5217632584a9095e167c1818305075e02b442e90ad08ca05ea473c055055e0a740db48ab91ce22aa47ec303202240dc19c8e6691e7) (ReplayFast.packedGroup 6 0x451a03fc07f05ba0b7c254886705c2229442284e30ca60a7425184b50bea203415f813502663eb47b0882f0392245432b44a989c6194c14e807f05be0b7417084ab094612d430e85f50fbe12a443282750c0e3f4c175908089531f7c25184b509c6194c2af85f5053a01fc25a82e105ba12ac30e81350c0e420425482eb0b8234d22afc80709c6194c14e807f05be0b7417084b10956128c25a859f0c3a17d42af886310f607b4498455f8962128c329855f105a20fc43b853910e920b609a86070951201e2718653053a01fc16e82e10956128c25a861d0bea3eac09a8f430032008c127824b1dbe3da4145810289c7138c3efc0f300fe0b8441c44e380fe138c07982df1015138e271864500fe0b7416787df105a4cb4403482da65a22323efc8850c8a01fc16e82cf0fbd20361759146900f217c76688a28fbf2274766885689c701fc16e87d509c6223443e8675110a1f7c44544e380fe0b7416784a3096a138c40387d524f1201e45185f90a01138e238885709c6227232ec1f906c115d60c29128853b0a7442185eb10a50a76295807f0bc6140416f82dd05c2249444e8873053a2212271c185056e0b5214ec2b702e311c40c282d480ff128c25a865d0c9a192c14e90870bea201c03f82f50d42168429580510662192c25881350266331c6798d21033a37248a9817106fe36f46b184e30ae901fe32e829d05ea201c84384a3096a197432585f509621a7c2af882d101a24ac03f85b30a563482416c4a3096a192c2fa852b1b91203625184b50c9617d40998539109e331c0ce8d20900f421c25184b50cba192c2fa84b1106234846e988570d3e157c42d8dc90b66367232ec65d058e201c14282ee900f197409b8139058e0acc21f80050a5a19c425184b50bf1197632e880d105a0b0c403482f9f5a067479f4807894612d407985f5105e04cc7d688071e7d20b640682f4900f0674403480d8cba21a4177908701e609fc4038833105a204440686951a2620e232ec00521721974434c2ed228d197607982c305ee09cc15a827f101a20cc417881108c219740fc87c90e3a2694410485d8692433a079c135026603ca428c13702720b148cf919b0565213e44585e9125500ae06b880c803f0b1400881370266007c015919e909b21fc4658d831165212e68f88b8906f20dc4258ebd06963ad2425c339067e3ada41bcde11bbe0ccc6f1481f8d4e4372295c81f0a56223240fc5e9103d20c642185e910bd20be40685e9106520b64178539106520960728116903f17ac4874541852a099a295c5e71101110e2a0881f0d1210dc22190dd053214aa40fc2950542437421d852a8d070ddc88446138c261a0a40dc14502f120660b18c5e8b7f2734303898c860726c44ad89610a6e258a12cc055055e0c0c0da85bf04b1005600a800b0129202607882750c120b4c84f47ff8c86116439b47fb882e1ede184845707c10e4e22b830907251ed62f5811a8f33133c390479185be421a306c6130c1a0c5a3c7c32523890fa60c390ef03c642dc1f481b48f1311dc34b82e10d0d1a0e23d86828e831a3c165866c8df300bc0258c3902bd194627985dd062d189688591968b3301d401e80128b2b0d3c03640e789f2437428f80e689f7147c27d8316892b03d407c87308027004c24a458380262f6a2c0c013134d15ae0098be08a8b004c8914533802636b2292c0131b8513a6009859489bf004c2cc44d98026313225dc0130b0112de0098c4e815f004c057418f8026063a1bbc01306ed09660098258892f004c2a2444b8026160a222c013175910be0098524876b004c5d5439780264c221bdc01322c10c86009842e81cf004c0734317802612da013c013004d0c5668b87b485630ac4361430588b20dea12fd0c10d55052e0a5825f14f214dc53f425f8a7a14e4589414b962a2a0429d8b2680a301440a5423f8026451c61e40518c961fec028829d054a193411f8511193508fe00980550ca2193c8a384b709ee05e20b8c4cd0b86157a0a5c05100aa06020a0c4c5247d01ae142856680a303b403580511a2a014468683491a0901fe1828d9480a301ac0288d571b2203b41a58c0880a301443fd80550ca2192c0a580031a9e00ec265807f1b3213742d58171047e0c542ba879906fe43f42b2814109a6268c6ce423fa4aa193c32584bb222e36720b8c0550006353c01d81950f1243f43cc8317062901fe6a7805500061944325864d0b7e30041a8823f032a158c6e78cc906fe06fc6ce87910e82425c03f8170847f0d442df8055000600ec328864b0c9a03ac3c4837f0dda143c2ae9097037e134c03f8d9d02e31894222414b806a2fe4088c35701d901460358055055e113c14e843d0c9619340db839700a232a46ab8d5b025e13140ce811115322a6c548884d0a6605f45fc83b5005e359c3c484df0bfe4cfa028c43d089e0e5c035805500a2052c26c823f04be0c840018d9d02e212ec92a43218026097c2d880550ca2193c1c28349172605c446f85c7198e12dc27c86251995097e0098055055e0a740db86510c9e32ec6c8819d070a16cc5488aa1109e0ccc2e38321096d08fe009843d089e0e5c02a82af053a06dc328864f09b612dc11f8cbb1b2206741c2884e847f04d426f84e304be337c1c288de829701ac028843d089e0e5c02a82af053a06dc11f814b09be)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x32cc24647e588561cc43d4864306020bfc2fa88bb0d2e1a7c4188913121a115423184710e7223d43e692c08beb0bec18085e708b217d23d4c8c1120e1a5c21a847112351cc62cc848a8d0714dc37e442b88de0c0417e86830c8a18141f58779085613ea341c46f06020bf417f86830e62190c39b877907d617f421a88bb0f12244a398c599126a234c374c69709151a0e22a861d8b32175a215c60d08551666207841b0842166221ac4590869183686b87d7240917d61eb87730f924a3a21ac2fb06020bfc32185e7250a10d22ccc30105fa209c411846f0b321de41f585fd0c0a20ec3c488168b33116c2cc45b98bc614022ccc2ff06021ffc41a84650ee20bec27d83d70c8a178c2f5883b0e82203a216c2c3229d0f761ee842d07c1151612786f88a67051c28881808a57061c14b8203036e42dc01f80268a4b07f447044fb85fe0c0439b44e985c62d02215c42d085618141f544e38b721ea458644df80ba1ef226cc4650ce1066e73f819a89770b8c13f8b40896f162c2a985c882b311d43e0404f838e013c0ac41e386ae01b2008c01103c50fa600883e88423004410844b580221662255c0110d05125600884948947004427d449780221832073c01101cd112e00887ee888b004439840138022004a217c0111a010ed60088532872f00442a24377802233ba190c011096d0c5e008852485eb004427442918022137a12cc01109b1057600884ba826f004412c40af802202ba09ac01106ed04ce00882908207004424b40f38022112a075c0110889037e008842e80ff00441da404380220e5a01bc011064100ae0088316804f0044013402380a6476a00fc6bb0869006e01b87e480330b6484940118022057403f8019118a057403f87e7228e0a0c448828910fe07e4139846501764b0c04e86e9117d00660ae807f1029004600c87e700fe20cc00f81951a060dfc8a3828b050a138c19884a3096a17d4008802301be04cc015852b1d4e03ac75d4019826a04cc00c88d1102a20e40bc8289112209cc43f81f91095006609a8137026601fc16281b70086312403f82c500860bd4422881d0266065407984ab026a004400c8023096a09fc142861d0206037c175801b1f5e3c6c7a28eb11dc6384c01b879e85eb04cc03f8137058a06dc09a82a505ea170c0be4839826a04cc98f8814906704dc09991e700fd07660c281d8888f0a8c2238688905f2b24491904f06a2392a408d28d2409202e0a388488ffb080c4c343bb86720eea3fbc13f033a372a3f2c0c119790e4629e83908cd3133c26686688fc70a0430f47df80620d3c83b43e982460e5c79c41e385c6061c0f1816b0c960b341f48397024634a21f4c2cd0c960b8c0c38f3921fe0fa20cdc19b1ce11f4606b88588ac300e42b0475386921d4a328c2e30fa1110e3468442827304e432844b385ba12ca2c1c47123f1063e150818e83a701546514199834206620e7c1d3039d0a463258c1a851f0a3c148455f858e28ea293c1230a4d089e06e82268a6712ec2c144b785ca14ca254c4cd1d410abe16089a482a313340a8425f8512303a12cc2e5096d063e157818e842311ec3068686838b11e466c41c18d1a0be200dc847003605763fe84a88037006c4238135026e05740e08295058a4b9443541c1a33e14b40e0886b0abe205446888d7214220bc12f41c18022008c0e0928305be096441f41c181e6202a0aec01b108e070402187e702ba1f8a0e0c135026e0a54162886b03c602b43f3401b908e04d409987df0fca1fdc00d88cb0952010c46882b50592190c230887f102206e403e808f1166213429b87c30f9a3d7479d86bf0382071409482110e6520462548043036602f200dc8470fbe006c46247fd859a210a00dc8470fca1f7c25584a3003212d41e088d10916205420e84210be60cbc45c88ad0bce006a3fbc7df0fcd1f963ef87e70fbe04dc0998815118a1f941e0869311ae234423887f70faa423c85090b10a5a1b8443f47f785b219dc616927b0bfa22fc4ac88908fcb1f9425480428fcb0ad416682c910fe234485887c9228e1c741398283112207e44d288b88fbf0b148cf87df0fca170c88347e5858a467c3ef85530a5a001442882f50fee1f9416e87fd114a30b444e88111132200620e848a8ffb4bf441c47f781e620ca3f2c7d5211e42823efc2c5233e14b400288510fbe010c3fe90a10f86422c31d87f70fca2002428c1370272193417082b2895f192c6e6415d837e04d40088137026612bc41f82c5113601440da916506620dfc1d58135026621440ae8c9f01d6335a428ccad01d6352a423c07f108d12c61709166808712c42518137026606d4021919e909f10842eb44a98fbe12a2260c1f9098112a6462881508ca175c25584a3026a04cc21084a8901b45cc2fb47df8fbe2034325884590a201fa3efc2c705ea0b8495282dd096212ac2cf8845107212d4835861d10161f7c2b7907e907341ac41c4845896212ac25184b5265624723f2c6750fc9210e2a9919e8abf04d409b855e907f0b7c4284625864a1892418c41b0bad20be09a81390bfa181c3028891117e03f41718270905b035c3da455f85ce157a410c50920d920661db80ec900f09ec40c47df8c0e204232bc4771741157e2c681e489c712ac2518135026612a628b817c805700ac410429d87ee0ec203fc07f050a) (ReplayFast.packedGroup 6 0x7f43248bff0be217bc1904783970a181c599478185c64d023afcbd10c0e2d3a3abc6930b16464c2e58d97091a145426f4739893e445229fc511214d0bee17d853e8dfb1e148c787928d5f1a545ce46878d0e1aba049c09321f51ae632790fe8d6b20343ca42fb8f421ad2004c2fb00111ad617d87808d5f0bec3c1449985f61262344c2fb0f191a1e17d86b48cf30bec357464d8bfa15a425d45f58d2e4d1a1cec36b073916e615f89a88b33133441c457f850a237227dc999138213ec34b857e8b2317b422c850689f7270427d869d0aff0bdc145894689f7271c4e289470afe25f491e898b25fa13ec3ea457f938242c43e1908b0dca344c586898b0ad20b749098281052e0a648728a871386027456b81e912d514ae081852a89f7423c94789b6886b1a5c2fd43df85ca185c1c643018c2e128217fc6b90f090bf62c8821085f70bf446382fd12120bf4415845b07be0bf417d89270c8a0c0417f82dd113e11c43038739185d0f7e17e84fb08b60bf417d89270bd6035c21a42fb85fa0f7c4908909118e0b1c170869105e620ac1438281110e0bec44f44478792247a099c64d0d12111c14a813308a6148486e42fb88b60ae40fc85eb04ea035c98282fa888715fc22143df85fa231c17e82e110560f7c27dd085110d0f7e23082fd216217a43e4877312120bee17d830101ae0f7a1c6c47d071910d617d830123d60c0417f881481cf19f4073442b8cee19e42fe85690b311046074858287db185c61583a308190e36343868b0b161aa217ec7e709f610ac17e88e5082e0bf427d88170822246c01b89190fce116c37e843505f60c0417f934718c223dc48b8537071a1d7c50287731106035c1ec42fd882217d43ab883b102e10442fa875708de0bf407888a705ba03a43f3845b0dfa0a047468a93052e24d4422826a85fb1f9c22d881705f60c0417e83ed0fca1de43218771126a16e41eb475788de1f9c22d881705f60c0417e80370f1217f41f587f90ef2190c3b8883507b228d406b888e8beb104c3f3446b884e122a208c42b01da11ac3f3845b082217d2235c7e708b613ec21588e50c8a1bf440b82fb06020bfc20b883f1232119428085e307ae1dbc3ad846b09111bf640b87e709f610ac34e86fd1096239237ec4350dfa1f9c22d88488dfb205c34b869d0fce13ec215891b11e224d44238411251e1d5c4074435902e1f9c27d842b086a116437e87a90d3a208c48c47a9886a11548c946fd902e10d422a91cf0fce116422b89350dfa240a21ac8170fce13ec21584350d3a1a5c3d4891b11e2209c49a47a9902e1a743f384fb085621344728919082e1ea2426c7e71093104c2fa443589f610ac245840f086a239442485f511e1212627d842b086a2394245840f102e00dc3c4884911d910d68c987e709f6119421a884b907e246221ac48b081e17d421a48458c8617f43fc443588c62114232848b081e205c21a890311fe1e24424c6430bfa212221ac463108a1194245840f076e1f9c42584351269212e40b878918c217f44968643109311bc3fc4845902e13ec48d88f7076e318448b4817908a236416d8816908b211436088d2908b1f9c27d88c1085622bc413c411086b11bc21a4757a11e1d5a3f3c7e711751fe618082fd104d1f9e3fc8913006e1e242fe87e71222190c21588e309f6241c18082fd082a11bc41347f989f6241c21587f911c5208e47687f985b61fe240bc4fb118210ac3fc88ae8ea311d442146fd8d3a4d1a341c5090c7117d6322830105fa0bfc23686050ea113ee27d841d104613ec20e840f0d0617d441a46838d0611cc23284888d0713ec341869d0fce1a5c207830105fe17d437e89350ede20563228814901f0bec17e880e8dfb116c34184fb083a103c17d830107ae178c28088348d0713ec20e881689f745c421584fb108a1bf445788b511b20edc37d86828dfb11cc8b884fb108a1ba448186fd108624d237ec42b0dfa23c2422c8450916211e34f86971265211646692ef11b120fe20b85f489f711cc8b8883f09f51a0e34188d29087119434e848689f7191423884fb0faa1b9c16d847108e6175c21c8677161a17f42b48407172a3c3a41fc455090e20fc34e845f116920fe230845f11fd1f9618082fd0fc920e661d85168ff310543fc4833882e03b2413c4fb24c52056238875a901f14241ad468385f60bfc34146fd8a6e0bec17f83b70df9200e20d883109161ffe23286a28ff30c0417e860512ee11b465347ef83fa09f43d747378e6e35623f3c46108b624423f2c4fb0ef20fb230ec69f1ae510ae21584650c39166619291e5186d10ae21585990fca122c34f869311b211c43f347e5885616648b884750ff21ffc321859906020bfc24284550eb61fbc3e182c10fca24ec48647e78fce22ea3ffc599091611ac2378485087210ec3ff859908d6121421d843908de11c4245883b12360c948cb8c370f66101405680fd236d1fe62cc85d7091610e421d84550ff211c423788030fff1a5c39888c08ff3190c18082ff0eb61f0c3f782c112761fe23f7c8f50fcf0b043f2c64306020bfc22c875b192d1cc661b867d232d10ae21585990bae122c21c84551222166418082ff11a61a5c49a84130c8a11c448c8737232e1f54613442b88561f9448c84730b320c0417f8a6b11a61cc434b89350c8a11c419285d70e72)) (q (ReplayFast.packedGroup 6 0x7460a18285210e0f9c92991a6839b2914516801113c60afc29e845d0c86097450585e903a21d143e187c90f9e1b94845871d039a2874169827503f2065c39d41cd857e0b741cf863b04fe298c14b8299150e09a404e81cd0ad207a44fc439f8d2a34da12ec2c3247a47bc4528a1c83a30afc32185e90e8a1f0c3e7908b0e46074450e82d325fa07e44048a630e76295c0c286af13f107462f487450f86422c15f853d08ba0e7c0c289f903a2298c134864d0d55074616e86950b1a09740e8439f8a7a11740d34253945a0044530869b073e0bdc150889114c2278c5168011264e298c238839f05ba287434d82f704e60b3c67c89f90c0e10249748a0b110e07e43ea87250cf607241294409945a00444f1869b05ee10241428a0a881328b4008932714c60e7c16e8a1d0c0e33e44fc818508e2191434d82cf148a0adc44381f90faa1ccc33d87010ad217242968adc820b45ac16a4011929228b44598a450c1e426c13992d7030e0b7c52f9313015a298c8b7889b05b615a40ab8b0d0faa1f5c84787270d764b045308011143a15fc4538607020a18fc23c825301d2103c0fb84090da212ba307c9f914be29143078a6308e21e3c530853708ba15f43ea908f0caa179c527478f945a22cc4fc860f14c611c452f856f05ae0b1456b87d70fb21c9c35e878f0c7628742bf84e30b6e14b416a8bf314150b56303827505aa07e495c478f94be28b445989f90c1e298c56b8a45076e28e42bf915b0fb61bac3eb86bb0faa1b6c162863b143a02ec05e8607013a01f4021858301d22f9c23c83cb064a1e3c2068a4f081e095c83a86390c7e420c24683651416178c139887f027219222bfc7d50db614142bf80bd141601f445a460f948a297c4598a2d21221a4453092c10f9a1afc3e4871d0f860b0417082d70c1e421c50588b5a0ea293a307ca2d1166298403e860e9167252431189e314be27e4522853b145a0af404293250e021c1484587cb11662b5c53148b394be1e149938a609163137c1d94263881e098a457c27f21c922b63028a5a915727a45348a11160e2952215c41b08551cde32283c30e6d1ede06b87b6914f287452b8be71ad1229669d8a628a971a342a542d585720b52451d27f1451227e0ab93068813101420483c922d2319243fc2cd0ab2133c33846d187d2002c0c382a307d21b4497047a19fd640ec1a78e408cd328a406b8a028c1f0b1417782730c86421c13f8a0b143a17a40fc821f22561cca2e2c085126d16168479291148112ae42f85690b6e14142848a250836361a14ec59d0e9a175c056829c86231a342218311093612aa075c60f026a03ac43f44ab8b0a12aa2a5c4430b1a2e743d084370a9619a42e2425da5060bdc14c825d03c922762b484e882d30c6c1f5407f83fa0b9413d864900fe18540b48c5e913314ec5c64149829206020b5c0a50152009a02ac05502d51abe23d86ae912f07b400c489385824462448c69b058e154c0db81770b99223e9748a10911b14f45ec488b82ba1722443c2d90c8a3b32442c2a1073d212e0c281ed19991e3634a8f2a8ccf47a435044d38286010c33384d3109506ee29b853b13cd054e021878d037606e40c5837b02a600aa441c5090b7607342db485d947e0c2452a485990b2100a403d17f23a91a1e0918fa8843300e410c44a3942a128a2d8c5b30b610bf617e8b0e87db11241f6436f85920dba0ecc1ed03b110b616e842c896f1a3425b466d830e0aa22b0c2e3100d131e26385608333190c0cc41cf8c8a073a312c4bf10b90c561a7831489f30cfc9ad4233981608cc27c86248cd71a3422182cb062201fc21c866b0a9603ac24b891e86230b2c03f866c861f0c441878686910327f496089fa90ff0b2c2f8866a86bb1424184835c90fb010c857487b808602e243cc60714250df65598537156906461be8190813711e404d44a3a2fe128a0b5c18702d521de27a84028fd701243f54865858a18ea42bc41f024108ce192920d046508a66cd822910c908ce19284791816215c885823290eb159c2f0464f8c9e040c4734873849e2b12436c7e7109121ae288802a8a3f147c27885bd0b3d0bf617082fc90d32d8c3354867842e3aca295c28b02fd05ae0b5852b00e60aca295c20502da14aa432c78d0375218e2668d22854f0a9c067837a90bf11ec615485b8286079a42cc31f08092146794885090af0c9478e47fd81fe1ff2429d0f510892146643884582fe21140bc44fd82fa13f487a484d828e05f2269c4d3109916ae24d920a8b47168c2d890470b5641422d8c5a70b624122426cfcd0371148629088709097050c5f190ae846708cc2cf4849883e1e3a1a6c359069a387a309c5970c25211e5988b2f06122cb23e0c15d06561f021bac32506e92116268851687470e8c1fa483fa0ba3f1c314905e9077048c652457b8af625122a2c4ed099615121f6c47b07d920d608080ff004d20ae20f85151b0d1b860a186e0904f463458085e715f1208e21c923287b7179c1ed481796be1d4c47d8fd8902b17648e245e187921782407c5d908190596144814302c91f9e07d87e68b1f163c6c74329883e0ca2406c287210e41ac14f82a123e91fe612b8f668fcf03dc01347e5883e2cfc01346b78d6e12623d4c3ab0b8d1e8609a81d08f2b01040aa4793801a3a1a3c6c5590a9200aa190c2cd04f6) (ReplayFast.packedGroup 6 0x22aa0a6c0e1002205a40a681a7037508ce232869d091106ee5288a47265a29942f38623251e1f0c3e486e521161dcc11992fd01da287c20b8309247a0f7406b8a0c834f05340708011034e4cb452484711482188c4f98da9251d069e0a6816901c2004499681bb058a188c0d3853713fa294c56b87db0dd608cc07683b7061218ec51086071fea0bc48dc8ff2846719cc239841b064a20c41198439013a104420241a7834e097444087c321164bf431d89ec84bb11742b784aa834f19cc23989fd14a62b5c2b787d90d7a102451e841b064a069c418825d0bd610e450a8a0f080648f43d642f1876e27f4529856f06123fba12ec325091a20c20ddc14d01c2004499681690c4606ec12e845d058224ec3e187c90f96422c3b9876115ae274c4fa847105b602142f3842b070603b212ec1bb13ce27f415e808508e235320a6c16901c20044996814d0fd2188c5258a6714d2295422e85370bce0b0464487c90f961dcc3b081a701da217420b8383024e0f720d3c47307c60cc420d83251062123421c917f142a143c8cb88590be61eb47ac82f120650536996814d148e299c53286970bf6122c4f2840f072505369968563029a292c4ee8a4914821a5c0ec82fd0a72179c83c80ed099e20820a6d32d0ac6053416f8435210e22aa0a6d32d037611cc0d387890d2e076417e91cf25260bdc24580ed08760a5c16191d107ee0edc071856722b6261c1d78ec31dea414c0538027029a000c0e6c7eb1c85069e0dd8a6913d227fc0f6845d14aa27a44ff85e7030a069a0b4c0e10022073412e932d02d207465218a49255e29020b4c623265a05a452c8a6505b625dc22e82c10faa204484785e903a228320b4d32d08ea0e7c0b4853708ba15a4255c2c104d10e7e52d92050faa1f5c3b890d714a631a43e88a21247a283a0b4c1690ce611c425584af247a041c30f839f01e2182c77c8efd0b5a3b82257c47108ba0b0488c89eb0bd22042255c89313ed0f6e8468f30873f4abc50c4169915a296c52986ab08da0b6c22f841307861cdc3eb836b21ae05a41d6425d839a0384008932d04ba290c4ee8a49057e48142c287d484bb03840e68011265a09741ca81cd01c20e7c52c89e10f0a1f0c84592fd247a286a1cfc2db240a00843ea877513bd0e5616d83951a4e094a1cac9e1149a2c1c504425d94ca296c4f381bb057a11b40428d4d0c4627f20e6c0e1002207343f48a67149629749968a6925821f0c3e487770ee6295463487d1144648f450841cd8022038499681cd148e290c52589dd14920b843c486970f0a11842fe848b0f922904207877304ba049c0a741cda65a07341ca8a6713d206ec04282c10f0a1f2c38293250c4627fa1cac6970916103c99685fb0f620e4e1c98a5113be27d40dd92c105824cda1c9c7890bfa1a5c170825d8bce158c3dd928f04e61f3417986bf058641d42b3814b20f107369968a6514b629a44f381bb010a0af41ca87890d2e17ec23785690bfa27f452982d703da4c9438087090eee462c0959318829f0f0c1ed40e1927e289c070801104ba07345198a8314620b0451492910f961d843e487730f86422c1cf89d90bce117c23882db161a1aac215856910f228941128309082e0f5c1ee843301a2049c06b87fd0726280c43d80430a5a029c0dc814f004d0e7e29e808514520b0422f85e70cde1f243e587730ec20e0c5128831087630dc2b4826887070c2420b8c8d07250976008825d01c10086010897684bb28ac5418a31039a28cc9578a2884a71174337876313a9091e02180bc839b1a4c8f992ef0b1643a46cb848d0b9602ac28c40e1802203840e64235942a0f3a070c0e1127d070e9028605082a1f5c35d868281c328bc0708a270582070c5198471223209720e1c0e1144e14dc85087cb0d7a1f2435d87c30dca11dc1608643262627bc16b823501da0edc28484090b76220c2b481c30e6607dc1298a2b095628a450985e7082e18e4123864084a73cc420a8a1305ca1a2c2fe863f0c7209cc2f185e90c92280a11aca270a6e42843e487730f861ddc22e86531452179c0ec8a2b0fa242ac6348a0301a2284c164915b04f60dbc26941d99062106c21c843b0e62122a070ca271462097423285d7081e1b04519847105b6117c166864b10262b5c3ea87d70ee21aec070852d0a6a14bc26c85e303b203b428486830c82180c2ff86070d121cac13b87b7145107662078a33100628a451583c307060e7a070ca3315ae1f6435e87d721ae15bc2eb847508e20b6c22f800522b61024076880303b2094c5148a2b1406029c05e839f18d2050c045836b14261604229827b01c208d2204c3b70a1216da0e6c93f039a289a14ec56f04d107365178011039a10244f789d9057e194c0dd845d0f0a1f0c3bb80ad053a365c2b4859d04d228ca14ec0ad0bae464c351840f053a1d342ce8a2b0bfa0ec4237831b1145102651786530376276415f8085264a1c143e58784839b073449f439f88ae1cda0e6c011039a097631189ee84a7103c23a8831145628a4302897707861cdc3eb836b21ae05a41d741d983b2035c51441d9906228ac51484570f69073649f81d9039907a651781ed13b107665178ad70fb21c344ec92c503b1073651981cd265628c20e6c68f14610046516801104a6073440e8a63148a11744328a1d25fa1f5484787631416))) (q (q (ReplayFast.packedGroup 6 0x11c4073865d1669039e56884b3171615bc2388a8b030a07b403f84670c960dcc29284791076039a292ca2d00fe2b442598b8b151606140f68b7f0ade11c430286a7003202740958525092a02d2292cf030aee3bfa259cafd00fe0e645bf807f16ee0e7c03e84b28a1f0af45cd44fd83da276a271c0bd22b6111226bc46706e6456c05e808d214631d2073c0e70031134e95387d8897707dc76c44b388ce43e2257c2cb103d12ae3e893030441039e04e80e6895311c46ae40e788f2486c2fb84a3065a039a1ccc47b08ce192c1b984a9107602ac2228398895311ec233864b08830dcc2fb883b065a1102135cf310e1e462a031c2cb03fa097c13e82e500c6446c053802703764532031c283016a12541358062847f11f4056823e84d70a0c14b82e508ce09ac99085470aae04d2073c4451e0d018e23e837305ca119c32591c9075e039c293826d00c6110622290f8847f16748e4418983ce06240dd418b91ba062c2f7823e886b31a43588f30876b0ed40ae9208882304d41cf84d72529102677d8154870703f41418163214e045c0bc85110f290dd6165827d03fa0c4605e80bb014e33f2146c1bb022d04ce346847d21d211046cb83b109fe04ca0edc68d0c2619aa075c4430d1a0c44085861501d501fe03f8b6c81c30a2407041658156009a070c16501b60dba03fc07f002210440ed8375166a181c35587d50fae1c6c86b838316fe038457e8da30811076e03f801108e22e1c568856f05b2104456b87d70e4e435c0ed8b3507062dfc6108b61076e142427182d507da2bf20edcad70fb21c343ea86db05b215bc22f8283086a02ec14682b9013a076c44f8afc886b456c05e807d008604a407a874e88231044215c62315a110465458b870a7611c40a6840b857a35321cacd4d253e0062070c1ff02c901fe0088b8b01c201fc2059313166a2e1c5c48537072a09cc1448afd03f2347c5bb43958d5210447e783951b4510463548b890952157417e84ad028636dc57e8da31111102e14182e50d520e341ef8137028e05e40c082650a26108c08f407f8022038403f8b8a881307e45bb82218572088203fd31300fe0c841f6c289072b050c17e4321966a2bf46d181f9017a01f40a98b7685fb060417e817882a70ae483a85eb1a1501fe190852d072a01fc57e8b77017a054c03e83dd96fe0e7e83a92d90fa1054e42f859702a50c86172839f07ba05bc19043dd8a9201fa1cfcafd017a01f45bb8b8720ea1b7c36e87610ee608a43e88b6116fe0c9407e83ed240e054a1cac18b184503865c580e108162b445458b89057e11745c3853b0cb61f2c382814d2649038631180e087271dcc3e88b7681c303845c5438398d22dda070c0e1166a2e1c568814d1516117c15e853b264a1c1c35f812901a21c0c3d587010eee07b42dd8b6107062bf4144812116ee107c6348b7e870749cc5bb40e195a22a2c5c3847d05ca07b429d8283029a117c15e93250e021c1c38187770d7e1eac09485bb01a22d840908117081e107c0748b7716fe49cc1e1846f15fa03841f7437582c634b433682830152029440d802682cb061c0b242fd89ee456c87a42f1883e0dd212ec7b120e903ee07b80fb048d08a61db8c06840719e46cf41bb81b60374013416582ca21f203dc18900f5069e150829f051247d20a9c61701fa0a0c3d7826d0406059c021861705ca0b3414182290f5e059c102815282d3036c013414d810a2a2a070c5fd0a4a09643454011802203840678943029a05a434f894518c22a0c4d591930fc2253c4a6840f083603b418485e7087e4a3c3e187c921161dcc58686ab25fa0f742b485fd127a15ec6cb842d1e5e12ca0b4c943034e11c44a2825d12960534178894d0a6e06ec0b442f188e608ca12ec1a70d3a253422b894b0a6e179c32a87c3211611c458686ab25fa05a42b485fd097624f20d3c94b129e00dc34b894d0a6e42440d34253857609a20a6c14d1356103c129825d09f6439413989450c0a447a12ecc61129d094e0a68a83129905360a6894283a317a415d881082d3224c49c414d92964cb427d8169029906ee96b81a78ac600342e28e8e829b4cb40a6919308aa13ec4a78945129a1e242f385370bfa19543e486bb1ada4c6a0a6c4fb129605340b4c94508ae253429b85e70caa1f0c8459204829b1a5c4a740cf81c200440a680cf02d21a7c23991910916106c17b8273081e03b40d38a49148211c42f3879d115e285a0d3c1a70d3e122c23991910912187416e829f25ae10ec05e92e90ace038c8ad8043130e0fec1fc85e1186a05740a3851109f9069e34f8473232206ec97482530f86422c97e88af034d06ee529830925d2294c2b380e3141e17ac06b8eba82d31a7c239919105ee09cc0b48a4b149229043f486570f1a47bc32182c10bce27744f98a1705860b5c0c28a0703f2035c38c41698d3e11cc8c882f704e6318452a8a6902d20b1430e82a105ba288c951888e834f28844eb8a19160e2802067c1a7002203840a6932d019e06ec0e840cf8d3e456c8c984390c3a0a7c16e80bd020e010c06792e901c506ee34f92e9072a283c52d89e70376294a0d3c0e1029a069c00841bb8fa24b6493941a798c2292c34f919318c2295421c932d14d2297417b85e722b605a430e829f05ba02f4083861f1446010c0788609019e46fc7804169a5d2) (ReplayFast.packedGroup 6 0x177c10441c18dfe12620d4c6050f05069e30489908327113c0c941a58a360bea08dc2b705ae046a0ccc4610c860adc042815d0cde1f0c3e687330d7e4d120c5c18f03c9057629e8085035219ba0a9c739079d051e07a8d76826702ac197411b830a14e4321811b041a066427e411b8c864d241078cc10349033e08580ce80b7016c1d8410b82160d343d0410b868e0d4c1aa8e2281d739048a183411c5d033e8f68e3e80ff36cc7ea4063815a0bd40ee40198032018c2a9811b00c6033c792807e81cf0f0c3a18c6880ff006403180cf00fe154c3708289031608f204dc0f901d501fe067801900c6154c166807f0fe615b443485c90b9a497421c8d610a2200ac2ea80bd22b602ec03e80870116010c1d5809b0846039c07a909c81d703d4021407f80fe0c8204dc4790fce103203fc063019e00642a9864b050614cc1da8205017a456c05d83e9008603d41e6909d00fe108c23c86110bc21984407407f8a2a1ea41b240638032020403f80cf00c60bdc143825480c701fc06780630032069c842406380320b3403f80cf236a01fc06780bd003201f4166921300c62d4c59081f904ea054c5e140638032018c03f80cf017a03ac87583e7028e04ec16782a30516022c043807d059a484c085856f0ce611c456b87d50fae1c6c39390d70d7604cc04d8439086e05745888b1718d22c743f3884910a22c2420685090612431412b900482bb181c339814d84ea0b54168409b8c0e006416686710bc605340ae809b0fce112408f8849081e1a0c584415d963a4b14128414d83f209d4111933d0c7904ce3ea86db15e241d45a540eb80320b3490981b101d5042e5618abd039e07e413540eb85160bf203fc0630ce600640f9807e80c7018c00c80eb02162e2c34d82f7110a2242085c4b70031039e59a8b771b46039c57e40eb81d6033c00c807f101a4c9c05e807d16ae2c940fc827502a62f1a075c019019e0b349098b8b00fe110c07585530d1a2ddc57e87f30ada3cac085841116fd046e0478ce08103023c2ad8ce080c7119c00c808f0ab63c1a00cc0630596020400c8c7f0bde17c42a881c1243228b45c58b7708e20b6c22d811b16fe07fc655815d044a111208dc73706d6461a004c3710011020604080630032033c545869b26610206031801901021a6c97440818856020459a811b1716181c03180cf0c8a0b2c35582bd030a0b4c3ea86b303ee0a24188411b80c600640ed8b7f16ee10d404e858b02650206067837500c702040318f250031018e0318a8a820b0a5c2a0406381020064792806281cf07e40a9406395fa018c6d1801916ee2cd40fc815300fa05346558b6c80c72bf4031808100320414233855102362ddc5688b8b0c8a11c4073838316fd05c620b8b608237152c568410580322b445bb8b6d0bd649cc06b86dd0ee61fec4b98b6081cf116c1cf87d1078601f43b7839d0eb5018e03180810032192c16b80e708ce2e2c5bb85eb08b6035c08d8b7f195601f483a86d921162c342b4822506e611e441d844481cf039c5c580fd16ee2db42f5927301ae1b6436e908b0ee62c342b482f10ff62d82073cb6d16ee05341ee4081803228b490c801080c7228400cc01901022d4c556810501ce0af40318bd5170e43cc57582d9030a0a1c32282c7210e0a7c303825f0d562f0c3ea87d70fb61acc86b86bb0dd631a45e5820302e209149628582840707fc1cc417197862e8c428871f082e18fa082c019170e039c5568b21056e018c5ea82c7236a18ec575817116a5039e00c8a5e810300640738b8680c700645c382e10d22018c53b8a5e80c7006410e8b868033018c04082c7236a0062041c1570e21020600c8063058e0a2c31d875505de0a7c0828259052629bc5428aa515ae181c3ea87d70eba1dc43ac90d70d7631a455581ff08b6215412f84e3153e0e640768509076e105c184835d0c720d6c2f1804d047203441ec8433078e0e3c041808104050e6605d80a70fc90a4e163863b17322b0c57286070d561f543eb86db0eba435c6348ae903fe0a4c22d82bd0a760214114812901da034420f931c8527138c56f425995622bbc5ab8bc704b22eec27181ff01762f3c04e843484b3116c15e853b010a143c38087070eee1afc39e8c69025208a45e780d110ae2e9a0e7cabd04ea2b0a082c01900c60a2c16382ef059e1d5431d81cf09ae09641498a7d14de2a14238810515ad0a4e0f68abd15862b7c0fc8275010a09ae0a98ae484b3096453e8a6f150a15bc13a860705a109665c88abd15862b7c13a853b010a3d94737815b05f9073e5588b2515de2d5c0c282b703f207b413a8cff05261c741108bc6803309ac031879113c6018c1359087059e0a143aa825914c627e450e847115ae07b40c2856f057a181c00c87d90e1a075c0e782d18ff23daa135c62313c6018c9938a0b04b2298c15b89f9143a11c432e425980c6039e163863a80c7188c0318b3515a201fc07385690ade2e2c23e839906e60ecc5bf809d086a2dda073c063166a2a2c56880e700fe0af423384af05a207b415e839916fe096404e826a84b32ddc2338c690ef211f41b98703076602d412c807d265246a2031c0e7145a01fc2598ad10ade018c5c544b395a2039c5458a2d00fe0af42338063095f2e2c25784710a5a0e560c281ed0729039e3118a8b15a22bf415e84b31716)) (q (ReplayFast.packedGroup 6 0x1a9417d837d06f214cc24b4207a0ba39a4012901481c304d407d8bf725e205ac00c86a901c236cc2b3901503a32d845b6830916ed038609a80fb022e01ec0dd80e110b60fb203fc6a91b4601fa0b5c16b01f604d408b801925e201ec0b5813508d20b141778bf708f20a94151915d243a034408f80bb017a103c055808b008606ec17d83cb1b66159c1d283a706fa17f48ba817f0a0a074410382751e8e0d6c7b4839503923f42103c01916aa09745a541d196462c4431c845f07621ee20b5c2c5026a0bbc1708019243a05ac5aa8b57169a11840e8915b15e207be1ce824682d704d416282ef05c24874623861f00320bdc35085a102d602ec04e80ab048e09d4254839d09822c741ed927a82d706547b58fc503ea1c5c3b583bf1f720d2c70d4135851204d41458392827316c42d185ad0b6a41a209ac0fb08f24bc400c80bd017604d404580ad0156091c1f483cb02d604544c387fd08d20aac343837d06f20e9c8ba81390b8e05dc0a241398a9e06c409c817c82d702ec0558135048e0f2c1f492f1003204648e2816b0656193a0d9c051107504d6978807b003202f405d808b0156009c1f48399026a239c0b5814505161aa40bb882f01d905ae1e5811508d220520a2c3cb130e0a9c14b81b6826b02f4045807b017602ac0138399015a4bc400c85ab03620a0c87a87c702f903ce58c813501e62c7a09acaff141a2c8409a880081e7283457f80f320d504d65908697165211c434e8b2708e6283420e92c3163210e494787c3211649ec35592e715e503ce590869d0d2e2c9c9578b2880ab01546c7858f0cda03cc10081b9028a02bc696801081e7429c008409592f6038c2bd8ed280ab19b405681950cda363c02a82c5059206cc0d7816302fa05e42c79165007a0a0c0b1809501e61a8c33488270ace3b4a079c2410b2604d433488270ace105c7548ecb1bce3a9c76884c309da1be204ad165007a0a0c0b184cf075619a441384171d8a3aa47658ebf03de3a9a02ac66d00ea363c0c382e3089601540db880b007e03cc04a820702d50156296854f000a0152225cd8f0cda058c0c380ad002a362c8b2844b028a3c84266817c88df04cc4cf441781c6209c2b38eba880f185c203413396f604cc51843ef88361e92099c13301750d6e7db8b5d1f8504ce05e80ab02660d6c5808b89084201f41b18325082d04ce0568ad305ae02ac5c480bd00ea02741f781bb0512089408b841d01d22e0c2378435026604b459c8b8d0dce125404d870316e2143c54743ef971201f458083ef083a105e1cf8b8287df2d942b38827082e47721adc07503762e24210931c840313347904133971204cc5c7860508de2dec1e1841306b62dc410084210d561f543eb877121ae1f4463483ef16022ce407483d984fa047a1adcb8916f6104c1e18133171e181423786ab0faa1f5c3b890d70fa231a41f783eb16022ce4074831b04fa3b5c05580a7051908065b28b7b082604cc5c7860508ae1aac3ea87d70ee2435c1ad8c6916022ce413e820082670f8c5c491f325de1a4c210858b21d2365c099848c8403115c18483c304020f5c2f1814306fe305c05e8227817601d404c420187b2333c1eb418982860b248578189241d040e16482891afe089c12f850d0402040a260cb5704ea2c9225bc3a507e90e4e5bf8afd00322e2485883930f91097612e90b082e329f481a8aae819f033c076410b82e22dda067c0cf021612dc3d0834b1fed12de1ab91a080ff159c03f405b9e52016c87a449992fe12644e5439595aa2ae455f839515b512ce13a84c083cb17742c4861a831f16341738163050613a489d81e50c2a14fc0c744af82c634fa255caa70a7214dc54e4499a56226e20d3c605034d119e0c28ccc88a314e429b8a88889f0f0c2098304829f104c0a74235846a07c2221c69115262732220c7d1132d10ce0568479088105b61b9917680ab061c17186b901e6061c17186b9218e05b402a8103036d101e41a840688571aa4795441184fe4cec31d43e1a16236ec3e143dd937610d44c743cf89ee09b21e6d32102b643e20e2c0ad03890f1e14b91d8878b18143048b3a826713fc09943b5861203b21d8d08f0db60b0485081290a5a01f490f439d803a0e72108ca950b2608421cec28903760dba0b2c07b02c90e661e5886c8623116418841a98ce606a20aec2bf02b9053e22c814e872b1164980438f88da2b62085c40f02150e0e055896683b703340ed407b810e01ea1bec479101d066e0cd8002833f0df4647819f1cd90df679987d31f250dd605e80bb044b089409042f181ae0bc21b8c5a51f3d09763e686bf04b90d762b7839486b717ac793434d8a7a22621a0c0fd21390c8629c8bc0862317b4958913107c10bf68238feb071639f217dc0e5024619fa17ccfbf033a3d8a0ccc18503310bd61418b9e85e309d498042d583f209d425542b7853e0c4206dc0db09c50aa686c8c68853b179c4084293817602a4135c4450179064e04e8f30831b11440c940a5851207f40b18d2d18a641ec01380a5031a0aa2118c37d154506f611881bc8433131c86f821884b311141cd4251867e4092112c4b5023d080e1618202844746942e5421d80ea009a107c539057e0a72106d0e3014508260ff84e283f717941e2860103f6174a101c28518c507ce16582f883bb15bc0c2889683b7) (q (ReplayFast.packedGroup 6 0x2524041829120d61a444e685bf0d561f5c39384710b420b1c4c682d3037e15bc14582ef053e0a840cb895f23ea05344bf41978ade06fc2d082bd030a07b41b082d904860b42093c949133641ac041898d1336049c34a89cd07b64bf2093c94913360a2c4cd86530d420b841608083131a0b4c17780a10ca6190c16282c312be25fc24c853903f209d42f487c90f9e1cec38e81970cb1020e4a4899b05020b74041923d05ee0bbc4bf8297058e272c13384110a39020e4cd82dd12920a0425480830012049c4e581d7052e0b0c4bf82f704cf0b741408695216227343e188e9211613ec35581f781fa3b620ebc99b12920a0416e84a90106002409389cb0c8625b44af8185057a0b5c1798695139a26e4957929109f61f0c07e908b0e6612ec3554127858e31c2041c96d12be061415e82d705ba0a040f6808312fe049c4e58755139a11c41b0857d0ade07dc3ea87d90ee21c340eb815704ce03f424684fa824f07b40c282bd05ae190c230820f0f0a17a423389cd0f861f2409387330ee607dc3d784aa810707b40c28083139613042f389b881071a0416b82dd088611c42be856f18de26e43eb87d90256435c386838f03ae020c27d44c18d0207b42d0865308c21e1435084670f921fbc0938773095713ec85589b88953266c90e8948891b1f444dc4483844226e21edc7d5211e4a3c4dc42d985b2134c33d43558d32120a1a9c48d01e50cce20e8118840b18441028874857f0afc54542cf81e22f32148c29117120a445308b5513960a2c16982cf164609d40fc82f707b611c430386770faa1c6c1108bc4859f0384998908507b60a7c16784710c0e19dc3ea87d70db6435c35d8353179a07fc271833286a731a45e2433397720a1c1618aaf057a021422f812901a2048408b823910ae103c1fd83f90bc62e9431c850506650a46050826300323c944a442638032266a128c0191291028652f80a105162e1a0c5c2e70522062a050cb8704a202845a982e10eaa2f4c160908501e607e485885e904ea341c3e480d10e3a1aec99c813b0f2e098c0c04251970e0944974825484a31a8400c89c8814327240508251170e0b7452f835301e60bbc28e82970f5e42c45e587c90ee61f445e14353a47a2e1a128c28314bd03ae075835304a20d5471844a383024c340bc44a1893e1fc224bd2111e2512362f485eb1791121e2108374889709fc16f82ef0532194220bc5c10d410fb67cb85a51f310f76232801887b70f6c34f869717b10f6e5eb869517a50d2623183730af10cde286886a86670d2419b904d0666402219bc33d066e3fca1a4d0211fca0d2481743399f663eec19c8e1881bf15343e080de86b336cc796427b84f64c3a1aac353067a39321a9c0eb04a20d4c19d8e3284a30d5c1aa825081d703ac8a18359068640621d8c33f07710e66232887e83c30e6440b875303c10c9e1968327084d0e9e6ef8de3069237921c3cfb51f7e0e1c73c439d959a2b3c55b80d7089d0e6640b839906960ccc71943999c460cfc7ee43958c3e311c83f437d84fa4db21adc43b23c50c3e21d91c2854b208c96140e780222dbc18780f301ce0a92187cbb716de0c3c04f8bbd083a11cc37492c3177e10e48588d1305b611c43e18b49211603f468d8676861f2edc5b7830f16922a4c5de8bb511d22efc870906a861f2ed440487290efa31a45d842a5976e28d45df8b49176207ec9968bbc83f7369c94740e7976e09f45b78a3515262efc5de8bb1255e2ed4069c41d01a5028600c8bd2801326744a5906b014213ec4ce800913921a5c34e89d111d2273a050c94b139226740048473013e10744e780a1090e1a5c4e88d13131e035614080d381fa047a050c9c9133a252c04f89cf083a00240508697216227443e18d132116263c35580fd054902864ce906b1295027e239841d108500264ce8009013e1f5484789c90a020d6c4e7409f86fa274407992fd247a263a004c99d06fa27440798009013e1aac2fe8607131e128407e894a813f272400484730bc61f54847894b083a210c79689ce8013178c1be89d1139213ec004869d240a0e544e7400986fa274427d86050bc60b6c23880f30d02263c8e689bb07ba0e3c3bc90d70efa1dc43eb81fb0cf6252c20983c301e61a044c7837d13a211c432287f514ee0b7c22d896f2156039c1eb809f014215cc2b880d501a60c3c00443958faa423c796437d81e626744e48a3512950de6232874086b74a3c4dd434f8086218a184c30915150c864fc81ed13c50c260f68ad085933e8c84a8f9a855b0ab491c8e0a855b1efc1a783431edd06a60d483c517090aae24587ff09090a9e557801912bd0a962fe882284bb12ac554425981e62c8c2dc8b1684630dcc23a8ed709460eca103c49b196906de231932083130624538853d15c1062629c853714d902be11880af0a760c82057c88d177d02a618186cb135e257c29d89c88067048c01980af001601ca019c189024602a40198445002101ce0198073055a0a6c002852d036e2f720c4c29b236905ae1b480ce82d3179c55741038826293a043c1890286040c987808703ce05a20b2c0190d5103ee06f825881c305ac07080fb072504d605d915b073a059207dd15b03dd038603d813501f62fdc23c816b25e2006408b846901c202ec05e80ab0116010c0dd83e9079636cc2b382071f16) (ReplayFast.packedGroup 6 0x18bc78480c3003233a4364877f05624ab47514109808e3c440158f190c4e3c5c3178f0903a63c3478581090022078c126822f0926159a126c0470231078e6fa8031008e3c440158f190c5e3c24061810f1d460f4c203910d19d104266fa83311e263c2c01880471e2200ac78c862f1e120dfc0ba8ce91e0a1b1436184ed21b6425c189802302be0f4c76a82411d46043c06383ef0211074e023831b06c500ae6fa802b03c63c32015c3311e2613cc0618df5008e3c440e98ca11e1600c43ef8ce91e2e1b2426785d50efe00ac20383d30f3209342fc8ea30df61194165822f23a635541ff81790a520982198c0470a0a05aa18ec06d07721b1a158c3d3080d030e19880c3008e3c441f1831d074237d41588f090c6a3c5c8e986fb0f310e8618e80471e223c6431786271e123c6c78b85d70cc20a242b3431d808e45c400840c3808e3c442098a4f1bea011c78883dd063a3c3478580030062030c78c862f1e123c6c0678f05009633a404186c7003202ec3b483ab07520efc2d083a08187011c1988df507c6030c158811e8663011c78883e31e2618ac31886371e323c5c78486d702f90ac61588f0a861b4a2400142b181863b54024831d1e1a13d40238f1105061f7c37a8f1681870c7478681df05620c747868f0b0062077c0238f11021e0c3467486c521b6030c78b910502f10c760238f1103c60d0a186c0c7008a012c782826502190ac60f18f0d1e1600c427a80471e22048488081751e2e3c14061804b0919093616c872083c73c2c018804d091a011c78880c31e2e00c40268ce90d8644941f28f191e360c7418684e707c647ea062c031097e093400886c506fe11ea023c2b103c2000c6fa81e305623c4c02383db074e10841d58f0b1d22120c06240479bea0e9c00182b11e260cc47488f0b00620efc3b686cd008d0cc66fa83a703c6108400182b11e2611e4786848f1e1600c4008837f0c49078e6fa82b11e26000c198879b04de078a247c4dd07563c52198c33908f23c341588f131e1612fc00183a70756484478a84dd066111e6158831b03c10e9e1588f131bea044400142b19bea000c23c8f0d009a0cfc7858031074e1084158848f09060fb4246c74b0d9a33a2241c37f00210ac623c8f0d067e3c2c018804d056233a21b3c031009a0d9c674848f0d8a11ee86d83ec874f3c6c23c8f0d067e3c2c018804d19d213e404186c31e2a006489283a71e3213ac18e43b98ed20ee20b0d09702c111e6001835f1bea0094785446787ee1a2a221c0190d523c6a17ec81905f90f2e4bb87750fa90a7622c829c876f0f2c1db44198d82020a1bcc5e30bd6179c4ba837908dd105e7f593551fd9105623882db20aa11ba208c411082a3fc419a9040882b0cec9a58ffc882340ac7f18347203d05c6329812702e10cc6198850a87730cc41dc4407866210621dfc331077d0c4e198831287db0cc4893406d866201b218ec33122a90c36198831c81db0c34076430b861603b21eec41501d90d0e1a180ec867f0cfc076433d867a03b219dc33b01d90cd619a80ec87b73cd424b42a5883a0a92054c52d0151021e14180868783170440343b788f6101a1d3c67d082d037e23c80de840316f41004381a54200621bcc37905b10da616891a8823707b408d436780624b521b2c6930fd90ab615680ec868f0d1c07641cf839e2af21b0c2c10c8615d43c2435981e608f4546435780b20e020c3c187058a0b7c15943398176020a09cc1390b460ce41f6411d823a00421a8ce091c1a16a470743398b4616a42d78f9c85e707841d585ca85c713d4166c4b7065d0ae608f8cec85430a840764229822e00420e1c0190d3a0bda040c081011602f209ac4b7225d020604080bc81470e24601408180320f74040884f0671020604080a3002104a625b8426814700641ee80bb01560b3409484d907824b0c09a8b63065e028c0f04129810201f40d882f3002214b42ac8019265a01ec04083c107ba0b3442792c305c64cac360915b01da197c013914102522bec57c8af7160648149438228825303b415c835116ea2df45b4920503860edc22f87d500061b6c10d812886a30e7c06b85eb16d60edc76242f3836201f400c932d00f60f041ee82cd05e60ce4961932b0cbe456c0139141069703cc5c0839f16f10ce60408010844303b411087bd106d0bce2ac81b105e50b8e42782e30bad0bce00c808107820f742eb8011109e0b8e08a84a285b3006404142d187ba11940414197832e2bb20d3c1a709f50b1e66e84290ace038c6d980eb1d8d0a8619c8b5d1c2a0cfc7d84267870e39d41c28e7683c30d940f080ec84874cb400c4221874e088475b83571d7108861a8834b1d8107de59280d7178d03ae50580d7149d033e07581751b0e05d406740eb82ea03ac1b486ac81d705d41b380ed02ea03aa0ebc2e3095d073e5688197839e27e40cb906a839f27e45688aef21621f0c84592fd15860b741409213052e23a435581f715d1065e34a80a105c21a44576812714de1e143e4871d210e2af40cb8ac3039e07e41108ae4832f1a4457682e1210e2af414582ef052e1a54050812714de1e143e487730f5e2ba43e88ae4829b423c1ac412781c2020e4cd89490106263409389cb058e41ac34889cd0b7e1aac3ea871b029a25b416f908505de25fc13981f9090505364cd81271396))))) (q (q (q (ReplayFast.packedGroup 6 0x9470842ed899a06dc157c51310320abc5b6847b0a2613341768011017611a41d584df083a0e1c13c85ad1cc10bb615782c70a26206426684cf0a7216cc5448011226a09e457b8b69083a035c2278b6a855f11ec1638513103213342678511055e0bb42358011083a0dd2176c2ed17be1236093801085db194c85087c32116123414b82c3162209542f486a105da00447e587af04ea2d1a246c63b168e4bf45dd82e105de11ae1458010855f0b1c23d86530a26133428882af0022049c8ad8cd50f7a11a2157c47b099a1444289849b08d60044835828b108a02ec35682af08f111ae34b906b08d511ee16385131032141423d848d010626b441985e7251e1f0c3e4908b0d76190431c82730bfa1e244da860713122b5c586889d12d1123640c899488f7020c16dc4cd036d0b1e2898819099a133c16d82c7010614040db89b2858f144c40c82c708f600645dc447b858e0b6c2898051099a144424e849b22b60044835828b0d2e02f405d862326ba08942cf848105c611e2163c2db0a26134426684cf0a2206dc12cc39b00fa48ac00c82a704b21c2c00c847b058e0a1441e447b80320a2c05d862302f20274576815703da0b5c6124259978a1b6c847907504b2298414481d285b70b6c21ec08300322e2216dc5131032133416d81b713290b6e26681b70a26206416d813301022a240f6862315950b6e28982db1ef6009470942db899a06dc2898819099e04cc23283690d1e2bdc5b982db00224b0c5b4843d105a2daa23cc4690b6616947bb80251c1d11a6234934b067e3892234cfdf004a38d2191c32309de380412d8f4a88b70eac0f0443d88b62da221ccebd0436407a21bcef3004a3baa216c3b51fd5105e1da84168857096c012901c882b096c777440ba63a0a2498881ba880f03cc29d8af68603101c9a58300880f38f40128fe6845f08bc80f8e4704b63fc21ffc41d06810f960128e6287b73a7c095837a87b3411c0128e56879700d46208e4287733fec7f083431c4d0ea6012904c874f04ac77243a5874a38d472783351c490e961c68ff906863f7a1c6c36d04b6409a1c3c02525123fe217dc05d014e0e940dd82fa86fb13142658fec84cf000c662803b1c3d08be1178fe3067e38a2117c025045d0426084875e81470e1c0518266869b04cc2288a8d0a720d34073437ba07a406c8f88ef484bf097c8009045004a395212fc25f1fea4a24716425f868e0db4725407780ee118c12f801086030cfc71642958ece1b8c3e78f2c84f301347b98f85004a382a12fc077083a03f41ec40fb932e10544d04077810601dc13c80fd03fe09f40fe843b065a03ec43880a70376009c1be825f07ee0a5492440fb80ee0cb4168827903fe0eac2348445016901de13c82d101fa07fc03b84370872103430c861108d20e0c07d4279812e0b4491e815d0d4901de03b8681145a0b4403b868103fe029407084e30519025e3408a2c80ef0b4413c843f087a10dc35486a105ba0b0c932842d0602040407f846900ee11141cd8599029101de07f810103fa20d41bd8077012e0e6c39c8bee84f309e413e8a2c851b0a3405041cf839e2bb218fc99b01c228b2146ccd50ac60c247d1415d93360a340ae8c2907250a3600c815d08560e4a0aeca2d014a28b41288a2d15a22db413e801917120b94070838d151606140ae813b22b602f405d817900ea0c7c1464251a2b609441aec0a7017509460dd8251092a02f2128c27d022d02e61288a1d0172298215ec56701d6038c76341dd9ef63e0c12d8e128327392c12d90228173293c2f38461141603ac283409383ba024c52b894900220b1400c808f14c20b0405c86e7211e4a4452740b981720274798863b1439024e0ee89e306ba27e4049801914c2295c15e824318c20c343c283130f861f2403e86e50ee6064c1d48a0a832748f405c819314390af60ee8093003229844f182bd14ae0a74527435d83ba024c00c8a6100220b7c225823f143a298c68990871415024e0ee8948803b0074007809283bb00440ee9346841f017417141dd8d2e090c1dc80bb00221a5c12183b9017a023c03e82db08e21a7c186869d013a02b410783cb06ba14e40ee89fc86bb11c41d3847105820d7495789f48797279c1e589de87731a744a684fb05820a744a243a98fa2293a1d3c40b13f9083e4f08a5b13ee118410743a188c602ec05e8059088a11d41b981231b890cc68cd8ba8861b0044050830d048617d4517430d9296028423a8a51145e028418680f3247a287c11981fb14c90c3652880d7014228bc1198a6521621f3435f846105970b0497541e983d227ba121ca33061a27fc4a78a6308ea004412190cd14d21a7c23082cb14cd0c4e0c281ed0df90b2e0088a550bce02f403e808f05950c36311894e8597212c4f442b1852a477a0e9d085041a469a0c7c18f03a5075e0eb852a855f0f040b1921484c338ac9a58e3a849b3fcc810825b1c9108be71c934b1c8d07965a190c483c705fc0ebc6ad03c1074e0eb82f503ca1a120cbc19715790426304860516b1030e83a90d1055d01360268e05068e3822026c36d25123dc2023c0471e2237d4186802b805637d4023804b1e0a01340678f08809b37d40258f05009a3c3428180491daa011c78886350c5e3c5c8888f18805704240418df51e1600c408480471e2200ac78c86271e2e) (ReplayFast.packedGroup 6 0x66c54480a30296085c53a414b9fe20ccc74140af815e1334288838b036e0b1405480bd0a221334268801b0686144c11d838b099e06dc28080af0586052c162829b0902000c17c8051001a188c05d83c1041e0e340c4c5a7011502be26684d1003614441c584cf09b21a8c94c8511099a133c289823b0716136435181b70036134424d80af06a6475c8ae863b10a502be26684cf0a2208ec1c584d9036e02bc35184d100060be400d849d0936068419182ef02960b7c258838d0ade0624539438da0b2085c7e043538d46000c7418e77042e20f40a543438a22133c26684d100360d4c1c6839b036e0d0c191814a8687134411d8003099e144c1a1439b89260e36288838b85b21a821a9c01b0476144c1c4433387160684544414b8d4622a40a542f98036134426684cf0a220be419985110142144c028801b04760d4c2408d310616083c37b83a71d290d4e288801b0476133c10580a10bae3f0c232835287133ecc7de836d1c310be628884cf099a134411d801b05f10d0e10b81cb83963fc217cc003064603cc10b8ff11f1a0be40ce8712866703cc191c369234e421c35141c183823912158c2b11c01022e0458f708327064c7fa42f9807602dc17c82131f1a067482943198006099c117821306173ecc7dd825b1c31074e354842903a636ca12fc511014214e42f38aa4839b17a415341bf805e467410940719cd2405412d9038809f013c1a1836d1fcd013e71e83351c59013612d902c804700bc18c401b804605d411d84d1099a133c289800304ce013c026801b045e0b1c09f86ed0de6425c8928749061607347178e011bc6097c1c6878b112a131c0898241037e376c0388c76839b144c11d817500461344001804f009a006c267822f04ce1334163813f0dda425c892830b0de61d2412d8ebd039a131a185ce1f1e963f64025910f04820c8c1f18b430c12093200dc04f009a134411d8003099e1bdc00d8e1f1fe23adc3f58ee88037013c18d804d081e134411d8003099a133c289849b0616414c1bd801b1d850c2e11d8175009e1bdc12f830b09a2099c00180230633467409f430b8096012476d425f809e0134268823b0006133c7238de3003637ba027c4d10476099c001802302ea13342678513093e12e418581cb009e390c71f813f07a21bcc3a481cd0631013e185830706da3d3c81e813f0dda425c437903f07563a6c0278647048213b4821916904bd0c2e1838fed1c3e3d2c09f86ed0de6425c137886f1fde0eac7328e96860f0c1c7f48e1f06863f62183c30706da096c80b43079c5e0cd471f42c7860e3fb2158cf4b04b63d320e0c42b1fdd013608a84cd0a26070421d804d23fa10a20e0c4cd2642013608a8010804705d411d84d1099a133c28885130972011c7b88f8d009a3e147a08e0901161bdc76e801b1d56045437b8edd1f123dc4097830d05623e3c2e884ed0a8a008c29881c085630c9c28c401b87aa006a131c2630d5107360388513076a0c2c4cb41cb9c8e0db4820408b9c12096c7be407180e20dfc144801080e301c4289823b099a133c04580191b663e34829822f0b4e072c82c408b89a208ec00181cd00e2144c1da84cd099e11cc0458307045e0e2c29b853b07120b1c158803d01c6039420e810f18b901be040806e858f2c6c0408a7a856310e410d825b1bc5022e0e6823b00e2144c1da837f099a0b1c1c585370a7602ec1d580a71d02022c071828b25861194237408b80224b0c19984650fce022c55441cd80e205d411d84cd0a26073400c82b1058f390c183836d058d0ac624d849f099e133400c82db0c3602041bf838b0a7614bc158824d1d0a475c3de42b1899e133400c82db09b2480c268839b0b4e0ac400184ed093612e409780b70dda425c01186890ba23bdc8dd822e85633d4c1e080ad05610e6e023812f016e1bb47a084b909da1a242e88f8c860f0c1c80d41cd839a120a1c6c25b221e38021c4cdd904b639ea0e6c0710616144c11d84d1099a133c17681cd05c714dc23741cd8712044c08a82e31d86000c0e6822e87130e3471a83351c9d0c2e145848285db456c3de42e39be6096c7784071899e144428980a100e20b8c2808285038d0b8e28983b50a222de216dc68f2405071e1a9822e80e31444289830b02ea08ec26882db05c6000c03880bb0142137c20e830c80e309e471f8f4f033a1fdc03881c7207e0eac74d42e385b6144c1858175047613441b6804d000638043fb81c70392376c1d58e4485b7144c11d84cd05b60db472142db899a144c28880a104760b1e0b7805120ae0b6c81e423b899a144428980510476028415780e700120b1c1a38385004a05bc2348e4f1cce0b6e24080bb22b60b8a163c23b0a22144c26884cd099e0b1c117830d08d20e24176833f1e3e3dbc16d8fb087130a2407983891bee387410d833b1bbe04547104389a5120cfc78f8fdb0436045475a42ed9bee381470a82db833a085c1ac883d01e50b1e11d85110a260abc07380090142133426782db25120c3405d80a709be10741638ffc85b700247148e250712375c05d807509be0c34163c0a125861074232840b06a50abe288823b05b6028211dc51309a2133426782c70ca611ec157839b245601f41768461089e42843e686bf0ece03441f2823b050a0a2451643e59b660f94806444f8a7216cc55285e71ef2)) (q (ReplayFast.packedGroup 6 0x71616c8f6d0512439a05ac21505b21a9421e808301c202d4061c43d166a2e2c5b68d3b151502d604181c50706030c0ff8289088a02d40538223004e31cc83d421585b21a94623861f042a168482f8e6b042e4a242119066842f0efc3d1806c842b311c04182d90d4a187c07082150ac6335400042158142311c30f8faf20be08542da82af20e10856623861f1f5e028416c85ad0b660e54865800084274d2c6f6404182f205fc0208b0a8367118c1b98475070620c40d98444840b01dc20f83408407206400442018246009a0e8d0d5001105a61da899480ef0ffc00c407182d2072a00cc08300e20a041a080fd0032499490985671b660f1c1fb822e80e3266c070801905060d041ef86a500a203f408b899b01a201c40e8807724920a8c05d84b701a507461ef86a5081e03f4102856721ce0bd457e8b7717120c24430831101420cdc00d81d10a86222a038c34107be1a941fb807106820fdc1ef86a513362a2c5c4825116da0c0404281d1072107ce14181a1803606820e9c7c50ecd06860c983cf0a2d066e944833b068e38720c8c0a90b86064419b4193803643120b4d289068e38a2069c3010325019e004809f25821f2c382853701a6020c0338037001a158c042850f1d1e1a5c4df8971160e1e444c1406781a605a44df806701ae1644432899080cf019c4c141698fd2020a069c2c1013e117c04180d300121a7c00890e5050e122c20e84fb12f62042069c2c1013e117c29b82690ad2027c160893b0f86422c37286ab01a6181427d40d380221aac2fe8083083a034c0748583013a3c3a069c083054a004204fc0d312f22654041809f136a28d4008409f88e2027c4d98169131249ec3ea908f251e26b20b4c0d312f248f44ca409f81a625e44ca80830d3a027c3408988813f265404189ad0c0e1aac3eb90d718d213ec04f801081a7265400889ad010605a44c48a9313660aec14092910f921dcc3e880d309f505a60fc827502d2347c4d941698106027c16a84fa81ab0c04811403792ae020c01b84fb08e60354119896281ab00dc27d808312ba05a44aa8937083a03520b4c16903f625920b4c459010624dc51a82f112a500de0418957006e254c4ae816912ca0684340819b12aa0b7c4a88c6921ae0a143eb90e50cea00220d0c16912ca020c34e92af12c5066e01b895314ee24da0b4c03712a6020c51a893682bb006c41c4037806e258c85887c90ee61f444ae4037926e020c549803712aa12cc4b240718ace36cc03841518b8e039a0a5c6f70a320f1a0a4cbcd178a0e7c591411d88361084049811d029228a4008934304864abc5184149812628aa08ec4210836024c515842100221a640f98421081e2a0c1f1809314520f8c04983c3140628c43348304821731840858b7f16ee0474630815d251e0aa459a41039b66109415e810314ad04b61da8c82823b168414882e50f0e2fea085c5a1021630a4148410b82960c7c0a8814b0bce0474516899b02164a3c3e487cd0d761afc1448461017602f41ba807d00ea103c3b3864101a2141408b81490fcd042e0a58a8b02d22b440c281510bce057459a811d145a07fc4cd84610582190c94782d30f861f2437287330ee6091441584e30176042c0e8809d07ae10c409641698296188c4cd415196ee052e101811d98c230a4061cda315fa2ddc59a81f913361ec406140af8b821a3c10086cf219502a600d91d480f702a42b1800080cf0b0c14290870286469c033929880df11a416340238e7e1bbc1dd401b899a01ec0db8023099e480c03784d10476000c00d851105ee415c7fa905d245e0674413814b02a20ccc3c9407b80de134411d80030046006c26684cf0a22020c82b905d0032067403d8a2d01c2097c557407ba46a0952037c02304763e42011c01b0476134426785110a26126c037802300f6120408e80ae829704cc1ac853708a208f457b411da2b6000c02880bb108a02b408e90f5063208bc18582410de2085c3978276823b11f410784df07560a8c23340af804601ec0378513099e133411d801b00a212042688003023a06dc34b82db0a2202ba08ec16f1f7e3fb4829803b04261bcc137811d2036083c74f8e651c85047618d82c6815f0024171899480f701bc0118697099e133416d801b047613442888513000606dc03d838904ce072c10986f304de02bc13c819d151209741da86351fd102be7f6903d0b2a390a03dc0af00de006c11d85110a260c1c196811d00f64c4c1a78851001e0eda08ec513099e08ec0e5801b099a01bc01182db047a25ea057c513099a08ec00d8023036e126c057830723760472057c23b0a2602bc26f8306815f006c289849b0f661ef48dd82b8814720cc4cb40238106006c288816500de0b84011823b09a213342678513217a028c00c80a119aa096429c8aa502d220cc82040a39f7e414c31a903c8047144413184d10476028c0018513099e02bc723822f0dee3bdc02480231f1902be268806f0d221444289801b03a5028e037869109a208ec00d84cd099e144428981d320a501be266823b00de126c289801b1f7e3fb42688003099e414c01d82130de609bc31a8e4304b646541bd406f803608ec26884cd099e1444001838b036e02bc35183690732028c1b4800d0296066c10b821500de3b120cdc00d06d23f0c03788668297101c53a40a38006) (ReplayFast.packedGroup 6 0x278c225811b032d0156011801905b21a84170800b0042024c023819700be287442f86170ad2015443282d9004600840cb800b14c200640508a0b21621f0c384832104fe0a3a02ac2d90016298400c80a10046008450590b10f921c743e185e90582190c00880830e66015410f405f85b2002c53080190142008c0108a0b21621f2438e87c30bd20b043218011010607e46dd933900ab0d840c1813b13c60b1404781b4808f002c008823f0105008e0058a2c80430a1407e400b80320b6401192250046002c010829923690086011800b05be020c00c828b008e1472005c0230016006405082d9032e0154145802120d606040ab86a102760b8417782b500be06140f6882916aa2c8c0fc827519fe1cd202fc12705b22abc5428a7d02e207e40e682752191015601182d9040a065c093805f00aa2aba02fc0230106002c1408181027600840ab9213056a0064050818503da0b5c19c809d03aa1c2c38187b10345011e056859d2501008e0118127016a006404181650bf6006404181650016028416c83091f36439c0e282c90512161c31987390be63eb2011c08301c2006404181650016006405082d9214e0a34184837f1f36384c7c8831d02210086295800b8042008c00580b88043011c010817501f9008e011923d0046002c08180968047008c023c00b1459008e432802102c60b6400c800b0142038c0758db30ace0c84757400b804213dc00c800b008a058c01140458036145a011c00b0106011414082dd05de499416c8205004205cc0b3806d008e02ec05e822500fa052c0328db30ace3de402f8f691c22008c7c0406d85b2065c09380190142042c0f68055955629f40b887c90ee61f445524045803202840228127061101160108019010605940b984431c2600bc03686c521b643f47bd801905b2132c1f680b706fe0654146400b8042006427b8083008a015416c86a105c242140ba800b0c4643d2032c2d90291017e23082948017005c005805f104901568358045816a011408185fa808b02940108173024e13dc28280190142020c79490f50612011402f80470726082c0b2801901420c2416c828d1c263e0c771837f005e019402a86c50d8e43f43b4813d07620bfa052c02102e605d400d8127016a13dc00c80a101060b64052851702ca43d418483291c263db402280470f3206fc7d640a58032020c0b280a480ff0b74844921280ab0b641678b548043008402a807f026e049c13f8285017104de09b8147029a0b641458a60829b006405080830f620c4a0a3c28b13c504de16c8285039d042e00c80a105b20a9c0f68aec804301fc02a831f087a28b45458ad105060a240c28b3500422bf2081c01904c50296173821080ff188c041405580aa13340bc807f014a040c00c82d9040e042a081c08302f2040c02a410b80320b6463c859b0e72148c0c5878101690296041817900aa0294081c1b10179029603f801901420b640bc813b17122a2c4148ad080ff020c0bc805501fa08b202ac17901060154978807f01fa0064041816500fe040c09d8019032628b400c80a101060b645c48a8b105214e45688fcf1eba0004052824b1669040e081808300aa01fc1bf801901420b641af80fd02ca2e2454585391cce40441b3903681fb006416c80fc8207020c03f801905b202f405d8225145a03f633382f680ff0154268808302aa003c271405589a2006404182d900aa01fc17b86a105c20bbc161840880ff015400c82d901060594311828c80ab134406d80190106059416c930700aa04dc03f405596da0064041816501420b6405a843d00aa117429b81cf1eba3e8c0e48afd04a62e2a06dc01905b2488c85e40c38ed20ef2042c22d02f90066085801880430b0432183e08033168400c8291004202145a38bbb25fa1f54847928f175d02162d08019052202141218a4f03f62872042c0c3010a082404140c3803202d404282c30b420a440418c4701260a1c842829f01861f0c79685e301b608e2061d08b0eee1aac5ab8bc718d22f3a042c5a100320a4404280c321621f0c84580d701fa2d2a061c5a100320a4416c8b2515e24bf40a687d4810b16841488461010602145928af125fa1f5436d82ca810b118404190b10f9a1afc165402186fe12342d080190522118401087cd0d7e1f0c84580850ece030c07e8af1150a2c1c5a540fda5fa07da042c08515624bf454240c3803202d4161837f0106004414382b7210900861bf80190b420a44947866f091a2a9200cc0c3247a042c16c80c30106112c0cb82d703fe008400c8103028e0a9c5dc808500220b6414080fd179a0e7c5e2414780220a0407e8147033223a45d9414791d22aaa081c2d705b22f5c55881991775006616c80190206030c16e8083021607fc140915b04d6003c07a8147094242740aa8cf50845006604183830032038c3fe826a8033308400c402185b2030c041844b032e07fc53e810b164a2c8c16b827f0c760a5c10a8b110042004458e80fd81fa006210ac2d916460b7458b928f255e1f0c58e86e521162c3464e8a86818728b40ff810b17160b6423782bf01862dfc14e8b7683ff219418f40fd81fa2fda0eec2f30175030e4158018816b28b404182d901c21a9410a80b50186020c05080e10706308410b82731b4607fc2228f23061221440ee4217810603840e286230611))) (q (q (ReplayFast.packedGroup 6 0xbb403b8070809b0ab4026811d074a169c027405589e20112027c19107720cd4100404d809e40040268e5480270e1401a8f96801f02ec0538013001e004408e80bd03c203cc0af820d1961003e009807b00a2003c2ec800500220d34145935c801f004c0538055001e451202ac07b00a2113405581348027029c055807b023a01441f48055004e004c06b80c90bb2078402280f3020e06ec87181c6820f04dc06481e103264482079c479038201bc23c818881af047405580550026029c01383e900f6014406b80f3025207840bb822881e7051421340d7823a0fa409b807b00a2049c08b822101ae0f9c079813903c21ab42ec83fd019a01943458271021103ce09b815d21d61a8a06bc177017a06bc0d5807b023a014409c81e10d5a176406682b305d62de406b8b9701e501560078246802702ac1f480a700f604740288013004e032c2ec81e1008a064c27b806f00aa057c23c808b0b4e070202acc7b04f60dbc0a1810700aa0f9c65c415fa186071a08ec17f02be047410b80b90b560114116421782fe057c08e8231024e085c01084fb0472078426690c5008a093411985aa847347c437b81df0b560194119c1550379085e0bf815f042e0472118c17f02be047449f821780d2085c116d1f103c105fe2e1817f03c105f608e817d084d05fe08e815f0f4e05f62e1815f023a084408981e282bf057c08e8011042205f42e181e1045a1ab408a817e845b08442e184fb01fa03ac0628117046209f411642318c3e0f14032422d934211bc4748974835b06f4032417d8022057c10880fd0b8605f4356915b065e39cc62280bc82fb057c2e181e082d337bc6f580351be1057e0b4815f042e07820afc16902be4d540f0415f804205a408e81371d26057c26a855d02aa078486280a9008a13dc0bb824d04da0eb465781a682bf065408e802102d204dc74981e1099a4314054804509ee157412683ad09b637a4158865f089208bc206817d09f61bb484b860902bd05f613384c9000505a60b48069065616ac27a84ff09f6008405c815503a206f48264169823a01ec296805102d2158c05c817d035908967ba85ad200906b6010852d132a074420b899682d301140b481ad004226540e8842d132d087e02e82cc835b047403d852d00a205f600280bb01560b320b4c0b91eb60b14022811d00f614b40288865000a05a4356832f02fa05fc00b81ad05d620120b4c52d000a12dc1d1821f22de016c426411d823a031405c85ab008a05aa08ec22d044a05a426690c5008a16ac0e7814b0396047427d4169844a05a4116c21702d508962e1816a823b06f44ca811d132e0ed47ff42238d5a05f210fc55d1e42148210bc5c300d201120cdc5c3218905b6183819b060e05b4710934b1c61080612d8e508323064481441bd8c0a26820c8c3b906da38da0b6c307067e00947ed4169932e00244ca80a321aa0ed47fb410f932a265c1da810e827705a44cb410f8ace028c4138ffc80330f4c00c40dd82760494100816c80f301dc192810e80ef043c27a812700ee011400d842f0512058c05a8121023e10fc07585c101ba10043f38147032201e41cb844705d206f2087c127263a049c09d81cf02c6101420182d1021e1e641b1841106ea44da092c06d024a42d20e5c13b008a064c43b40718ace209c0e580711ca600947fe4215824e05aa108c127016a058c03682d102d6170c26685ab183e145a08ec3dd10662dd2005c11d00150826967800a803b007400542058ea2002a101c3ef001506de0db800a83ff47f400541fba5f6002a0fcc365001507de2fa800a83db0d5400541e98692002a0ecc487001507561ad800a839f4af400541cd861e002a0e2c2ab001506fe118800a836b1ba400541b383b2002a0d8c2330015068e427800a83331d5c0054197a1f6002a0c5c9ab00150616401800a82b3056400541839dae002a0c0d2db001505d6541800a82e31e240054165a68e002a0b1d2c30015055e872800a82ab1b04005414da686002a0a5c6fb001505262af800a828f3c3c005413d8f66002a09dc473001504de23f800a824f1074005411b8836002a085c4750015040e210800a81fb1a6400540eb8d26002a070c4770015036e347800a818b1a7c00540b98d3a002a05bc697001502d6245800a812f12240054083890a002a03dc481001501b6231800a80930124186406980d202042d540498016012400880bd22e201ec0f040498016004404b804906be45c2024c00b0022025c1f78093017a02ec04180ad00da38246868f711f0e0e8476e80490189025e0058011017a02ec0419171012e02b403d809300da43547c340af8016014423a8463015a10cc35a40838016004405e81b30022020c05d81e10756024c05e80ad00da0d44052837f063a109a052d1710015028600880978016118c0d990f8810702f4005801108c6175c03dc0bb015a002c0088463268e06cc213835f2642056426680af0a3d01b62d08011011e07a2032c06500da392401a8e5c80db31041d44065a01238ac0888ff280bf002c1b9847521f606dc8d88dcf040e316a02ac2850d45011e0d3807a8077175c0054023a326002a010c203013d006601d922080170064011802104aa002c011802100320b64350804700aa0b5c0cb400b8016008c0108a0b05b2298400c80a1010609cc13a80db143a) (ReplayFast.packedGroup 6 0x540ea801f02ea0824001401f821643a42c584ff01dd000e093800309f606f407d40158116040c029831b024e000c27d80510216103c06280eb00f605f40de803b003e019427f861b065e176c00a8995132e268487883c308ae1914236845307d60dac3a1401f81d603140ba84fb0216103c28284df015244dc1d98995132e268431c836b0786115c322846d003d014e0458127000613ec081814d02ca03140de805306e601b408581b700ca150c2a6855506620dda045c127000605d427d810303c2022c06280eb037a04248e99137045d022e08180d280a702a40434003817a000c046810300da02ec02881270116137c08584e306e60bec09184530196045c02982890799022e081800303c200a60b280a902b1000e05d8103024e02ac176808b045e133c0ba87990be6456c0568199021212b42e785670206049c176802f017602f403a801301a607bc1e085650132070401d8029007e146c2728003025e0df435b813e8117022c081812701560bb406980fd018a209a045c127020602ac17680d30bc6040c05580bb017a01d42e18c17226a0262043c373021622c40ac405780ae3ba420a8dee80af015c19f80251dcd019e2098067137901be0b48437188204447744057842637aa024c0570192012419f8e5e80af413c81183451c95012619e80c8805f01bc04540138026015c0ab8103024e00bc1768049017a02ec03a8087020e13cc30f86210baa03840a680eb02aa2e74117822b104e05e460b81430131021e06080cc80af040c093802f05da012400981e5008a015c0838629045e0c048718137036202fa024c0130092021c08181dd026e01ec05d80bd00a202ac0f0808d092a0bec08b40878206049c17680130092055c05e80bb00ea023c08b809b02ce079c1368105010e020407e81eb03f5021e1768057017a055c2d082410f3208bc413820b010e09dc8eb872d06fe030a04dc1bb02ea04c2047c103024e0bb40098049017a03e405d807501ea009c04d849500ae01bc0ab85a1048205d409981310416305c13b91890e5a00ec38a876903ea14f41de40498026040c01781f3003603e407a84a3017a02ec01f821c805f004c093810303c5004e0938103022602f403e828b011e004c0f9827d005d004e047828b020602f403e81270512004c017c1e10d5a021402480388027023c14581030026049c176805503ca01140838069005e27c40d4408f8206004c09380ab05da0a2404740cd8bfa07e40d440ab817607840ee83ab023a171a047c08f005e0c02047c11d0601004e14580bd002606dc144815a802702f4047806d00fa02ec08980130206014409381b70a5a001405580d503c201741d585d9225e059410f80cd227a081c33282370072435411240d585da07cc0f28045020e081c05fc155035102ae0db8103024e014c17685bd02b1014e08181270446078201cc127069500d65bc8b37086a2e02009c039036e040c09380390026078401a8039051202aa01ac03502064d2c01c81270026014c03785b301ce00940ab8b6901da02fc6fc80d7028102fe01a8103269600e4093801300a601bc2d980e702ae009470b8b6b017a02ec03a803f017e37b406a8847049205cc6ff40d582064d2c01c8127002600d405d80bd00ea014c03785b301ce055c0128b6b007e02fc0c78173159637fc0e48e37018302a418040bf96d2027402c802701ea10d44234053820600ea01ac10300720e1401d4013806a0bb4356915b036e45cc19785c70272129c24d80e700c6004c1c283b51eae13848344039820600d40128051024e14b400280d506fe01b405e80bb00720bb4356805d22e60cbc2ec8e0d1c06111472c84db09fe072406585ad00ca05a41de824f00a605843b24039817a03541bf8103004a4d2c094822f022a378401c84c707aa1d1c36980bf022637b406080d90416086c0ad8df8817f378405d80bd06fe045c70b8059043202fc2224115820604a411780d5004a4d2c08a8e1703c213340b2819b0c52041a094c1e101aa02f4047877b02c90356081811d006a00940938e5f05da0c02055c0bb0206012401d8385015607841d581b702a102ae081934b024e00bc17680d480af015c9a580251c2d015e70a833f1f6100be00580bb005e137c09381b7002100be00580a900760124037802f26960cfc713851b0152389c02b8dfd09ee04d4022402f80de02a401d81291fc238740178f1f1df605cc5858f49032a02aa017c02f033a0502094c0a90076130c01283851c6e04a409ac0fd018a04c62b38827045d04a605e803b03260114073810709b613dc5b19231011a37fc1178b0b0262174406b81a480df01bc9a580251c0d01be702833f1edd0126024813908b602ea024c00b0b42015402284f501e5002e081800b009100ee037803b02520f2c1ec403b825204d401d81451c860d1c727807b1ccd0516094813500760db4012903d00f6415a09acc0d004a365201dc03b0dee05bc10781351be604ac6ee413582de00ec1078129004a103c27a831b07b504a60db8e251fda0e1c09a8e251fda04a480184df1d320e1c37b812b1dd904d60938010825338940888fec82130934083c261004a0cfc7f240d79c0e38d40ce8df8819340c40888e3c815716b4420404f809e05ac0b6807189ea0112027c16b039a02d42e181ff002202d4062838102da)) (q (ReplayFast.packedGroup 6 0x90a005c007002e007433980010026080c02880070006042c1b980a50032065c0f8917904ae0eac00583568033042c001800706e601b41d781bf0fba0fc41938f071752024400c40178216000c003806d00120dcc052801f0026080c02890d500460ebc3ee807107f2005a011c37300da00cc0f483f50015007e003801d814a006e002893e803301b406e4015800a4c72001c007002a03140ab817500d6000c1428094802b001c001893e80170f2408d815903c213c41b981ff03c2037c0224007800e004408581810016001c02980070141004e0008092801f059405a8005002100360008010800f00140b58005009e0d7405d8007023200340dd805d06c50036002804f017a001c08c80d100fa0004006852d0346115416888270266074c32a400d800a001c08c80bd007a039409180b5000212f40e7800f03d20032007c013000a013c003837502ee02ec00080810ace209c1b184f50756427431180bb013a0004001803500b6003a009c005009e07340e780b50002000c3988184800f0014027835d01760dd405e8001000612d40678059000e058c101821101ee01e43f382d100863bec2b38827069a398c79b9061201a3d64765804b09960c52003c00506ea033c02780bd017612d404e807d0002000c141828902ee001c070814b01060d8c2b3882708aa0eac0998623073a00d44258013002a00ac7578f9500323de200ac5ad0029004e767901320ca006479e400f801e004c00ac2671eaa416436a8e46802716cc2d69072801f3e341b88fa4800f00140008003006d00160008003024e040c0028113000e003c05e80bb02aa01d402c81e30326006c03884a3021200fc01380f50351003e000812709f6001c00780db000a03a44cb89a10c1a0e3a007c00705a2008a003c0050226040c0938003000e004c0f1805500e200a400740138006001408181130026064c038820d02120a84314822e8027000400180050206004c028812703c21ab40168061222647c4881849b094a043400481d103d215746c582fd1329004e0018001000e1a8c09b800502060b940ae81e1222647c40ef849b062d001e0ea80070206000c08583ad00aa0122003c0050226040c37b91f103be438c331883e800b040c001800503e6011402a8193003601c425384f702b2001c0098069005e018c079810900ae0ac40e081c910e5001e08180050006015403881590326049c00084fb0042042402b813b02f500160f080050206000c0e880070206049c3568001000602f48ad80bb00fa0cbc8b980a700d204e42b58038800f0014081800303a201b4081812721f206dc356808922b615ac04240058006040c00a8013004201440938005000e05940c18159092219f42bb81e9016201ca003c005002a004c00181030042014409384ff000e0cbc0f4805d002f324c0958c56800b00040938015002613ec08181ad002a004c0aa81e10206049c3568004802b040c0938e4103c23bcc3568f51002a41343cf80311fd5005677984ff065e01740958e9c800f0ff400b8940800b000489b8007000a09f48b6400589f6001403740078ace401c72d802500cd0016078898480030104145801d000e040c001800101c202dc8d192750ace25ec162809700da00842b1830320a50006023886500820074003810300ca000c000804500aa081c01d80870605000600a800100820a2c00e8005000e040c032800300be00842b183031f7e18b4823401580820074002800702060194001804d00be013400380650206000c020801d003e0052026c865008d00060238041003a0014003810300ca000c432805f0001011e003801d008e040c00181d08003158c1818000808f0194003861f003a069c00281030006011c059804d1b8236fc03b8021209901de08581e906e608d40cb404d800e040c03284df00520132023c065000e187c00e81a70206000c023804509ea060c026c0070082040c001804521c6007401085ab00020c0c89a897b20b5011e032861f003a069c826801d000a001c0818003004206fc0db404185a202e4011401d8516001c081800500ca000c17b81c3016e075c1e08087001d001616f8003000a02e496b8a7702ca0522002c04d000e040c028804700820b7c0328003210a06dc296800503d2076c0c3801d02a5013602690a680cf25ec825404d85be001c0818003008a015427b90b32369011e020800702060a4c00b80ae8083188c001800702064ad42b18015860600ea003c16b000600540208007050201fc27b83630089001e00a804100ca41ac1458375023e02940268047256a001a026c37500060154026404180060d8c0c9401580ca06d400a87e30c3e048408f8265243a48f4020401580ee081403280030516047c05280150ac6426c90e8006802b0194145811f00c2029409080c706ea13ec102800300f6484c91e807f058a35240b98067002901ee032810c80ef13d40018044809b01340044065842a000c6108127039e072a023c0b9018a05c402340078206001c030810d018e0482003c1d90206001c09e4053884e013a01bc10b0389007e73991850c35000e0018515020605aa00ac1b9003d000e001816d0006005401b80b509be02a40a34037800605aa00fc19f006d0056093816b024e062c10881b703da20ac0278077021d0036006803d044d000e09381030116) (q (ReplayFast.packedGroup 3 0x404f92c10f961d843e48773002e001c00789750016000c003846f0012000404f92c10f921dcc220400f8006001c49f800508de0024000809f25821f243b9801501a2265c1b1814f001d005e4cb800706f2000c0038001013e11740048537004204b2009c6730389003e19284fa801706cc27d4001814a001c005801b0026000c0038009014a046c02890d5001e02e400c8003023609fc0d0923d000e00042bd80168033042c08d80ff02020fe41fd83f3024a009c00380b90002219400c857b0052005a00cc00304fe0b7416181fd0ac233940c6913d03fd005e003800112f6159c0718ec88017002c00f81f70002) (ReplayFast.packedGroup 1 0x400680010022000c08580050026000400680071342001c20c80070012003c4cb84130015003e00380a28013001c001846f0012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32309 : (runProg 6 (evenMask 217) (s32309,get4 s32309 0) p32309).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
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
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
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
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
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
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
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
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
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
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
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
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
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
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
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
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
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
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 54, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h14 h15 h16 h60 h64 h68 h78 h79 h80 h84 h88 h98 h103 h104 h106 h124
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u16 (R u15 (R u14 Z778 14) 15) 16)
  have u8 := (R u16 (R u15 (R u14 Z779 14) 15) 16)
  have u32 := (R u16 (R u15 (R u14 Z780 14) 15) 16)
  have u48 := (R u16 (R u15 (R u14 Z781 14) 15) 16)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s32309 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4046 u8 8),(R (R Z7753 u64 64) u98 98),(R u1 Z3 1)⟩,⟨(R u93 Z1287 93),(R Z4979 u12 12),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2235,(R (R Z6000 u68 68) u104 104),Z2235,Z2235⟩,⟨(R u60 Z3003 60),(R (R Z6810 u68 68) u104 104),(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨(R u14 Z256 14),(R Z4442 u106 106),(R Z7852 u64 64),(R u14 Z256 14)⟩,⟨Z1445,Z5441,Z1445,Z1445⟩,⟨Z2473,Z6244,Z2473,Z2473⟩,⟨Z3245,(R Z7012 u104 104),Z3245,Z3245⟩⟩,⟨⟨Z558,Z4616,Z558,Z558⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5606 u32 32),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2616 113),(R Z6452 u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3527,Z7395,Z3527,Z3527⟩⟩,⟨⟨(R (R u84 (R Z1041 u68 68) 84) u88 88),(R Z4836 u8 8),(R (R u84 (R Z1041 u68 68) 84) u88 88),(R (R u84 (R Z1041 u68 68) 84) u88 88)⟩,⟨Z1925,(R Z5739 u32 32),Z1925,Z1925⟩,⟨(R u103 Z2816 103),Z6592,(R u103 Z2816 103),(R u103 Z2816 103)⟩,⟨Z3733,(R Z7657 u88 88),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4094 u12 12) u106 106),(R Z7774 u104 104),(R u65 Z30 65)⟩,⟨Z1330,(R Z5000 u12 12),Z1330,Z1330⟩,⟨Z2286,Z6034,Z2286,Z2286⟩,⟨(R Z3049 u124 124),(R (R Z6841 u68 68) u98 98),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u15 Z317 15),(R Z4496 u48 48),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R u93 Z1490 93),Z5477,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2509 113),(R Z6354 u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R Z3311 u124 124),Z7165,(R Z3311 u124 124),(R Z3311 u124 124)⟩⟩,⟨⟨(R (R Z617 u68 68) u80 80),(R Z4703 u48 48),(R (R Z617 u68 68) u80 80),(R (R Z617 u68 68) u80 80)⟩,⟨Z1789,(R Z5643 u48 48),Z1789,Z1789⟩,⟨(R u113 Z2713 113),(R Z6484 u88 88),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3570,(R (R Z7523 u98 98) u104 104),Z3570,Z3570⟩⟩,⟨⟨Z1114,(R (R Z4858 u8 8) u32 32),Z1114,Z1114⟩,⟨(R (R Z1976 u98 98) u104 104),Z5778,(R (R Z1976 u98 98) u104 104),(R (R Z1976 u98 98) u104 104)⟩,⟨Z2840,(R Z6624 u104 104),Z2840,Z2840⟩,⟨Z3813,(R Z7680 u88 88),Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4316,(R Z7800 u104 104),(R u65 Z69 65)⟩,⟨Z1360,(R (R Z5022 u12 12) u106 106),Z1360,Z1360⟩,⟨(R u109 Z2318 109),(R Z6098 u64 64),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R (R u60 Z3078 60) u64 64),(R (R Z6857 u68 68) u104 104),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4531 u32 32),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 (R u14 Z1510 14) 29),Z5526,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u49 Z2526 49),Z6386,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3339,(R Z7266 u104 104),Z3339,Z3339⟩⟩,⟨⟨(R Z907 u20 20),(R (R Z4741 u8 8) u12 12),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1826,Z5668,Z1826,Z1826⟩,⟨Z2762,Z6520,Z2762,Z2762⟩,⟨Z3632,(R (R Z7570 u88 88) u104 104),Z3632,Z3632⟩⟩,⟨⟨Z1149,(R (R Z4889 u8 8) u48 48),Z1149,Z1149⟩,⟨Z2083,Z5816,Z2083,Z2083⟩,⟨Z2871,Z6668,Z2871,Z2871⟩,⟨Z3868,(R Z7708 u104 104),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4364,Z7824,(R u65 Z129 65)⟩,⟨Z1401,(R (R Z5049 u12 12) u48 48),Z1401,Z1401⟩,⟨(R u45 (R u14 Z2339 14) 45),Z6158,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z3196,(R Z6874 u68 68),Z3196,Z3196⟩⟩,⟨⟨(R (R Z507 u78 78) u106 106),Z4556,(R (R Z507 u78 78) u106 106),(R (R Z507 u78 78) u106 106)⟩,⟨(R u93 Z1583 93),Z5555,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2578 49),Z6422,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3456,(R Z7341 u88 88),Z3456,Z3456⟩⟩,⟨⟨Z962,(R Z4809 u8 8),Z962,Z962⟩,⟨(R (R Z1865 u98 98) u104 104),(R (R Z5712 u32 32) u48 48),(R (R Z1865 u98 98) u104 104),(R (R Z1865 u98 98) u104 104)⟩,⟨Z2783,(R Z6558 u98 98),Z2783,Z2783⟩,⟨Z3675,(R Z7631 u64 64),Z3675,Z3675⟩⟩,⟨⟨Z1193,(R Z4960 u12 12),Z1193,Z1193⟩,⟨Z2162,(R Z5962 u68 68),Z2162,Z2162⟩,⟨Z2942,(R Z6755 u68 68),Z2942,Z2942⟩,⟨(R Z3992 u8 8),(R Z7737 u98 98),(R Z3992 u8 8),(R Z3992 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4064 u12 12),(R Z7757 u98 98),(R u1 Z18 1)⟩,⟨Z1304,(R Z4985 u12 12),Z1304,Z1304⟩,⟨Z2239,(R Z6008 u68 68),Z2239,Z2239⟩,⟨(R u60 Z3009 60),(R (R (R Z6821 u68 68) u88 88) u104 104),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z277,(R Z4452 u48 48),Z277,Z277⟩,⟨(R u84 Z1453 84),(R Z5455 u32 32),(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R (R Z2485 u80 80) u104 104),(R Z6254 u98 98),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3261,Z7017,Z3261,Z3261⟩⟩,⟨⟨Z562,(R (R Z4655 u48 48) u106 106),Z562,Z562⟩,⟨Z1723,(R Z5612 u48 48),Z1723,Z1723⟩,⟨(R u60 Z2645 60),(R Z6460 u88 88),(R u60 Z2645 60),(R u60 Z2645 60)⟩,⟨Z3536,(R Z7501 u88 88),Z3536,Z3536⟩⟩,⟨⟨(R u93 Z1076 93),(R Z4840 u8 8),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1940,(R (R Z5745 u32 32) u48 48),Z1940,Z1940⟩,⟨Z2820,(R Z6600 u64 64),Z2820,Z2820⟩,⟨Z3756,(R (R Z7662 u88 88) u104 104),Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4102 u12 12) u48 48),Z7778,Z35⟩,⟨Z1343,(R (R (R Z5005 u12 12) u32 32) u106 106),Z1343,Z1343⟩,⟨(R (R Z2294 u106 106) u124 124),(R Z6054 u88 88),(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨(R u60 Z3056 60),(R (R Z6845 u68 68) u98 98),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z332,Z4512,Z332,Z332⟩,⟨(R u93 Z1494 93),(R Z5492 u106 106),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2513 113),(R Z6364 u98 98),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R Z3316 u124 124),Z7224,(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),(R Z4708 u48 48),(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨Z1800,Z5649,Z1800,Z1800⟩,⟨(R u113 Z2726 113),(R Z6494 u98 98),(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3578,(R Z7541 u104 104),Z3578,Z3578⟩⟩,⟨⟨Z1120,(R Z4866 u8 8),Z1120,Z1120⟩,⟨(R u103 Z2021 103),Z5784,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2846,Z6634,Z2846,Z2846⟩,⟨Z3826,(R (R Z7684 u64 64) u88 88),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4328 u32 32),(R Z7804 u104 104),(R u1 Z90 1)⟩,⟨Z1368,(R Z5027 u12 12),Z1368,Z1368⟩,⟨(R u109 Z2322 109),(R Z6122 u88 88),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R (R Z6861 u68 68) u104 104),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4536 u32 32) u48 48),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1531 93),(R Z5532 u32 32),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2531 49),Z6394,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3355,Z7280,Z3355,Z3355⟩⟩,⟨⟨(R u84 Z923 84),(R (R (R Z4746 u8 8) u12 12) u48 48),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1830,Z5676,Z1830,Z1830⟩,⟨Z2769,(R Z6534 u98 98),Z2769,Z2769⟩,⟨Z3639,(R Z7588 u98 98),Z3639,Z3639⟩⟩,⟨⟨Z1155,(R (R Z4894 u8 8) u48 48),Z1155,Z1155⟩,⟨(R u109 Z2121 109),(R Z5848 u106 106),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R (R Z2890 u88 88) u104 104),Z6680,(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩,⟨Z3876,(R Z7722 u64 64),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z4375,Z7833,(R (R Z164 u8 8) u20 20)⟩,⟨Z1408,(R Z5056 u12 12),Z1408,Z1408⟩,⟨(R (R Z2381 u78 78) u106 106),Z6182,(R (R Z2381 u78 78) u106 106),(R (R Z2381 u78 78) u106 106)⟩,⟨Z3205,(R (R Z6882 u64 64) u68 68),Z3205,Z3205⟩⟩,⟨⟨Z512,(R Z4572 u48 48),Z512,Z512⟩,⟨(R Z1604 u79 79),(R Z5572 u48 48),(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R u49 Z2588 49),Z6430,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3463,(R (R Z7354 u98 98) u104 104),Z3463,Z3463⟩⟩,⟨⟨(R u84 Z971 84),(R Z4817 u8 8),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R (R (R Z1870 u68 68) u98 98) u104 104),(R (R Z5718 u32 32) u106 106),(R (R (R Z1870 u68 68) u98 98) u104 104),(R (R (R Z1870 u68 68) u98 98) u104 104)⟩,⟨Z2787,(R (R Z6566 u64 64) u98 98),Z2787,Z2787⟩,⟨Z3691,(R Z7640 u88 88),Z3691,Z3691⟩⟩,⟨⟨(R Z1198 u88 88),(R Z4965 u12 12),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2209,(R Z5976 u68 68),Z2209,Z2209⟩,⟨(R u60 Z2959 60),(R Z6766 u68 68),(R u60 Z2959 60),(R u60 Z2959 60)⟩,⟨(R Z4012 u8 8),(R (R Z7741 u98 98) u104 104),(R Z4012 u8 8),(R Z4012 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4074 u12 12),(R (R Z7762 u64 64) u98 98),(R u65 Z22 65)⟩,⟨Z1315,(R Z4990 u12 12),Z1315,Z1315⟩,⟨Z2244,(R Z6016 u68 68),Z2244,Z2244⟩,⟨Z3041,(R (R Z6826 u68 68) u88 88),Z3041,Z3041⟩⟩,⟨⟨Z292,(R Z4470 u32 32),Z292,Z292⟩,⟨(R u29 Z1477 29),Z5464,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u49 Z2491 49),(R Z6264 u104 104),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3294,(R Z7083 u88 88),Z3294,Z3294⟩⟩,⟨⟨Z595,(R Z4667 u106 106),Z595,Z595⟩,⟨Z1730,(R Z5620 u48 48),Z1730,Z1730⟩,⟨(R u84 Z2667 84),(R Z6468 u88 88),(R u84 Z2667 84),(R u84 Z2667 84)⟩,⟨Z3545,(R Z7505 u88 88),Z3545,Z3545⟩⟩,⟨⟨(R u93 Z1088 93),(R Z4848 u8 8),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1947,(R Z5756 u48 48),Z1947,Z1947⟩,⟨(R u103 Z2827 103),(R Z6608 u104 104),(R u103 Z2827 103),(R u103 Z2827 103)⟩,⟨Z3769,(R (R (R Z7666 u64 64) u88 88) u104 104),Z3769,Z3769⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4108 u12 12),(R Z7786 u64 64),(R u1 Z39 1)⟩,⟨Z1352,(R (R Z5010 u12 12) u32 32),Z1352,Z1352⟩,⟨(R u45 Z2302 45),Z6068,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u60 Z3066 60),(R Z6849 u68 68),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R u103 Z345 103),(R Z4516 u32 32),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u93 Z1498 93),(R Z5502 u48 48),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2517 113),(R Z6371 u104 104),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3320,(R (R Z7237 u64 64) u88 88),Z3320,Z3320⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4718,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1818,(R (R Z5656 u32 32) u106 106),Z1818,Z1818⟩,⟨Z2738,(R Z6502 u104 104),Z2738,Z2738⟩,⟨Z3586,(R (R Z7545 u64 64) u104 104),Z3586,Z3586⟩⟩,⟨⟨Z1140,(R Z4872 u8 8),Z1140,Z1140⟩,⟨(R (R u103 Z2026 103) u104 104),(R Z5798 u106 106),(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨Z2853,(R Z6650 u64 64),Z2853,Z2853⟩,⟨Z3835,(R Z7688 u98 98),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4336,(R Z7808 u104 104),(R u1 Z101 1)⟩,⟨Z1381,(R (R Z5038 u12 12) u106 106),Z1381,Z1381⟩,⟨(R u109 Z2326 109),(R Z6132 u98 98),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6865 u68 68),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z459,(R Z4546 u32 32),Z459,Z459⟩,⟨(R u29 Z1564 29),(R (R Z5537 u32 32) u48 48),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2552 113),(R Z6404 u88 88),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3385,Z7290,Z3385,Z3385⟩⟩,⟨⟨Z927,(R Z4799 u8 8),Z927,Z927⟩,⟨Z1834,Z5697,Z1834,Z1834⟩,⟨Z2774,(R Z6542 u98 98),Z2774,Z2774⟩,⟨Z3645,(R Z7606 u104 104),Z3645,Z3645⟩⟩,⟨⟨Z1165,(R Z4900 u8 8),Z1165,Z1165⟩,⟨Z2150,Z5859,Z2150,Z2150⟩,⟨(R u49 Z2895 49),Z6696,(R u49 Z2895 49),(R u49 Z2895 49)⟩,⟨Z3880,Z7727,Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4388,(R Z7842 u64 64),(R u1 Z195 1)⟩,⟨Z1412,Z5427,Z1412,Z1412⟩,⟨(R u45 (R u15 Z2398 15) 45),Z6198,(R u45 (R u15 Z2398 15) 45),(R u45 (R u15 Z2398 15) 45)⟩,⟨Z3209,(R (R Z6974 u88 88) u104 104),Z3209,Z3209⟩⟩,⟨⟨(R u15 Z531 15),Z4587,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1654 u88 88),(R Z5593 u48 48),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2602 113),Z6438,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3493,Z7365,Z3493,Z3493⟩⟩,⟨⟨(R u84 Z1017 84),(R Z4825 u8 8),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R Z1894 u39 39),(R Z5723 u32 32),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2802,Z6576,Z2802,Z2802⟩,⟨Z3708,(R (R (R Z7644 u88 88) u98 98) u104 104),Z3708,Z3708⟩⟩,⟨⟨(R (R Z1224 u8 8) u20 20),(R Z4969 u12 12),(R (R Z1224 u8 8) u20 20),(R (R Z1224 u8 8) u20 20)⟩,⟨Z2217,(R (R Z5984 u68 68) u88 88),Z2217,Z2217⟩,⟨Z2990,(R Z6773 u68 68),Z2990,Z2990⟩,⟨(R Z4028 u8 8),(R (R Z7745 u98 98) u104 104),(R Z4028 u8 8),(R Z4028 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4080 u12 12) u32 32),(R Z7770 u104 104),(R u65 Z26 65)⟩,⟨Z1323,(R (R Z4995 u12 12) u106 106),Z1323,Z1323⟩,⟨(R (R Z2264 u12 12) u48 48),(R Z6024 u68 68),(R (R Z2264 u12 12) u48 48),(R (R Z2264 u12 12) u48 48)⟩,⟨Z3045,(R (R Z6831 u68 68) u104 104),Z3045,Z3045⟩⟩,⟨⟨(R Z298 u78 78),Z4490,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u93 Z1486 93),Z5471,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2505 49),Z6280,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3304,(R Z7132 u98 98),Z3304,Z3304⟩⟩,⟨⟨(R (R Z613 u68 68) u80 80),Z4687,(R (R Z613 u68 68) u80 80),(R (R Z613 u68 68) u80 80)⟩,⟨Z1737,(R Z5634 u106 106),Z1737,Z1737⟩,⟨Z2681,(R Z6476 u88 88),Z2681,Z2681⟩,⟨Z3563,(R Z7510 u88 88),Z3563,Z3563⟩⟩,⟨⟨Z1101,(R (R Z4853 u8 8) u32 32),Z1101,Z1101⟩,⟨(R (R Z1972 u98 98) u104 104),(R Z5772 u106 106),(R (R Z1972 u98 98) u104 104),(R (R Z1972 u98 98) u104 104)⟩,⟨Z2831,(R Z6616 u104 104),Z2831,Z2831⟩,⟨Z3794,(R Z7674 u88 88),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4118 u12 12),(R Z7795 u64 64),(R u1 Z44 1)⟩,⟨Z1356,(R (R Z5016 u12 12) u48 48),Z1356,Z1356⟩,⟨(R u109 Z2314 109),Z6082,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R (R u60 Z3073 60) u64 64),(R Z6853 u68 68),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),(R (R Z4526 u32 32) u106 106),(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5511,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨Z2522,Z6378,Z2522,Z2522⟩,⟨Z3331,(R Z7251 u98 98),Z3331,Z3331⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4737 u8 8) u12 12),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1822,(R Z5661 u32 32),Z1822,Z1822⟩,⟨Z2749,Z6512,Z2749,Z2749⟩,⟨Z3594,Z7559,Z3594,Z3594⟩⟩,⟨⟨(R Z1144 u88 88),(R (R (R Z4884 u8 8) u48 48) u106 106),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R (R (R Z2052 u8 8) u39 39) u48 48),(R Z5809 u48 48),(R (R (R Z2052 u8 8) u39 39) u48 48),(R (R (R Z2052 u8 8) u39 39) u48 48)⟩,⟨(R Z2865 u64 64),Z6660,(R Z2865 u64 64),(R Z2865 u64 64)⟩,⟨Z3859,(R Z7695 u98 98),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4352 u48 48),(R Z7812 u104 104),(R u65 Z125 65)⟩,⟨Z1385,(R Z5043 u12 12),Z1385,Z1385⟩,⟨(R u45 Z2335 45),Z6148,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3181 u64 64),(R Z6870 u68 68),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R Z483 u12 12),(R Z4551 u32 32),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u29 Z1568 29),(R Z5546 u48 48),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R Z2574 u98 98),Z6414,(R Z2574 u98 98),(R Z2574 u98 98)⟩,⟨Z3451,Z7323,Z3451,Z3451⟩⟩,⟨⟨(R Z957 u20 20),(R Z4803 u8 8),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1838,Z5704,Z1838,Z1838⟩,⟨Z2778,(R Z6550 u98 98),Z2778,Z2778⟩,⟨Z3654,Z7624,Z3654,Z3654⟩⟩,⟨⟨Z1172,(R (R Z4955 u12 12) u32 32),Z1172,Z1172⟩,⟨Z2158,Z5871,Z2158,Z2158⟩,⟨(R u113 Z2928 113),(R (R Z6723 u68 68) u104 104),(R u113 Z2928 113),(R u113 Z2928 113)⟩,⟨Z3884,(R (R Z7733 u98 98) u104 104),Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4408,(R Z7847 u64 64),(R u65 Z232 65)⟩,⟨Z1440,Z5434,Z1440,Z1440⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6218,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨(R Z3235 u64 64),Z6987,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z546,Z4600,Z546,Z546⟩,⟨(R (R Z1658 u80 80) u88 88),(R (R Z5601 u32 32) u106 106),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2612 113),(R Z6446 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3500,(R Z7375 u104 104),Z3500,Z3500⟩⟩,⟨⟨(R (R u84 (R Z1036 u68 68) 84) u88 88),(R Z4829 u8 8),(R (R u84 (R Z1036 u68 68) 84) u88 88),(R (R u84 (R Z1036 u68 68) 84) u88 88)⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z5734 u32 32) u106 106),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R Z2810 u39 39),Z6584,(R Z2810 u39 39),(R Z2810 u39 39)⟩,⟨Z3718,(R (R Z7649 u88 88) u98 98),Z3718,Z3718⟩⟩,⟨⟨(R u29 Z1255 29),(R (R Z4974 u12 12) u48 48),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2224,(R (R Z5992 u68 68) u98 98),Z2224,Z2224⟩,⟨(R (R Z2996 u106 106) u124 124),(R Z6797 u68 68),(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩,⟨(R Z4035 u8 8),(R Z7749 u98 98),(R Z4035 u8 8),(R Z4035 u8 8)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4047 u8 8),(R Z7754 u98 98),(R u1 Z12 1)⟩,⟨(R u93 Z1292 93),(R (R Z4980 u12 12) u32 32),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2236,(R Z6002 u68 68),Z2236,Z2236⟩,⟨(R u60 Z3004 60),(R Z6812 u68 68),(R u60 Z3004 60),(R u60 Z3004 60)⟩⟩,⟨⟨(R u14 Z265 14),Z4447,(R u14 Z265 14),(R u14 Z265 14)⟩,⟨(R u84 Z1447 84),Z5444,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R Z2482 u104 104),(R Z6246 u88 88),(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3258,(R Z7013 u104 104),Z3258,Z3258⟩⟩,⟨⟨(R Z559 u79 79),Z4619,(R Z559 u79 79),(R Z559 u79 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5607 u32 32),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2617 113),(R (R Z6454 u88 88) u98 98),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3528,(R Z7397 u64 64),Z3528,Z3528⟩⟩,⟨⟨Z1042,(R Z4837 u8 8),Z1042,Z1042⟩,⟨Z1930,(R Z5741 u32 32),Z1930,Z1930⟩,⟨Z2817,Z6594,Z2817,Z2817⟩,⟨Z3735,(R (R Z7659 u64 64) u88 88),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4095 u12 12) u106 106),(R (R Z7775 u64 64) u104 104),(R u65 Z31 65)⟩,⟨Z1331,(R Z5001 u12 12),Z1331,Z1331⟩,⟨(R (R Z2289 u106 106) u124 124),Z6038,(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨(R Z3050 u124 124),(R (R Z6842 u68 68) u98 98),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z4506,(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨(R u93 Z1491 93),Z5480,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2510 113),(R Z6356 u88 88),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R Z3312 u124 124),(R Z7203 u88 88),(R Z3312 u124 124),(R Z3312 u124 124)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4704 u48 48),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R Z1791 u39 39),(R Z5645 u48 48),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2714 113),(R Z6486 u88 88),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3572,(R Z7531 u104 104),Z3572,Z3572⟩⟩,⟨⟨Z1116,(R Z4862 u8 8),Z1116,Z1116⟩,⟨(R u103 Z2015 103),(R Z5779 u48 48),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2841,(R (R Z6626 u64 64) u104 104),Z2841,Z2841⟩,⟨Z3818,(R (R Z7681 u64 64) u88 88),Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u98 98),Z4318,(R Z7801 u104 104),(R (R Z87 u68 68) u98 98)⟩,⟨Z1362,(R Z5023 u12 12),Z1362,Z1362⟩,⟨(R u109 Z2319 109),Z6106,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z6858 u68 68) u104 104),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u1 Z420 1),(R Z4532 u32 32),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u93 Z1527 93),(R Z5527 u48 48),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2528 49),Z6388,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3351,(R Z7267 u104 104),Z3351,Z3351⟩⟩,⟨⟨(R u84 Z920 84),(R (R Z4742 u8 8) u12 12),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1827,Z5670,Z1827,Z1827⟩,⟨Z2763,Z6524,Z2763,Z2763⟩,⟨Z3633,(R Z7575 u88 88),Z3633,Z3633⟩⟩,⟨⟨Z1152,(R Z4890 u8 8),Z1152,Z1152⟩,⟨(R u45 Z2084 45),(R (R Z5843 u48 48) u106 106),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2877,(R Z6670 u64 64),Z2877,Z2877⟩,⟨Z3873,(R Z7709 u104 104),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4366,Z7825,(R u65 Z130 65)⟩,⟨Z1404,(R (R Z5050 u12 12) u48 48),Z1404,Z1404⟩,⟨(R u109 Z2357 109),Z6162,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3197,(R Z6875 u68 68),Z3197,Z3197⟩⟩,⟨⟨(R (R Z508 u78 78) u106 106),(R Z4563 u106 106),(R (R Z508 u78 78) u106 106),(R (R Z508 u78 78) u106 106)⟩,⟨(R u93 Z1590 93),Z5557,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2579 49),Z6424,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3458,(R (R Z7342 u64 64) u88 88),Z3458,Z3458⟩⟩,⟨⟨(R u84 Z967 84),(R Z4811 u8 8),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R (R (R Z1866 u68 68) u98 98) u104 104),(R Z5713 u32 32),(R (R (R Z1866 u68 68) u98 98) u104 104),(R (R (R Z1866 u68 68) u98 98) u104 104)⟩,⟨Z2784,(R Z6560 u98 98),Z2784,Z2784⟩,⟨Z3677,(R (R Z7635 u88 88) u104 104),Z3677,Z3677⟩⟩,⟨⟨(R Z1195 u88 88),(R (R Z4961 u12 12) u48 48),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2189,(R Z5966 u68 68),Z2189,Z2189⟩,⟨Z2946,(R (R Z6756 u68 68) u104 104),Z2946,Z2946⟩,⟨(R Z3994 u8 8),(R Z7738 u98 98),(R Z3994 u8 8),(R Z3994 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4066 u12 12),(R (R Z7758 u64 64) u98 98),(R u65 Z19 65)⟩,⟨Z1307,(R (R Z4986 u12 12) u48 48),Z1307,Z1307⟩,⟨Z2240,(R Z6010 u68 68),Z2240,Z2240⟩,⟨Z3018,(R (R Z6822 u68 68) u88 88),Z3018,Z3018⟩⟩,⟨⟨Z285,Z4454,Z285,Z285⟩,⟨(R u84 Z1456 84),(R (R Z5459 u32 32) u48 48),(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R (R Z2486 u80 80) u104 104),(R Z6256 u98 98),(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,⟨Z3263,Z7028,Z3263,Z3263⟩⟩,⟨⟨(R Z563 u79 79),(R (R Z4656 u48 48) u106 106),(R Z563 u79 79),(R Z563 u79 79)⟩,⟨Z1725,Z5613,Z1725,Z1725⟩,⟨(R Z2651 u20 20),(R (R Z6462 u88 88) u104 104),(R Z2651 u20 20),(R Z2651 u20 20)⟩,⟨Z3538,(R (R Z7502 u88 88) u98 98),Z3538,Z3538⟩⟩,⟨⟨(R u93 Z1077 93),(R Z4843 u8 8),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1943,(R (R Z5746 u32 32) u48 48),Z1943,Z1943⟩,⟨(R u103 Z2821 103),(R Z6602 u104 104),(R u103 Z2821 103),(R u103 Z2821 103)⟩,⟨Z3763,(R (R Z7663 u88 88) u104 104),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4103 u12 12) u48 48),Z7779,(R u1 Z36 1)⟩,⟨Z1347,(R (R Z5006 u12 12) u32 32),Z1347,Z1347⟩,⟨(R u45 Z2297 45),Z6058,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u60 Z3060 60),(R (R Z6846 u68 68) u98 98),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R u103 Z333 103),(R Z4513 u32 32),(R u103 Z333 103),(R u103 Z333 103)⟩,⟨(R u93 Z1495 93),(R Z5494 u48 48),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2514 113),Z6366,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3317,(R (R Z7230 u88 88) u104 104),Z3317,Z3317⟩⟩,⟨⟨(R u16 (R u15 Z729 15) 16),Z4714,(R u16 (R u15 Z729 15) 16),(R u16 (R u15 Z729 15) 16)⟩,⟨(R u103 Z1808 103),Z5652,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2731,(R Z6496 u98 98),Z2731,Z2731⟩,⟨Z3581,(R Z7542 u104 104),Z3581,Z3581⟩⟩,⟨⟨Z1127,(R Z4867 u8 8),Z1127,Z1127⟩,⟨(R u103 Z2022 103),Z5785,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2847,Z6636,Z2847,Z2847⟩,⟨Z3827,(R Z7685 u88 88),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4330,(R Z7805 u104 104),(R u1 Z91 1)⟩,⟨Z1369,(R Z5028 u12 12),Z1369,Z1369⟩,⟨(R u109 Z2323 109),(R Z6124 u88 88),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R (R Z6862 u64 64) u68 68) u104 104),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4538 u32 32),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1533 93),(R Z5533 u32 32),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2532 49),Z6396,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3357,Z7284,Z3357,Z3357⟩⟩,⟨⟨(R u84 Z924 84),(R (R Z4747 u8 8) u12 12),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1831,(R (R Z5688 u48 48) u106 106),Z1831,Z1831⟩,⟨Z2771,(R Z6536 u98 98),Z2771,Z2771⟩,⟨Z3641,(R (R Z7589 u98 98) u104 104),Z3641,Z3641⟩⟩,⟨⟨Z1157,(R (R Z4896 u8 8) u48 48),Z1157,Z1157⟩,⟨(R u109 Z2122 109),(R Z5853 u48 48),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R (R Z2891 u88 88) u104 104),Z6683,(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩,⟨Z3877,Z7724,Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R Z4378 u32 32),Z7835,(R (R Z165 u12 12) u20 20)⟩,⟨Z1409,Z5421,Z1409,Z1409⟩,⟨Z2382,(R Z6186 u88 88),Z2382,Z2382⟩,⟨Z3206,(R (R Z6883 u64 64) u68 68),Z3206,Z3206⟩⟩,⟨⟨(R u15 Z524 15),Z4576,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1639,(R Z5577 u48 48),Z1639,Z1639⟩,⟨(R u49 Z2589 49),Z6432,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3465,(R Z7356 u98 98),Z3465,Z3465⟩⟩,⟨⟨Z979,(R Z4820 u8 8),Z979,Z979⟩,⟨Z1871,(R Z5719 u32 32),Z1871,Z1871⟩,⟨Z2789,(R (R Z6568 u64 64) u98 98),Z2789,Z2789⟩,⟨Z3694,(R Z7641 u88 88),Z3694,Z3694⟩⟩,⟨⟨(R Z1199 u88 88),(R Z4966 u12 12),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2210,(R Z5978 u68 68),Z2210,Z2210⟩,⟨(R u60 Z2962 60),(R (R Z6769 u68 68) u98 98),(R u60 Z2962 60),(R u60 Z2962 60)⟩,⟨(R Z4013 u8 8),(R (R Z7742 u98 98) u104 104),(R Z4013 u8 8),(R Z4013 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4077 u12 12) u32 32),(R Z7763 u98 98),(R u65 Z23 65)⟩,⟨Z1318,(R (R Z4991 u12 12) u32 32),Z1318,Z1318⟩,⟨(R u60 Z2245 60),(R Z6018 u68 68),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨Z3042,(R (R (R Z6828 u64 64) u68 68) u88 88),Z3042,Z3042⟩⟩,⟨⟨(R Z294 u78 78),Z4475,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u29 (R Z1483 u13 13) 29),(R Z5466 u106 106),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u49 Z2494 49),Z6270,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3298,(R Z7087 u104 104),Z3298,Z3298⟩⟩,⟨⟨Z601,(R Z4671 u106 106),Z601,Z601⟩,⟨Z1734,Z5621,Z1734,Z1734⟩,⟨(R u84 Z2670 84),(R Z6470 u88 88),(R u84 Z2670 84),(R u84 Z2670 84)⟩,⟨Z3546,(R Z7506 u88 88),Z3546,Z3546⟩⟩,⟨⟨Z1091,(R (R Z4849 u8 8) u32 32),Z1091,Z1091⟩,⟨Z1949,Z5757,Z1949,Z1949⟩,⟨Z2828,(R Z6610 u104 104),Z2828,Z2828⟩,⟨Z3773,(R Z7668 u88 88),Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4114 u12 12),Z7788,(R u1 Z41 1)⟩,⟨Z1353,(R (R Z5011 u12 12) u32 32),Z1353,Z1353⟩,⟨(R u45 Z2306 45),(R Z6070 u104 104),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u60 Z3067 60),(R Z6850 u68 68),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R Z347 u79 79),(R Z4518 u32 32),(R Z347 u79 79),(R Z347 u79 79)⟩,⟨(R u93 Z1499 93),Z5505,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2518 113),(R Z6372 u104 104),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3321,(R Z7240 u104 104),Z3321,Z3321⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4719,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1819,(R Z5657 u32 32),Z1819,Z1819⟩,⟨Z2742,(R Z6504 u104 104),Z2742,Z2742⟩,⟨Z3589,Z7547,Z3589,Z3589⟩⟩,⟨⟨Z1141,(R Z4874 u8 8),Z1141,Z1141⟩,⟨(R (R u103 Z2027 103) u104 104),(R Z5802 u48 48),(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨Z2856,Z6654,Z2856,Z2856⟩,⟨Z3840,(R (R Z7689 u98 98) u104 104),Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4342 u106 106),(R Z7809 u104 104),(R u1 Z102 1)⟩,⟨Z1382,(R (R Z5040 u12 12) u106 106),Z1382,Z1382⟩,⟨(R u109 Z2328 109),(R Z6138 u104 104),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3158,(R Z6866 u68 68),Z3158,Z3158⟩⟩,⟨⟨(R u14 Z466 14),(R Z4547 u32 32),(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R u29 (R u15 Z1565 15) 29),(R Z5540 u32 32),(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨(R u113 Z2553 113),Z6408,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3417,(R Z7291 u64 64),Z3417,Z3417⟩⟩,⟨⟨Z928,(R Z4800 u8 8),Z928,Z928⟩,⟨Z1835,(R Z5698 u48 48),Z1835,Z1835⟩,⟨Z2775,(R Z6544 u98 98),Z2775,Z2775⟩,⟨Z3649,(R Z7608 u104 104),Z3649,Z3649⟩⟩,⟨⟨Z1167,(R Z4952 u12 12),Z1167,Z1167⟩,⟨Z2151,(R Z5864 u48 48),Z2151,Z2151⟩,⟨Z2916,(R Z6708 u64 64),Z2916,Z2916⟩,⟨Z3881,Z7730,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4402 u48 48),Z7843,(R u1 Z206 1)⟩,⟨Z1413,Z5429,Z1413,Z1413⟩,⟨(R u109 Z2409 109),(R Z6202 u104 104),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3211,(R Z6975 u88 88),Z3211,Z3211⟩⟩,⟨⟨(R Z536 u12 12),Z4588,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R Z1655 u80 80),Z5594,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2603 113),Z6440,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3495,(R Z7371 u104 104),Z3495,Z3495⟩⟩,⟨⟨(R u84 Z1019 84),(R Z4826 u8 8),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z5724 u32 32),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2805,Z6578,Z2805,Z2805⟩,⟨Z3710,(R (R Z7645 u88 88) u98 98),Z3710,Z3710⟩⟩,⟨⟨(R (R (R Z1226 u8 8) u20 20) u32 32),(R Z4970 u12 12),(R (R (R Z1226 u8 8) u20 20) u32 32),(R (R (R Z1226 u8 8) u20 20) u32 32)⟩,⟨Z2219,(R Z5986 u68 68),Z2219,Z2219⟩,⟨(R (R Z2993 u106 106) u124 124),(R Z6774 u68 68),(R (R Z2993 u106 106) u124 124),(R (R Z2993 u106 106) u124 124)⟩,⟨(R (R Z4032 u8 8) u48 48),(R (R Z7746 u98 98) u104 104),(R (R Z4032 u8 8) u48 48),(R (R Z4032 u8 8) u48 48)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4082 u12 12),(R Z7771 u104 104),(R u65 Z27 65)⟩,⟨Z1327,(R Z4996 u12 12),Z1327,Z1327⟩,⟨Z2273,(R (R Z6026 u64 64) u68 68),Z2273,Z2273⟩,⟨(R Z3046 u124 124),(R Z6837 u68 68),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R Z299 u78 78),Z4492,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u93 Z1487 93),Z5472,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2506 113),Z6288,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3305,(R Z7145 u104 104),Z3305,Z3305⟩⟩,⟨⟨(R Z614 u80 80),Z4691,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1765,(R Z5636 u106 106),Z1765,Z1765⟩,⟨(R u49 Z2682 49),(R Z6478 u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3564,(R (R Z7511 u64 64) u88 88),Z3564,Z3564⟩⟩,⟨⟨Z1107,(R (R (R Z4854 u8 8) u32 32) u48 48),Z1107,Z1107⟩,⟨(R (R Z1973 u98 98) u104 104),(R Z5773 u106 106),(R (R Z1973 u98 98) u104 104),(R (R Z1973 u98 98) u104 104)⟩,⟨(R u103 Z2832 103),(R Z6618 u104 104),(R u103 Z2832 103),(R u103 Z2832 103)⟩,⟨Z3799,(R (R Z7677 u64 64) u88 88),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4119 u12 12),(R Z7797 u104 104),(R u1 Z45 1)⟩,⟨Z1357,(R Z5017 u12 12),Z1357,Z1357⟩,⟨(R u109 Z2315 109),Z6086,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R (R u60 Z3074 60) u64 64),(R Z6854 u68 68),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨(R (R (R (R Z404 u68 68) u80 80) u88 88) u104 104),(R (R Z4527 u32 32) u106 106),(R (R (R (R Z404 u68 68) u80 80) u88 88) u104 104),(R (R (R (R Z404 u68 68) u80 80) u88 88) u104 104)⟩,⟨(R u29 Z1507 29),Z5512,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2523 49),Z6380,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3333,(R Z7254 u98 98),Z3333,Z3333⟩⟩,⟨⟨Z883,(R (R Z4738 u8 8) u12 12),Z883,Z883⟩,⟨Z1823,(R Z5662 u32 32),Z1823,Z1823⟩,⟨Z2750,Z6514,Z2750,Z2750⟩,⟨Z3596,(R Z7560 u64 64),Z3596,Z3596⟩⟩,⟨⟨(R Z1145 u88 88),(R (R Z4885 u8 8) u106 106),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R (R Z2053 u8 8) u39 39),(R Z5810 u48 48),(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨(R Z2866 u64 64),Z6662,(R Z2866 u64 64),(R Z2866 u64 64)⟩,⟨Z3860,(R Z7697 u104 104),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4354,(R Z7815 u104 104),(R u65 Z126 65)⟩,⟨Z1394,(R Z5045 u12 12),Z1394,Z1394⟩,⟨(R u45 (R u14 Z2336 14) 45),Z6150,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨(R Z3182 u64 64),(R Z6871 u68 68),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z488,(R Z4552 u32 32),Z488,Z488⟩,⟨(R u29 (R u15 Z1569 15) 29),Z5549,(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨Z2575,Z6416,Z2575,Z2575⟩,⟨Z3452,(R Z7324 u104 104),Z3452,Z3452⟩⟩,⟨⟨(R Z958 u20 20),(R Z4804 u8 8),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1839,(R Z5708 u32 32),Z1839,Z1839⟩,⟨Z2780,(R Z6552 u98 98),Z2780,Z2780⟩,⟨Z3665,Z7625,Z3665,Z3665⟩⟩,⟨⟨Z1174,(R Z4956 u12 12),Z1174,Z1174⟩,⟨Z2159,(R Z5907 u88 88),Z2159,Z2159⟩,⟨(R u113 Z2933 113),(R (R Z6740 u68 68) u104 104),(R u113 Z2933 113),(R u113 Z2933 113)⟩,⟨Z3885,(R Z7734 u98 98),Z3885,Z3885⟩⟩⟩,⟨⟨⟨Z244,Z4418,(R Z7848 u64 64),Z244⟩,⟨(R u84 Z1441 84),(R Z5436 u106 106),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u109 Z2420 109),(R Z6230 u64 64),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3237,(R Z7001 u104 104),Z3237,Z3237⟩⟩,⟨⟨Z547,(R Z4604 u48 48),Z547,Z547⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5602 u32 32),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2613 113),(R Z6448 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3501,Z7390,Z3501,Z3501⟩⟩,⟨⟨(R (R u84 Z1037 84) u88 88),(R (R Z4831 u8 8) u106 106),(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z5736 u32 32) u106 106),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R Z2811 u39 39),Z6586,(R Z2811 u39 39),(R Z2811 u39 39)⟩,⟨Z3719,(R (R (R Z7651 u64 64) u88 88) u98 98),Z3719,Z3719⟩⟩,⟨⟨(R u29 Z1267 29),(R Z4975 u12 12),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2225,(R Z5994 u68 68),Z2225,Z2225⟩,⟨(R (R Z2998 u106 106) u124 124),(R (R Z6798 u68 68) u104 104),(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩,⟨(R Z4036 u8 8),(R Z7750 u98 98),(R Z4036 u8 8),(R Z4036 u8 8)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4048 u8 8),(R Z7755 u98 98),(R u1 Z15 1)⟩,⟨(R u93 Z1293 93),(R Z4981 u12 12),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2237,(R Z6004 u68 68),Z2237,Z2237⟩,⟨(R u60 Z3005 60),(R (R (R Z6819 u68 68) u88 88) u98 98),(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨(R u14 Z267 14),(R Z4450 u48 48),(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R u84 Z1450 84),(R Z5449 u48 48),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R (R Z2483 u80 80) u104 104),(R Z6248 u88 88),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,⟨Z3259,(R Z7014 u104 104),Z3259,Z3259⟩⟩,⟨⟨(R Z560 u79 79),Z4620,(R Z560 u79 79),(R Z560 u79 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5608,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2628,(R (R Z6456 u88 88) u98 98),Z2628,Z2628⟩,⟨Z3531,(R Z7489 u88 88),Z3531,Z3531⟩⟩,⟨⟨(R u29 Z1044 29),(R (R Z4838 u8 8) u32 32),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1936,(R Z5742 u32 32),Z1936,Z1936⟩,⟨Z2818,Z6596,Z2818,Z2818⟩,⟨Z3737,(R (R Z7660 u88 88) u104 104),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4096 u12 12) u106 106),Z7776,(R u65 Z32 65)⟩,⟨Z1333,(R (R Z5002 u12 12) u32 32),Z1333,Z1333⟩,⟨(R (R Z2291 u106 106) u124 124),Z6046,(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨(R u60 Z3054 60),(R (R Z6843 u68 68) u98 98),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z329,Z4510,Z329,Z329⟩,⟨(R u93 Z1492 93),(R (R Z5489 u48 48) u106 106),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2511 113),Z6358,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R Z3313 u124 124),(R Z7207 u104 104),(R Z3313 u124 124),(R Z3313 u124 124)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4706 u48 48),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u103 Z1796 103),(R Z5646 u48 48),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2719 113),(R Z6488 u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3574,(R Z7539 u104 104),Z3574,Z3574⟩⟩,⟨⟨Z1117,(R (R Z4863 u8 8) u48 48),Z1117,Z1117⟩,⟨(R u103 Z2016 103),(R Z5781 u48 48),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2843,(R (R Z6628 u64 64) u104 104),Z2843,Z2843⟩,⟨Z3823,(R Z7682 u88 88),Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z88,Z4322,(R (R Z7802 u64 64) u104 104),Z88⟩,⟨Z1363,(R (R Z5024 u12 12) u48 48),Z1363,Z1363⟩,⟨(R u109 Z2320 109),Z6114,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z6859 u68 68) u104 104),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z4534 u32 32) u48 48),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u93 Z1528 93),Z5528,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2529 49),Z6390,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3352,(R Z7269 u104 104),Z3352,Z3352⟩⟩,⟨⟨(R u84 Z921 84),(R (R (R Z4744 u8 8) u12 12) u106 106),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1828,Z5671,Z1828,Z1828⟩,⟨Z2764,Z6528,Z2764,Z2764⟩,⟨Z3635,(R (R Z7577 u64 64) u88 88),Z3635,Z3635⟩⟩,⟨⟨Z1153,(R Z4892 u8 8),Z1153,Z1153⟩,⟨(R u45 Z2089 45),(R (R Z5845 u48 48) u106 106),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R Z2888 u88 88),Z6674,(R Z2888 u88 88),(R Z2888 u88 88)⟩,⟨Z3874,(R Z7710 u104 104),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R (R (R Z162 u8 8) u12 12) u20 20),Z4370,Z7827,(R (R (R Z162 u8 8) u12 12) u20 20)⟩,⟨Z1406,(R Z5052 u12 12),Z1406,Z1406⟩,⟨(R u109 Z2358 109),Z6178,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3199,(R Z6876 u68 68),Z3199,Z3199⟩⟩,⟨⟨(R (R Z510 u78 78) u106 106),Z4567,(R (R Z510 u78 78) u106 106),(R (R Z510 u78 78) u106 106)⟩,⟨(R u93 Z1592 93),(R (R Z5567 u48 48) u106 106),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2586 49),Z6426,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3460,(R Z7345 u104 104),Z3460,Z3460⟩⟩,⟨⟨(R u84 Z968 84),(R Z4812 u8 8),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R (R (R Z1867 u68 68) u98 98) u104 104),(R Z5715 u32 32),(R (R (R Z1867 u68 68) u98 98) u104 104),(R (R (R Z1867 u68 68) u98 98) u104 104)⟩,⟨Z2785,(R Z6562 u98 98),Z2785,Z2785⟩,⟨Z3689,(R Z7638 u88 88),Z3689,Z3689⟩⟩,⟨⟨(R Z1196 u88 88),(R Z4962 u12 12),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2197,(R Z5968 u68 68),Z2197,Z2197⟩,⟨(R u60 Z2949 60),(R Z6758 u68 68),(R u60 Z2949 60),(R u60 Z2949 60)⟩,⟨(R Z4002 u8 8),(R Z7739 u98 98),(R Z4002 u8 8),(R Z4002 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4070 u12 12),(R Z7760 u98 98),(R u65 Z20 65)⟩,⟨Z1309,(R Z4987 u12 12),Z1309,Z1309⟩,⟨Z2241,(R Z6012 u68 68),Z2241,Z2241⟩,⟨Z3037,(R (R Z6823 u68 68) u88 88),Z3037,Z3037⟩⟩,⟨⟨Z286,Z4462,Z286,Z286⟩,⟨(R u29 Z1470 29),(R Z5460 u32 32),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R (R Z2487 u80 80) u104 104),Z6258,(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,⟨Z3292,Z7029,Z3292,Z3292⟩⟩,⟨⟨(R Z564 u79 79),(R Z4659 u106 106),(R Z564 u79 79),(R Z564 u79 79)⟩,⟨Z1727,Z5615,Z1727,Z1727⟩,⟨(R u84 Z2661 84),(R (R Z6464 u88 88) u104 104),(R u84 Z2661 84),(R u84 Z2661 84)⟩,⟨Z3540,(R Z7503 u88 88),Z3540,Z3540⟩⟩,⟨⟨(R u93 Z1082 93),(R (R Z4844 u8 8) u48 48),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1945,(R Z5748 u32 32),Z1945,Z1945⟩,⟨Z2822,(R Z6604 u104 104),Z2822,Z2822⟩,⟨Z3765,(R (R Z7664 u88 88) u104 104),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4104 u12 12) u48 48),(R Z7781 u64 64),(R u1 Z37 1)⟩,⟨Z1348,(R (R (R Z5007 u12 12) u32 32) u48 48),Z1348,Z1348⟩,⟨(R u45 Z2298 45),(R Z6062 u98 98),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u60 Z3061 60),(R (R (R Z6847 u64 64) u68 68) u98 98),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R u103 Z336 103),(R Z4514 u32 32),(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R u93 Z1496 93),(R Z5499 u48 48),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2515 113),Z6368,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3318,(R Z7234 u88 88),Z3318,Z3318⟩⟩,⟨⟨(R u15 (R Z750 u13 13) 15),Z4715,(R u15 (R Z750 u13 13) 15),(R u15 (R Z750 u13 13) 15)⟩,⟨(R u103 Z1809 103),(R Z5653 u32 32),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨Z2734,Z6498,Z2734,Z2734⟩,⟨Z3583,(R Z7543 u104 104),Z3583,Z3583⟩⟩,⟨⟨Z1128,(R (R Z4869 u8 8) u106 106),Z1128,Z1128⟩,⟨(R (R u103 Z2024 103) u104 104),Z5788,(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨Z2850,Z6638,Z2850,Z2850⟩,⟨Z3829,(R (R Z7686 u64 64) u88 88),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4331,(R Z7806 u104 104),(R u1 Z92 1)⟩,⟨Z1370,(R (R Z5036 u12 12) u106 106),Z1370,Z1370⟩,⟨(R u109 Z2324 109),Z6126,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z6863 u68 68),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4539 u32 32),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u93 Z1535 93),(R (R Z5535 u32 32) u106 106),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2549 113),(R Z6398 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3359,Z7285,Z3359,Z3359⟩⟩,⟨⟨(R u84 Z925 84),(R (R Z4749 u8 8) u12 12),(R u84 Z925 84),(R u84 Z925 84)⟩,⟨Z1832,(R Z5693 u48 48),Z1832,Z1832⟩,⟨Z2772,(R (R Z6538 u98 98) u104 104),Z2772,Z2772⟩,⟨Z3642,(R Z7597 u104 104),Z3642,Z3642⟩⟩,⟨⟨Z1158,(R (R Z4897 u8 8) u48 48),Z1158,Z1158⟩,⟨(R u109 Z2128 109),(R Z5855 u48 48),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R (R Z2892 u88 88) u104 104),Z6690,(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩,⟨Z3878,Z7725,Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R (R (R Z166 u8 8) u12 12) u20 20),Z4382,(R Z7836 u64 64),(R (R (R Z166 u8 8) u12 12) u20 20)⟩,⟨Z1410,Z5422,Z1410,Z1410⟩,⟨(R u45 Z2394 45),Z6192,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3207,Z6952,Z3207,Z3207⟩⟩,⟨⟨(R u15 Z525 15),Z4583,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1645,(R Z5579 u48 48),Z1645,Z1645⟩,⟨(R u49 Z2590 49),Z6434,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3488,(R Z7357 u98 98),Z3488,Z3488⟩⟩,⟨⟨Z980,(R (R Z4821 u8 8) u48 48),Z980,Z980⟩,⟨(R u45 Z1879 45),(R (R Z5720 u32 32) u48 48),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2792,(R Z6570 u104 104),Z2792,Z2792⟩,⟨Z3696,(R (R Z7642 u64 64) u88 88),Z3696,Z3696⟩⟩,⟨⟨Z1205,(R Z4967 u12 12),Z1205,Z1205⟩,⟨Z2211,(R Z5980 u68 68),Z2211,Z2211⟩,⟨Z2965,(R Z6770 u68 68),Z2965,Z2965⟩,⟨(R Z4016 u8 8),(R (R Z7743 u98 98) u104 104),(R Z4016 u8 8),(R Z4016 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4078 u12 12) u32 32),(R (R Z7767 u64 64) u98 98),(R u65 Z24 65)⟩,⟨Z1321,(R Z4992 u12 12),Z1321,Z1321⟩,⟨(R u60 Z2250 60),(R Z6020 u68 68),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨Z3043,(R (R Z6829 u68 68) u98 98),Z3043,Z3043⟩⟩,⟨⟨(R Z295 u78 78),Z4476,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u93 Z1484 93),(R Z5468 u48 48),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u49 Z2495 49),Z6272,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3299,(R Z7120 u104 104),Z3299,Z3299⟩⟩,⟨⟨Z607,(R Z4676 u48 48),Z607,Z607⟩,⟨Z1735,Z5623,Z1735,Z1735⟩,⟨(R u84 Z2673 84),(R Z6472 u88 88),(R u84 Z2673 84),(R u84 Z2673 84)⟩,⟨Z3547,(R Z7508 u88 88),Z3547,Z3547⟩⟩,⟨⟨Z1095,(R (R Z4850 u8 8) u32 32),Z1095,Z1095⟩,⟨Z1950,(R (R Z5769 u48 48) u106 106),Z1950,Z1950⟩,⟨(R u103 Z2829 103),(R Z6612 u104 104),(R u103 Z2829 103),(R u103 Z2829 103)⟩,⟨Z3774,(R Z7670 u88 88),Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4115 u12 12),Z7789,(R u1 Z42 1)⟩,⟨Z1354,(R Z5012 u12 12),Z1354,Z1354⟩,⟨(R u45 (R Z2312 u13 13) 45),Z6074,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨(R u60 Z3068 60),(R Z6851 u68 68),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R (R (R Z401 u68 68) u80 80) u104 104),(R Z4519 u32 32),(R (R (R Z401 u68 68) u80 80) u104 104),(R (R (R Z401 u68 68) u80 80) u104 104)⟩,⟨Z1500,Z5508,Z1500,Z1500⟩,⟨(R u113 Z2519 113),Z6374,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3325,(R Z7248 u98 98),Z3325,Z3325⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4731,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1820,(R (R Z5658 u32 32) u48 48),Z1820,Z1820⟩,⟨Z2746,Z6506,Z2746,Z2746⟩,⟨Z3591,Z7553,Z3591,Z3591⟩⟩,⟨⟨(R Z1142 u88 88),(R Z4875 u8 8),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R (R u103 Z2028 103) u104 104),Z5803,(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨Z2859,Z6656,Z2859,Z2859⟩,⟨Z3854,(R Z7692 u98 98),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4349 u48 48),(R Z7810 u104 104),(R u1 Z103 1)⟩,⟨Z1383,(R (R Z5041 u12 12) u106 106),Z1383,Z1383⟩,⟨Z2329,(R Z6140 u104 104),Z2329,Z2329⟩,⟨(R Z3179 u64 64),(R (R Z6868 u64 64) u68 68),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u14 Z477 14),(R Z4548 u32 32),(R u14 Z477 14),(R u14 Z477 14)⟩,⟨(R u29 Z1566 29),(R Z5544 u106 106),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2555 113),(R Z6410 u98 98),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3422,(R Z7308 u88 88),Z3422,Z3422⟩⟩,⟨⟨Z934,(R Z4801 u8 8),Z934,Z934⟩,⟨Z1836,(R Z5700 u48 48),Z1836,Z1836⟩,⟨Z2776,(R Z6546 u98 98),Z2776,Z2776⟩,⟨Z3651,(R Z7609 u104 104),Z3651,Z3651⟩⟩,⟨⟨Z1169,(R Z4953 u12 12),Z1169,Z1169⟩,⟨Z2156,(R Z5865 u48 48),Z2156,Z2156⟩,⟨(R u113 Z2921 113),(R Z6712 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩,⟨Z3882,(R Z7731 u64 64),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4404 u48 48),Z7844,(R u65 Z221 65)⟩,⟨(R u60 Z1417 60),(R Z5432 u32 32),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6210,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨(R Z3233 u64 64),(R Z6982 u98 98),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z541,(R Z4595 u106 106),Z541,Z541⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z5598 u32 32),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2604 113),Z6442,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3496,(R Z7372 u104 104),Z3496,Z3496⟩⟩,⟨⟨(R u84 Z1024 84),(R (R Z4827 u8 8) u32 32),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R u109 Z1905 109),(R (R Z5732 u32 32) u106 106),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2808 u39 39),Z6580,(R Z2808 u39 39),(R Z2808 u39 39)⟩,⟨Z3715,(R (R Z7646 u88 88) u98 98),Z3715,Z3715⟩⟩,⟨⟨(R (R (R Z1227 u8 8) u20 20) u32 32),(R (R Z4972 u12 12) u106 106),(R (R (R Z1227 u8 8) u20 20) u32 32),(R (R (R Z1227 u8 8) u20 20) u32 32)⟩,⟨Z2220,(R Z5988 u68 68),Z2220,Z2220⟩,⟨(R Z2994 u124 124),(R (R Z6794 u68 68) u88 88),(R Z2994 u124 124),(R Z2994 u124 124)⟩,⟨(R Z4033 u8 8),(R (R (R Z7747 u64 64) u98 98) u104 104),(R Z4033 u8 8),(R Z4033 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4084 u12 12),(R Z7772 u104 104),(R u65 Z28 65)⟩,⟨Z1328,(R (R Z4997 u12 12) u48 48),Z1328,Z1328⟩,⟨Z2275,(R (R Z6028 u64 64) u68 68),Z2275,Z2275⟩,⟨(R Z3047 u124 124),(R (R Z6839 u68 68) u98 98),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z300,(R Z4494 u48 48),Z300,Z300⟩,⟨(R u93 Z1488 93),(R Z5474 u106 106),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2507 113),Z6350,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3306,(R Z7146 u104 104),Z3306,Z3306⟩⟩,⟨⟨(R Z615 u68 68),(R Z4694 u48 48),(R Z615 u68 68),(R Z615 u68 68)⟩,⟨(R Z1787 u39 39),(R Z5638 u48 48),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2705,(R Z6480 u88 88),Z2705,Z2705⟩,⟨Z3566,(R Z7514 u104 104),Z3566,Z3566⟩⟩,⟨⟨Z1108,(R (R Z4855 u8 8) u32 32),Z1108,Z1108⟩,⟨(R Z1974 u104 104),(R Z5774 u48 48),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u103 Z2833 103),(R Z6620 u104 104),(R u103 Z2833 103),(R u103 Z2833 103)⟩,⟨Z3800,(R Z7678 u88 88),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4120 u12 12),(R Z7798 u104 104),(R u65 Z66 65)⟩,⟨Z1358,(R Z5019 u12 12),Z1358,Z1358⟩,⟨(R u109 Z2316 109),Z6090,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R (R u60 Z3075 60) u64 64),(R (R Z6855 u64 64) u68 68),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R (R (R (R Z405 u68 68) u80 80) u88 88) u104 104),(R (R Z4528 u32 32) u106 106),(R (R (R (R Z405 u68 68) u80 80) u88 88) u104 104),(R (R (R (R Z405 u68 68) u80 80) u88 88) u104 104)⟩,⟨(R u29 (R u14 Z1508 14) 29),(R Z5516 u48 48),(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u49 Z2524 49),Z6382,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3335,(R Z7257 u104 104),Z3335,Z3335⟩⟩,⟨⟨(R Z904 u20 20),(R (R Z4739 u8 8) u12 12),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1824,Z5666,Z1824,Z1824⟩,⟨Z2754,Z6516,Z2754,Z2754⟩,⟨Z3613,Z7561,Z3613,Z3613⟩⟩,⟨⟨(R Z1147 u88 88),(R (R Z4887 u8 8) u106 106),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R (R (R Z2054 u8 8) u39 39) u48 48),Z5812,(R (R (R Z2054 u8 8) u39 39) u48 48),(R (R (R Z2054 u8 8) u39 39) u48 48)⟩,⟨Z2867,Z6664,Z2867,Z2867⟩,⟨Z3861,(R Z7705 u104 104),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4356,(R (R Z7816 u64 64) u104 104),(R u65 Z127 65)⟩,⟨Z1395,(R Z5046 u12 12),Z1395,Z1395⟩,⟨(R u45 Z2337 45),Z6154,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3183,(R Z6872 u68 68),Z3183,Z3183⟩⟩,⟨⟨Z499,Z4553,Z499,Z499⟩,⟨(R u93 Z1580 93),Z5550,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2576 49),(R Z6418 u104 104),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3454,(R (R Z7335 u88 88) u104 104),Z3454,Z3454⟩⟩,⟨⟨(R Z959 u20 20),(R (R Z4806 u8 8) u106 106),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1844,(R (R Z5710 u32 32) u106 106),Z1844,Z1844⟩,⟨Z2781,(R Z6554 u98 98),Z2781,Z2781⟩,⟨Z3672,(R Z7626 u64 64),Z3672,Z3672⟩⟩,⟨⟨Z1186,(R Z4957 u12 12),Z1186,Z1186⟩,⟨Z2160,(R Z5954 u68 68),Z2160,Z2160⟩,⟨(R u113 Z2934 113),(R Z6743 u68 68),(R u113 Z2934 113),(R u113 Z2934 113)⟩,⟨Z3886,(R Z7735 u98 98),Z3886,Z3886⟩⟩⟩,⟨⟨⟨Z247,Z4422,Z7849,Z247⟩,⟨Z1442,(R Z5438 u48 48),Z1442,Z1442⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6240,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3242,(R Z7010 u104 104),Z3242,Z3242⟩⟩,⟨⟨Z548,Z4608,Z548,Z548⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5603 u32 32) u48 48),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2614 113),(R Z6450 u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3505,Z7393,Z3505,Z3505⟩⟩,⟨⟨(R (R u84 (R Z1038 u68 68) 84) u88 88),(R Z4832 u8 8),(R (R u84 (R Z1038 u68 68) 84) u88 88),(R (R u84 (R Z1038 u68 68) 84) u88 88)⟩,⟨(R u109 Z1917 109),(R (R Z5737 u32 32) u106 106),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R Z2812 u39 39),Z6588,(R Z2812 u39 39),(R Z2812 u39 39)⟩,⟨Z3722,(R (R Z7652 u88 88) u104 104),Z3722,Z3722⟩⟩,⟨⟨(R u93 Z1281 93),(R Z4977 u12 12),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2229,(R Z5996 u68 68),Z2229,Z2229⟩,⟨Z2999,(R (R Z6808 u68 68) u98 98),Z2999,Z2999⟩,⟨(R Z4042 u8 8),(R Z7751 u98 98),(R Z4042 u8 8),(R Z4042 u8 8)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z4062 u12 12),(R Z7756 u98 98),(R u1 Z16 1)⟩,⟨(R u93 Z1299 93),(R Z4982 u12 12),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2238,(R Z6006 u68 68),Z2238,Z2238⟩,⟨(R u60 Z3006 60),(R (R Z6820 u68 68) u88 88),(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩,⟨⟨Z276,(R Z4451 u48 48),Z276,Z276⟩,⟨Z1451,(R Z5454 u32 32),Z1451,Z1451⟩,⟨(R Z2484 u80 80),Z6252,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3260,(R (R Z7015 u64 64) u104 104),Z3260,Z3260⟩⟩,⟨⟨(R Z561 u79 79),(R Z4651 u106 106),(R Z561 u79 79),(R Z561 u79 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5610 u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u60 Z2633 60),(R Z6458 u88 88),(R u60 Z2633 60),(R u60 Z2633 60)⟩,⟨Z3533,(R Z7493 u104 104),Z3533,Z3533⟩⟩,⟨⟨(R u93 Z1070 93),(R Z4839 u8 8),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1937,(R (R Z5743 u32 32) u48 48),Z1937,Z1937⟩,⟨(R u103 Z2819 103),(R Z6598 u64 64),(R u103 Z2819 103),(R u103 Z2819 103)⟩,⟨Z3739,(R (R Z7661 u88 88) u104 104),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4099 u12 12),Z7777,(R u65 Z34 65)⟩,⟨Z1342,(R (R Z5003 u12 12) u32 32),Z1342,Z1342⟩,⟨(R (R Z2292 u106 106) u124 124),Z6050,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨(R u60 Z3055 60),(R (R Z6844 u68 68) u98 98),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R u103 Z330 103),Z4511,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R u93 Z1493 93),(R Z5490 u106 106),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2512 113),(R Z6362 u98 98),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R Z3315 u124 124),Z7212,(R Z3315 u124 124),(R Z3315 u124 124)⟩⟩,⟨⟨(R u16 (R u14 Z682 14) 16),(R Z4707 u48 48),(R u16 (R u14 Z682 14) 16),(R u16 (R u14 Z682 14) 16)⟩,⟨(R u103 Z1798 103),Z5648,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2720 113),(R (R Z6490 u64 64) u88 88),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3575,(R Z7540 u104 104),Z3575,Z3575⟩⟩,⟨⟨Z1119,(R Z4864 u8 8),Z1119,Z1119⟩,⟨(R u103 Z2019 103),(R Z5782 u48 48),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2844,Z6630,Z2844,Z2844⟩,⟨Z3825,(R Z7683 u88 88),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4326 u32 32),(R Z7803 u104 104),(R u1 Z89 1)⟩,⟨Z1364,(R Z5025 u12 12),Z1364,Z1364⟩,⟨(R u109 Z2321 109),Z6118,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R (R Z6860 u68 68) u104 104),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4535 u32 32) u48 48),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1530 93),Z5531,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2530 49),Z6392,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3353,Z7275,Z3353,Z3353⟩⟩,⟨⟨(R u84 Z922 84),(R (R Z4745 u8 8) u12 12),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1829,(R Z5675 u48 48),Z1829,Z1829⟩,⟨Z2768,(R Z6532 u64 64),Z2768,Z2768⟩,⟨Z3637,Z7585,Z3637,Z3637⟩⟩,⟨⟨Z1154,(R Z4893 u8 8),Z1154,Z1154⟩,⟨(R u45 Z2090 45),(R (R Z5846 u48 48) u106 106),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R (R Z2889 u88 88) u104 104),Z6676,(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩,⟨Z3875,(R (R Z7711 u64 64) u104 104),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),Z4374,(R Z7832 u64 64),(R (R Z163 u8 8) u12 12)⟩,⟨Z1407,(R Z5053 u12 12),Z1407,Z1407⟩,⟨(R u109 Z2363 109),Z6180,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3202,(R (R Z6877 u64 64) u68 68),Z3202,Z3202⟩⟩,⟨⟨(R (R Z511 u78 78) u106 106),Z4568,(R (R Z511 u78 78) u106 106),(R (R Z511 u78 78) u106 106)⟩,⟨(R u93 Z1594 93),(R Z5568 u106 106),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2587 49),Z6428,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3462,(R Z7353 u98 98),Z3462,Z3462⟩⟩,⟨⟨(R u84 Z970 84),(R Z4816 u8 8),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R (R Z1869 u68 68) u104 104),(R Z5716 u32 32),(R (R Z1869 u68 68) u104 104),(R (R Z1869 u68 68) u104 104)⟩,⟨Z2786,(R Z6564 u98 98),Z2786,Z2786⟩,⟨Z3690,(R Z7639 u88 88),Z3690,Z3690⟩⟩,⟨⟨(R Z1197 u88 88),(R Z4964 u12 12),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2198,(R Z5974 u68 68),Z2198,Z2198⟩,⟨(R u60 Z2958 60),(R Z6761 u68 68),(R u60 Z2958 60),(R u60 Z2958 60)⟩,⟨(R (R Z4006 u8 8) u32 32),(R (R Z7740 u64 64) u98 98),(R (R Z4006 u8 8) u32 32),(R (R Z4006 u8 8) u32 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4071 u12 12),(R Z7761 u98 98),(R u65 Z21 65)⟩,⟨Z1311,(R Z4989 u12 12),Z1311,Z1311⟩,⟨Z2242,(R Z6014 u68 68),Z2242,Z2242⟩,⟨Z3038,(R (R Z6825 u68 68) u88 88),Z3038,Z3038⟩⟩,⟨⟨Z289,Z4463,Z289,Z289⟩,⟨(R u29 Z1473 29),(R Z5462 u32 32),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u49 Z2490 49),(R Z6262 u104 104),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3293,(R Z7030 u64 64),Z3293,Z3293⟩⟩,⟨⟨Z594,(R Z4666 u106 106),Z594,Z594⟩,⟨Z1729,Z5616,Z1729,Z1729⟩,⟨(R u84 Z2664 84),(R Z6466 u88 88),(R u84 Z2664 84),(R u84 Z2664 84)⟩,⟨Z3542,(R (R Z7504 u88 88) u104 104),Z3542,Z3542⟩⟩,⟨⟨(R u93 Z1083 93),(R Z4845 u8 8),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1946,(R Z5752 u32 32),Z1946,Z1946⟩,⟨(R u103 Z2823 103),(R Z6606 u104 104),(R u103 Z2823 103),(R u103 Z2823 103)⟩,⟨Z3767,(R (R Z7665 u88 88) u104 104),Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4106 u12 12),Z7785,(R u1 Z38 1)⟩,⟨Z1349,(R (R Z5008 u12 12) u32 32),Z1349,Z1349⟩,⟨(R u45 Z2299 45),Z6066,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u60 Z3062 60),(R (R Z6848 u68 68) u104 104),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R u103 Z342 103),(R Z4515 u32 32),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u93 Z1497 93),(R Z5501 u48 48),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2516 113),(R Z6370 u104 104),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3319,(R Z7235 u88 88),Z3319,Z3319⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4716,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1815,(R Z5654 u32 32),Z1815,Z1815⟩,⟨Z2737,Z6500,Z2737,Z2737⟩,⟨Z3585,(R Z7544 u104 104),Z3585,Z3585⟩⟩,⟨⟨Z1138,(R (R Z4871 u8 8) u48 48),Z1138,Z1138⟩,⟨(R (R u103 Z2025 103) u104 104),(R (R Z5797 u48 48) u106 106),(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨Z2852,Z6640,Z2852,Z2852⟩,⟨Z3830,(R (R Z7687 u64 64) u88 88),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4334,(R (R Z7807 u64 64) u104 104),(R u1 Z100 1)⟩,⟨Z1380,(R (R (R Z5037 u12 12) u48 48) u106 106),Z1380,Z1380⟩,⟨(R u109 Z2325 109),(R Z6130 u98 98),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6864 u68 68),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z455,(R Z4540 u32 32),Z455,Z455⟩,⟨Z1553,(R Z5536 u32 32),Z1553,Z1553⟩,⟨(R u113 Z2550 113),(R Z6402 u88 88),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3382,Z7287,Z3382,Z3382⟩⟩,⟨⟨Z926,(R (R Z4750 u8 8) u12 12),Z926,Z926⟩,⟨Z1833,Z5694,Z1833,Z1833⟩,⟨Z2773,(R (R Z6540 u98 98) u104 104),Z2773,Z2773⟩,⟨Z3644,(R Z7605 u104 104),Z3644,Z3644⟩⟩,⟨⟨Z1160,(R Z4899 u8 8),Z1160,Z1160⟩,⟨(R Z2133 u106 106),(R Z5856 u48 48),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2893,Z6694,Z2893,Z2893⟩,⟨Z3879,(R Z7726 u64 64),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R (R (R Z167 u8 8) u12 12) u20 20),Z4384,(R Z7841 u64 64),(R (R (R Z167 u8 8) u12 12) u20 20)⟩,⟨Z1411,(R Z5426 u48 48),Z1411,Z1411⟩,⟨(R u45 (R u15 Z2395 15) 45),(R Z6194 u98 98),(R u45 (R u15 Z2395 15) 45),(R u45 (R u15 Z2395 15) 45)⟩,⟨Z3208,(R Z6971 u88 88),Z3208,Z3208⟩⟩,⟨⟨(R u15 Z530 15),Z4586,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z5580 u48 48),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u49 Z2591 49),Z6436,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3489,(R Z7362 u104 104),Z3489,Z3489⟩⟩,⟨⟨Z988,(R Z4822 u8 8),Z988,Z988⟩,⟨(R u45 Z1880 45),(R Z5721 u32 32),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨Z2796,(R Z6572 u104 104),Z2796,Z2796⟩,⟨Z3707,(R (R Z7643 u88 88) u98 98),Z3707,Z3707⟩⟩,⟨⟨(R (R (R Z1222 u8 8) u20 20) u32 32),(R (R Z4968 u12 12) u32 32),(R (R (R Z1222 u8 8) u20 20) u32 32),(R (R (R Z1222 u8 8) u20 20) u32 32)⟩,⟨Z2212,(R (R Z5982 u68 68) u88 88),Z2212,Z2212⟩,⟨Z2979,(R (R Z6771 u68 68) u104 104),Z2979,Z2979⟩,⟨(R (R Z4024 u8 8) u106 106),(R (R Z7744 u98 98) u104 104),(R (R Z4024 u8 8) u106 106),(R (R Z4024 u8 8) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4079 u12 12) u32 32),(R Z7769 u104 104),(R u65 Z25 65)⟩,⟨Z1322,(R Z4993 u12 12),Z1322,Z1322⟩,⟨(R u60 Z2256 60),(R Z6022 u68 68),(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨Z3044,(R Z6830 u68 68),Z3044,Z3044⟩⟩,⟨⟨(R Z297 u78 78),Z4480,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u93 Z1485 93),Z5469,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u49 Z2497 49),Z6274,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3300,(R (R Z7129 u98 98) u104 104),Z3300,Z3300⟩⟩,⟨⟨(R (R Z612 u68 68) u80 80),Z4679,(R (R Z612 u68 68) u80 80),(R (R Z612 u68 68) u80 80)⟩,⟨Z1736,(R (R Z5633 u48 48) u106 106),Z1736,Z1736⟩,⟨(R Z2675 u124 124),(R Z6474 u88 88),(R Z2675 u124 124),(R Z2675 u124 124)⟩,⟨Z3550,(R Z7509 u88 88),Z3550,Z3550⟩⟩,⟨⟨Z1096,(R (R (R Z4852 u8 8) u32 32) u106 106),Z1096,Z1096⟩,⟨(R (R Z1971 u98 98) u104 104),(R Z5770 u106 106),(R (R Z1971 u98 98) u104 104),(R (R Z1971 u98 98) u104 104)⟩,⟨(R u103 Z2830 103),(R Z6614 u104 104),(R u103 Z2830 103),(R u103 Z2830 103)⟩,⟨Z3793,(R Z7673 u88 88),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4116 u12 12),(R Z7790 u64 64),(R u1 Z43 1)⟩,⟨Z1355,(R (R Z5014 u12 12) u106 106),Z1355,Z1355⟩,⟨(R u109 Z2313 109),Z6078,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u60 Z3072 60),(R Z6852 u68 68),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R (R (R Z402 u68 68) u88 88) u104 104),(R Z4520 u32 32),(R (R (R Z402 u68 68) u88 88) u104 104),(R (R (R Z402 u68 68) u88 88) u104 104)⟩,⟨(R u29 Z1505 29),(R Z5510 u32 32),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2521 113),Z6376,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3328,(R (R Z7249 u98 98) u104 104),Z3328,Z3328⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4736 u8 8) u12 12),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1821,(R Z5659 u32 32),Z1821,Z1821⟩,⟨Z2748,Z6510,Z2748,Z2748⟩,⟨Z3593,Z7558,Z3593,Z3593⟩⟩,⟨⟨(R Z1143 u88 88),(R (R Z4883 u8 8) u106 106),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2042,(R Z5807 u48 48),Z2042,Z2042⟩,⟨(R Z2861 u64 64),Z6658,(R Z2861 u64 64),(R Z2861 u64 64)⟩,⟨Z3858,(R Z7694 u98 98),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4350 u48 48),(R (R Z7811 u64 64) u104 104),(R u1 Z104 1)⟩,⟨Z1384,(R (R Z5042 u12 12) u48 48),Z1384,Z1384⟩,⟨(R u45 Z2334 45),Z6146,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R Z3180 u64 64),(R Z6869 u68 68),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u14 Z478 14),(R Z4550 u32 32),(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R u29 (R u15 Z1567 15) 29),Z5545,(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨(R u113 Z2557 113),(R Z6412 u98 98),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3427,(R Z7312 u104 104),Z3427,Z3427⟩⟩,⟨⟨Z936,(R (R Z4802 u8 8) u32 32),Z936,Z936⟩,⟨Z1837,(R Z5701 u48 48),Z1837,Z1837⟩,⟨Z2777,(R Z6548 u98 98),Z2777,Z2777⟩,⟨Z3653,Z7618,Z3653,Z3653⟩⟩,⟨⟨Z1170,(R Z4954 u12 12),Z1170,Z1170⟩,⟨Z2157,(R Z5868 u48 48),Z2157,Z2157⟩,⟨(R u113 Z2927 113),(R (R Z6721 u68 68) u98 98),(R u113 Z2927 113),(R u113 Z2927 113)⟩,⟨Z3883,(R Z7732 u64 64),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4406,Z7846,(R u65 Z226 65)⟩,⟨(R (R (R Z1434 u12 12) u20 20) u32 32),Z5433,(R (R (R Z1434 u12 12) u20 20) u32 32),(R (R (R Z1434 u12 12) u20 20) u32 32)⟩,⟨(R u109 Z2411 109),Z6214,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R Z3234 u64 64),(R Z6984 u104 104),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z542,Z4599,Z542,Z542⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z5599 u32 32),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2605 113),Z6444,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3498,(R Z7374 u104 104),Z3498,Z3498⟩⟩,⟨⟨(R u84 Z1030 84),(R Z4828 u8 8),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R u109 Z1906 109),(R (R (R Z5733 u32 32) u48 48) u106 106),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2809,Z6582,Z2809,Z2809⟩,⟨Z3716,(R (R Z7648 u88 88) u98 98),Z3716,Z3716⟩⟩,⟨⟨Z1254,(R Z4973 u12 12),Z1254,Z1254⟩,⟨Z2223,(R (R Z5990 u68 68) u98 98),Z2223,Z2223⟩,⟨(R (R Z2995 u106 106) u124 124),(R (R Z6796 u68 68) u98 98),(R (R Z2995 u106 106) u124 124),(R (R Z2995 u106 106) u124 124)⟩,⟨(R Z4034 u8 8),(R Z7748 u98 98),(R Z4034 u8 8),(R Z4034 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4088 u12 12),(R Z7773 u104 104),(R u65 Z29 65)⟩,⟨Z1329,(R Z4998 u12 12),Z1329,Z1329⟩,⟨Z2277,Z6030,Z2277,Z2277⟩,⟨(R Z3048 u124 124),(R (R (R Z6840 u68 68) u98 98) u104 104),(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨(R u15 Z314 15),(R Z4495 u48 48),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R u93 Z1489 93),(R Z5476 u48 48),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2508 113),Z6352,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3310,(R Z7147 u104 104),Z3310,Z3310⟩⟩,⟨⟨(R (R Z616 u68 68) u80 80),(R Z4696 u48 48),(R (R Z616 u68 68) u80 80),(R (R Z616 u68 68) u80 80)⟩,⟨(R Z1788 u39 39),Z5639,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2708 113),(R Z6482 u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3569,(R Z7522 u98 98),Z3569,Z3569⟩⟩,⟨⟨Z1111,(R (R Z4857 u8 8) u32 32),Z1111,Z1111⟩,⟨(R Z1975 u98 98),Z5777,(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨Z2835,(R Z6622 u104 104),Z2835,Z2835⟩,⟨Z3803,(R Z7679 u88 88),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4314,(R Z7799 u104 104),(R u65 Z67 65)⟩,⟨Z1359,(R Z5020 u12 12),Z1359,Z1359⟩,⟨(R u109 Z2317 109),Z6094,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R (R u60 Z3077 60) u64 64),(R (R Z6856 u68 68) u104 104),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨Z406,(R Z4530 u32 32),Z406,Z406⟩,⟨(R u29 Z1509 29),Z5522,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2525 49),Z6384,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3337,Z7262,Z3337,Z3337⟩⟩,⟨⟨(R Z906 u20 20),(R (R (R Z4740 u8 8) u12 12) u32 32),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1825,(R Z5667 u48 48),Z1825,Z1825⟩,⟨Z2757,Z6518,Z2757,Z2757⟩,⟨Z3620,(R Z7565 u64 64),Z3620,Z3620⟩⟩,⟨⟨Z1148,(R (R Z4888 u8 8) u106 106),Z1148,Z1148⟩,⟨(R (R (R Z2055 u8 8) u39 39) u48 48),Z5813,(R (R (R Z2055 u8 8) u39 39) u48 48),(R (R (R Z2055 u8 8) u39 39) u48 48)⟩,⟨Z2868,Z6666,Z2868,Z2868⟩,⟨Z3866,(R Z7707 u104 104),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4362,(R (R Z7817 u64 64) u104 104),(R u65 Z128 65)⟩,⟨Z1396,(R (R Z5047 u12 12) u48 48),Z1396,Z1396⟩,⟨(R u45 (R u14 Z2338 14) 45),Z6156,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z3195,(R (R Z6873 u64 64) u68 68),Z3195,Z3195⟩⟩,⟨⟨(R Z506 u78 78),Z4554,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u93 Z1581 93),(R Z5554 u48 48),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2577 49),(R Z6420 u104 104),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3455,(R Z7340 u88 88),Z3455,Z3455⟩⟩,⟨⟨(R Z960 u20 20),(R (R Z4808 u8 8) u48 48),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1852,(R Z5711 u32 32),Z1852,Z1852⟩,⟨Z2782,(R Z6556 u98 98),Z2782,Z2782⟩,⟨Z3674,Z7630,Z3674,Z3674⟩⟩,⟨⟨Z1191,(R (R Z4959 u12 12) u106 106),Z1191,Z1191⟩,⟨Z2161,(R Z5958 u68 68),Z2161,Z2161⟩,⟨(R u113 Z2939 113),(R (R Z6754 u68 68) u98 98),(R u113 Z2939 113),(R u113 Z2939 113)⟩,⟨(R (R Z3976 u8 8) u12 12),(R Z7736 u98 98),(R (R Z3976 u8 8) u12 12),(R (R Z3976 u8 8) u12 12)⟩⟩⟩,⟨⟨⟨(R u14 Z255 14),(R Z4426 u32 32),(R Z7851 u64 64),(R u14 Z255 14)⟩,⟨(R u84 Z1444 84),Z5439,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨Z2467,Z6242,Z2467,Z2467⟩,⟨Z3243,(R Z7011 u104 104),Z3243,Z3243⟩⟩,⟨⟨Z554,Z4615,Z554,Z554⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5604 u32 32),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2615 113),(R Z6451 u88 88),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3506,(R Z7394 u64 64),Z3506,Z3506⟩⟩,⟨⟨(R (R u84 (R Z1040 u68 68) 84) u88 88),(R (R Z4833 u8 8) u48 48),(R (R u84 (R Z1040 u68 68) 84) u88 88),(R (R u84 (R Z1040 u68 68) 84) u88 88)⟩,⟨Z1924,(R (R Z5738 u32 32) u48 48),Z1924,Z1924⟩,⟨Z2815,Z6590,Z2815,Z2815⟩,⟨Z3729,(R Z7653 u88 88),Z3729,Z3729⟩⟩,⟨⟨(R u93 Z1286 93),(R Z4978 u12 12),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2232,(R (R Z5998 u68 68) u104 104),Z2232,Z2232⟩,⟨(R u60 Z3000 60),(R Z6809 u68 68),(R u60 Z3000 60),(R u60 Z3000 60)⟩,⟨(R Z4044 u8 8),(R Z7752 u98 98),(R Z4044 u8 8),(R Z4044 u8 8)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32309 ok32309)
