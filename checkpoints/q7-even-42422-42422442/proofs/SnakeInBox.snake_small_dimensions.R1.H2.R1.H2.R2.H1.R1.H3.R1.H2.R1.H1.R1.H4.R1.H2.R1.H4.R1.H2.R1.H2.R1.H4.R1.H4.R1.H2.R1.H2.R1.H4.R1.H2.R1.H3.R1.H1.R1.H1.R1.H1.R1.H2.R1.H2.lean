import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s35017 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506557) (lf 936856480538820676) (lf 57349)) (node (lf 10847144907794593103878) (lf 6420241635954756255760) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 15906513037) (lf 9150485879449511854132) (lf 15906513037) (lf 15906513037)) (node (lf 136905641205941) (lf 138004682096696) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 11208351879) (lf 10940039198) (lf 11208351879) (lf 11208351879)) (node (lf 96218744414351) (lf 9297933719155262193694) (lf 96218744414351) (lf 96218744414351)) (node (lf 1549304248956297288) (lf 9298167936022699835476) (lf 1549304248956297288) (lf 1549304248956297288)) (node (lf 2056427) (lf 17181925464) (lf 2056427) (lf 2056427))) (node (node (lf 11745353871) (lf 13087653934) (lf 11745353871) (lf 11745353871)) (node (lf 135802505322663) (lf 900815594260594734) (lf 135802505322663) (lf 135802505322663)) (node (lf 1925349) (lf 1130511268005314572) (lf 1925349) (lf 1925349)) (node (lf 3195149) (lf 1153011673955860492) (lf 3195149) (lf 3195149))) (node (node (lf 118209782145171) (lf 1135017070347386952) (lf 118209782145171) (lf 118209782145171)) (node (lf 17248559295) (lf 105564659515436) (lf 17248559295) (lf 17248559295)) (node (lf 136904835670185) (lf 1044920335768289302) (lf 136904835670185) (lf 136904835670185)) (node (lf 3195205) (lf 747687701855387684) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1597573) (lf 783715955024183312) (lf 1098992666072973382) (lf 1597573)) (node (lf 92919941079177) (lf 98965710602256) (lf 92919941079177) (lf 92919941079177)) (node (lf 1712209) (lf 109963377180726) (lf 1712209) (lf 1712209)) (node (lf 69826975162423) (lf 1071964473856475204) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 9731907717) (lf 109964250382408) (lf 9731907717) (lf 9731907717)) (node (lf 1369129474180087824) (lf 8264952079822667284510) (lf 1369129474180087824) (lf 1369129474180087824)) (node (lf 794717) (lf 139653010145376) (lf 794717) (lf 794717)) (node (lf 14093884496544902529086) (lf 140754334613612) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 9731956873) (lf 12080021539) (lf 9731956873) (lf 9731956873)) (node (lf 1007677) (lf 1116992774421282870) (lf 1007677) (lf 1007677)) (node (lf 7852597349) (lf 698140415144149006) (lf 7852597349) (lf 7852597349)) (node (lf 3490077) (lf 738668407972724750) (lf 3490077) (lf 3490077))) (node (node (lf 1302559) (lf 1753283) (lf 1302559) (lf 1302559)) (node (lf 15369576645) (lf 9371954890327439704108) (lf 15369576645) (lf 15369576645)) (node (lf 139104127639725) (lf 137999715713060) (lf 139104127639725) (lf 139104127639725)) (node (lf 3424597) (lf 1044925280483328036) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1409392645) (lf 117660831580176) (lf 1153055658985029712) (lf 1409392645)) (node (lf 11611234443) (lf 109960827043856) (lf 11611234443) (lf 11611234443)) (node (lf 8929188018558074372242) (lf 9371846814931498893376) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 140204310323383) (lf 130852286480454) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 3020005387) (lf 954857689941966892) (lf 3020005387) (lf 3020005387)) (node (lf 64324987412501) (lf 109961766567966) (lf 64324987412501) (lf 64324987412501)) (node (lf 17114603743) (lf 882790748243132424) (lf 17114603743) (lf 17114603743)) (node (lf 141304358772929) (lf 675614715594063880) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 7748434236364146507923) (lf 12214255651) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 532541) (lf 136353804517496) (lf 532541) (lf 532541)) (node (lf 16443547845) (lf 738675560972320788) (lf 16443547845) (lf 16443547845)) (node (lf 3309863) (lf 140747018534926) (lf 3309863) (lf 3309863))) (node (node (lf 1843393) (lf 16644333688) (lf 1843393) (lf 1843393)) (node (lf 40136939708425) (lf 9371765740242601426990) (lf 40136939708425) (lf 40136939708425)) (node (lf 17114718383) (lf 140754334023716) (lf 17114718383) (lf 17114718383)) (node (lf 3514795) (lf 882796791127900198) (lf 3514795) (lf 3514795)))) (node (node (node (lf 7231862348606289805445) (lf 1143993478645571600) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 130303739125925) (lf 774711505488019486) (lf 130303739125925) (lf 130303739125925)) (node (lf 9003002017000365523092) (lf 9298113886230101524552) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 66528306077753) (lf 1130534362313244752) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 25840603766799) (lf 810743594935025710) (lf 25840603766799) (lf 25840603766799)) (node (lf 134152566636692) (lf 139648580960286) (lf 134152566636692) (lf 134152566636692)) (node (lf 15101305041) (lf 1098963530357309448) (lf 15101305041) (lf 15101305041)) (node (lf 3260675) (lf 1044909887320539144) (lf 3260675) (lf 3260675))) (node (node (lf 1237015) (lf 1116998268757762112) (lf 1237015) (lf 1237015)) (node (lf 4228243487) (lf 8264952087519248678956) (lf 4228243487) (lf 4228243487)) (node (lf 15638257831) (lf 1130537656821645332) (lf 15638257831) (lf 15638257831)) (node (lf 3424567) (lf 7674584207470803320854) (lf 3424567) (lf 3424567))) (node (node (lf 10773348927598900822020) (lf 6641539514444890226704) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 57730333745161) (lf 1144031964774252590) (lf 57730333745161) (lf 57730333745161)) (node (lf 68727329300565) (lf 1130537658029604902) (lf 68727329300565) (lf 68727329300565)) (node (lf 3309935) (lf 140750642249784) (lf 3309935) (lf 3309935))))) (node (node (node (node (lf 90119) (lf 3408255) (lf 9002947964452679057476) (lf 90119)) (node (lf 127005338443943) (lf 94567664025616) (lf 127005338443943) (lf 127005338443943)) (node (lf 129757137731780) (lf 116560312827956) (lf 129757137731780) (lf 129757137731780)) (node (lf 139104664330421) (lf 138005219033144) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 40133315338245) (lf 1116999920575774750) (lf 40133315338245) (lf 40133315338245)) (node (lf 131403384938639) (lf 7084333437505344225310) (lf 131403384938639) (lf 131403384938639)) (node (lf 1827037) (lf 9298276022413756923988) (lf 1827037) (lf 1827037)) (node (lf 14020088513050138345532) (lf 1130534363923857512) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 1140973581) (lf 1135002774548742190) (lf 1140973581) (lf 1140973581)) (node (lf 1107989974220161174) (lf 819754099502661684) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1925351) (lf 85221547114508) (lf 1925351) (lf 1925351)) (node (lf 3244303) (lf 140746884055052) (lf 3244303) (lf 3244303))) (node (node (lf 7896026205551422750854) (lf 1008922877850550356) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 614467) (lf 7822320301741961707564) (lf 614467) (lf 614467)) (node (lf 9150634525732254580904) (lf 1098963531296833558) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3342661) (lf 1153012775078117412) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1597575) (lf 878300893047848976) (lf 134148203937862) (lf 1597575)) (node (lf 92919873962120) (lf 7379517363785671557136) (lf 92919873962120) (lf 92919873962120)) (node (lf 1843409) (lf 1008923976489762870) (lf 1843409) (lf 1843409)) (node (lf 136905775538391) (lf 1107993268728021060) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 11342585993) (lf 1597608) (lf 11342585993) (lf 11342585993)) (node (lf 3691405331) (lf 8264961087021922041886) (lf 3691405331) (lf 3691405331)) (node (lf 15101305045) (lf 139654889193596) (lf 15101305045) (lf 15101305045)) (node (lf 141304358953199) (lf 1130538762775740532) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 114908697043081) (lf 1135006073083625524) (lf 114908697043081) (lf 114908697043081)) (node (lf 1564843) (lf 954873083440300104) (lf 1564843) (lf 1564843)) (node (lf 7315693637) (lf 137998239203342) (lf 7315693637) (lf 7315693637)) (node (lf 3490079) (lf 738668410120208398) (lf 3490079) (lf 3490079))) (node (node (lf 1288081174635470870) (lf 138552827994236) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 14295801989) (lf 9298276000423524368428) (lf 14295801989) (lf 14295801989)) (node (lf 15906676909) (lf 90168208588836) (lf 15906676909) (lf 15906676909)) (node (lf 3277145) (lf 8560226089090658467876) (lf 3277145) (lf 3277145)))) (node (node (node (lf 4630683653) (lf 10939924496) (lf 140753461166168) (lf 4630683653)) (node (lf 15771984011) (lf 116557896908816) (lf 15771984011) (lf 15771984011)) (node (lf 64327403610133) (lf 9371900858127027437632) (lf 64327403610133) (lf 64327403610133)) (node (lf 9372063017957968363702) (lf 135250333057094) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 9887652990688889487364) (lf 1008913530458210348) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 64324987297813) (lf 116558836432926) (lf 64324987297813) (lf 64324987297813)) (node (lf 2089183) (lf 74775045652488) (lf 2089183) (lf 2089183)) (node (lf 141303956119745) (lf 747672309632122888) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 3556941829) (lf 1135007172595253302) (lf 3556941829) (lf 3556941829)) (node (lf 8389107765) (lf 1135030262674980960) (lf 8389107765) (lf 8389107765)) (node (lf 7449944167) (lf 137998641856532) (lf 7449944167) (lf 7449944167)) (node (lf 3309867) (lf 738671707447132180) (lf 3309867) (lf 3309867))) (node (node (lf 352291) (lf 16912449603) (lf 352291) (lf 352291)) (node (lf 57730333745223) (lf 105564793733166) (lf 57730333745223) (lf 57730333745223)) (node (lf 16577896691) (lf 1130511269750145062) (lf 16577896691) (lf 16577896691)) (node (lf 3228003) (lf 91265371258918) (lf 3228003) (lf 3228003)))) (node (node (node (lf 2617319431) (lf 783715955963707422) (lf 2617319431) (lf 2617319431)) (node (lf 129753983303820) (lf 954855490583167006) (lf 129753983303820) (lf 129753983303820)) (node (lf 135254830145746) (lf 123158724870216) (lf 135254830145746) (lf 135254830145746)) (node (lf 136905775554793) (lf 140754334384208) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 96216999387275) (lf 819750794189783086) (lf 96216999387275) (lf 96216999387275)) (node (lf 65424767508531) (lf 810742502201393196) (lf 65424767508531) (lf 65424767508531)) (node (lf 843877) (lf 140747891343368) (lf 843877) (lf 843877)) (node (lf 3350935) (lf 8560226073697495678984) (lf 3350935) (lf 3350935))) (node (node (lf 1252030385236402194) (lf 1144019866924638272) (lf 1252030385236402194) (lf 1252030385236402194)) (node (lf 12953575599) (lf 7084369473998944649260) (lf 12953575599) (lf 12953575599)) (node (lf 1108016365787996326) (lf 747682760361295894) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 3309881) (lf 140747555143702) (lf 3309881) (lf 3309881))) (node (node (lf 99517145063557) (lf 86871082516496) (lf 99517145063557) (lf 99517145063557)) (node (lf 128106595131529) (lf 138550143057966) (lf 128106595131529) (lf 128106595131529)) (node (lf 112434528969722038816768052) (lf 140754334040102) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (node (lf 3211639) (lf 140751447654456) (lf 3211639) (lf 3211639))))) (node (node (node (node (lf 548875) (lf 734173610343907344) (lf 1098986069003272260) (lf 548875)) (node (lf 100617059360903) (lf 7379481334988652527632) (lf 100617059360903) (lf 100617059360903)) (node (lf 129757137633420) (lf 9298167918430513791028) (lf 129757137633420) (lf 129757137633420)) (node (lf 9298276040563618382004) (lf 936856485035114564) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 1188989884648439812) (lf 1144003926154002462) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 1071952929991475342) (lf 95668115193886) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1827027) (lf 1117015867252473952) (lf 1827027) (lf 1827027)) (node (lf 141304224653533) (lf 1130538761970434152) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 5435957263) (lf 878307492533633076) (lf 5435957263) (lf 5435957263)) (node (lf 66524279136309) (lf 1008905283852566580) (lf 66524279136309) (lf 66524279136309)) (node (lf 1990891) (lf 1062934733606715404) (lf 1990891) (lf 1990891)) (node (lf 3162391) (lf 140746884317196) (lf 3162391) (lf 3162391))) (node (node (lf 1220745) (lf 1117009263874179139) (lf 1220745) (lf 1220745)) (node (lf 1613893) (lf 9150539918246993887276) (lf 1613893) (lf 1613893)) (node (lf 7449976939) (lf 140754333909014) (lf 7449976939) (lf 7449976939)) (node (lf 3260743) (lf 1107975676205924388) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1335443) (lf 900799095143424016) (lf 1108015258624950342) (lf 1335443)) (node (lf 127554691580040) (lf 9150404794865009737744) (lf 127554691580040) (lf 127554691580040)) (node (lf 15101206729) (lf 9150593966940080570422) (lf 15101206729) (lf 15101206729)) (node (lf 140204444672183) (lf 114359611818054) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 7379454313395251101828) (lf 783720904101576748) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 16308936883) (lf 963875883977277470) (lf 16308936883) (lf 16308936883)) (node (lf 16980353237) (lf 698139315229851656) (lf 16980353237) (lf 16980353237)) (node (lf 9445881521099733975230) (lf 5534653800828964536328) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1204243) (lf 900819991971561526) (lf 1204243) (lf 1204243)) (node (lf 1466523) (lf 1135017068535447624) (lf 1466523) (lf 1466523)) (node (lf 6778560549) (lf 936833944174329870) (lf 6778560549) (lf 6778560549)) (node (lf 3227941) (lf 1153012773601722382) (lf 3227941) (lf 3227941))) (node (node (lf 14966579343) (lf 15033172035) (lf 14966579343) (lf 14966579343)) (node (lf 1468213065706651654) (lf 963869287981154350) (lf 1468213065706651654) (lf 1468213065706651654)) (node (lf 69826438291503) (lf 1062939682415673380) (lf 69826438291503) (lf 69826438291503)) (node (lf 3391835) (lf 9076734923155465437220) (lf 3391835) (lf 3391835)))) (node (node (node (lf 11074084997) (lf 1116982327450206224) (lf 1153055660595642472) (lf 11074084997)) (node (lf 3020251149) (lf 14362476560) (lf 3020251149) (lf 3020251149)) (node (lf 102762974726248130400632852) (lf 123158187999296) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 9372058511608756486326) (lf 17180876870) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 95117487743109) (lf 1116987276527599660) (lf 95117487743109) (lf 95117487743109)) (node (lf 99517816152213) (lf 1117010365936238622) (lf 99517816152213) (lf 99517816152213)) (node (lf 12986944728738600517712) (lf 85221278679048) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 1157564759124213952) (lf 140746615619592) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 12147925139) (lf 900825483422752832) (lf 12147925139) (lf 12147925139)) (node (lf 1564735) (lf 6641611587432091074604) (lf 1564735) (lf 1564735)) (node (lf 7986864231) (lf 137998641971220) (lf 7986864231) (lf 7986864231)) (node (lf 3309873) (lf 882786896731209748) (lf 3309873) (lf 3309873))) (node (node (lf 1400995) (lf 17046683715) (lf 1400995) (lf 1400995)) (node (lf 57729796874309) (lf 109962840309806) (lf 57729796874309) (lf 57729796874309)) (node (lf 16577880243) (lf 1130517866820010022) (lf 16577880243) (lf 16577880243)) (node (lf 3260777) (lf 9076861025044543668262) (lf 3260777) (lf 3260777)))) (node (node (node (lf 4764852231) (lf 819741998096760862) (lf 4764852231) (lf 4764852231)) (node (lf 3154468903) (lf 1116985077168799774) (lf 3154468903) (lf 3154468903)) (node (lf 135254830145686) (lf 9298276015816687157320) (lf 135254830145686) (lf 135254830145686)) (node (lf 136905708437736) (lf 138004547862616) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 96217938927759) (lf 954858784151855150) (lf 96217938927759) (lf 96217938927759)) (node (lf 65424767508503) (lf 954857690277511212) (lf 65424767508503) (lf 65424767508503)) (node (lf 942183) (lf 698139315498287116) (lf 942183) (lf 942183)) (node (lf 3383707) (lf 1153049057083326472) (lf 3383707) (lf 3383707))) (node (node (lf 12282159251) (lf 117661166534723) (lf 12282159251) (lf 12282159251)) (node (lf 12819292319) (lf 8264961094718503436332) (lf 12819292319) (lf 12819292319)) (node (lf 13282196222757368004680) (lf 882790749182656534) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3522875) (lf 82469278236694) (lf 3522875) (lf 3522875))) (node (node (lf 125906229502117) (lf 783718703803252752) (lf 125906229502117) (lf 125906229502117)) (node (lf 1044949476249731208) (lf 100067638165556) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 136905641320629) (lf 16844898360) (lf 136905641320629) (lf 136905641320629)) (node (lf 3342711) (lf 140753461166136) (lf 3342711) (lf 3342711))))) (node (node (node (node (lf 1106053) (lf 107213659176976) (lf 9076861041537218084932) (lf 1106053)) (node (lf 8486322024707362447522) (lf 6715425569931664982032) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 14899871886) (lf 105565330604086) (lf 14899871886) (lf 14899871886)) (node (lf 2023543) (lf 1044942876092203076) (lf 2023543) (lf 2023543))) (node (node (lf 92918464454791) (lf 107213927809068) (lf 92918464454791) (lf 92918464454791)) (node (lf 4362461229) (lf 7084360459103108497438) (lf 4362461229) (lf 4362461229)) (node (lf 1728667) (lf 17047404670) (lf 1728667) (lf 1728667)) (node (lf 1153060609606910172) (lf 1099008061853302892) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 5435957257) (lf 954862082686738484) (lf 5435957257) (lf 5435957257)) (node (lf 1405189058262908980) (lf 954863187835650102) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 1990819) (lf 1107970729880502284) (lf 1990819) (lf 1990819)) (node (lf 3326231) (lf 6051198666989325418510) (lf 3326231) (lf 3326231))) (node (node (lf 1269899) (lf 1144030866671910996) (lf 1269899) (lf 1269899)) (node (lf 11953940559313576148996) (lf 1135024765385277484) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1126030764565946538) (lf 882795697320525860) (lf 1126030764565946538) (lf 1126030764565946538)) (node (lf 3178833) (lf 882795692824231972) (lf 3178833) (lf 3178833)))) (node (node (node (lf 872488965) (lf 954852740864573456) (lf 1044949469739286608) (lf 872488965)) (node (lf 3020251147) (lf 105562780467216) (lf 3020251147) (lf 3020251147)) (node (lf 14295916691) (lf 139650191573046) (lf 14295916691) (lf 14295916691)) (node (lf 140204310421719) (lf 127553751547974) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 11476787339) (lf 819749701120606252) (lf 11476787339) (lf 11476787339)) (node (lf 8929043885775664726162) (lf 9298023791147809767454) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 6510338079) (lf 747682759421771784) (lf 6510338079) (lf 6510338079)) (node (lf 141304359002337) (lf 1152998479547695112) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 12013707411) (lf 117659958534198) (lf 12013707411) (lf 12013707411)) (node (lf 2056347) (lf 14228455508) (lf 2056347) (lf 2056347)) (node (lf 15638241445) (lf 1062934733740933134) (lf 15638241445) (lf 15638241445)) (node (lf 3162407) (lf 78071231725582) (lf 3162407) (lf 3162407))) (node (node (lf 1843359) (lf 1135030262339436640) (lf 1843359) (lf 1843359)) (node (lf 1646665) (lf 7822239238048180518958) (lf 1646665) (lf 1646665)) (node (lf 16040943791) (lf 1130537657895387172) (lf 16040943791) (lf 16040943791)) (node (lf 3375457) (lf 140748494929956) (lf 3375457) (lf 3375457)))) (node (node (node (lf 13221601413) (lf 1134996725959720976) (lf 1153056760375722092) (lf 13221601413)) (node (lf 7315234853) (lf 139647641436176) (lf 7315234853) (lf 7315234853)) (node (lf 1098999269653364932) (lf 9298276011418640646208) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 66528440295513) (lf 1044949473161969744) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 774698310208405636) (lf 1144008871808172067) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 99517749035156) (lf 9298167906335885885470) (lf 99517749035156) (lf 99517749035156)) (node (lf 1585320401457315920) (lf 1062934733338279944) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3187075) (lf 8560172030501967134728) (lf 3187075) (lf 3187075))) (node (node (lf 14295408773) (lf 12885426211) (lf 14295408773) (lf 14295408773)) (node (lf 8523358271) (lf 9297942734051098345516) (lf 8523358271) (lf 8523358271)) (node (lf 7986798631) (lf 1130531059751780372) (lf 7986798631) (lf 7986798631)) (node (lf 3391797) (lf 140747421188116) (lf 3391797) (lf 3391797))) (node (node (lf 55528894341157) (lf 1144050657881211000) (lf 55528894341157) (lf 55528894341157)) (node (lf 57729259970569) (lf 116559910174766) (lf 57729259970569) (lf 57729259970569)) (node (lf 68727329415253) (lf 1130531060959739942) (lf 68727329415253) (lf 68727329415253)) (node (lf 3244397) (lf 1153055656166457382) (lf 3244397) (lf 3244397)))) (node (node (node (lf 9597689991) (lf 954870333990141982) (lf 9597689991) (lf 9597689991)) (node (lf 7449600047) (lf 7822194193255813709854) (lf 7449600047) (lf 7449600047)) (node (lf 66526426865737) (lf 1135024768069632084) (lf 66526426865737) (lf 66526426865737)) (node (lf 1040507) (lf 135250333057112) (lf 1040507) (lf 1040507))) (node (node (lf 11745222795) (lf 1008901984982138926) (lf 11745222795) (lf 11745222795)) (node (lf 93696104730989123407855654) (lf 1116987276863143980) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 876611) (lf 747682759690207244) (lf 876611) (lf 876611)) (node (lf 3260681) (lf 7674485122781442850828) (lf 3260681) (lf 3260681))) (node (node (lf 12282159239) (lf 13422362691) (lf 12282159239) (lf 12282159239)) (node (lf 17114325151) (lf 9371765739143089799212) (lf 17114325151) (lf 17114325151)) (node (lf 136904835915945) (lf 137998776188950) (lf 136904835915945) (lf 136904835915945)) (node (lf 3506497) (lf 1153035863883120662) (lf 3506497) (lf 3506497))) (node (node (lf 8412526037914533249156) (lf 117659019640848) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14832771269) (lf 9371810779537410097204) (lf 14832771269) (lf 14832771269)) (node (lf 139104933028069) (lf 16845045816) (lf 139104933028069) (lf 139104933028069)) (node (lf 3375485) (lf 1044942872669372484) (lf 3375485) (lf 3375485)))))) (node (node (node (node (node (lf 90117) (lf 3539325) (lf 8560226106682844512324) (lf 90117)) (node (lf 10847144912192639614982) (lf 6641602564839673528336) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 15906611397) (lf 9298059832039456702516) (lf 15906611397) (lf 15906611397)) (node (lf 136905641074869) (lf 134150821412920) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 11208417415) (lf 10603749406) (lf 11208417415) (lf 11208417415)) (node (lf 131403384971431) (lf 9371720695450234617886) (lf 131403384971431) (lf 131403384971431)) (node (lf 778333) (lf 136353669906516) (lf 778333) (lf 778333)) (node (lf 2072701) (lf 1062977065811017832) (lf 2072701) (lf 2072701))) (node (node (lf 6420178585566483398790) (lf 1116988376039227438) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 135801968320663) (lf 11678318638) (lf 135801968320663) (lf 135801968320663)) (node (lf 1990885) (lf 85221546967052) (lf 1990885) (lf 1990885)) (node (lf 3244301) (lf 747674507715854348) (lf 3244301) (lf 3244301))) (node (node (lf 118208171532423) (lf 1144024264971190339) (lf 118208171532423) (lf 118208171532423)) (node (lf 17181450430) (lf 9150449846254446313516) (lf 17181450430) (lf 17181450430)) (node (lf 1117020816129425608) (lf 1130531059885998102) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3227973) (lf 747687702794911780) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1138823) (lf 878297594512916496) (lf 1107999865461932102) (lf 1138823)) (node (lf 128104447402149) (lf 9150395787665754980368) (lf 128104447402149) (lf 128104447402149)) (node (lf 53331750363153) (lf 8265096208204882935862) (lf 53331750363153) (lf 53331750363153)) (node (lf 13798732086666477846630) (lf 1098986071620747332) (lf 13798732086666477846630) (lf 13798732086666477846630))) (node (node (lf 110510650499205) (lf 14362894504) (lf 110510650499205) (lf 110510650499205)) (node (lf 167128854790160) (lf 98966650126366) (lf 167128854790160) (lf 167128854790160)) (node (lf 8389369941) (lf 9298276029010826690656) (lf 8389369941) (lf 8389369941)) (node (lf 14093884496544902398014) (lf 1130538762373087342) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 114908697059465) (lf 12080930868) (lf 114908697059465) (lf 114908697059465)) (node (lf 1007679) (lf 1144014372185554998) (lf 1007679) (lf 1007679)) (node (lf 7047258181) (lf 738675560569667598) (lf 7047258181) (lf 7047258181)) (node (lf 3522845) (lf 7231862345302922264590) (lf 3522845) (lf 3522845))) (node (node (lf 34636696838159) (lf 136353804124227) (lf 34636696838159) (lf 34636696838159)) (node (lf 13490495621) (lf 136350985551916) (lf 13490495621) (lf 13490495621)) (node (lf 15906726061) (lf 936838892849070116) (lf 15906726061) (lf 15906726061)) (node (lf 3539285) (lf 1107975676206039076) (lf 3539285) (lf 3539285)))) (node (node (node (lf 2483134469) (lf 1008895936393117712) (lf 140753058463832) (lf 2483134469)) (node (lf 15772000427) (lf 9150485859658302554128) (lf 15772000427) (lf 15772000427)) (node (lf 1744981) (lf 8265096213702441074752) (lf 1744981) (lf 1744981)) (node (lf 140204310192311) (lf 138004682096710) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1140957189) (lf 954857684640227372) (lf 1140957189) (lf 1140957189)) (node (lf 31339638464533) (lf 9150485867354883948574) (lf 31339638464533) (lf 31339638464533)) (node (lf 1827031) (lf 882780302010253320) (lf 1827031) (lf 1827031)) (node (lf 141304224751841) (lf 1153003977105915912) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 1220629) (lf 12215148598) (lf 1220629) (lf 1220629)) (node (lf 8389140541) (lf 138552827773052) (lf 8389140541) (lf 8389140541)) (node (lf 16443547813) (lf 1130493676355878932) (lf 16443547813) (lf 16443547813)) (node (lf 3326247) (lf 9076861011850404134926) (lf 3326247) (lf 3326247))) (node (node (lf 123158188507280) (lf 16643981379) (lf 123158188507280) (lf 123158188507280)) (node (lf 48933703852103) (lf 7379562416274619760686) (lf 48933703852103) (lf 48933703852103)) (node (lf 1144045712696983726) (lf 91269867438118) (lf 1144045712696983726) (lf 1144045712696983726)) (node (lf 3539297) (lf 7674728331454972461094) (lf 3539297) (lf 3539297)))) (node (node (node (lf 1105927) (lf 92369916772382) (lf 1105927) (lf 1105927)) (node (lf 130303739076749) (lf 783718704742776862) (lf 130303739076749) (lf 130303739076749)) (node (lf 1098999269653250196) (lf 9371900862525073948744) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 66528305946681) (lf 1098992668690514000) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 25840603750411) (lf 878300895061114926) (lf 25840603750411) (lf 25840603750411)) (node (lf 1499191) (lf 9372062969021915398174) (lf 1499191) (lf 1499191)) (node (lf 17248821469) (lf 1130537656016338952) (lf 17248821469) (lf 17248821469)) (node (lf 3285391) (lf 1098953083654291464) (lf 3285391) (lf 3285391))) (node (node (lf 30238650327059) (lf 1135012667535654947) (lf 30238650327059) (lf 30238650327059)) (node (lf 8523341871) (lf 98967589650476) (lf 8523341871) (lf 8523341871)) (node (lf 16577847527) (lf 1130538756333289492) (lf 16577847527) (lf 16577847527)) (node (lf 3178809) (lf 738672808166719510) (lf 3178809) (lf 3178809))) (node (node (lf 99517413531813) (lf 7084261372214724771856) (lf 99517413531813) (lf 99517413531813)) (node (lf 99135754527523827993837576) (lf 123156980039726) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 68727329169461) (lf 1107976778201088038) (lf 68727329169461) (lf 68727329169461)) (node (lf 3482023) (lf 114354578571320) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 155655) (lf 3441023) (lf 9076734940747651481668) (lf 155655)) (node (lf 100616656707719) (lf 9150359758868735950864) (lf 100616656707719) (lf 100616656707719)) (node (lf 120960239304844) (lf 14362771508) (lf 120960239304844) (lf 120960239304844)) (node (lf 134705544077493) (lf 17181925432) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 1188959098322862084) (lf 1134996726899245086) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 131404458745999) (lf 7822203200455068467230) (lf 131404458745999) (lf 131404458745999)) (node (lf 1810643) (lf 9372062998708729348180) (lf 1810643) (lf 1810643)) (node (lf 114852565098911132447113276) (lf 1099005862830047336) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 44531361898509) (lf 1144009973803499566) (lf 44531361898509) (lf 44531361898509)) (node (lf 1107986125593821334) (lf 864790095776448564) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1990887) (lf 137998105247756) (lf 1990887) (lf 1990887)) (node (lf 3178773) (lf 76971720097804) (lf 3178773) (lf 3178773))) (node (node (lf 1237141) (lf 14227767331) (lf 1237141) (lf 1237141)) (node (lf 680003) (lf 109962706092076) (lf 680003) (lf 680003)) (node (lf 1117020816129196200) (lf 1130537656955863062) (lf 1117020816129196200) (lf 1117020816129196200)) (node (lf 3162439) (lf 90164651556900) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1204363) (lf 819744752043212816) (lf 135247849783366) (lf 1204363)) (node (lf 127554691580068) (lf 7822239221555506102288) (lf 127554691580068) (lf 127554691580068)) (node (lf 1712273) (lf 14362787894) (lf 1712273) (lf 1712273)) (node (lf 136905775538359) (lf 1130538759554515012) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 13490069641) (lf 138551552704636) (lf 13490069641) (lf 13490069641)) (node (lf 92487031301390908245950482) (lf 100066161770526) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1843421) (lf 698134917183275016) (lf 1843421) (lf 1843421)) (node (lf 141304358953183) (lf 140754334679156) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 14026940557) (lf 1135006070465912884) (lf 14026940557) (lf 14026940557)) (node (lf 1564827) (lf 117661167321160) (lf 1564827) (lf 1564827)) (node (lf 7315693605) (lf 882790748645785614) (lf 7315693605) (lf 7315693605)) (node (lf 3522847) (lf 8560027918612425900046) (lf 3522847) (lf 3522847))) (node (node (lf 1288081174635470862) (lf 139652339056707) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 15369543813) (lf 9372062976718496792620) (lf 15369543813) (lf 15369543813)) (node (lf 16980484269) (lf 137999715860516) (lf 16980484269) (lf 16980484269)) (node (lf 3293529) (lf 8707800041680603316260) (lf 3293529) (lf 3293529)))) (node (node (node (lf 4630814725) (lf 9664225296) (lf 140753863868504) (lf 4630814725)) (node (lf 8633859947400709554314) (lf 9150539902853831098384) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 64327135043605) (lf 14362869824) (lf 64327135043605) (lf 64327135043605)) (node (lf 9372063017957968232630) (lf 135248185573446) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 95117487743115) (lf 11544059948) (lf 95117487743115) (lf 95117487743115)) (node (lf 93089501971846011145191444) (lf 9298113863140357341214) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1826975) (lf 137997836664840) (lf 1826975) (lf 1826975)) (node (lf 1157564759124410592) (lf 1153012773199069192) (lf 1157564759124410592) (lf 1157564759124410592))) (node (node (lf 5704425477) (lf 1135014320695902262) (lf 5704425477) (lf 5704425477)) (node (lf 499757) (lf 16644374648) (lf 499757) (lf 499757)) (node (lf 7986815079) (lf 882790749048438804) (lf 7986815079) (lf 7986815079)) (node (lf 3178801) (lf 7674584206371291693076) (lf 3178801) (lf 3178801))) (node (node (lf 417827) (lf 16913031292) (lf 417827) (lf 417827)) (node (lf 48933166964745) (lf 9371810776238875213870) (lf 48933166964745) (lf 48933166964745)) (node (lf 16443662547) (lf 91269867552806) (lf 16443662547) (lf 16443662547)) (node (lf 3309923) (lf 140748629000230) (lf 3309923) (lf 3309923)))) (node (node (node (lf 4764803079) (lf 810737553727979550) (lf 4764803079) (lf 4764803079)) (node (lf 1062944631225090188) (lf 117659019755550) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 122060220809366) (lf 136352864600136) (lf 122060220809366) (lf 122060220809366)) (node (lf 141303956300009) (lf 127553751547992) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 9731956875) (lf 900815587817930787) (lf 9731956875) (lf 9731956875)) (node (lf 34638441930791) (lf 819749701456150572) (lf 34638441930791) (lf 34638441930791)) (node (lf 942181) (lf 140746616168456) (lf 942181) (lf 942181)) (node (lf 3416479) (lf 1153035862943596552) (lf 3416479) (lf 3416479))) (node (node (lf 1252030384766599174) (lf 954873077803057219) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 12953575583) (lf 7379517379178834346028) (lf 12953575583) (lf 12953575583)) (node (lf 1908841) (lf 1130494776001740822) (lf 1908841) (lf 1908841)) (node (lf 3359035) (lf 7674728322658879438870) (lf 3359035) (lf 3359035))) (node (node (lf 125906229469349) (lf 9150296708473952649232) (lf 125906229469349) (lf 125906229469349)) (node (lf 128107132035209) (lf 139649654702126) (lf 128107132035209) (lf 128107132035209)) (node (lf 112434676557187076642734132) (lf 107762541953080) (lf 112434676557187076642734132) (lf 112434676557187076642734132)) (node (lf 3252619) (lf 17180590136) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 286739) (lf 92368640696336) (lf 1107993268392230980) (lf 286739)) (node (lf 127005875364007) (lf 963865987432955920) (lf 127005875364007) (lf 127005875364007)) (node (lf 16040730767) (lf 136351522422836) (lf 16040730767) (lf 16040730767)) (node (lf 9150688575524852891828) (lf 1130517868833275972) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 1188989885118226438) (lf 1144021518340046878) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 1071961176664260750) (lf 9150368773764572102686) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 2056415) (lf 1135030265761988704) (lf 2056415) (lf 2056415)) (node (lf 9445872513900345131228) (lf 140754334580840) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1140957193) (lf 900818892459933748) (lf 1140957193) (lf 1140957193)) (node (lf 66524816023607) (lf 12080971828) (lf 66524816023607) (lf 66524816023607)) (node (lf 1925315) (lf 1130533258238197772) (lf 1925315) (lf 1925315)) (node (lf 3211543) (lf 9076861010750892507148) (lf 3211543) (lf 3211543))) (node (node (lf 10067542152) (lf 1117009268907638868) (lf 10067542152) (lf 10067542152)) (node (lf 46734143692805) (lf 9298113870836938735660) (lf 46734143692805) (lf 46734143692805)) (node (lf 7315742763) (lf 747687708499165220) (lf 7315742763) (lf 7315742763)) (node (lf 3293511) (lf 140748494667812) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1597587) (lf 900809545336029200) (lf 140753326932038) (lf 1597587)) (node (lf 127554691563656) (lf 9297978747454954586128) (lf 127554691563656) (lf 127554691563656)) (node (lf 14027399313) (lf 9298167919530025418806) (lf 14027399313) (lf 14027399313)) (node (lf 136905775440087) (lf 138002668585030) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 1138699) (lf 810742501865848876) (lf 1138699) (lf 1138699)) (node (lf 12282388627) (lf 8265006123018195828766) (lf 12282388627) (lf 12282388627)) (node (lf 2072797) (lf 698140414741495816) (lf 2072797) (lf 2072797)) (node (lf 9445881521099197104318) (lf 6124949611188743929864) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1543675923) (lf 900819985864613942) (lf 1543675923) (lf 1543675923)) (node (lf 2056371) (lf 1144024267790205000) (lf 2056371) (lf 2056371)) (node (lf 15906709733) (lf 85221681332238) (lf 15906709733) (lf 15906709733)) (node (lf 3260709) (lf 140747018272782) (lf 3260709) (lf 3260709))) (node (node (lf 8191210140077751713934) (lf 15033983072) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12027736542807803314182) (lf 98967723868206) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1648378493627318318) (lf 1130533259848810532) (lf 1648378493627318318) (lf 1648378493627318318)) (node (lf 3490139) (lf 1153035864822644772) (lf 3490139) (lf 3490139)))) (node (node (node (lf 13221568645) (lf 1116971880478695440) (lf 9076870070726705397868) (lf 13221568645)) (node (lf 7315234859) (lf 123154966773776) (lf 7315234859) (lf 7315234859)) (node (lf 117112149942421) (lf 136352327729216) (lf 117112149942421) (lf 117112149942421)) (node (lf 2039929) (lf 17181925446) (lf 2039929) (lf 2039929))) (node (node (lf 9731940485) (lf 1116999921515298860) (lf 9731940485) (lf 9731940485)) (node (lf 134702322573477) (lf 1144031963700510750) (lf 134702322573477) (lf 134702322573477)) (node (lf 12986944728738600517712) (lf 137997836812296) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 1157564758855778496) (lf 882780298453483528) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 14295408787) (lf 954868679756505152) (lf 14295408787) (lf 14295408787)) (node (lf 4362592311) (lf 6715398563727063498796) (lf 4362592311) (lf 4362592311)) (node (lf 7449927751) (lf 85222083985428) (lf 7449927751) (lf 7449927751)) (node (lf 3162419) (lf 81369766608916) (lf 3162419) (lf 3162419))) (node (node (lf 1466531) (lf 17047249022) (lf 1466531) (lf 1466531)) (node (lf 44535120437257) (lf 9298059828740921819182) (lf 44535120437257) (lf 44535120437257)) (node (lf 16309182643) (lf 91269867700262) (lf 16309182643) (lf 16309182643)) (node (lf 3309929) (lf 1153051258119880742) (lf 3309929) (lf 3309929)))) (node (node (node (lf 2617434119) (lf 864777994370547742) (lf 2617434119) (lf 2617434119)) (node (lf 3154468879) (lf 1134999475678314526) (lf 3154468879) (lf 3154468879)) (node (lf 1108007568553951382) (lf 9372062992111659581512) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 140754200477928) (lf 130852286480472) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 11745239183) (lf 117659421491235) (lf 11745239183) (lf 11745239183)) (node (lf 65424633258023) (lf 117659288272940) (lf 65424633258023) (lf 65424633258023)) (node (lf 843843) (lf 698140415009931276) (lf 843843) (lf 843843)) (node (lf 3178761) (lf 9076861008551869251592) (lf 3178761) (lf 3178761))) (node (node (lf 14429642899) (lf 117661167542344) (lf 14429642899) (lf 14429642899)) (node (lf 17114325175) (lf 100067101294636) (lf 17114325175) (lf 17114325175)) (node (lf 1621361843598311496) (lf 882787998591647766) (lf 1621361843598311496) (lf 1621361843598311496)) (node (lf 3350935) (lf 140747555258390) (lf 3350935) (lf 3350935))) (node (node (lf 6641602578041397330052) (lf 819747500822282256) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 127556839309448) (lf 7822284277342989189172) (lf 127556839309448) (lf 127556839309448)) (node (lf 139104664576213) (lf 114359611818040) (lf 139104664576213) (lf 139104664576213)) (node (lf 3449251) (lf 140753863868472) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1138821) (lf 774708755769425936) (lf 1153055658179723332) (lf 1138821)) (node (lf 8486285992611741450374) (lf 7084360451406527102992) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15973613710) (lf 9298023804341949300790) (lf 15973613710) (lf 15973613710)) (node (lf 69827109511283) (lf 1130531062973005892) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 110510650499207) (lf 95668786282531) (lf 110510650499207) (lf 110510650499207)) (node (lf 3154485265) (lf 7379508364282998194206) (lf 3154485265) (lf 3154485265)) (node (lf 1126021967398977690) (lf 1144050659156279416) (lf 1126021967398977690) (lf 1126021967398977690)) (node (lf 1139548161054703836) (lf 1130537662727225452) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 79724190736521) (lf 117659824316468) (lf 79724190736521) (lf 79724190736521)) (node (lf 1405189058732695606) (lf 117659959361590) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 8929278100447367282850) (lf 140747891376140) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3375389) (lf 7674512145478718750734) (lf 3375389) (lf 3375389))) (node (node (lf 156136825323532) (lf 123159665205344) (lf 156136825323532) (lf 156136825323532)) (node (lf 97926681115941660810297348) (lf 123156845821996) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1941613) (lf 1130511269615927332) (lf 1941613) (lf 1941613)) (node (lf 3244369) (lf 1153029267752779812) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1409359877) (lf 954842291477438480) (lf 140751447720016) (lf 1409359877)) (node (lf 7181017131) (lf 9371810759746200797200) (lf 7181017131) (lf 7181017131)) (node (lf 16309215443) (lf 7822320312737077985344) (lf 16309215443) (lf 16309215443)) (node (lf 140204310421687) (lf 138004279394374) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 765696608578928779) (lf 900814494413422636) (lf 765696608578928779) (lf 765696608578928779)) (node (lf 1482805) (lf 9371810767442782191646) (lf 1482805) (lf 1482805)) (node (lf 8523603999) (lf 1130494775062216712) (lf 8523603999) (lf 8523603999)) (node (lf 141304359002305) (lf 7674485120582419595272) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 14161191059) (lf 117660831891510) (lf 14161191059) (lf 14161191059)) (node (lf 1126004372394033306) (lf 1117009267095699540) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 16443613413) (lf 1071941932995690510) (lf 16443613413) (lf 16443613413)) (node (lf 3211559) (lf 140747018387470) (lf 3211559) (lf 3211559))) (node (node (lf 15101075615) (lf 1135030264486920288) (lf 15101075615) (lf 15101075615)) (node (lf 44535120453701) (lf 963870387492798510) (lf 44535120453701) (lf 44535120453701)) (node (lf 17114718439) (lf 1107975678689460260) (lf 17114718439) (lf 17114718439)) (node (lf 3408225) (lf 9076861023945032040484) (lf 3408225) (lf 3408225)))) (node (node (node (lf 11074183301) (lf 1134986279256612880) (lf 9076897093423981297774) (lf 11074183301)) (node (lf 7315234829) (lf 9298275985030361579536) (lf 7315234829) (lf 7315234829)) (node (lf 990909030104334484) (lf 9372062987713613070400) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 66528440295481) (lf 1130531063778312272) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1171471) (lf 1144008874291871788) (lf 1171471) (lf 1171471)) (node (lf 134152566751396) (lf 9371954882630858309662) (lf 134152566751396) (lf 134152566751396)) (node (lf 1585320401323098192) (lf 1130533257969762312) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3195139) (lf 1153029265873731592) (lf 3195139) (lf 3195139))) (node (node (lf 14295670933) (lf 12886237248) (lf 14295670933) (lf 14295670933)) (node (lf 4228309039) (lf 9371729710346070769708) (lf 4228309039) (lf 4228309039)) (node (lf 6912794663) (lf 1062934734143586324) (lf 6912794663) (lf 6912794663)) (node (lf 3424565) (lf 9076861015148939018260) (lf 3424565) (lf 3424565))) (node (node (lf 10773132750418740527108) (lf 1144052854756982908) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 57730333810761) (lf 9371900848231422787630) (lf 57730333810761) (lf 57730333810761)) (node (lf 68727597867093) (lf 1062940781927301158) (lf 68727597867093) (lf 68727597867093)) (node (lf 3162479) (lf 107756837699640) (lf 3162479) (lf 3162479)))) (node (node (node (lf 10134560903) (lf 117658347921438) (lf 10134560903) (lf 10134560903)) (node (lf 7449468943) (lf 8264916051025648255006) (lf 7449468943) (lf 7449468943)) (node (lf 66526963769417) (lf 1144031967324389460) (lf 66526963769417) (lf 66526963769417)) (node (lf 2072827) (lf 138005219033176) (lf 2072827) (lf 2072827))) (node (node (lf 96217938911367) (lf 11677319203) (lf 96217938911367) (lf 96217938911367)) (node (lf 93696104730988573316399126) (lf 1135001675372658732) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 942147) (lf 85221546852364) (lf 942147) (lf 942147)) (node (lf 3293449) (lf 6051198665889813790732) (lf 3293449) (lf 3293449))) (node (node (lf 14429642887) (lf 13423370312) (lf 14429642887) (lf 14429642887)) (node (lf 1581121) (lf 7379562415175108132908) (lf 1581121) (lf 1581121)) (node (lf 128108608430249) (lf 936833944711200790) (lf 128108608430249) (lf 128108608430249)) (node (lf 3522881) (lf 140747555405846) (lf 3522881) (lf 3522881))) (node (node (lf 8412526040113556504708) (lf 11275468816) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15906513093) (lf 7822320306140008218676) (lf 15906513093) (lf 15906513093)) (node (lf 139104933028053) (lf 138004279394360) (lf 139104933028053) (lf 139104933028053)) (node (lf 3391869) (lf 1098986069003124804) (lf 3391869) (lf 3391869)))))) (node (node (node (node (node (lf 155653) (lf 3359103) (lf 8707800059272789360708) (lf 155653)) (node (lf 100617059377319) (lf 7379472327789397770256) (lf 100617059377319) (lf 100617059377319)) (node (lf 14832672909) (lf 9371846808334429126708) (lf 14832672909) (lf 14832672909)) (node (lf 139104664461525) (lf 138005084799032) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 747680011046158471) (lf 13087522846) (lf 747680011046158471) (lf 747680011046158471)) (node (lf 131403384971407) (lf 6641611579735509680158) (lf 131403384971407) (lf 131403384971407)) (node (lf 778323) (lf 138552693194836) (lf 778323) (lf 778323)) (node (lf 14020088513050675347516) (lf 1130533264412213352) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1187857) (lf 1116988373153112110) (lf 1187857) (lf 1187857)) (node (lf 855784546461073558) (lf 1135002774884286510) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1876163) (lf 137998105100300) (lf 1876163) (lf 1876163)) (node (lf 3293453) (lf 1153012773467504652) (lf 3293453) (lf 3293453))) (node (node (lf 118209782210711) (lf 117661971939395) (lf 118209782210711) (lf 118209782210711)) (node (lf 565315) (lf 9298023798844391161900) (lf 565315) (lf 565315)) (node (lf 1117020816129425576) (lf 1062934734277804054) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3260741) (lf 7674593222366639472676) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1204359) (lf 810737552788455440) (lf 140751447654470) (lf 1204359)) (node (lf 128104447402121) (lf 9297969740255699828752) (lf 128104447402121) (lf 128104447402121)) (node (lf 184723389874192) (lf 116560447045686) (lf 184723389874192) (lf 184723389874192)) (node (lf 13798705064518622167094) (lf 1130537660042870852) (lf 13798705064518622167094) (lf 13798705064518622167094))) (node (node (lf 11342520453) (lf 123158389915744) (lf 11342520453) (lf 11342520453)) (node (lf 1466419) (lf 9371756724247253647390) (lf 1466419) (lf 1466419)) (node (lf 761941) (lf 138555109113976) (lf 761941) (lf 761941)) (node (lf 14093884496544365527102) (lf 140753461534830) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 14026940559) (lf 12080144436) (lf 14026940559) (lf 14026940559)) (node (lf 11585104751533025017898) (lf 1008911880922333248) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 7047258149) (lf 747682759824424974) (lf 7047258149) (lf 7047258149)) (node (lf 3359007) (lf 738668408912248846) (lf 3359007) (lf 3359007))) (node (node (lf 1288063580368977934) (lf 136353804738680) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 117111478853765) (lf 138550008840236) (lf 117111478853765) (lf 117111478853765)) (node (lf 16980484325) (lf 1130517866685792292) (lf 16980484325) (lf 16980484325)) (node (lf 3178841) (lf 140748494782500) (lf 3178841) (lf 3178841)))) (node (node (node (lf 4630618117) (lf 1008913528579162128) (lf 1108015258624950360) (lf 4630618117)) (node (lf 11745452171) (lf 9298059812248247402512) (lf 11745452171) (lf 11745452171)) (node (lf 64327403610181) (lf 116561118134336) (lf 64327403610181) (lf 64327403610181)) (node (lf 135805189939383) (lf 134150821412934) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 3020038157) (lf 117659287257123) (lf 3020038157) (lf 3020038157)) (node (lf 64325255864357) (lf 9298059819944828796958) (lf 64325255864357) (lf 64325255864357)) (node (lf 17114587351) (lf 1130511267736879112) (lf 17114587351) (lf 17114587351)) (node (lf 141304224751809) (lf 7674584199774221926408) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 3556941843) (lf 12214362166) (lf 3556941843) (lf 3556941843)) (node (lf 4094074925) (lf 139652339400830) (lf 4094074925) (lf 4094074925)) (node (lf 15369543845) (lf 747682760227078164) (lf 15369543845) (lf 15369543845)) (node (lf 3162411) (lf 9076870019049658892302) (lf 3162411) (lf 3162411))) (node (node (lf 303139) (lf 16644595832) (lf 303139) (lf 303139)) (node (lf 57729796874311) (lf 7822284274044454305838) (lf 57729796874311) (lf 57729796874311)) (node (lf 1990771) (lf 137999849816102) (lf 1990771) (lf 1990771)) (node (lf 3162467) (lf 882796792335859750) (lf 3162467) (lf 3162467)))) (node (node (node (lf 1006706695) (lf 774708756708950046) (lf 1006706695) (lf 1006706695)) (node (lf 95119165653132) (lf 864783498035593246) (lf 95119165653132) (lf 95119165653132)) (node (lf 135804116164759) (lf 14362935368) (lf 135804116164759) (lf 135804116164759)) (node (lf 66527500640313) (lf 1107999867945271376) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 25840603750407) (lf 819750793317302307) (lf 25840603750407) (lf 25840603750407)) (node (lf 31339772796967) (lf 9372080983420424912926) (lf 31339772796967) (lf 31339772796967)) (node (lf 17248821457) (lf 1107970729612066824) (lf 17248821457) (lf 17248821457)) (node (lf 3293443) (lf 140746615734280) (lf 3293443) (lf 3293443))) (node (node (lf 30238650327047) (lf 1135014321366990912) (lf 30238650327047) (lf 30238650327047)) (node (lf 8523341855) (lf 9297969755648862617644) (lf 8523341855) (lf 8523341855)) (node (lf 16040911015) (lf 140754333892628) (lf 16040911015) (lf 16040911015)) (node (lf 3211577) (lf 1153011674626949142) (lf 3211577) (lf 3211577))) (node (node (lf 95119098552453) (lf 7379409277394614468624) (lf 95119098552453) (lf 95119098552453)) (node (lf 128107132035269) (lf 9150593962542034059310) (lf 128107132035269) (lf 128107132035269)) (node (lf 112434676557187077582389300) (lf 1130538757541249062) (lf 112434676557187077582389300) (lf 112434676557187077582389300)) (node (lf 3195253) (lf 5906153528) (lf 3195253) (lf 3195253))))) (node (node (node (node (lf 548871) (lf 3506559) (lf 1153035866970128452) (lf 548871)) (node (lf 127005875314855) (lf 9297933711458680799248) (lf 127005875314855) (lf 127005875314855)) (node (lf 129756332327052) (lf 123157382692916) (lf 129756332327052) (lf 129756332327052)) (node (lf 9298276040563618513108) (lf 107762541969476) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 9740205138888510980100) (lf 1134993975838007326) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 855780147877691534) (lf 963865988372480030) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 2056413) (lf 9372081013107238862932) (lf 2056413) (lf 2056413)) (node (lf 141304224719085) (lf 1130537662458789992) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1140973577) (lf 819754092724666420) (lf 1140973577) (lf 1140973577)) (node (lf 1107989974220062870) (lf 900818892795478068) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1892547) (lf 1044920335097200652) (lf 1892547) (lf 1892547)) (node (lf 3195157) (lf 140746884169740) (lf 3195157) (lf 3195157))) (node (node (lf 10134659209) (lf 14227767363) (lf 10134659209) (lf 10134659209)) (node (lf 1614019) (lf 9150485875051465343020) (lf 1614019) (lf 1614019)) (node (lf 1117020815994978472) (lf 1107970730551590934) (lf 1117020815994978472) (lf 1117020815994978472)) (node (lf 3211591) (lf 936838887815708708) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1335435) (lf 819734301515366416) (lf 17180590150) (lf 1335435)) (node (lf 1044928033423917192) (lf 963870385479532560) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 15101206729) (lf 1117010367546851382) (lf 15101206729) (lf 15101206729)) (node (lf 140204444672231) (lf 140750642962500) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 110512261177481) (lf 139649252352126) (lf 110512261177481) (lf 110512261177481)) (node (lf 12282405043) (lf 9371765731446508404766) (lf 12282405043) (lf 12282405043)) (node (lf 16980386013) (lf 1130480481410842632) (lf 16980386013) (lf 16980386013)) (node (lf 141304358953151) (lf 140754334695542) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 14026940553) (lf 1144013272338382900) (lf 14026940553) (lf 14026940553)) (node (lf 2056383) (lf 13423149128) (lf 2056383) (lf 2056383)) (node (lf 7852564549) (lf 85221681184782) (lf 7852564549) (lf 7852564549)) (node (lf 3178789) (lf 8781388847497343172622) (lf 3178789) (lf 3178789))) (node (node (lf 10671546511) (lf 15033172003) (lf 10671546511) (lf 10671546511)) (node (lf 8412670170696942895236) (lf 9372080991117006307372) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1135037413930598572) (lf 1044925283906158628) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3342681) (lf 8781587017975575740452) (lf 3342681) (lf 3342681)))) (node (node (node (lf 9463472261) (lf 13087408144) (lf 140753998102616) (lf 9463472261)) (node (lf 1417261) (lf 9298113855443775946768) (lf 1417261) (lf 1417261)) (node (lf 102762974726248130400632900) (lf 1117010368217940032) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 9150697582724241866934) (lf 138005219033158) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 9731940491) (lf 13087637548) (lf 9731940491) (lf 9731940491)) (node (lf 93091568025198314593337380) (lf 9371900839435329765406) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 17114587295) (lf 936833943771676680) (lf 17114587295) (lf 17114587295)) (node (lf 1157564759124410560) (lf 74771488768008) (lf 1157564759124410560) (lf 1157564759124410560))) (node (node (lf 5704687637) (lf 1144014371850010678) (lf 5704687637) (lf 5704687637)) (node (lf 8389107757) (lf 16912810108) (lf 8389107757) (lf 8389107757)) (node (lf 7047274567) (lf 1130511268542185492) (lf 7047274567) (lf 7047274567)) (node (lf 3211569) (lf 738671708655091732) (lf 3211569) (lf 3211569))) (node (node (lf 1351843) (lf 17046683683) (lf 1351843) (lf 1351843)) (node (lf 57729259986953) (lf 7822320302841473335342) (lf 57729259986953) (lf 57729259986953)) (node (lf 16443662515) (lf 137999849930790) (lf 16443662515) (lf 16443662515)) (node (lf 3178857) (lf 1153035864956862502) (lf 3178857) (lf 3178857)))) (node (node (node (lf 1543626759) (lf 810734798842003486) (lf 1543626759) (lf 1543626759)) (node (lf 129753983254668) (lf 1008898686111711262) (lf 129753983254668) (lf 129753983254668)) (node (lf 1108007568553951382) (lf 138551887888456) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 141303956283625) (lf 138004279394392) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 96216999387271) (lf 900827139535339566) (lf 96216999387271) (lf 96216999387271)) (node (lf 31339772698647) (lf 864785697729937452) (lf 31339772698647) (lf 31339772698647)) (node (lf 827459) (lf 140754333794312) (lf 827459) (lf 827459)) (node (lf 3514795) (lf 1044909887320686600) (lf 3514795) (lf 3514795))) (node (node (lf 1252030385236402182) (lf 954873085252239432) (lf 1252030385236402182) (lf 1252030385236402182)) (node (lf 17114341567) (lf 7822239236948668891180) (lf 17114341567) (lf 17114341567)) (node (lf 1621361843598311524) (lf 85222217941014) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3391803) (lf 882787996242837526) (lf 3391803) (lf 3391803))) (node (node (lf 125905424130181) (lf 9297870661063897497616) (lf 125905424130181) (lf 125905424130181)) (node (lf 127557309112516) (lf 7822239241346715402292) (lf 127557309112516) (lf 127557309112516)) (node (lf 139104933028083) (lf 138001863180344) (lf 139104933028083) (lf 139104933028083)) (node (lf 3277175) (lf 1108015258624950328) (lf 3277175) (lf 3277175))))) (node (node (node (node (lf 548883) (lf 92369916657680) (lf 140750642413636) (lf 548883)) (node (lf 127005338427527) (lf 95667175669776) (lf 127005338427527) (lf 127005338427527)) (node (lf 16040845455) (lf 138550545711156) (lf 16040845455) (lf 16040845455)) (node (lf 9298262528114529304756) (lf 107762542116932) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1188989885118226436) (lf 94569275613228) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 1071961176664227982) (lf 9297942726354516951070) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1826971) (lf 16644751480) (lf 1826971) (lf 1826971)) (node (lf 1153060609606975724) (lf 1071986464089030764) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 44531361882121) (lf 900818886352986164) (lf 44531361882121) (lf 44531361882121)) (node (lf 66524816023605) (lf 1116991674909655092) (lf 66524816023605) (lf 66524816023605)) (node (lf 1925283) (lf 1071941932861472780) (lf 1925283) (lf 1925283)) (node (lf 3227927) (lf 1153051256375050252) (lf 3227927) (lf 3227927))) (node (node (lf 1302683) (lf 1135023667417153620) (lf 1302683) (lf 1302683)) (node (lf 11953940565910847266882) (lf 9371900847131911159852) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 16040960235) (lf 1130494776941264932) (lf 16040960235) (lf 16040960235)) (node (lf 3342663) (lf 882795691616272420) (lf 3342663) (lf 3342663)))) (node (node (node (lf 7158066364012550996100) (lf 900799095143686160) (lf 140753461166150) (lf 7158066364012550996100)) (node (lf 1400875) (lf 7379562399781945344016) (lf 1400875) (lf 1400875)) (node (lf 14430150867) (lf 136351656640566) (lf 14430150867) (lf 14430150867)) (node (lf 136905775440055) (lf 10402594886) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 1006739467) (lf 810742495423397932) (lf 1006739467) (lf 1006739467)) (node (lf 16308953267) (lf 105563719991326) (lf 16308953267) (lf 16308953267)) (node (lf 1826911) (lf 738675560167014408) (lf 1826911) (lf 1826911)) (node (lf 9408965512754617893054) (lf 630578718380752904) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 3422740499) (lf 900827140072210486) (lf 3422740499) (lf 3422740499)) (node (lf 1400987) (lf 117661972627540) (lf 1400987) (lf 1400987)) (node (lf 16443580645) (lf 1044920335231418382) (lf 16443580645) (lf 16443580645)) (node (lf 3309861) (lf 7674728318260832927758) (lf 3309861) (lf 3309861))) (node (node (lf 1302673) (lf 1117015863829921888) (lf 1302673) (lf 1302673)) (node (lf 12027736542807803314182) (lf 9371756733043346669614) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 17114718443) (lf 1071946881670430756) (lf 17114718443) (lf 17114718443)) (node (lf 3539291) (lf 1044925280483475492) (lf 3539291) (lf 3539291)))) (node (node (node (lf 10000375941) (lf 1116999919636250640) (lf 9076897092324469669996) (lf 10000375941)) (node (lf 59926403964941) (lf 136349106503696) (lf 59926403964941) (lf 59926403964941)) (node (lf 121510330671253) (lf 138551351017536) (lf 121510330671253) (lf 121510330671253)) (node (lf 66528440393817) (lf 114359611883600) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 11611021453) (lf 1135001675037114412) (lf 11611021453) (lf 11611021453)) (node (lf 134702322573461) (lf 123155906297886) (lf 134702322573461) (lf 134702322573461)) (node (lf 1585320401457348696) (lf 1044920334828765192) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 1157563659344150720) (lf 7674728314962298044424) (lf 1157563659344150720) (lf 1157563659344150720))) (node (node (lf 117110136283283) (lf 117660629622848) (lf 117110136283283) (lf 117110136283283)) (node (lf 4362592303) (lf 963865989312004140) (lf 4362592303) (lf 4362592303)) (node (lf 7449927719) (lf 137998642118676) (lf 7449927719) (lf 7449927719)) (node (lf 3195187) (lf 140747421040660) (lf 3195187) (lf 3195187))) (node (node (lf 1351717) (lf 1135043458626453624) (lf 1351717) (lf 1351717)) (node (lf 57730333745221) (lf 9371846805035894243374) (lf 57730333745221) (lf 57730333745221)) (node (lf 9224480056519836713138) (lf 137999850078246) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3342697) (lf 1153052357631524902) (lf 3342697) (lf 3342697)))) (node (node (node (lf 4764917767) (lf 900806791725080606) (lf 4764917767) (lf 4764917767)) (node (lf 3154436111) (lf 1144006674933071902) (lf 3154436111) (lf 3154436111)) (node (lf 53332287332425) (lf 9372081006510169096264) (lf 53332287332425) (lf 53332287332425)) (node (lf 140754200461544) (lf 138004682096728) (lf 140754200461544) (lf 140754200461544))) (node (node (lf 96217938911371) (lf 117659421663278) (lf 96217938911371) (lf 96217938911371)) (node (lf 65424633258007) (lf 1008900885806055468) (lf 65424633258007) (lf 65424633258007)) (node (lf 843811) (lf 738675560435449868) (lf 843811) (lf 843811)) (node (lf 3211529) (lf 1153051256106614792) (lf 3211529) (lf 3211529))) (node (node (lf 12282224791) (lf 13422362659) (lf 12282224791) (lf 12282224791)) (node (lf 12819226783) (lf 9150404810258172526636) (lf 12819226783) (lf 12819226783)) (node (lf 1621361843598295112) (lf 1130511268676403222) (lf 1621361843598295112) (lf 1621361843598295112)) (node (lf 3375425) (lf 936831191771381782) (lf 3375425) (lf 3375425))) (node (node (lf 8412526040113757855906) (lf 900812294115098640) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 127557309112456) (lf 963875885453672500) (lf 127557309112456) (lf 127557309112456)) (node (lf 139104664576181) (lf 138002668585016) (lf 139104664576181) (lf 139104664576181)) (node (lf 3187075) (lf 936856480001867844) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1204357) (lf 774698305241579536) (lf 114355115524166) (lf 1204357)) (node (lf 8486322021408760414342) (lf 7379508356586416799760) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 130856783577230) (lf 9371810780636921724982) (lf 130856783577230) (lf 130856783577230)) (node (lf 69827109511223) (lf 1062957274601717828) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 11342520455) (lf 95668787241006) (lf 11342520455) (lf 11342520455)) (node (lf 4362461201) (lf 7822230222052832739358) (lf 4362461201) (lf 4362461201)) (node (lf 6510321749) (lf 136354475212896) (lf 6510321749) (lf 6510321749)) (node (lf 2089087) (lf 1108015261108060268) (lf 2089087) (lf 2089087))) (node (node (lf 9731956877) (lf 1008905283517022260) (lf 9731956877) (lf 9731956877)) (node (lf 1405189058732695604) (lf 1008906383364194358) (lf 1405189058732695604) (lf 1405189058732695604)) (node (lf 1876069) (lf 140754333827084) (lf 1876069) (lf 1876069)) (node (lf 3391773) (lf 6051207674188580175886) (lf 3391773) (lf 3391773))) (node (node (lf 156136825651220) (lf 1753123) (lf 156136825651220) (lf 156136825651220)) (node (lf 11953940565910645915652) (lf 9150593961442522431532) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1639370194860933164) (lf 90170355925028) (lf 1639370194860933164) (lf 1639370194860933164)) (node (lf 3260753) (lf 936838887815823396) (lf 3260753) (lf 3260753)))) (node (node (node (lf 2483101701) (lf 117658684096528) (lf 1153049061915164752) (lf 2483101701)) (node (lf 90068884478223274941366282) (lf 7822320286348798918672) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14430134419) (lf 109964048269376) (lf 14430134419) (lf 14430134419)) (node (lf 135805995245751) (lf 129752774836294) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1155085) (lf 900814488306475052) (lf 1155085) (lf 1155085)) (node (lf 31339638579221) (lf 7822320294045380313118) (lf 31339638579221) (lf 31339638579221)) (node (lf 15101321431) (lf 85221278416904) (lf 15101321431) (lf 15101321431)) (node (lf 141304358969569) (lf 1153002877594271752) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 12013723795) (lf 1008906383028650038) (lf 12013723795) (lf 12013723795)) (node (lf 4362575925) (lf 123159664984160) (lf 4362575925) (lf 4362575925)) (node (lf 15906676933) (lf 1130534357884059662) (lf 15906676933) (lf 15906676933)) (node (lf 3227943) (lf 936826793724870670) (lf 3227943) (lf 3227943))) (node (node (lf 1581201) (lf 1144037461594194016) (lf 1581201) (lf 1581201)) (node (lf 48933166964805) (lf 8264961095818015064110) (lf 48933166964805) (lf 48933166964805)) (node (lf 140203773452463) (lf 1130538757407031332) (lf 140203773452463) (lf 140203773452463)) (node (lf 3473761) (lf 1153051257985663012) (lf 3473761) (lf 3473761)))) (node (node (node (lf 13221666949) (lf 1135014318145765392) (lf 13221666949) (lf 13221666949)) (node (lf 59926403915789) (lf 9372062961325334003728) (lf 59926403915789) (lf 59926403915789)) (node (lf 1098999269653364884) (lf 9372081002112122585152) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 66528440164409) (lf 1062963871671484496) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 17043571204107) (lf 1144021519279570988) (lf 17043571204107) (lf 17043571204107)) (node (lf 134152566751380) (lf 136350046027806) (lf 134152566751380) (lf 134152566751380)) (node (lf 15101321425) (lf 1071941932593037320) (lf 15101321425) (lf 15101321425)) (node (lf 3219847) (lf 936823494653034504) (lf 3219847) (lf 3219847))) (node (node (lf 117110136283269) (lf 12885450816) (lf 117110136283269) (lf 117110136283269)) (node (lf 4228309023) (lf 7379508371979579588652) (lf 4228309023) (lf 4228309023)) (node (lf 16040927463) (lf 1130533258775068692) (lf 16040927463) (lf 16040927463)) (node (lf 3506485) (lf 1153055654958497812) (lf 3506485) (lf 3506485))) (node (node (lf 10773348927599370608674) (lf 1144052852273938499) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 48933703852041) (lf 14362722350) (lf 48933703852041) (lf 48933703852041)) (node (lf 68727597867061) (lf 1130533259983028262) (lf 68727597867061) (lf 68727597867061)) (node (lf 3244399) (lf 936856480001851448) (lf 3244399) (lf 3244399)))) (node (node (node (lf 11208302727) (lf 117660831694878) (lf 11208302727) (lf 11208302727)) (node (lf 61026049810471) (lf 94568603549726) (lf 61026049810471) (lf 61026049810471)) (node (lf 1549304248956297300) (lf 123159530176596) (lf 1549304248956297300) (lf 1549304248956297300)) (node (lf 2089211) (lf 17181139032) (lf 2089211) (lf 2089211))) (node (node (lf 10671480967) (lf 11678277678) (lf 10671480967) (lf 10671480967)) (node (lf 135801968418983) (lf 1144008874627416108) (lf 135801968418983) (lf 135801968418983)) (node (lf 106994141370981130044981282) (lf 137998104985612) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3326217) (lf 1153003977374351372) (lf 3326217) (lf 3326217))) (node (node (lf 14429905047) (lf 1117002666804314179) (lf 14429905047) (lf 14429905047)) (node (lf 4362575929) (lf 7822284272944942678060) (lf 4362575929) (lf 4362575929)) (node (lf 136904835899593) (lf 85222218203158) (lf 136904835899593) (lf 136904835899593)) (node (lf 3547567) (lf 9076861016248450646038) (lf 3547567) (lf 3547567))) (node (node (lf 1368103) (lf 1116985076229275664) (lf 1368103) (lf 1368103)) (node (lf 14027366541) (lf 963880283500249140) (lf 14027366541) (lf 14027366541)) (node (lf 139104933028021) (lf 129752774836280) (lf 139104933028021) (lf 139104933028021)) (node (lf 3416479) (lf 1107993268392083524) (lf 3416479) (lf 3416479)))))) (node (node (node (node (node (lf 548869) (lf 3383707) (lf 8781587035567761784900) (lf 548869)) (node (lf 96218610196615) (lf 7822194185559232315408) (lf 96218610196615) (lf 96218610196615)) (node (lf 15906414733) (lf 8265096207105371308084) (lf 15906414733) (lf 15906414733)) (node (lf 139104664461493) (lf 135250333057080) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1122313) (lf 1116979577060089886) (lf 1122313) (lf 1122313)) (node (lf 131404458746023) (lf 6715398556030482104350) (lf 131404458746023) (lf 131404458746023)) (node (lf 12765696389844770111562) (lf 139652204838996) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 14020088513050675216444) (lf 1071984265065775208) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 9346855575561) (lf 1116999921649516590) (lf 9346855575561) (lf 9346855575561)) (node (lf 1107989974220161190) (lf 1144009974139043886) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1876131) (lf 936833944040112140) (lf 1876131) (lf 1876131)) (node (lf 3162383) (lf 936825693676175372) (lf 3162383) (lf 3162383))) (node (node (lf 118209782145159) (lf 117661972848724) (lf 118209782145159) (lf 118209782145159)) (node (lf 581699) (lf 9371810775139363586092) (lf 581699) (lf 581699)) (node (lf 1049465172316979368) (lf 1130534358420930582) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3293509) (lf 747687704002871332) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1335431) (lf 810727102260609040) (lf 127550328864838) (lf 1335431)) (node (lf 128104447385737) (lf 9371756716550672252944) (lf 128104447385737) (lf 128104447385737)) (node (lf 1712329) (lf 9371900852629469298742) (lf 1712329) (lf 1712329)) (node (lf 140204444672243) (lf 1107993270875504708) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 13490004101) (lf 1376419) (lf 13490004101) (lf 13490004101)) (node (lf 3691421747) (lf 7084369466302363254814) (lf 3691421747) (lf 3691421747)) (node (lf 1024093) (lf 139654620758136) (lf 1024093) (lf 1024093)) (node (lf 115457101795695841518534718) (lf 1108019659154571380) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 9731940489) (lf 13087703092) (lf 9731940489) (lf 9731940489)) (node (lf 1564851) (lf 12886278208) (lf 1564851) (lf 1564851)) (node (lf 7852630117) (lf 85221681070094) (lf 7852630117) (lf 7852630117)) (node (lf 3408159) (lf 7674584203072756809742) (lf 3408159) (lf 3408159))) (node (node (lf 1288081172555022350) (lf 138552827412547) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 125907571875973) (lf 139649520484396) (lf 125907571875973) (lf 125907571875973)) (node (lf 139104127590573) (lf 90170356072484) (lf 139104127590573) (lf 139104127590573)) (node (lf 3211609) (lf 936838888352776228) (lf 3211609) (lf 3211609)))) (node (node (node (lf 2483200005) (lf 9663963152) (lf 140753326932056) (lf 2483200005)) (node (lf 15772016811) (lf 9371846788543219826704) (lf 15772016811) (lf 15772016811)) (node (lf 48933972254741) (lf 9150539929242110165056) (lf 48933972254741) (lf 48933972254741)) (node (lf 9372063017957968363734) (lf 138005084799046) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 3020005381) (lf 1008900885470511148) (lf 3020005381) (lf 3020005381)) (node (lf 64325255864341) (lf 963886879093719070) (lf 64325255864341) (lf 64325255864341)) (node (lf 14967038111) (lf 85221278531592) (lf 14967038111) (lf 14967038111)) (node (lf 141304224555201) (lf 1153011673687425032) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 5704425491) (lf 13087719478) (lf 5704425491) (lf 5704425491)) (node (lf 499765) (lf 15033761888) (lf 499765) (lf 499765)) (node (lf 1892455) (lf 1130494775867523092) (lf 1892455) (lf 1892455)) (node (lf 3260715) (lf 1153052356020912142) (lf 3260715) (lf 3260715))) (node (node (lf 319523) (lf 16912769148) (lf 319523) (lf 319523)) (node (lf 44535120453641) (lf 963875885051019310) (lf 44535120453641) (lf 44535120453641)) (node (lf 7986913395) (lf 882796796832153638) (lf 7986913395) (lf 7986913395)) (node (lf 3195235) (lf 1153029267886997542) (lf 3195235) (lf 3195235)))) (node (node (node (lf 1543577607) (lf 878296495940796446) (lf 1543577607) (lf 1543577607)) (node (lf 129753983303844) (lf 900812295054622750) (lf 129753983303844) (lf 129753983303844)) (node (lf 135804653068439) (lf 1117010368754810952) (lf 135804653068439) (lf 135804653068439)) (node (lf 141303956300021) (lf 1130538760359821392) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 9961448974183116652550) (lf 819750800632234030) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 31339772796951) (lf 783720904437121068) (lf 31339772796951) (lf 31339772796951)) (node (lf 1153045214564942032) (lf 1130538755527983112) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3326211) (lf 936823495189987336) (lf 3326211) (lf 3326211))) (node (node (lf 10256632915856606773254) (lf 1144019866924613667) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12953575607) (lf 9371756731943835041836) (lf 12953575607) (lf 12953575607)) (node (lf 16577781927) (lf 1130493676490096662) (lf 16577781927) (lf 16577781927)) (node (lf 3277113) (lf 747680006213517334) (lf 3277113) (lf 3277113))) (node (node (lf 125905692598437) (lf 7822131135164449013776) (lf 125905692598437) (lf 125905692598437)) (node (lf 114912455598217) (lf 136351119769646) (lf 114912455598217) (lf 114912455598217)) (node (lf 112434676557187077582258228) (lf 140748629696550) (lf 112434676557187077582258228) (lf 112434676557187077582258228)) (node (lf 3277173) (lf 17180442680) (lf 3277173) (lf 3277173))))) (node (node (node (node (lf 155659) (lf 3539327) (lf 1044942872669519940) (lf 155659)) (node (lf 127004935774343) (lf 6715398548333900709904) (lf 127004935774343) (lf 127004935774343)) (node (lf 129757137731724) (lf 9150593965840568942644) (lf 129757137731724) (lf 129757137731724)) (node (lf 9298276040563618513076) (lf 138001863196740) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 9740205138888510980100) (lf 1135014319085289502) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1071961176664260774) (lf 8264925058224903012382) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1810587) (lf 15034138720) (lf 1810587) (lf 1810587)) (node (lf 141304224719069) (lf 1108013062084804712) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 44531361898505) (lf 864790088998453300) (lf 44531361898505) (lf 44531361898505)) (node (lf 35737953558581) (lf 954862088324022324) (lf 35737953558581) (lf 35737953558581)) (node (lf 1892515) (lf 1130531059214909452) (lf 1892515) (lf 1892515)) (node (lf 3277077) (lf 1153035863212032012) (lf 3277077) (lf 3277077))) (node (node (lf 1237129) (lf 14228676692) (lf 1237129) (lf 1237129)) (node (lf 1728707) (lf 116559775957036) (lf 1728707) (lf 1728707)) (node (lf 1925227) (lf 1130538756467507222) (lf 1925227) (lf 1925227)) (node (lf 3227975) (lf 90165859516452) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1597579) (lf 864770297587589136) (lf 140753058463814) (lf 1597579)) (node (lf 1044928033423917192) (lf 100065222246416) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 14027399313) (lf 123157516910646) (lf 14027399313) (lf 14027399313)) (node (lf 140204444672215) (lf 140754334285892) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 13490266249) (lf 139649252048963) (lf 13490266249) (lf 13490266249)) (node (lf 12148170899) (lf 7822284265248361283614) (lf 12148170899) (lf 12148170899)) (node (lf 1810645) (lf 698136016694919176) (lf 1810645) (lf 1810645)) (node (lf 9445881521099734106334) (lf 5239505895649074839560) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 936828446616682632) (lf 1144013269854871604) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 1466539) (lf 1117002670025932872) (lf 1466539) (lf 1466539)) (node (lf 7852564517) (lf 137998239318030) (lf 7852564517) (lf 7852564517)) (node (lf 3195173) (lf 9076536752677232869390) (lf 3195173) (lf 3195173))) (node (node (lf 12819095695) (lf 15033720928) (lf 12819095695) (lf 12819095695)) (node (lf 1468229558448218178) (lf 7822230230848925761582) (lf 1468229558448218178) (lf 1468229558448218178)) (node (lf 1957999) (lf 1130531060825522212) (lf 1957999) (lf 1957999)) (node (lf 3359067) (lf 9002947946860493013028) (lf 3359067) (lf 3359067)))) (node (node (node (lf 10000343173) (lf 1116971880478433296) (lf 9076861061328427384936) (lf 10000343173)) (node (lf 3020251173) (lf 9371900831738748370960) (lf 3020251173) (lf 3020251173)) (node (lf 102762089264516544363790356) (lf 1144031965982212160) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 9372063017957162926262) (lf 17181139014) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 11610988683) (lf 1116987273641295907) (lf 11610988683) (lf 11610988683)) (node (lf 93091568025198314593337364) (lf 14362591262) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1843297) (lf 1130517864806744072) (lf 1843297) (lf 1843297)) (node (lf 9482770506747171569856) (lf 936823494652919816) (lf 9482770506747171569856) (lf 9482770506747171569856))) (node (node (lf 10182981059645083369476) (lf 1144014369366499382) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1024061) (lf 17047027838) (lf 1024061) (lf 1024061)) (node (lf 7047274535) (lf 85222083837972) (lf 7047274535) (lf 7047274535)) (node (lf 3244337) (lf 140747420925972) (lf 3244337) (lf 3244337))) (node (node (lf 1368227) (lf 17046986878) (lf 1368227) (lf 1368227)) (node (lf 48933703852101) (lf 963880283097595950) (lf 48933703852101) (lf 48933703852101)) (node (lf 16577880275) (lf 936839992360697894) (lf 16577880275) (lf 16577880275)) (node (lf 3211625) (lf 140748629147686) (lf 3211625) (lf 3211625)))) (node (node (node (lf 2617368583) (lf 819744752982736926) (lf 2617368583) (lf 2617368583)) (node (lf 1433647) (lf 11275583518) (lf 1433647) (lf 1433647)) (node (lf 135254360342678) (lf 139651399532616) (lf 135254360342678) (lf 135254360342678)) (node (lf 140754200477940) (lf 129752774836312) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 9731956871) (lf 954858789453594670) (lf 9731956871) (lf 9731956871)) (node (lf 65424767508519) (lf 900814494748966956) (lf 65424767508519) (lf 65424767508519)) (node (lf 827427) (lf 698136016963354636) (lf 827427) (lf 827427)) (node (lf 3547567) (lf 140746615881736) (lf 3547567) (lf 3547567))) (node (node (lf 10671546515) (lf 117661167280200) (lf 10671546515) (lf 10671546515)) (node (lf 12819292335) (lf 963870387358580780) (lf 12819292335) (lf 12819292335)) (node (lf 1621353597059760200) (lf 137998776074262) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3506491) (lf 1153029266813255702) (lf 3506491) (lf 3506491))) (node (node (lf 99517413499013) (lf 9371657637358869921808) (lf 99517413499013) (lf 99517413499013)) (node (lf 114362699776136) (lf 963870387895451700) (lf 114362699776136) (lf 114362699776136)) (node (lf 136905641320661) (lf 10402447416) (lf 136905641320661) (lf 136905641320661)) (node (lf 3309943) (lf 140753326932024) (lf 3309943) (lf 3309943))))) (node (node (node (node (lf 77978150488493595035746308) (lf 92368640958480) (lf 1153049061109858372) (lf 77978150488493595035746308)) (node (lf 6715398561535624495238) (lf 9371729694952907980816) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 15973728464) (lf 139650057355316) (lf 15973728464) (lf 15973728464)) (node (lf 9298276040562678857908) (lf 138001863344196) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 9731907719) (lf 94569274826796) (lf 9731907719) (lf 9731907719)) (node (lf 8781505959233624260750) (lf 9371729702649489375262) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 2056403) (lf 16913186940) (lf 2056403) (lf 2056403)) (node (lf 1153060609606975708) (lf 1130534364192292972) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 5435957261) (lf 900827139937992756) (lf 5435957261) (lf 5435957261)) (node (lf 1405158271937331252) (lf 900819992307105846) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 1990851) (lf 1098963530625744908) (lf 1990851) (lf 1990851)) (node (lf 3277079) (lf 1153055654421626892) (lf 3277079) (lf 3277079))) (node (node (lf 1269907) (lf 1144030862041055299) (lf 1269907) (lf 1269907)) (node (lf 11953868501719538221060) (lf 14362705964) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 16040943787) (lf 137999715598372) (lf 16040943787) (lf 16040943787)) (node (lf 3457353) (lf 7674728330355460833316) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1089541) (lf 900827137522073616) (lf 140753863868486) (lf 1089541)) (node (lf 3154485291) (lf 7822284257551779889168) (lf 3154485291) (lf 3154485291)) (node (lf 16309199059) (lf 138550679928886) (lf 16309199059) (lf 16309199059)) (node (lf 136905775308983) (lf 16845045830) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 9597722763) (lf 819749693805658147) (lf 9597722763) (lf 9597722763)) (node (lf 16308920467) (lf 9150449838557864919070) (lf 16308920467) (lf 16308920467)) (node (lf 8523620447) (lf 1130493675550572552) (lf 8523620447) (lf 8523620447)) (node (lf 141304359002361) (lf 7674476113383164837896) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 10134659219) (lf 954863182198366262) (lf 10134659219) (lf 10134659219)) (node (lf 2056363) (lf 1008922876038611028) (lf 2056363) (lf 2056363)) (node (lf 15638241477) (lf 1130531059349127182) (lf 15638241477) (lf 15638241477)) (node (lf 3326245) (lf 1153029266276384782) (lf 3326245) (lf 3326245))) (node (node (lf 1581215) (lf 1117015865977405536) (lf 1581215) (lf 1581215)) (node (lf 1468229558381068294) (lf 7084369475098456277038) (lf 1468229558381068294) (lf 1468229558381068294)) (node (lf 140203773485231) (lf 1130534359360454692) (lf 140203773485231) (lf 140203773485231)) (node (lf 3318163) (lf 1107975676206186532) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11074117765) (lf 1134986279256350736) (lf 1153055660864077932) (lf 11074117765)) (node (lf 3020201997) (lf 138548129792016) (lf 3020201997) (lf 3020201997)) (node (lf 134704470204565) (lf 139650862661696) (lf 134704470204565) (lf 134704470204565)) (node (lf 66528440393785) (lf 138002668650576) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 11610988677) (lf 1135014320024813612) (lf 11610988677) (lf 11610988677)) (node (lf 134702322458773) (lf 9150593953745941037086) (lf 134702322458773) (lf 134702322458773)) (node (lf 1585320401457348688) (lf 1130531058946473992) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3162371) (lf 882780299661443080) (lf 3162371) (lf 3162371))) (node (node (lf 12147925125) (lf 1008913531800387648) (lf 12147925125) (lf 12147925125)) (node (lf 4362592287) (lf 95669054717996) (lf 4362592287) (lf 4362592287)) (node (lf 7986798663) (lf 1044920335634071572) (lf 7986798663) (lf 7986798663)) (node (lf 3375413) (lf 9002947938064399990804) (lf 3375413) (lf 3375413))) (node (node (lf 29140078338053) (lf 1144050653250650179) (lf 29140078338053) (lf 29140078338053)) (node (lf 48933166948361) (lf 963886880167460910) (lf 48933166948361) (lf 48933166948361)) (node (lf 2007157) (lf 1044926383417786406) (lf 2007157) (lf 2007157)) (node (lf 3195245) (lf 9076897053841562697766) (lf 3195245) (lf 3195245)))) (node (node (node (lf 4765048839) (lf 954849988058832926) (lf 4765048839) (lf 4765048839)) (node (lf 7449468967) (lf 6420241643651337650206) (lf 7449468967) (lf 7449468967)) (node (lf 66526963769429) (lf 14363033684) (lf 66526963769429) (lf 66526963769429)) (node (lf 1024123) (lf 138005084799064) (lf 1024123) (lf 1024123))) (node (node (lf 10671480971) (lf 117660831825966) (lf 10671480971) (lf 10671480971)) (node (lf 65424633159703) (lf 11544100908) (lf 65424633159703) (lf 65424633159703)) (node (lf 942187) (lf 1130493675819008012) (lf 942187) (lf 942187)) (node (lf 3227913) (lf 1153055654153191432) (lf 3227913) (lf 3227913))) (node (node (lf 14429708439) (lf 13423108168) (lf 14429708439) (lf 14429708439)) (node (lf 17114325167) (lf 9297978762848117375020) (lf 17114325167) (lf 17114325167)) (node (lf 136904835915977) (lf 85222218055702) (lf 136904835915977) (lf 136904835915977)) (node (lf 3408193) (lf 9002947939163911618582) (lf 3408193) (lf 3408193))) (node (node (lf 8412490009117514285188) (lf 954855489643642896) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1044949476249731208) (lf 105565196386356) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 134706483601589) (lf 10402594872) (lf 134706483601589) (lf 134706483601589)) (node (lf 3219847) (lf 107758045675588) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1335429) (lf 878296495001272336) (lf 1044949469739221062) (lf 1335429)) (node (lf 8486322024707295297670) (lf 7822230214356251344912) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15973728398) (lf 963880283634466870) (lf 15973728398) (lf 15973728398)) (node (lf 69826975260727) (lf 1130533261996294212) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 13490004103) (lf 109962438402120) (lf 13490004103) (lf 13490004103)) (node (lf 4362444817) (lf 963869286907412510) (lf 4362444817) (lf 4362444817)) (node (lf 8389402717) (lf 138553498501216) (lf 8389402717) (lf 8389402717)) (node (lf 14093884496544902529118) (lf 1130538762238869612) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 114908697059469) (lf 1008913530995081268) (lf 114908697059469) (lf 114908697059469)) (node (lf 516157) (lf 12215189558) (lf 516157) (lf 516157)) (node (lf 7315726437) (lf 698139315632504846) (lf 7315726437) (lf 7315726437)) (node (lf 3440925) (lf 6125057700878335901710) (lf 3440925) (lf 3440925))) (node (node (lf 156136825651212) (lf 1753155) (lf 156136825651212) (lf 156136825651212)) (node (lf 14295834821) (lf 9298167914032467279916) (lf 14295834821) (lf 14295834821)) (node (lf 16980484331) (lf 90168208441380) (lf 16980484331) (lf 16980484331)) (node (lf 3391829) (lf 90165859631140) (lf 3391829) (lf 3391829)))) (node (node (node (lf 4630585349) (lf 117657408397328) (lf 9076861048134287851600) (lf 4630585349)) (node (lf 11745468587) (lf 963880281084330000) (lf 11745468587) (lf 11745468587)) (node (lf 16309182611) (lf 9150485886046581620800) (lf 16309182611) (lf 16309182611)) (node (lf 140204310323415) (lf 138004547862598) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 1140957195) (lf 900827139401121836) (lf 1140957195) (lf 1140957195)) (node (lf 64325255864371) (lf 963880282023854110) (lf 64325255864371) (lf 64325255864371)) (node (lf 1843423) (lf 137997836550152) (lf 1843423) (lf 1843423)) (node (lf 141304358969537) (lf 6124994647185017716744) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 14161207443) (lf 1008913531129298998) (lf 14161207443) (lf 14161207443)) (node (lf 4362575917) (lf 1753256) (lf 4362575917) (lf 4362575917)) (node (lf 15906676901) (lf 1130485979774369812) (lf 15906676901) (lf 15906676901)) (node (lf 3260711) (lf 8560226076996030562318) (lf 3260711) (lf 3260711))) (node (node (lf 1843345) (lf 16643981347) (lf 1843345) (lf 1843345)) (node (lf 57729259987013) (lf 100067235512366) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040911023) (lf 140748495478820) (lf 16040911023) (lf 16040911023)) (node (lf 3490145) (lf 140748628885542) (lf 3490145) (lf 3490145)))) (node (node (node (lf 13221798021) (lf 1144003925214478352) (lf 13221798021) (lf 13221798021)) (node (lf 95119232770189) (lf 9372080975723843518480) (lf 95119232770189) (lf 95119232770189)) (node (lf 1098995421161226388) (lf 116561655005256) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 66528306077785) (lf 1130533262801600592) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 17043571204103) (lf 810743601377476654) (lf 17043571204103) (lf 17043571204103)) (node (lf 1098977826827436180) (lf 138549069316126) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 17248821471) (lf 1130534357481406472) (lf 17248821471) (lf 17248821471)) (node (lf 3227907) (lf 74772696842248) (lf 3227907) (lf 3227907))) (node (node (lf 954862087049461892) (lf 13087801408) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 8523341879) (lf 963869287846936620) (lf 8523341879) (lf 8523341879)) (node (lf 16577798375) (lf 1098963531162615828) (lf 16577798375) (lf 16577798375)) (node (lf 3408183) (lf 738672806958759958) (lf 3408183) (lf 3408183))) (node (node (lf 10773348923200854310916) (lf 756691608480759824) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 57729796874249) (lf 1117010367009980462) (lf 57729796874249) (lf 57729796874249)) (node (lf 66528305913909) (lf 1071947981182058534) (lf 66528305913909) (lf 66528305913909)) (node (lf 3285391) (lf 107758045659192) (lf 3285391) (lf 3285391)))) (node (node (node (lf 10134610055) (lf 1008895937332641822) (lf 10134610055) (lf 10134610055)) (node (lf 61026049810447) (lf 9150359766565317345310) (lf 61026049810447) (lf 61026049810447)) (node (lf 1549304248486494280) (lf 9150593983432754987092) (lf 1549304248486494280) (lf 1549304248486494280)) (node (lf 2056435) (lf 17180876888) (lf 2056435) (lf 2056435))) (node (node (lf 11745222791) (lf 11677491246) (lf 11745222791) (lf 11745222791)) (node (lf 135801968418967) (lf 819750800967778350) (lf 135801968418967) (lf 135801968418967)) (node (lf 1892581) (lf 882790748511567884) (lf 1892581) (lf 1892581)) (node (lf 3178765) (lf 7674584201973245181964) (lf 3178765) (lf 3178765))) (node (node (lf 118208171532435) (lf 1117002671837872200) (lf 118208171532435) (lf 118208171532435)) (node (lf 1441187619047702584) (lf 963875884916801580) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 136904835899561) (lf 137998776336406) (lf 136904835899561) (lf 136904835899561)) (node (lf 3178821) (lf 1153055655092715542) (lf 3178821) (lf 3178821))) (node (node (lf 10846928735012479320070) (lf 1144006673993547792) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 14832771213) (lf 109963242962996) (lf 14832771213) (lf 14832771213)) (node (lf 136905641205973) (lf 138004547862584) (lf 136905641205973) (lf 136905641205973)) (node (lf 3441021) (lf 140750642266180) (lf 3441021) (lf 3441021)))))))
set_option maxRecDepth 524288 in
private def p35017 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x457e0e38069012b15648af40938126000404a51f1870a00fc1cd51ef85de1edc3a091e4a37746ec346823f210e18428f6c5c90d1a18328f5c71d0e4d47a6123833aa29345243c051e7807e46928f2c1c70ab6080a8a8c1c705da454404951e384ea08021d8c7730f2a0ec28f0c06b0126477e37e87730f2a456a8eec3872341476e3358fb2a3b33e7403591b88fab1f543a1519385da1984163911d2325475e8de8090a3ab1fd48e9c6f301214746862878ca39f1edc3a051cd8ac61aa48b591cb8a22170a8e4d1c30ae1471e2b891c5a2b2470e89887cca38300ec0c58f4aa37f09dc10051bb8d1a16b4288860ca34b0e14296844507353eb61f78ec507723e748dd8fad1f3a154c0358387076a1e2c3fa86f30122024c01b8281234946f637e87730f2a45628ddcec500d60a24793810d2373024c8dbc6fd0ee61e548dac38707610a06082810d1e4e0a048c0840704cd11c61c38791076111be237849108e146ce089808aa36310d423651af8b92150428d51ad83223d2a8d5c4470735468e8d091a302d541ce1c69072a35300fc04851a785ee464a3eac7730faa15b28d2c03d00723bfa8d1d18d0f2146862ab83b4a33f461403587d3233b0244186c7b70df50c2e18583270619466e03680b5002d448e0e29122a33318341588610a327071c8c95197838e0bbc10191450ae5465639e87098fd61c228c9c54f00e6080a8c8c1c702660bb4101918f82d61cfc8c6c7df0e2d462e0f4815d05c1462633c84b706ca1a8c8c3d0630351433626184688c2f0ddc86646118c2e140c30851858a9a15c28c1c54503f5114e229849aa30302dc06c517f8b921504307517d858a447a8bdc36f060945e627f85010b8545de3b987d483bf0714021825d03bd45d62e4916a8d9f02dc081464f8cfa19ec367464b8c96142c3275173839e45c62b3821ea2df0da4868516d901e1dc6192877d0ee11d863f98760a2d7158c3548648a2d31924323830308d5459e21b85d4a2cb1e343f2c7f70fc9458e0e882410069458635485c2a28301ac8a0515f85de080a8aec0270a35456e2ad9159870e0eca8abc7330fcf1f7c3f35155855a0cea8a9c1cf0aca146a8a8c203229f1dec379514d80f2446a50fd14d144a176c50f514d8bba177c526514b811e1cbe39791498fee1bd23a7c7eb0e9d451e10091458ef61f328a1d1310f3145061c383b3011e1e2c3fa86f2a27f08fc146513d9c0a0b0c6b0513b889a1ffc3d0c7f30f4144e62e08103083144de2ae85848ff7005c39687f50dad1bae3fd86eb0f76135289ac34106fd0e661c28398a2670e1c1d751318fea1e2a897c48f081544b61778b16a25707140ef46858cee0d2434251258cfe4492894c3850a460f441cc51278e061cc2892c5cb0935448e1618525008e0782890c52307aa15c288fc1c700e60bb4100911d86321ce43fa8762a23708fc05c8102a233182434b511782ee131c0d95115895e0e7c20551138cfa131432186b0a2231efc3e08778a21f0db4359510d89aa11240ce469989661a62885c681099216d435983290b31442633d86970d32172429d851a8dbb005c36e86daa20f135c3529105900a1ee285bc00d000242da881c3770d69440629c82230b0d43fe2a48572a1fb14940ef50fb899e070a87cc561043943de05c8281020543d615a833aa1e712bc20750f1855a0c1a3d4d0e70ec91b8e37187a908fd1ad633e86b48ecf1f7c3b350ef871a073402f8034a1db10d424d50eb895e126a85ac00b000242d2386c7f70e191f6e3fa87da9a7b34f469d849aa1d3439c3e747878f6e1e1a85ac14f216a11fa873c7f70e5d1cde09c833a8dd31ba439b40bb833202ea85bc47f216e0e6a872c7df0f51435e0e790d6a1c712ac214840aa1c3079401a50d7843a15841f94725a1ae1c9286fc5af05251bc639286f10f72135a86ec67d043e15942b386b4a1b7159c10e50d9839e087a86bc8070f7143560a981590069434e08090d1847e0a4a867c4af08b5433633e84c90b821aca218c4ab0862102a865c7830e071fac381470f8fbe1c3a3ecc7eb0fb143262e4860ca16b42d438650c78cf61a62862c7f70f01430e38e87baa18341a43dd50bf8f0e1edc39a50bd8966104285dc58107ed42e623f90b78f0242d63fb87a6a1671d6c3f9871ea16308fc84350af8f021fdc3e750ad86b20d8c5e150ab8bba0d2434350a98b2a16b2853c23f051d42962af8582a14708fc2d481e704cd163627f86488b17162c27f858ca143099419d81d5054a0b3284fc6ed1001427605e859b2121426e2b18648a13305741d48462a12f20143fc508b868e422a84ac32f052d424e0e881d30675424611f8268a11f290414f8b8aa11b19ec2d5869aa0eb19dc83a508b8cee129c2ee8686a11341dc1bf47458eee1c763fe871c8db31b643a2823ca10f078c13247598ffa1d62842c38f093520ce41b88330069420e06b81ef04d542061d48034a0ff050c2eb845ca0fb0ab483dc23f067541e6253819ca0ef41a43bb5075894e1a1a839c541075941c6396877b8fea1ce2377c6ef0ef51f1636c87c509f941be09b8034a0db10d422e506b83d208ba834c7fd0ff5419e3ba9065900e1c92831c80d0e531f043944805900e2012830c805100e1dd2376c6ed0e41417e25083410339136e25c83570351136626d848309b141762cc83350935) (ReplayFast.packedGroup 6 0x1e442b387f50fbe1e9438b847f2382110c224844705c63ebc7cb821d0a820e3402980af075948ee0c783b2a32346447b051fd8092448485784548e3347f438c5145a28a15c286dc1cf0606436a3d6c3870f5946ae8e2856e8f3f1ff43cf4455870a148c8d54441a24a126c09f844088a71154229439b870a0e6a91cc1c7040548560e3854f242948de3548646a46b041c04751718106073c1819170a3db14ec8f652338a9a4562918c5210cbe4612915c03b0121489e07c8034a37f071c8df52258a9e468a7d5c5230a9215ba1d9c3b31f393b162a691c487673b140358167079a15341c38fab076545de37e91770add48868bb86fca41b17048814fab82ce0f342a687930f161edc3fa87d30de60244049920d1f56487e28f856ea3b7452404846fb8116096c37d82a30f6e1d4239cc7390fea1bcc04551ad821a022a883c073232143e6257845c9f67003c073455980d2156432b90f89f5312dc88340138aa2004a3ebc2c70cae486a3e3c7f70fad059e3e38f9d1f52059c7d383cb1d8a3e347d98561235a3e127d9c1671f4e0ef47cb8fa907720f2c7628f8d0ca648747c280770ab6476c7d882ef012a1d0c3b987f10c4a171c7d951dba3b63ea290ec537044a161a90dc2ef223a02528fbc0e70e0f1fd438347dd8fd61f728f7c25b0a52484a8c7c2f7231e47923e3cf9d02ce3e9c7c687c71f0a0f2c76291ada436156c03b919123591fa605980e68f8f3e9c0b38fa907960ef476291f71f2d1dae403876b0649004e2c886250fd21fc43fb87730f8e1c6427e801302d50ec62bf851a83ff071c08682750126453c0ff41678762059a8f1c133088e01240a751a3838e478a8cdc4bf09cd36962e4864687633e741d8807d00f6018c7c2855b1f1a3d841c38da48f0313a48ac43b19d8a3e7403183b101063e140c58f4b00763eb21d8cf8d1f3a018c7b087811dfe0ec47c24eff870e487a1d8c3b11d891eb617891a28f03018c7ce91b91d890ec604083b08db70bb48f244f5870a1e02231c0730ab246420b3c1671d8a3ea4231818f1f3a1b6c1f48f971f4e02bc7c68f6100ea13d43d686531dfd1eb67c68f9d0db602bc7b084f51f4e01d41f48f97070e1eb48d644f585c60bb427a47ad8f5a476428e922a8db7486c7c6810500ea466c058801f00a6013c7cb8f4b23de194c36d8fa71f0a158410e82e30f5947be082919b0162013c7a580531f2e007c03a83871f4e47bc7c2855b232147be2b0821d0b120b8c28e91d8a33701d491250f9812a171c31291fd0e852cbe31b830a88c7059c7628fa908c62cba27acf85039e43e2231c18f09e9117e22f848b08c51e06223804908fe1e9c3d587f70f6e1e043f7839b09d61892793c07723dd13d67ce8f6109ea3e9c7c683e91f2e01d43298f271f0a0bb477f4f2789ea3e747b08fa707d23e5c2bb858100ea194c0e7821d05c63bfe8d687ad8266111c0b5847f0e321dcc3d644f59ec23e7427a8f850db73e34176855b00ea0e1c1da87910fbe1c5c0b58133235913d62b08225039e08747ce86db147e3d842b08225039e087417184f48db718dc23744f580ea0e1c0c8812702423d2c77f8f27026601040b587130e2e1fdc3ef86db0f22466c27a83b4965f3ea40b38b2f1d891b9e2ad8077038e0e1c8cd921d0dcd48661c683ac965f3e347ce92210a3a489c5978fa724564862917d159245b039c384878ea45719749118fb0965f2cbc7c65227a44e486a910d2212435488e2af8584a4433e347ce838700ea48849114da585da36941da5229865e0a32910cf9d244e01d41c381cf0ac247dc10e8f9705c648847d3522780ea3e34912c387044a488e7c2921f838e156c176921f040547d63c087f700ee47d2910d1d92359486e0c78f60965f486c5978fa71f62198c2af8faf0a6a162290fc743243b1dcc3ca83b4a4372cbc32e8fa6a43302ac4fe51f78ac208941f491f6a3b301242238133073605ac3bf87118fea1c420b3cfa902ce476290bc2f10c4913be27784e9242b0bb410151a189da13ac27491a105e247ee3c991fb0c4947be8ee8da3012906c622485e8812b071c04a41679f3a059c8ed8fb11f1a01ac0d891dd1f0a47bc3c952138b221672908c5370b094706099816a82cf059c7ce43b1821a3c9a140c50d0a1e00d20b3c06b02ce3ec41408f85239e3d848e083b0a39f0e1c17b91a11b4b47946d1d1cf0f250ec60b38fb100d60ec48ee428182ce3ec40d8c1cf00d604146d28da3021a044c7938eff016e47743c587f50de6483c01b803f00763e5c7a5838d006a101409d849b03620a04367520f80d60242906c1131dfe00fc2038f96a3bf46dc0484471880a126a0b3cf9d02ce3e1403491df1f1a01a423851d58986126a238c091000a11c48e08f6088e301a4176816b0e2e1f7c2384fada2b60ec68ea878a82cf059c7ce421f8aa645620b3c105021a044c7938eff1f4e01ac2af808702ce3e5c1f7803f0b06024429a86f51f5e1fdc3c091a482cf02dc1c381cf0abe0e3429b80590b0600d47d68131043e1b3c171830303423d840b383b10e31482e2b08584a4131ce43fa86f30125481e0359158a40b189c28d520380d64772180c4c90d690bf617e8301067548062749140a3ff1bf48fec7730fe147ee3db87eea3f3073c10e51f78a6e16228fac78d22b547ce03591df01193ece7d7866d1f65)) (q (ReplayFast.packedGroup 6 0x7e2416c82d2289496e1948268905b01047be8133021202d40368fed103a3eec028882d016201f4797d0311e5e3f42416cfed1efa08841138fd10616413c176854f1059207602080bd03aa071412b82c304da20743fdc7fb03b5491602983e7016148fe2a281f6a37704cc8dd816aa3c74964371c6e30f2107ce02881f2a3b301241c281332156478a8a2c1911eb53cbe2ad818f03223fb47be91071eb5080e03982ed04053cb60c78f7c9e57155c17884f49e4b156c03b827722b53c8e2058489082d3c863cd84249e3f0a2478ec56521b13c66144914488c748fc792923f1e3e118c1dc80af1e463cb42a9818f1e3a01d492c8791231a01f40c88f191e42470417182f123f2159c7974f29a48a44ca791cf29015e0e1c03e83b90aca47e41718191031e3c6478e8075238246343c8925909d215348ec8f2b07d23c8a92cc07522b1495e2f6851a89eb197427a52378b8e469431287af0f091fa603891b510821e3c8c187090fd248da92ac4d50ea61eea916c071043e09ec9165253855a0b62928c2b52201493e141833aa49b091c28d5143a2864562925c4950831471e2a68523238d3e3626581b29e3f48fc0c78f1d1e3e118c792855b1f1a0ee48ac87950e861b6c79050cb8a5202d4022825b0192432c1cc523f88c6059c91f80ab022227e2924c55d248f14cc2c25245a1ca1e42921c073242949063b6871aa47f02bc23143b58b92199c1da523d8f9a48ee89890f6a43b16543e042038a4619941015143a28610927dbc15502813ed629086610ae13e8e02291289f1f14b41cd4f8ba472368c8ac4f8789960dc40d946df8dbe039a7c1c2751f693d8e33285749ebf45648e1857488c731940b3846322313d36386871288c73e2c026816703223e8429b846324313d26112807d016136962af86691b49118e25781671f423d8c0c78f5f0836460c2ae845d243a3e3c7a683c31e923e0c2318fa29e9b3d347db8f871f3d48de0e7856523f200d415981408dbf1c2436f51d1a3a245627c5c1671f1644646325231888e28f2912c55b220d48363e685758aea13a42b94f8b9f163192901c0b50db947f629e840ea3db115c83947fd8cb61ff28f2c55d0b0d46be0c8845c9f1746bc029853724320e340c88f8aa39f13340d94f8f8aba14dc33485829f0f3e1c3f9c1330fe53e2e257841b2306157422e840f0b2a160c2f785fb0a3616b40e882649ec73e2c1e18f8e9ebf3d8c1e18f5ea39336746d0849aa377463400b51af9f42059a416c1c7105a48e437287408f031e041cc51a18a66161a8cfc06f2449465e2a78200a32b148c2b75191a1ee368c88b518f8cea1724339515ba2b643da8c1c491083145a61b783069f6b039c8ca82009f433e847cf83c51f69459e03890f70ab609d48adc795228f1d0c10051458aca086a88cd1191f3e0eec7cc5119879e0f0c7ca510d8912106287ec51f0ad9437625f8418a1571c3c00b4fa187b60f0c7d050998cca3d2a82ec53b23753bfe250910c8883421422048078ace45a23fec54f232d1fde1e6919e8e2f153c38b47f580d2486a3f9c077231d1fb603a91a08fd701dc77f47e3839e43723efc68120b91f5e1e492308ab30bbc2ac47cb80d21f5a3e4c069234513be03984ee8f830e348d747bf80ee473a36dc0770db51ede0e290fc8f6b19ec88c47b3895e4262345c6770d1507760e281dc83b707140ed41e1838a07821cac38507290e5e1c28396873b0e141ce4201838e0802350c6790d411a9e33c86a68d4719e4351469f8cf21a7a3d8c67721551a1e33b8686876f0e1c1db46898cee1a22352c6790d491e961ea87a48efb199c8f6472b8efa1caa391c77d0e451d563e087548ee71f043df46fd8ee61bf2372c7b70dc91eae3db87aa8f271edc3c947058f6e1c123cbc7e30f2d1d6e3f9875a8ea71ff43a947498ffa1d223b6c8070ed91ebe3ef87ec8f371fac3cd42ab8fee0aaa380c7f70e011d1e3fa87468daf1fd436b44fd8f9613f23b7c7c909f9121e3da84868edb1ebc24347558f66121a3a9c7b1090d0c963b783248e931db419242ab8eaa0aaa3a3c753055508f63a4823c8dc31d1c11e40178dc2005a36fc6df002d1b5e36b80168dcb1b9400b421f80e2087a88bc07723c9444e1e59202a21f07348c151018cfe459a0efc52b03bd43de03b915aa1b7065488b46998cf61a62846c67d221d41f62b09100a0eb020487b4141832e05022eac67f0ba9092e0e8824a8d5f19f435746b18cfa1ac2359c67d0d65086e0e7821a8433073c10c41fb839a07ea0fcc1cd03f107d60e681f483ef07340fb4217839e085a2ccc6810b311a5e33d86968d2b19ec34a46938cf61a4a15cc1d3057107ce0e681f2836706540d9469b8cf61a6a7d8c34f20e93ebe04190da9f4f13249064f9d86e6444a7cbc4b321193e3603880771e3d3e161978329060d0ebe2a6838723920eba7b0c43508d105be0b780349e970f548fe41678766063c0b342038a9e071c8a2820282cf3d840b380751f3911561ea84548f5b02d407347a5809211523c5c36f20f91c8639083250f821dba3a1c7730e85059e1d9819102cd1c5e0e390ff04ee451a1dac563246d0eb62ca8416843b131488141679e96059c7ce854d1f1a08747c2923b232108767ce81671f1a3e9c33283c91e9615341c383b3039e01f491d8f6102661eb41da8fb10f16) (q (ReplayFast.packedGroup 6 0x4154379913103c213a4943928320b14a1e0568ef300ca0ee4947526fa4de44da797cf43250e02b4779810d01260c34797529d861a022a94dc05b0a860b5c0fc5299821a4502942c10d25094a5e05680931de54a562929244a5170c343e98574a4d71ddc1bf45978a9a0f3401e85252519092e2cb824aa46b02b477983b9078249ac2c350538a22140430949f98a4a15247969244902f00e403292348007000c822457380d246fa001c817061a1f4c94590530006413c2a489f90ae5205e94588171e2602b477992938226024a948c05f24314a3e8ac9030a51b45dc04750afa15e0e62943c0ad250e3bca945c0ad1de6000c943904e902f000c82780ad1de6205c943c3e12089205e40b9030a2871f4c1868092902f02b4779806b20a6000c8278549102e00fc80c83fd207e04648a148178006413c0568ef300d6414c2a491d6800702b47798003023240fc0898f1307fa406401f9031102e414c2a9806b23ad000e0568ef32062000c1e590448007414c81880031e4a3f42001d2872032414c8188553015a3bcc0018e9f1d3a02049458fbb007a4502945c05f24bd4a2602e91eca50f414c8188553015a3bcc942c03f2281497e111925ea37f15548df5267823a4602001c0031e8547de047821f884a1e6c37b4003815a3bcc086905324ce3c4c10f8003007e406482291f70de6024c1ee83fd207d47de0568ef3021a09ec03291f6843f499c78980ad1de60434829806525021bcc8989031102e087a93fc2c524fd4a0e29a866d0b05499e0568ef3021a414c13d8065007202d49339281815a022c779527f8a5e078293ec55324f70f048ac52798a620e6293bc553007204548a0527582b60b72939c2ad06111ea63d48318a4e348ec379526f8cda4162936c0ad1de60f74822526b8a6e4062934c3d72089499e8fb86f2902f02b477983c70782205a932c3c50add498e37f80c8a3ab01bc8ea5261a4763f42922c04304ae44aa91cc0490586078290ac7670639483603982ed2471475605a81091f05471e1df8075238d47462a181f8a387012c1df81e121d246128a2c2ad06de0c223fdc48908d91fa60ad906c826305cc0a040ad8ff63eec09890452062474482783c90fd202b411091c28fd3049c09840ad8fd2424413490452062474482783c9015a1fec7dd8051026248347e891d522894836194832f00fa085c10d83090a1a05c48b151d584ea2c028e8d031026241148e883c3085640fa8e8c131228a1fec7dd82270a7202b48188131020a049c78980b5245a479482947e9a0621fec7dd8051026204148228121025a3d0c81f807107861fa48278227223f14e40fb47e98a9a450a056c1310fd240c488f8131015a026c1dc87fb1f76014474f8e9d08420fb492f91c39fa2459c8a2c1211e85447e1dc83e9209e153488f8f4300e245643c98f2f8fa63cba88fc12102613cbe82289f90ae93cb687387cf0add1fee09881210ff63cb244bc43523a91fee09881271e8601b40e281d502623c4c136804304ae02d40c88f5b026602a47f682c3112e1fea416c04b0a62115416187890dd207823f4c12d207d1156223839a8263063c09842038f520c72098d0311efa04c47a1806d04063c4c026904508de1fa44168fd100fa3d24058904f044215341e48fed1f764564332852508a920b6036855b105a45643e883bd102f40fc1fe90188fd30ee47be8f4300da1fa4827854d22b21e348628817207e0f9c80c87a5228927e63328fec902f3d0c0888a508fd30ee47be8f4300da0fac81f8111236a1e5420d87430aba205c7e8822500fa106c10d819104de1fa2416c7950e86205e36d8fec90270acc1844131826211bc59f4131815e04c222ad1c3230904c682282031e263fb403c804d016e3df422a86530cca198c8279055044a14d47e8807305da20b439f918d0262160a3e8c3c322b104c6286850f026200d2373c55d0b0511560268f7d08aa3eec37387650ec61d9c873877b0fa2205c409904f044a3f44416d1172061204e4098fba902f01e417182ed1fa23d2478f904f20a614942a4856c8dcf3eec37382e3102e0bb482782251fa1205e7dd80790ad614941158f1f20a615242b687cf21ce204e89191448dcf0c64161914488ab02dc03c8221044e3fb47e8904f00e6153c90a82ed0cca1cfc3bd918d0f9a448480c90ef026304c40b542039efa41143738f4308aa205c4fc8203017a3eec136804304ae281440990191fda014c0c88fbb1eb604cc1618a0303b60b8439985410e1e4864221814e8407205c101901900a606447f68f5b0266010441689f91f760b0c0ed87330e1e053c22184492432150482a49f984423cba416c053049a095c14d8fbb0442089c8878fd1209e0aec2a78665223d080e40b8045102620b412b8fbb0442089c1018fec905b06447f68f5b088e20747dd8221044e080e7e88203209d2076298912b217e0e6a40bc079017a02c4029805120323eec136825715de204e1de903088ab41147be86e71e8601e4057845508de27e222ac3b9022e40fc92283eb032240c480c904f1eb601d4022854d23a21152373c82d1efa41140c88f5b026601040c88f5b1fda027c05780a70772042405a806d1d3e3a7440e8fbb1026413c92f90310dce3f42409c665102e483440986d6a41b0ee4906525f8ac214e48fc821b03f21e2c0fb525d8a8a) (ReplayFast.packedGroup 6 0x9d46ef4d3d892a123c24c8d2504ee34f29a6c199032a10ac081534ba1de10429a3c8cd268d4d160cb819926894d26209840ea68f232c01a534583ee07342828034a6870d5c1bf5341891e0e4420841238246040a99fc56b04614cf62a691409e5b3cb43db533b84b233d299cc7d3061a4cde048806b1a051ed625887b48dc71b8c8ee533582b6064a521c47508ee290a999ca4908ee2952998c38f08d54cbe24f90890d11060e0e881cf051905fe0bf818300694cb625b867909421d4a995c43508b54c2616b9308a65309141495327871a1022992c5f50c0e146a991c4b71f76441426a53218a1613fc309531f89424c427ddc35f1f754c7625093112186135298dc4a126224c6686184d6a62f06ac98ac72509a94c4e402906506ca4b940d585af01b6107a988c34b018a067a55dc4b709722aea987c36b06f21b4a986c3d307a23bc2985d00d1db60f7c80b5199a3320b62984c54303f54c1e1038228a60b082c11453038986107a980c5c105214bfe1bb82958c5e13143584291852a0ca414852fd898605cc23652fb8c5e3e9a97cc20506154bde32192e6a5eb0814979cf85051d4bc61bb86b2a5df17742ef8c60a5db159c10c52eb893e1ec2974c43d02814b9e0be8308a5cb0d9425d86a4a5c7131484652af82864aba8e5c50b239545b633c861d054e45b435150df81b6437a970c6310d613eee25b8fbaa5bf081c01a52dd8d864b6e2fe8696a5b3166c34d52d781d602ea96ac21122f54b4e2eb8fb0a5a30d6435152cb8692178c34340d181a24b2a967c23f01e617041bb8292a59b078c16c52cb819600d2964c1e304514b1e15682dca58b14f490c52c38c3205841854fd189763f42960c6c3095a1a5a95fc15b08b90be60fe82f8a57b159410c52bb900a1a9295cc43902811e8e39187a2a56f078c95992b58d1a099a959c1e305b54ac621a846aa55f175c16e52ad864e0b72955c08100694aa60bd846e97f7176c2ee8bfaa54f0d94351906303554a968928612a52302f40ea8264a3db02f48edc59b04d146b630e8c94a12f202483487b0a0df0cbc1335055886a1162827c32904cd40fe25185db0d0d40c62ed8fb0a033425c3434fed86d20a4a7e8c35f1f7718743514f6782c218641844ec9840a0a32760c53903e93afe7b38ec100ee01d475f4ec19ece3b240398ec09ecf019c034806b1ecd3d6e03483cb1f593c4e29892449de7111c02490b907353a7e29c87a980a207da229d27f058a1ea2202c53523b507fe03291ac826f012c93f90bf234902b603f906e80074a4420281ff000602b47798e9f1d3a105409b8037007a00fc01d8fbb20323d6c29c8453243104de09b800303fe40c40568ef3082640fc1e3904f254904de00181ff252240c40568ef3082640fc1e3904f080a04dc37a86f3218a439c89890f722b23f4427482231f763fb4922803d24fe0784789905505863d6c02a91ed07324062948d04f077240c48db9290a54b04640475291880a4a441f2903f077202b477992a38232024a94bc55b04014a460568ef3203200fc1dc904f03fe000c209903f20624a0608c9269811e450437a84e924c343141cc5235a48a044c8a5504f815a413c7794405815a3bcc202904f80d640c2202d031015a3bcc8278037007e406401d8f5b00723c4c91a8fbb026e07fc00180ad1d3e3a741188081016e0e340e680350276101420a849aa09f02b4779904f079a15348de92609e3f020478f5261815a02447795235815a3bcc8279031079a1534035803d23ad411601e811322964a527c7c54f0a4a15ba09bcf8f015a3bcc09b8fbb007a000c0ff8f191fa201a48e990452061476e2ae866d0b0941169308f8f815a3bcc81883cd209e000c2ae9234826f000c0568ef3026e0ee481883cd209e157429c8586826f04dc8184f7d807e476c8d24137815a3bcc09b8f5b0076000c0ff8f191fa201a47d64f4388963e3a09bc0031e8602b477981ff1e323f440348f7d026e4984379904501213e2e1718f8aa4c3000c0ff8f1924c1411601f803920323c4c05b90ee9e8707fc03f9031015a3bcc7a1904f079a3df600181ff1e323f447be87eb1fd93d0e00181ff1e323f44818807f1efa006429c81f905763fb436d82ed0e7e1d9c18c8653226d3c660408f189e5f153c332912083ff3fb482280ad1de63d0c0328f2f1fa249a47be82ed03fd49a60c59280a08b41149349018a4db1bf40495045a08a3c4c7a180ad1de60ff481f810f24da4a5c3799131208a3c4c7978fd107fa40fc9369290a5431bf40465045a08a02b4779903107963cbc7e8855b1e8601948de8816a53f00ec1eb8454a52343dc818528f8586076a940cf5b015a3bcc7978fd100763d0c032810d01161bcc3bd91a30ab640c2937c5452521416629782c901161cbc0f04f2f9e5e413c0568ef31e860434001856500ca49bc80c8fed20b23eec83e83b9012646dc8185059815a3bcc29b810d00ca00f482c82c325020b147ad86f320aa115c02e913124320ee48da9030a4df3cbc82780ad1de63d0c086806524de41547f680ad1de600fc94086f5218a439c93f8fbb20fa0ee48d29044a4df02b4779803f1e8601940868f2f209e49a404686f5218a49bc11192791f7549be001853524dd4a1e11181f8a4d302b49348ef28b9b173415c5059815a3bcc01e810d00ca022c37a90e724fe)))) (q (q (ReplayFast.packedGroup 6 0x420624a84991bcd346e68d8cc69bcf11a44d04d1b8ab632f47938ce51a3633a24fcc199032e43bc3be8cc7198222d61de8cd08efb1df41e083d71c691df670683cb1c2917162e2877d07c20f3471a477d8b8a331c1e48cd08e9f0f649a845c58b8a379c3be874f116a06640cb90ef25260c343e98e731f5638522e2cde70b8a1d3c45a80390332065c87789f91c1a148c2098d2d102e498437a49f99bce1d3c45a8113210122d60cc819721de33fc4fc88b51a2927e60cc819721de33fc2a48fab0f9a340c8989206916b00fc681933d116a3a923a7cde70efa1d3c08989f90b2e369a3a7ccf50a4a340c2a6806b235517163be8d091bce17146f3874f0efa369a822c2891b2527e62b58495091e12648e4904513f201a40328e411b9634b41198f18a44338342cb8d988b8b00e48f78197033243bc2e28fa3a67a38322e2c0390b8a38c42a6934e8b8b17147d151ef8232044c683508180724cf22cbc06b0b2d3a96086811319dd379e3be8cd09b7f125420b4dbb816a04249164d1b8b2a158c35484130b8632bc13780b5021201c4917477d8ae60cd40cb81991d4a1df46558cc10a7a43bc1328cb5252a27e48738cdd0f9e16542ba865f19c233a434685ac8efb1df46dd8d1b19fd36ee0cb819921de346c67a803d267215d268dd28b25251df62b98335032e0664332865f0cb237ac87782651a361df47014d1b9a3236ec822806b1c911df60cc819721de0e34840877d1a3636fc82289f900d2379a840c199032e43bc8408d1b0e9e36fa840c68d0a7a0e340cb81990b5a14548404ea59d4a199465e85731d4a19948f786590cbe1bd486292210a9a00fc291839b2197110c86551ef807e33ec089808f00d637ba752c523032e47bc2b88f4b0f9e1f4c86290e7061a3a946558cb1008a3c4c1cd91a5196a110c670805b251b0b5c0af51ef8a9a15d43e9830d198e3a9601f9293266d379e29d85c90efa3a946f391778b2a454a865ce491c9e1df4722496f832e06644b78973006938862a586590ae10a060cb81990501357e21385868b8b1e2437e92928ae74d1c24785730b8a104237bc3bd1cdd1716688803700be014c02e933b1b6233646ad85c50dee39ba3efc06701151bde94983cb1c79171637a90e7251e37f22b9d347091e4d5c37b8573268e1f7c2e2825b006e4d0437d81df16a31cc43818b511a2f02d408480c896a3104c65747df891e4d5c65546f78dee340c37b8573268e345c67787df079634223efc037021a01ac04786f5218a439c3ef8cf50a562d423efc197033243bc02d87de9a2f00dc45a8d171a1a104c68383c700d6023c8a086f509d2156c8738cf91e32088c5a8d33b225633d245ac1190826341a37bc573268e00dc08986f70b8a22d45a88d17082634d268bc06b0a3e0f342a6928c96a301ac089803716a2345c70c805f1b5a077c94e87349a2f044c1e090ca96a3147c1e6854d22ee205a45ac0371c7222d437a841303fe34b245ac51f032e125424784990332431487381df239243bc70683d907311d4618687508fc30f7c71c474fa52a1cd418692928def1bdc9a3852b248a1cd418687310e06044c12d803700111d363a68e3107ba38d23a6c3c70796395237bc197091e066437b874d26961d3a3edc5e3029a357a3a7c08704511d3612d833504d22bda37bc573268e065c24781990dee4d2c78c8d23016a1d3a37bc5730226096c9a3803704461d340898b510dee104c3cd81671b3a0f1c212474d9a4602d43a6803703fd1d3e089825b006e2d443a6c6f50e0203222e2c48f081d15ce2b99347006e17149a086fb04b214ac895872d0fb61d3466e80531c411d3613785910b66154c66380531c191bee37d805f00a632d237dccc100a236622e2c57304de4d1c01b86fb26761714295912b0e5a1cc43ed874f054609bc0898d150b2222d42d946fb8ae609bc9a38197033243bc37d81131a2a47bc2c88d030aa601ac2d991590f261f8237dc05b0332065c877826f006e1d3468b86fb23df33fc1e08d029a2f06640cb90ef1a2e023a3a6c199032e43bc3a64d178dea1bdc862874f0546096c3efccff19e214a494f8d088e9b01ac6818e4104b60a8c3a687c723de38322e2c037092a123c24c933b19ea044c1518751061a1f7a2b9d35326b617142b98cb5268e4d5499d848f033206545a886f70e9e4d646918103024a103a5b3c4b9262d2d460898037092a123c24c87df811601ac8e445c58a5615cc9a3935326aa164499d935d03bd16c624a841e8ae74d6c19a8269268e4d4c9aa933b091e125424c87df006e33d4655852b22561cb43bd85b10ae633e22d8c59119ea14ac01b912b21ce1f3c39681c5003e0084198935f1a1a158486c8cfb0b6233fc1c288b50f8a171428d85351a2e0b6c1628b62916b154c68145b199f633d40e2801f00420cc402e853719e20b6428d82c30b8a22d45a887c50aa216c468c863b16cd4d7e2a4856f07c234229aec7310fb21672091c199032a048a9adc48f26ae4d1a9acc27b02120a8a9aad33b091e36d49aa8cdd26af014c20853559a2a00dc0ef87310e6a1c0c1868d1502263454004c0c90012022a9a9c197091e06649a5535187c238529a3c19703324d1c877848f08214d3e035808f244348848ca5347866a09a499d819703324d1a99dd34f267634429a7c25704b636c269ecd3d04f6) (ReplayFast.packedGroup 6 0x1f142c78166916b01c40ae874d19991d468f98dc683b7065c0cc8ea521de0a820aec071032e123c0cc81db02ba1d4465a47c584463c620aec33503aa09940ed8cab04ae15cc2e280710e7214cc0cb81990f8a32c46df85950b5a44bc0ae838d00ba00d411488948f8b01c424a8417066a07541328cab04ae15cc2e280710e7214cc0cb81990b2a15742d6912f02ba0e343c391150746334401a88c1089233a43468ce08f0f08a42c341db80e21d3403891ef03b6340c035819703321e1c67a90ef054249a467f478780d600f48fb41db80e2123c20587870f8a0e3419a81d504ca01c48f785730b8a1ce429981970332076c01a81cf0a2a16b445a80391b96393c034868d246a14bc72241db866a0754132803900e247bc02e83a307522e2445a8d4f029a024c39781da916b00e4035858e8f8b01c42e287390ae60cd424a848f09321f1413291c900d600e48f7853324ee023c6da86f30b2a44c445a47c580e220da1cbc08f0dea1bcc862877b07320e5c04a852d21951e1e3c386f32262095c12680710ae6171439c85330f8a49dc41b8db50b2a22d62d6912f02ba43dc6c9415d871a15740cb848f066212640cc81cf22a600d41d1815d0b0520de0cb848f03321d423e2c257032e123c0cc87511b391e1e03891ef01251ce66868cd51cb238e48f78197091e066439c8dad0ea343bc205473980d60f1c01c858fa40248d22aac5ed0ba914462738383038513d625d92a688c3023c8a791be83eb01a439c91be82bb17b42ea866b0d2d049685f927880e317140928cd51a1a044c01c80711d0e38e42a98e6b07964502092c0710ae60cd40cb832b033214cc0ae8265039a43bc0928cab19ba33042308cc709ea0794111803519720a3c13b88b51b7623b40fa8cae89eb33742a98199032e43bc6608045066a0cac2c38585077236ec6688caf03ea0a3c8fc82e309ea46ac67244f58b0a194c2c383b9246e338494d8cbd09ea32c2230ccdd0332065c8778335065615842af828119720a3c02d82771962330424a848f09323344234845b088e2f5a092c12500e216c2092c199032e0cd40ae826521de1df409242a1807200fc67f41258332065c19a815d04ca43bc12685730a6601c41958331032a0494081826f051e158483e8223085a161486b81c30ca60dec1c1866b0612062c230811325261d44150446199fe340c6848d1919e201ac22386e282bb15cc03883fb02ba11840898cff1a2a00fc681806b0782154c8ac87950dfa4cda230c0710ae60fec0ae84270a660cd41958461051e0a4c2b085830a2204943be908f1469144624a832b09320e0c33581250efa11a451f446180e24d342d84431942a28e410dc299141107d60cc8195085e040a0aec07119ba32ac19a832b02ba32e41478555269a4754657415d80e215cc2998cab03ea16b42c785090332065c28a8513006a10c4660821b084e161c0cc81970ae614cc2d685150a2600d4288822300c233a4336905d02ba183a10dc04504364d341118caf196a02d408482570a62491489380c88863330466e8461198e154c3c3822308611e1e65e8ce10a5a01141c28331196a0b6c0e28257058a49145b2872d0e6a1f143c385d9073911866608ce10a5a337419a832b091e0cc424c8cb9051e09dc9a68caf00de20dc02d8cb108c20b745d78cbc906f32e465a924520e246fa0faccc119ba14cc19a832b03ea20dc1478533106e32e413b8ce90d1a32f40e68cc1091e1264670843116a2016c0f48cb108c22ebe22582c7175d2d460cb8199120200d2218c3311d8210c49a248378662158411185851d824d142fe843180b60b720faccb50a62491429880450e6a1e1c1cc88b5198d01c62b9859500e20fec21885330b5a357c0fa8837195632d466082571e26010c5a848378ae60fec3be88369d4b00f401c8cf4906f109c2b985950a6616b46af81cf0aba123c19884990b0648b434b866b0baa146c209842b1d4a20da916c5ad0bda25ec28d41f58aba088c0fa4d5f8aba1254195848f122e109c2c186b70d2e19a435844318ae60fec2e28d0d19aa386401c8113086236b429889f91abe48d24fcc3c11c7110c666a89f90862357e0358e3888630fec70c808f0dea43141cc84e9228238e20fac1cd06624d140fa802100b64c9416e40718b8a0cd41328071086234344fc81131c7200e403587dba36e023a218c55d00e215cc2ca833504ca27e424a832b086248b43ed86b1122e109c83e47db89321254234855d0332065c19a826521de15cc29f81cd0b2a123c198866d08b2175428d87db122e104c83e8ea5085e21023edc0210cda15742b9833504ca14fc35b87db210e357a916c55d0a7e109c2c14d1b82be064a48bc3350656170c209828c886315740388573066a099429f8199032e073421885850b06079401a8413085e3a9442644318aba15cc19a82650a7e27e40cc819721de0734195848f0932065433586690706116434b8d1b006a1f6c8438587086210cc0e147db832e07e40af858112da26043ed89169a3715740f28d5e80e317142b98595066a099429f89f90332065c87781cd1956330466a855d198e334468d80350a36016c0f28cb10b0a111c3298071197201dc8d58cd1198e1b8c67240718ca6334466391f91e3218ac6578ce500e21b8a68dc55d0a7e346c65c82230b0a42048d5c66b19d1)) (q (ReplayFast.packedGroup 6 0x66421580d8917747d493c489982521ce602680b0822b0cd40cc822700e2099c094804d01b1043e08781151a221ce4210833504ce049c44c410f917e34e466c8065021e1ce46d8803d1176023c3799131236a38f24b7c267113123b6298804b229644aa45fc739022a3444210833504ce047444cc48f0332036402c84088e7310840cb848f03321ce42108495083201e466c88991bb638f445f811923c122fe71e83c31cdd226621084951132020420c48998332108424781970e7343bc2044115817a22fc69c88ed1132336408a88bf1a72108405e857300d207f403f873891db376c0408070913322fc69c80bd11311f160cb81990f8922fe06d8421249522ee1ee8e6e916b12ec0d5489980f215ca3f0c3c70fc120de91f8db0906739046ef8f5b1ce5207e253834f0d111fb6833837e8f030dec0e147399bb6361471e8dfd1cba156c1e391508dff09dc5df404580e20114657807f0246125424c846b01de2942022c045198d1bee18282ed15fd163e855814e808b334406d8495083201c42c78cb90106125424c846b19560cd437d826f04f6337437f80711956018c39c878119aa088c65a825700891e062ca80831966018c01483c90a9a46d43c6879321ce1f4c94a87d7196a338429f9153197a17243328ce50fda15c239cc5650b2a170c0418cb300c600a41988499257a0b8c39c91b50f1a1e44873918d238232c43c08cd5252a32d429f929b22a618ec2ea47818b2a0cac19885332492454c31583088e730ee41e487808df701c42c78cb90106125424c846b195602d409180630df6081c10a873901ce1c243c783b7236a15341dc8781a342335239cccab066a1bfe1348cd904b62e5a022c3fb198201141de8d170dfe1c0c89887830f011bee24a849900e2020c23581230856284a2c7c0710ab632ac05a812300c63e0a092c62f08d1048e0918125021204346554125824601c40928cab19de020403f8d0319f233cc67d8d0903b70f2c3f541258246044c657812302263344089812300e2331c040807f092a12642358113024632cc65c855b022e33340388063066a0cac1988cbd060a0bb436d8741018a1e4c5b7915904d20ef41fd8cc0824701c403d807d00f2048c092819103b604246938d25244a347a0edccfb19f2489467841259a060424696412399e60424690407183b601c4091857307f602bc09241238ae601c40ed83fb024a0cd4091826503ca163a091c57300e2076c1fd8125024601442c7c227092a12640c7818308d625ba091c57300e2076c1fd8125032e0664091858f0e7204b440d881f106d163e2c7804500e2076c2b983fb024620cc44c8f1304ae1cc43818d170df5226624a848f0932369c1de91c89067065c24c8199025a20cc502804f0e72095c8678d412462369a091c58f0ae601c40ed83fb024a065c0cc81091132048c12b88bb117e20da091c335032e0cac0cc8d230246104c14781cf014a25ec01a48998b1e042437dc07103b615cc1fd8125113234cc695818f03221bea44cc3350656048c209828f044a060a37dc57303b60fec24c90cf077a353c22381830ae601c40ed83fb024a0cac1988225060a35dc51a8def1b960bb45b6458f8ae601c40ed83fb19fe33d4684858f077a340a2c7cd0919fe064467d882d19e1060e2c78183077e0f5471a458f9c1a38641e48e1483072d4471c412583b601c419a832b024a07340e78265112a163c12b81830246104c1474183839e33e4195818319de09d444e458f839a33d4062842b1029049619a807111320144132858f03b61bec0278037116a33c46a58d53252a0f5409248b58932123c027845b00a222d439c82571a120f5422380a7165122d61988af1029a0b6457446fb809e0144043848f09321bec67a8d41025a369c22d844715e203144fb4899832e066445480348b1f01c42c788ed1169163e44c8d0d066a073400f82651b5a095c2c74b51877a39aa45ac8991c32076c038848f093238e40c88e6b08b6355c1de8447084e2ca244cc1db00e215cc19a8495065614cc1f585870aba15841478123083d076e03881db039e23b48974837814a00d239cc89919fd076e45a8335106e09940ed87391a0628d408b8a08946b125424784991a06095c8e44a019a6a09d46eb49779b2609d469148ed832e06641c68053006922d624a8419116a20dc0ed8071091e23b420581970332014c01a811702422122476c197033233e467a912f00a600d44768d0d07d225dc1e18d0891db0f1491e8f8e916b123c1c6840a9133095c6cc41db83b638c23e2c1cd00a200d20edcdcf1a0e01c42b98335092a06640ca80770ab6076c08281091a62040c20b85bf04de16543e2826502ce080439d874121ce1e4c94a8f13248a43dc72c8e110a3a14bc1dc858300a64b142d685fb1cc51f162ad8077032e066487780511c2208043a0879321ee0ee41df80b1044e39620edc1db0e7301c424a85c5824210622c7c1970332225444c803483b7373c0388197033206540ed810304de163c0e68051109a00d22c7c55b00ee341c0388335032e0664132816704ae206c40f8201006a1cec02990e71e2638420edcdcf1a0e01c419a8197065606641468d3104ea208c410803500a209940b38257140105761628ae880e301c40ae8ccd1c6201ac0ed91ef1a0e171439c8495082e106445a91f31b9e) (q (ReplayFast.packedGroup 6 0x1dfc3e284610f1e33e46e58d690072153404786f30f9344c492c478f80e21bdc040877f0f8a118403f80630246153c3c7803919e6454467d478f80e2018c091808f0de61dec8cb827700e20204419446180e2018c0918d0d1bae3a1c01c84608eff1bdc20980710dee0204091877f0f1e38e46868dd7007247ca3c7c77f024648243bf807100c6048c3e4854d2282456401c878f1e42341a3e4c6f70efe1f24001807100fe02046e58d77234e39242b188311c9d1f2603880ed0246021c1fa8a408eff1f8472c83cd1c611bde03880630052048c00186f70a7e1dfc71c8d2d1a0602d43e488170de61dec383919f1b96020c073826f04f639042ca856522a6125424c8419106e11cc2158427147d226644c88312211226624a832b066212642ea868d0d611f261ef8e3107b20fec706477f80e2018c091877f0a9a0f348de80928f5b148c1cc477f80e2018c0918d0d1a6a00e43bf808f0de61dec3d68d810106375c2ad87c88f5b000c69a8d0d00e21dfc6dd8e870b2a048c0318039011e1bcc89886f70a7e00a4043816123ba0214747856522a61eb413788378b2a12542e18419084e18e42158a3e906316548b047ad8efe018c01c808f0de61c1c3d646f780e2018c0918ea50f8a023c37a90e70dee38e451a87b71b391bde37b81231d4a1f1499e8071010e08b4107812300c63a9400187c5011e1bcc89886f521ce009c6d68d0d1a6a3c4c91a8dbb23ba38642978e871d1e487474547c58efe38e41f08e348eff0f341e58e6a8def492c091842b13f515ce321847288ab373c13a8d3087cb109c20c4219866a0cac0408293043104a602b8128838f3ecc0b541298a7e098c0fb411b824e025c038411580320134038410f823601c2044c49500f21062001c089021e39740948cd91c7a0fac7418e6f022a38740018db10a620ee40e390c50f9e46143328dfc838f02240878e5d0252336471e83eb1d0639bc08a8e1d000636c4298804b0772065c1cd84550886356c027815f057637f433291c2825339bc71e806b022a38740018db1009602241dc8495093204a46c2846b01220224043811507e638f470e80031b6214c402583b9091e1bd437990c52262479c1cd911324b23a642218e9d0aa614d42e486691b4a3a5430686a9218d04a671e806b022a38740018db10a62012c04483b90316356c22a91492455000e001801900ae15ca001c1151c3a02241dc810f1cba04a474183eb19b238f401f806b038e000c94d822307ca0242001c10f1cba02240948e8307d6336471e806b0772356c001822324560f969388dda800702241dc81291d06043c72e8e6f1c7a0fac66c806b038e356c08a8e1d088e000c29c8dfd03fe488c74e41ff8cba1b8a001c6530cd21b8c00141c782523a0c044810f1cba39bc1f58cd90772045470e8e9923ce1e1487284451bfa198c23f4129839a045470e8089032e12542478499033204a466c8e6f038e3a6422c844503fe027c0c680352662261a0ffce6f038e3a6432f81151c3a38f42a68f4b1ab5071e044812919b239bc08a8e1d0a460ee46fe8665038e3bcc6ad41c7815e4a6a094ce3d0a9a01ac08a8e1d007e02241dc91d300d604540ff8e1c822b043c72e89e5021e397404483e719b200e471e806b07ca3a0c2a683b923ad026622b928c811304543e280891a7201e441840898f8a04540448d8500f620c2044c6f71c3a043c72e81c70112336401c89e48113071c37b8e1d022a00640878e5d066a022404c81291a2209a402188368113071c45f87c50dee38740878e5d01120ff466c8d1100821dfa0e3c1c7022a02740b080db1132021408a48bf913205846ed849506560cc424c846b1bfa0c141768a2c838f045445f8cd91c7a0e1c44c8ddb038e1bdc70e8063021e39741fe8d11016a06446fe8d5b05da46ea45fc6f71c3a043c72e88bf020e27961fe8d10917f036c44c8ddb0dee387408a8019021e397419a832b051a09d44f8812b04d248fc99d8ae691331f1408a807d106338f466c83cb1cdd1f1608a810f1cba1f1466c8899010234e471e88310256344440b86f32262018c8da4831822a226471e8387010636140408d390f8a336437b8e1d00c6043c72e819507fa344401c8107102e02d44f2883113ea1bd410586dd02c628a244cc7c519b21bdc70e810f1cba0ff4688803911311f160ca811500c6043c72e8495093201e403e807b025a34e46ed8e3d1b0a11ac2ad9259157e28fc3ca80e1228d1bde08a87c500fa336401f80811a72043437b8063011e1bd486288bf09d20e6245fc1150f8a38f40408d390dee01f49428cd88f8b1f1466c803f1133376c66c8e3d1eb639ba3e2cddb0dee045419a84950656126403c807b1a720a342358275179d1dfe0c88d5a8def1bdc71e41158ae6043c72e812b1c7a0454741810f1cba0ff470e83bf021e39741fe8e1d022a3a0c19a8495093206643bf8cd9009a03640c7826708d625cc3e2477f8a46153401f839900d61dfc0ffd13124f504560878e5d0ae607fc66c8115113107fe0ff810f1cba15cc1fe8e1d1c7a0f0459641ff821e39742b983fd1c3a00fc45f8d5b140a36c42988dfd24721cb439a9131061a07fc69c84131c7a3a54035927c940b043c72e83fd1c3a00fc50248bf821e39741fe8e1d007e0cd402a88bf04ce28161118ddb00d238f41e08fac917f) (ReplayFast.packedGroup 6 0x225a032c19703321eb2022c2c903c100de2fd86968007043c925803700ca01140018401006e01940478cc719a201fc65980811972156c0318003199a0f0c79287d10f7e33743ca8ce50e86158c94b826f106233a2047c03700ca33440228195011e1b3c137810f199a045465c8cc707860e5a08ac10f011e0ecc6df410f806e01940958044811f00dc032811d008902260448e351c620f3c7064089811238541e18e1081130ef41dd8e5480cb046c08a8003032e066403283b9011201c420080d90dee101c1268219039e00d4144810f044a023c40c4219822a0664044807101b2093400184070dee01941dc819504321b3c13784610542154a10cc08900e2045400186f700ca0ee4203819901b209342008335032e0cac146808f043225dc41088230069086603283b9000604540448071080e087a047c2190542023a044c09f00cb02240388123065601f419a8079051a144403280031402115404e89f488ab060c1fd8455078a0f6c71a4511813a27c2032c08900e2000c31380648113045400184950932100437b840701120a0403e807900f611ac231821f030615742d8421f8332036412682a10add02260018115080e100410f80890513000c0cc80d9049a1bdc0c182891b5a3864150c5310541022600184010111087e0018401043e189c6df421f80060454200819901b216a42c18f49032e087c01a85110cd64202288c4950656123c0ca8510843f1254195848f032a1444001819901b216a42c18653080e1bdc0cb84950656123c1988499032a19b4335845905b611a4183815f0312492c367826f043e250c3a68d771ae235a46c68d7d1ada0ef4793474d8e9a0bb417b8e068e9b372c6e98dc71b86378c6a283c31e55043e24a810f0766105a37bc19904c603622b7ce0d1b8e459c6954289833203641268197092a123c24c81950dee00d41448523054247240b3854d24ca1f34426808f0d9e48ec8228416851312540ca8e0d1b321534292856f109a1f3410c923b0d9e371c14484168def06540e7924b0d9e09bc23085250542154e70683971b8d118624a848f093247246c9839780ee20da150c04b0f0d087e6e781671cca37cc6bd8e311cc6155c8be42199c220444695408f82ce04446914087809614c48954065892a01e420f4037800600dc3be83fb0e9900de00180650542021c09580710246018c04786f30ef600dc0408dcb237e104c7204037892a021c24784990006118401b806507f638340958d030542048c0388063011e1bd48738f1323921be43b386f30ef614cc37b8e41237e372c2b08223250e08642c282bb05c6194c18c8dee825710040014065892a105c043800308c2087c1cb812b1b3a1e3c71881190aa6018c0324397810e38c408c821f0006372c034878f007e0e5c6f74553807a154a10fc087043e38c237bc0710dee189a10fc07100c6048c0438d03007247da043c003010e00e415087510246341c10f80928ea3000c043803d007e1d442038d988ea3000c2308037010e00fc0cc8263025603642038dc722ce047469542a187f61004150408780061f6c20080871b7d04ae1118128810f1f6c00184610a6612542ca812b0b5a1004203824d04c60354043841907661d4408c8dcf11761f123a8c06b11da1d421d9c199032a0a240408102810f01ac04383b325023662095c0370fb6000c44c84950256205a44cc1990b560362419c02922b91f6e03581230fb51bde24a83e48c4f009c0148533066a0cac2ca855d0a36161c2c186270b861bdc20982070519189e24a832b0662126431386b12506175237bc4950dee170a40bc11d08311e1e1cc90bf22551bde07f84188b2f165c8ce8734806f000c01b80190dee01c208fc401082d00de0018461006e158424a801900e2205c1448401083100de3c3801900e2015c02c8037000611846e38d931b9601ac1e0811f1066373c08c8553811e1bd48629278823f006403880591b8e372c1e080371bbe047c2a992991a491e1e00c807100b2118400181fd00d21df43c38833023e34f444c86f30ef646fc100855b1c81226601b80909067006403885950aba245c2e088168f0f006403880590efa07f402b800308c214cc043883307de15743c348378ab6456a419c1fd006e006408f88331a5a3c9469d483380d2043404786f30ef644c48df90f71c81047e19a832b051e01c40cc81951b7e047c0814817803e0084299848f0b2a146c2e188990e9f035c2d645978a6248e2230c00308c2165c203874f0b2e1184001840713f238623d6c1cd00ae00d22cbc59708c220dc70c803f000638e403592690232100472c477fa4da1e222cbc46100061dfc2cb8001006e00fc01d878f0a9a1eb408c84072442352c13193091c4637ac3dbd1c51f691eb63e280028b2f021c00181990b2e20cc40b8105080203643d6824d04c61e243db83b2902f20cc99e88168f5b1eb43e24833823222fc37a808f00c601ac032c0651066047469648bf8232431441b91291f4520de20380028b2f000c00c805900ae034c41b90c50f5a38343e28d990232165a41bc8330dea1e34047810d023248cc69684131c6120ce0cc819500d601a40328dcb1a5a0a2408147b78dd21eda40bc003080238c23f0d1431f551f1620084071c211e3e2038e0c8eff118400186f7880236fa230c0710246018c37b808100fe))))) (q (q (q (ReplayFast.packedGroup 6 0x1d3413386f705b2090c2fa8607032208a4119856110664362904c32706524adc2015205a09e0e0a900c5650b8547f635d8382a3ef132435986b10b6a34c28fac5bb264947ce30385a70d293c4e30c81611e2545862af91610c9147be2d792e4a3db166c13351e785b247868eb872310064b4a8ebc14323ab0d3c83c51d3887618a42f88d84a39f19b436551c5831e11ba8e1cd3918a146f62e08296a30f0d9425d918725c946ee1708533032208ca8dac5c11f4e159c6af512986ca44a2743c34f1d0d46ae15683048aa70d3c2538552a34f376c313468b90061a2a7c6cdb51f193a2e64f8b4703c60d3c74592b305b2175c0a18fb1213e41e2745c4a7069e0cbc3a690870b363a2a8d1c55f0d69468688d86cf04d120c6418846ea33f130c20b519d83e214d416d51978b5e106a8bec55f0c9145ce03c80b10036040a8b0c5030b0945760a18192a2b727e440451518ac6472c3244e73869e39ca8a7c04d04c91a9e30c86a6a29701fc88d5129847e0a3485380db0b5e44a445a514985260a342b2914780fa47e28a0c19105b144be119822b00fa45ca78ec07d1e3944a683192e49f670ddc7d9512788921a1a88fc4451fc1443e31b81850611441684390df865e0b6286bd18308d5085e97682171cc7020c2374d09855a398c3c5867f1a11434e8ab85e8a1970d0c3434e8f8c861ad269ccd3b1d1e16ac69c50ab891e4b64001509d82c211ba847c4a50339120e241819e9a130ab43c5836f0d023422838c60320bb056c1704d079a0e0b6282cc6b70c2d41162de91029f6716f42db8d689f5b1044691926e9f571a6c9928fa9848e16627d1c5b50b313e3e7d38d5f0ace0a3a7c3c1e905b13e0e0f482e09d1f3a3c64f4f678d1a0b827a1c15705b13a3e7478d3a8907120c3514f2b996200d2790ce9503853c662c0867490470c9c19788229e27461c5004ec994023d9c0d44ea58916104210fc18f043e070a74fc1d31ad93a3e6d6823f06863a3a72ec3591cb93a760c682289d334b9486f88b49d2b05dc0d94e8f968e34e4843859b094e3a2e05e85529d0f41a438e84a71d07189c84e86889aef17046bb4e73a0d21c7425389f90c4e1a2419791ec9cdf1a04121833a9cc707c430082da9a9712ec6a54e5d8ff2200c724c8bf1a55391603c80b09c8318c46d34e3d9a1a2e6a6ddcdbb17c538e60c882e09b6b03f46da4e2383c608aa70ec1050385386625386889c2b0a943b54e0786c206aa6fec0ff244d37be0cb82af20f5378e253834f1bb6067207dc57d0c0219c207ac0fb01e9377e0f7815705c1376e84f8fb09baf0e7c9954dd38992105a6e7c32f051d05d60ba81b29b970b845a8845e9b8f05840c94dc38b2a099a6dfc32f05a209926ddc0e115a936d607b80349b63160488f4dad853a2f8a6d3c4c90d61367619783351aad366619782da81eb03d401a4d9383160b726c2c2b10ba9360616d82dd00b607da6bdc9af1366146a6bbc37721a50876317821c9adb0abc01a4d69a0f6424c158851a8a230d3425385111a1934c63208d309abf0a3c6a982929ab70ddc33e86410c76355e849924d0675354e04091f89a9f0ac419d4d4b81c206aa6a2c50309fe19326a0c33b2126090c28d4d3d81061f8a2e7c5cf0a3534ee14f8b9a9a730a745a38be303c633e269ac4cd06f21ad2699c5bd0a3534c631d851a9a3312bc68c4d2d884e1032695c6ef06fd349e7d881430bae117a692c4272229348e213840e9a4316dc2cc4d1f8486166268cc39f081134560ad845e9a2307ac1194d0d894e4c42685c39f08bd342628d8d0304260c1a683c32f04d5340e31586350a3533fe0f1823299f7130c20e4cf9847e099a67ac04720b133ce33c8fa882570efc0954115808e0452678c343265d33be034809099bb0f2c90745318a62470a66cc54d24c90116297804484370a7410d4cb980d649ea65ac37325ed32c621e92fc995f02749824cab808e4a3a40ec04b103901be03791a28e8f072c3a342ab83960aaa11ec1c904791b660e486d88dc307243704a018976280248bc4bf122d1f1625f87c48c4f0d3c31345b1899216c22b7c4ab0add2f5e02592789063158c4184bcf80ee4a5a5d7c4a325952d961eb91e6809301247a142d580ea47720d9c4cb0365086629f8218821f0b540874b5180be48fa573c2271d3d28fe02f910e946b0d948328805097628040d4861902c211b2516c3770b7a08248534a2989761fe483288050356281613d92e494030d9435149f9869e129c38e9069033a4abc7d849f182b6182416e49e5840a45ea4bbc4c106e61ac248bc429083923b62529310917f12ec832880503520bc435141b386ea04040d948bb896e135244cc60308b920de8fe840a90470abc3a14819a5f6205e36a86168fef128426a47db9a16342424d47d1830a3e1a3e2c4ab0852139a179c8050d420bcc3b5458f816a01042c747bf89aa441435147ad86de3b223c7c48909221e1e30192be8ea305d41b883048e9b0cbc0f182668e870a3c14980b725551bde83782da8c5b0d0c81f4627894e067a2d8c5bb0c5a1aba2b7c429081d154e0cf85118e46200c3444461810245ca22ac4a109ad100e2d5869887671bc40d542898c5a481210fc379239d086602b826303f504e6201849a825700fc2a691d6823700f429287f6822b1124164814e821f04e42e6408f895e) (ReplayFast.packedGroup 6 0x48fe5d09227247d4d3e0578192a50309543b54d939b2634ea405c05502bd1a4e25986928ec30154026819285f30d7c18882a70976280427a916d1016036c11a876105f20a326c9cb47050a4d3c924817f181a06dc1a586c50d760da433d8ad5194232741b284bb244e30bc6c9916d0e36094c4768003250231f29a9c5c90c914d460479320a69f42cc92446938b4a17e43494e8f86e63a3a92bc4b30d321a5c2cf85a524ad4d162af830a850b0a1464f4283840a1eb4148832f05054bce2c08230a44f0dbc10292270e52203450092e50c3216bc979522786ca12ec45a81a901b605846e7d3510f59369e2eb906c8f03069c0b092f913ca1aa46e7428597360a146d381050f0139061b98e409b4f0a146d3922718a234343918803269e4d049a2534f85362f8a913d22718a22f8c1b48d0d0e360d3c6c94da79b4e4d3a9a8c32f13c9369e6288d0d0e46200c9a283730c621afc6d3534f9a1a1c6c142922715aa2f8c1b792ed1941470e1a791c2a6970acc4f24285836e34ea05cc28501714d1e127876aa68b4cec7d553418d7e185a99ec5af0c321a7a99dd08b19394bde29f92f6a6730844146533785660cea997c53903f14cae2f79100a61306441fb5305a0ca22d297ec36707054bde02881f8a5db41944028ec9065e3a62970c23f1d0e20243938e98a5bf18dc96cc17d08dd4b56648808f18fd4b2e1a784a70cee1c9c39490690d123ec42cd82c104d208d419252bf8a7209b295ec7231006422a95bc17d098646c283fc435095e41e483f8fb09aa715846a952af85923ec2955c347094a05340ce529f8eee4a2e1a9837e9d330d9474c51ed8e3e1c8c3ad880305961a240ea91ec9d070d3c253871b0ff23a0a614c08f1851425e25390971fa149762af8650a49b1c740ce523d80be49728e1c71d20d241e41638fb0a37714d430750b386d20e0a167d0b3059d3eae0bf8c0c8bff17fc28d468b894e0d3c34586269f0f09a4133805723a134e61c7838d08b117ae02b805505b1179e91e877489d717ac27585e69a6716dc69948239192208a0bfc17f23851a46934869a85e71aec30b417f820a34e4926817f168e0da41c18fab0d1a3e0c8dd82f30cf6166c00190930d223e1c19782af251638f27c3d24d02fe2d1c1b483831f561a347c1867b0b36000c849869105ba0cec0c5819102a2091494580351bfa081c04242f38b36000c1b482f31f0e4a9c8c08d4f22ee0a328ddc1eb23753eae0bf924d1a720414259929f03a60cbc7d5838d217a4a9e017802101b13eae34d86070bea232414782091f554a7e0bf84b30d36181c94b867b249a34e40828f43253e12cc691921921794a7e7c380d903320cea7a1c1e91e854a76174871aa53312ec1b281a8a52f1824258869a917f0d9445f529583224a3245ac36511694a3e2578410a51b07dc02882d8a517266c2619084899b133408085c1083d4a1e29c853505c1435e26190d69a7734ec62852858b5e036c148524f886a48be1cf90cea3d314ec2d651a78ace1932141c6a905053c0e0e881cf051d3a7626286b483ef0b6493681f69c7b37f414680bb25bd38567d4851a9b2730bc6508cfd85d22b525cfc68123d10a0e1418306919316e42df851a85e74a1c1794641886a12bc1cf84588c7714242d642e9900a47bc33c835d20ca201445a82f501b60ba43b542f386d246047c3829285d308d4149417fa386493469c817f055a2d1c4f282e9234e175c6c942e986d20ab4102830713ca0e0c46482e90d9619f4354863b0c820a3c6ce81eb1d3a49b2174c369055a081418389e50706199c33582dd031a08c20bfcd3902fe2e7c8d38c9f185e327471e85d70bb619dc1a685110e3631f412981b702b62b5416e835d1c2905fe9178123249a0da41c18d390d7e05fc2d78b9f193e32846178e3d0cee0d341af80c50a221c6c12988050ed60bcc35082a505d23c0c67e924e82ff05fc0628b9f9a722e6a0bfd24d06d20e0c35f8d39173e175c5cd8c9f194226cc61789af0cee38f41a6835f0a221c6c1299065100a1dac1528c8f05ba0b6c02d82f515aa04040d9932902fd0bd61af84bb14020bd40d4522fa49a0da469c8105017a48bc5a38f87173e175c94391810b820a4a917c1051a7249341b49285250e460406c93290b5e48bc0db8ad4a45f327c6508e3d245e4b926a7c67f1a9d4a1e02a805705c14a1605e8d390bae2e7e8d38b9e9f0f0cbc12280d900aa3e1a8d3cddb193d2e7e8d38b9ea1db0a4c146856523f1092e25790ec817302e41255281811e323a93ec71d262149ee2e4858d0c1949e621e849aa21f0dc48874ec989760d9483288051d9149de1b992e0a4db0b642a182dca4d30b6c29f8d80a4cb08ac119807d21b1498607084f4a49b34e4924d22717c548fe0db8a7aa47b20145004f8382ae3e0a91dc059230148e63678019230148de83b8fb0a46712bc20452318c8649ca917c6ed101948b61568cb4a44f0a6c5cd4ddb9bb63432345c7230d152b6e1b0836315b54886244845aa43b125c246845aa34715748d1520f8e8a0dfa8fac5b523e90a5e05d85bf006a085414b520980f201f41464e8b82f24b5269ccd391d163142169c32f05a6099a745ce8b168e078c904823f0b56099a904ce8b168e078c9048383241e0ab495982d9256e17d43038243031646ac1068d7aa41f3a2c5a385ab03c6)) (q (ReplayFast.packedGroup 6 0xabc7db53178a7e1ea2098c2af02614c5630582da8037006c00c8102a5db073c11452e1a03a40e41e68ee68e4b1c940d452d589724c540d452af85da114a948c0511c8949ae0ab81511b69499619782dea25707c429a86f6a20305440ab8dfca14305dc235507f80fe02048d54a61853e298283cc49f219535b68498d6d0675290e5218a4b08f628f27d5c07f00f2064a623c62d0686422261fc4b906ae0eca61dcc3b188e11d461f4f878fda06aa7c2c36116cd07d608981f4987711ec23b8c3a9e5712e41ab93169e271dcc26c4f0f8a2e14343264e99900a419411f836f1d3117fe012801902bd17be2f785fe9d07035470cc42b21e516c62d8925696e30d3c38e90690c4e386405e8b70859f177c1674e3d886a28d270ac10f037a294a6ddc20501e60a326d6c2a714f505e60bc8211061530461b68382980f150c3074235980e08d46084c078bba301a2cbc03f0b2d1cbe048872f225520ce3ab88330a35364e1028f850f59352e04190d885ff15e4339413d85fe04f269dc02b004a040a2e7d0850b9e126a419c833005e040a67ec2b90675324e2d385f90d2932461158229015e160a09ec13d188532060f480a50451310e2e882b8986705c49a54c318c0649d217cc34705f130a61b18d4a98470dbc9764c078bb6301a5f2c2a7059d2ef602d8264973b2c7430a4b3786861a2258ec629087611a2547c43d02820ccc24d4a7b846e0d143a449e589fe14fc93249b5844a19ca142c36f040a0d9425d89e51e260c1a0b6d0a90b2a2e72087c16d020a070c142810f1aee26d2516c1e5163917b62f6869693774abc83c49b59b5a05b462842cf868e0b3c955475b819e09aa3abc02d004e040a1adc5a10b4e34c20b6c10f02da0bcc142810f02da2d1c0bf8c0d0d0a0db453690a306b61d5c651831118651d5e8518a2d047e19f40bf875b10021bb431380bd0246424413290930676168c0f287571376146a3adc3471c32422c2cd89b7136a348428d8c910c723e9a1adcc9f047e19f43ad85dd211620043768627017a048c1ad475b975e08fc0bf8c3118fe0a9c6488a7b1f4e10d40a186390c1e43e2342c5c112ad05b6087836d23fa043c1428b3702d90d6e1a490a104d21d6c2cd87ff0d0905b60b68c9e846b177c640416d9f560d3c33b81b714da0d6c5f28a8f177a177484582a706ba0c443fc87ff10021dac3ad86ed046a05b21adcbaf069e19dc1b6867d1886189c05e81231926177484587f90ffe1d6c611835b054e0c443b582352141308e6148c229927048c5d792d498871c8c401933a96e3166c1364b37966e3eaa5a4c4c90a3634c42dd86b4966f043c0db8c9f14da2ebc5f18dbb15aa327463e836121161fe483281ab034a323c25a8161164b190c8d84b1d81ae0992536c36d0d7e0e0a2e9ce870eed043e0878ca0859b174c21e82b882db189c94882cc821f0a140b6823f02fe043c56c8a6c96230c3c9454ad98b563e1c7cb4a6d821e05b4142810516922b640e18a6d15b70da49704ad9821e2d240b681b702fe2c445d78b37068e2c940ba8b1d061e4a2c59e87770e3a41a483f41d58c3a179a087c1d5021e387256bc2b5060d2aa6102836f22512a86244841c92af08141b790a6927f34ac352416f82de045c08c8eb88adb43a42b6416f9e1e044c775410f82da0a140b7817f02ea04042d5823f06ea0a340ca867b067633e41108f970b9a043c09e819282df0a140b681d502fe05d449f816f050a05b411f826503ca079c0e6909106ea06544ab90d1051a45dc4ddc75d1c79255e080816c927f247c4ab89bb127e0d1c1ac8e87061e49aa0b7c9af136605b4142823f01ae033c0b7475d8cfe0adc19d416f86ea06cc080828d040e05ba3abc51700660ae20eac16d050a06dc55090b306d205fc56d86cb03aa3032241d065100a3a620eac3470cf608fc85185ab1f2e424467c85d7017a035c06781d5090644a410382090eae26dc17c893e8eaf0734032803506760adc4648e1489070d1c5548ad706be0a9c188861d059a1d5c3ae88050dda120a550c3691a7605fc56c8c1125c22a8256cc369216634ec56d8b7121460d1c1b48cfd137226ec56c82e90e36324c9558c81095e310c8b788c90cfe18a42f78d93112d33f61a3836919fa3a0a6c9c3312201310e21a84af01fe03e486a906d219e199c1d48f2a96e32aa49708c3295b7489c56a469f8b5e1a7a0b6c16d19412ace19e8b7082db2f8c559816d1b260a146218adb25cf1b4c2014adb95b6352c393871d02fe4b9c9558c0ca5cf038433d84b309ea327463e86190c3a30bc647889706ce0cc49734c439b262b52559cfab050a05b46c98be315b64d5c14e8ab31a961c9c38e92ab26aa310a9abc6c5080505b66508fab1b260a140b68be2a597042445a416d868e2b6c64f92cb0e3641940b652cb8c4e41e405e92cb02db352c56a416982da002c0b453558bf63e5a6d3d0791f62050c6d352498e3a4aaa5d7d2ab213e2eba695c34f1a5548fe0f280a5046534ae404880f238634aa8f6c1cd039e08aa6c9c1b71b5a314201bc4b1006d34ee3628382859f05341674ba183ca035c1364b9d89fe170a53dc347094e47b483c4285850a492453d82f31a7529ee53d8d3a96e30d6457ac31506fd29ee6c98ba102fe2d841a38af524920a141b4923f16e206dc8598a7b0d8a2e7417cc61d05f1) (q (ReplayFast.packedGroup 6 0x3b947658eb919d233b477784210772194c11492ed07f649bc77a844307f2096c0028ec303163af487c906d058e124421b85cf00160b8c8858650822b01bc68b87030e79002e88e9116800b01dc36d82ed0e761cfc380918d0ece43940b4816b063611f40028d17094230fa004c3fd0772089483e8ec71eba002c02e921907f6110c08a803d24fe1cc439a8703061a00241e5806b23663c42004c03d1e1a044c12b8008822b0b142978eb91dea01160ef82570e621ccc3ec87e70bd213dc2ce400b95ce07f40058ebd1d72010402284530e66045490a400b807a002c93f41fd9dde40b47ac8f1100d63c2208ac3530e661f9c387872d0a5e07f430c800b19d63af475c837d0892045412b85e9001e04cc15484f71d860bec8b8875f04de1b643a4400b8e6a0c34399870f19ba3d5478681150226002c67a4f5da0963bdc1e590369e9f0ee4799c2030abe161a784c11319e907d67e58f0d03ea40d2768ced11e1240b41e3903a9e130f2c1ee90249da33bbc77583c31dc93b1e7638fb907963e923c1c783204a3ffc1e7902c95cf0b0c1628f5c903b40dc7e592af1ee51e6e7ff83d720591e2601e84528f0b1e1477783c120291e161de83cb1db51e0e3c19015077640ea3c1c3c322ad1ba6101855f0f060ee42c387830dd219ac7f587851da20f2c7f34785844e08947f38f931f7e0f0c03b855b1fd20fec1fe8fef1e12077c396877b00de46fc79984131fe11e0e33587831da21e140c78f688f0b19ac37487831da23f9c1018feb0cd23fcc1f487850abe194c2c382251f7e156c8f147838cd61e0c7b480670f123c2401c879b022602323cdc66b0f063da47f38067236d1e2633587831ed23f9c03391b90cd61ba41fe81191fd11e162218449243201747a747838cd63f9c335806b0f0a1e0c7df47858dd219a43358ff31f5e16041118f930a5e00f491a8f0907fa101c7f48fef0232096452080d517151e0e335927100d61e0a374c6690cd63fcc7f586531fc2447c9dc86e91da242e45b24783831648ac7a746e9a77219a43358ff31fc214b47f5911f27763fa43748f09072a1e0c3cd811708491ba633593b90cd23f847f5804d0f0a3fbc7f9881d1f26012c8d287890dd214b40f08ff3103a4ebc7c9481d844e04a23c2c66b277219a47f98fe10a5a3fac88f8653072a1e0c3c287d90fce2b9c2ce84f70bd20aec40e8f93044e4cba40ec66b0cd23fac88f8fe127722074573c24d04b22b9c7c953bb8406157c1f58587277219ac3348feb223e3f841138f93103a096412b8fef08023c228abd00d077a4092861c5e909e24832766d15703c138e67f28fdb07ae3b32101c57f0afa2cb433586690a7214dc10190c31c72405476d83cb1ffd430e9dd86690a72080c170866b21864ef477783c120594ef633485391c72080a861c3d7088a430a9ddc2030afe14e48388b38a23f447c7f942038afe080c58953b98cd64ee2101c57d0afe2cb4101866b0a6e4eec16293b99fd64ee47f053bb8a6e14e47cdcf9b1f71080e2bf8203164e4eec1878b1f0c6e2cfa9ddc66b0cd23fca9dcc3bd1fcd4ede25484589f8f3f2c1de8fc6a76b12f495853b3895211649d8c49109cd1ce60118738a75f0b240c88f4ea187064477b50bf895e116282ac16720820b147f442038cd61f14101439381aa09b2101c66b0cd215f429c85370afe430c1bd851d0ca62cb45a39055202a42fc59c83931f72412c7f585e3040542fe5968b4720aa40542218fb920963fac1cec04b24fe42fc1ce505588ea2ce482a8b3e8407080c93f50c38afe19a4299866b0d2a2d32269d0c309a5415625790549f373e941de8f9aa75b1b1c34b53ab895241b2268c4a709a243047d853a9868622ec3df87bb0f8641a437790cb0cae0dfa9d3c2ad24e9208e1588822a74b17f434d45b18d6e16c29d1c6c5006d374e2dd8dd2a743167c2cc539f867a2bd28edc347033904ae035812a99bb00f466e51758cce45d2690c2471a41011602380449f5316e47d44f03866a476c00147439e061d0a989c4bb262545b61af916c976f0d7c5db520f8682483a3aec1970eb928a61aa8a28a57712dc95d84d4a73b0d641aa835317814e6e53292e11dae0f44776539985b64e5e94482d8a72b0d3434353938696067a9c8c71d26c94e3e25b84b914e94e360f782d8a71711d44c3520fa41e067a098c151026104ee09d8192a71320147dd53678a6e4d9a9c3c4b709722b4a7c2c0e11f094e1625b84b913dd44d61ab91349c0f03847035383a5da162275bc10d0212044475b5381898611aa757c119022e3aba9bfc491083d008e011801901b11c9639284d6a6fb12e438d871d20ca1eec0d5811109ad4dee1248598a6f32cac23a8b34a6bf299476b935f1dd94dde1a5819ca5774aec3dc5375896e4b429b9cc4108ea31229b8c32705b54d8e0e69362a6df0d64679536d8926105a9b5c365160d3ede21c8fb6a6d31bc445a536780b248629b2c341033d2996532900f0782409a9b1c1d104cd4d865328ed726bf0efc76f4a65879a0f647fb4a6194ca29844ef535da4de102a9adc59b000504c621e8130a6b309640b351ab82fa46aa767c5350a720b6a626c61d18993ad65688477158d326e75a81171d9d31ee64d847718f54d5e992869a8f7f12dc3df534b864e0b7a976c1cd25d94cee25c86f1034d034e06980349f6f) (ReplayFast.packedGroup 6 0x35ac1788c2a8deb025417787410f2609c43828d8685ef0cdc196828f06660c146e28d6f1c020bdc38246d99c5e0f04676454f839a0ccc1968305055208c429c84f10d0219fc277851b06660cb418286d9197e37146fc8df10a9e37b236cc493092e11cc36c8d6b1bca0bc449d46d98a3e124c24b84730dea1b646c746f585da24ea2a7c03f1eb5147e28f8cd31c6e0f0470b451f8a3e33141e58e0e8a3f0ef41eb8cca89e31a0433f84930cfa157c32893310a350aa611082a90a9e063c37a8333065a0c1419b867f092619f424b84f108d6189432586510ca6158c147872d0a3e37346bc8e4305da1bfa28fc3c9078a3754275851f0e191cb66fc83c91be116766e28e010b3a46fa386c0770db646fc6c346f5831e153c1548221044e124c24b847309e20ccc19683050772189437a8e3724de37c46e68d790cb20bb48838c2d1aa2115c338470584ee2eea381ce0b0cb63ab232cc6590cca3822380cba317ce0a6462946f587920f146ea8df91cf613ac03b865b012a147e28f87d48c4b18941df83c91c2d189671b83d51c1d153e0c78227044237646fd8d831c76156c0c891071ab10aa611382210a9e0aa43bd8dfb1bb218940c78d828c4b1b6c71d454f855244c43bd8221065a0ccc0c783050c4a153c37a920d24b237c237ac67f092619f424b8d6f0db2363c6bc846b00ee19448df85631b0d1b667938d788c4b08840c782a9226235ac27892591b9916766f880771b8915166e880771c650c6632d86591bf10aa63e68221044e0aa46fd8dd91c763c9c11382210f9a0aa46ec8e3b072e089c74882211bb21a0433e826f04ee0c6474444ef8d0219fc0e6838d0a8a146a23ec5750cca196c73d42a9866e0cb423e84ef09e20aa4137828d0b3a37346e4852319b2104c6e8459d872e465470742a9855237c46e28ded0a4633646fa841322ce34a2278c54d0a9e3732154c6810cfa0aa418cc5630b850aa618c82a91c563cbc73d42a98cb60bbc15485232322383a18ccdcd1b92379432d831889df1a0433f81cd071a151428d856309de37146f2865b0ae913be2778f6309e113de71f83fb1c6513c670486590ae913be71b80771bf21ff473d447d88fa37c472190ff0cca38da23ec47d1c023d8c73a447da1fe3c9423e44eb9ce20fec72b447d9b8a19946ea43f99c76386c1e08cd6873b148c2908e2486fb01f4028822101610c6629183bf23090bee2ae856504590bae222852d0bd10b962ab86248553153c2b8427180ea0eda12ec359093e4ea2100c477093a22ea0fec67d1f6507ee25c849f076507d6799858a836312b496e41698eee1de408ac71d20d21dcc083ceff1f610326189928a80df09643974045a3c613c423f85e90fca1e9a002c66b1e9e0014022806f044a3f1c7e7406f8cd60014034c7850f363b92022c6530cd619a43748f4f000a011480d8fff0f0a089c7cd82c5031e002c1768f6e808b19ac33486e91e9e0014022806907ae0ef47729037044e14b4222839d1f3501a680a904b207601a43c2902c80d3089c7dc804b24fe1cb43bd902d0ab601dc03791bf04e101162108782800b3d3c3358005008a03240348fce819303241e18ed1044a3f2a064cfcd00d308947684045800a3d3c1dc86e9040619a43358ed100a6089c90c806920aa41042218653008a063c7bc40698cd600147688f4f044e1ba43348069209640b47dc82c50a5e0324396877b0db6063c7bd40c983ba491412c8f11080e411a034c0050cd63b441018f4f044e1ba4334865307860ee47d29037058a14bc034872d0ef63b44029921908861ccc3f385e909e248340c78f7280d3077492282591e1a101c819404585da0c643b180450ef613ba022c7650ec61f943bd90c2801301740298192800b0ff47a786e9040619a43358653001201a411383fb000a3c5c7868f011e2a3c14162852f04b20774396877b0db6063c77e400584060ee403480532432110c1fd8f4f044e194c33586690dd200240028fd91f123f4c162852f0089003e02182571a2e045438284e90e6a4912002c203077201a4029921908860fec7a7822708421ba43358653000a010c064400584060ee403480532432110c1fd8f4f0ca619ac33486e900121084083800f209640dc82b825d000a063c7bf400f8886194c162927f0e661d9c3f3870f0e621c0c396877b001e063c40e400f863a01dc5e7829d001d041e10183b900a6486422183fb1e9e089c21086e90cd6194c064cfa51f723ef412d8005031e3d92034c6530cd619a410186e91e9e00241fe816903fa01a4154803901921d0418691b2819305a433583fd0552194c33482030dd23d3c00481f5007207f40348f5d07724864937805d1d8e0324162852f24fe114c399873505da1f9c186808b020a041c0fd826f04022f3c27881b1205907ee17283cb103a07ec79d42e59ef63d040fdc1ad003507d60b4866b07fa0aa401c86530cd2080c3748f4f001207f40348f5d08860ea4089808b0dea1be4380870d21ce1f943b3927f1d8e46fc00782bb03f6093468b81f5079609c67a08413209107d60fa84131e75003e007820109d213c42f4400f86320bac1728271001d03267ac83cb1ea9003e275831d0cee0d0c14c80c9001e129c3b5814f0e360672154cf1107963c320fecfcf07963f2a0b4c66b0cd23d7432982030dd23d3c00483fd0abe)))) (q (q (ReplayFast.packedGroup 6 0x2cc459485e316191cbe6fd861909260cb419984971b0611cc184870585e22c6a37ec30722591bee0c68d7e8caf124c30c859d892e11a401c8b3e87d739b403dc3eb0a7200e424984970b3a186423486fb09e201ec73b8df90cae2d0203dc3eb0b3a01ec37d8493092e1864234803922261e3486286fd0e0a2d946f647058072167424983eb092e186423486fb0a7213c470286fd8cba2d0237dc5390d0219fc0e685770a36124c24b86191bcd16761f5853900721a0433f81cd0b3a15dc32dc8a90a35167602d859d0cfe124c33e84971c56157c40383911b91167629c80392446125c246853909e2116401c8e7b1d52153e2228b3889e300e433f867b2536487430643eb8072016c596407b89e204b401c84f107d64a4403d44f1884e14e402d8039066e0cb48f2907d19be32ec18bc28f025309dc580407b892600e429c91e5083d016e03d83b900b649bc28f410d8072123420581290811016e18b810d0072016c0ad932e88fb11f46658e3307ba38da18bc10d077200e418b858a88fb11f466783c319a511f61e383cb1cad0c5e03d8039062e48f428f4317891a125c44c410d821a01ec17bccd71c760f2c17b410d80f600ee01d83cd021900ee01d8cca843313c466583bf198901ee01c805100f64cbc91e82190c4a38ea10cc03900f648f4028932f0432189470d4219877e0e6203dc21900f2124c01486810cfe073418b807b1c7614e42ad851a80f7086403d8d7900fa373401c832d06661cb41768305163d0c5e10c809705760cb403c807b00fa00e419b833308fa0f2439683051baa35fc36d82ed0e7e27cc3b3828d062e0a7457f447d843201e4249807b00fa00e423e854f0ab7157420f454f865a0cdc1468d371bb209d46c18dd9065a0ccc37d8dfa88fb086401486810cfe0734277851b0a72386c1ccc3bd1cd9086601c8051077202c409683b900720144058848d092e076c5a8923d24de03543c3840f0b16166c10c82a91c660f2472d42a987b60f0c71d42199c6e39b41e284ea83b7076c10c8e370776395a10cc3cf077a38ca0edce0f1c260f0c70b409185de2c8201cc0910072076c11182a9199638ec086c3e11c6d024601c81db044602446f88e3b021a08642a1847d1c8d0866086839903b6088c01c8e3b043238cc048854f0fc2390a2a7c6810cfe454c426842f12f5043601c81db0122088c71d8df107320aa433f867b0ab6043467f865b0aea1f3c3e990c5061a16742a784431af218540c58e470896354232dc67f0cf6194c3308c071c8d043601c80910226341402b810d1a5e04148c0455b807202440ed8399044638ec2918df1007e150c7238661215e15d22a7c0670a9d0e661cc80391c1d0e6610c80910072076c11184ef0ace37c471d8e331c9a196c2ba87d3061a4a4c1fe8d048433024401c81db044637c471d81190732383c27785671c9a196c10c439983b600e41118e3b01220464291803f0efe0e6223ec6610433450c2ba409180720aa4665403983b6088c154803919ae32fc2a6809119a619942ba87cd226244ca048c1db04460aa401c8cd700770f24669403983b6088c01d855b03b6088c01d806b043211f43ca86fd012200e4687809302320ff472d447d843213bc2a39206843301ac01d81db0446386c01f91de8077076c1e6803b09de159c10c872f08f908660ed803b09de159c1e6854d00d6382418c8f5e807704ac3828e25079a153403591590f2a1e4c37e87d301224a4c90f803b1a02387c6a682d704311cc633f867d0ace0c0c3284705879a1534035812b0f6e37b2024c3bf00911bfe712865f1c2d167629183d923e1156e1e58e6c83b70aa40ed8230872319fc33e864905c646420edc3910b3a124c1968333092e076c2bc855f0af61574183855b08d20cb437f838318ce307c33e83131882313475646ff8cf61bd633e86cb03821b322adc333065a0c1c24984970ab6393423486fe8ab70f2c1e38e810cf619f436583b789ca395a0edc1cd0a720e442ce81db05521a0433f84ef0a360edc707803f0a3e19fc33e86f50ab619ac72946f59b9a39348af8741061a33ba1dbc493092e0edc1e086f50e0a1cc42c0846912e51cc6793867d0e621cd44ec865d1ba91cd624984970c3a11a44d2473186660cb41838493092e11a449d47059bca1c147928ea28deb0edc1e0848d092e1bd433586690b0211644b68e81088a3aaa37ac67f0cfa156e323817d0c910ede33f867d1b92156c1db8e2b0dea1924171851f222e368c90346f58cd638ba1dbcdc922be1d043c991131c2d0e4637a859d0552335c66583b709de0e4466243b79976156c03b855f19ce02543a08793076d0e461c88ccb19761cc4673851f0ab601dc33f867d0e6a3e2c32447358cd633b2398cccb19760bbc8c883910a3d1cbe1e6806b1d891c3633286611ced026602f80988b3b37c43868ded09de0aa465f86f51bf6157c2ae8e090b3a1d043c991131bf11c361548231055232fc6f883c11b8a1cbc2ae870c8e5f3714382870d9e4a3802382c6810cfa170c13783968deb0aa499f454f87b246a2278c3cd07b2383a17bce6d079a334a0edc333065a0c141548493092e0734118853909e2153c2a3855d08e60bdc6738e091bca363c72681db1cf50bde75f832d06660c1417b86f50dff0cdc196828f1b9a390c17787048deb0cdc196828f0dea) (ReplayFast.packedGroup 6 0x196c8ea44cd855a4b3210fc75f0842087c32c87bb0e3a189c05e9069103e166c1c684cc8cb313bc25384d909ae11ec25a84b70f4a264c4c3812513311336947898e88971eec26c44478392072c3a4421f88561084277875f08ea13643dd9069103e166c38e8627017a0d3c81f87b9088e2ebc1c684110912087c2258e87099a343442644cd91a606dc433931314da2372225c9270a261434014802f036e040c4fc841f064e170c266844b10aa1afc14a8840899b241c35f829511ed112e1c689c5110a1afc0708f36843f13bc210875f08ea13643dd9069103e3ec438e862723aa111c5d786830386112c10f882911c60a74488421f8d06070c10f844b871a06cc266818f0da201a210fc59b071a02f420884890bae050c16e86830a1a00a41c68327055a436480a81c3071a1b543688fc51fbe112c20986a9043e404c3e58ed688970e3420f86b5035a00147b69193201d111e5d784210896111c3dd84d908561cf2277c97b09de19643bf8989175e1b8c39e477f8cb21e143bf87a70f92111c4c747c989c2138c81d47a78f0a1dfc3d38447076e1edc25f90848f6f39542728e7c876f0edc74047a7931e196632c84ef0ebd1e961c6838f219e47843cd4125871e0492371c38d0dc513be3c2877f12f6129c3d284d909ae111c25a84b90f4e109c27747a7871e21e485089868f4b25ec1c687bb0e3a41a4313881f017a166c6964793871e1e4a3c2c97b084e1e123cdc4af1a711e461c68581015e0fca3c2c7850efe15144bd838d071e40343c883ed0cd61e56866899a8f231dfc1c68785094e1e4438b84d68f230e3c25a84b9096e1e443c9c87d024a224a3c8c419035a4cc44d047858efe15141a784a7071a1e143c687910c4e1c7439187bb1006135c40f84b50972166c9198795207e21e43c989868f2b22244d28793883206b49984791938a02f43bf878d12f60e3434185050a2e445430690090bb6263a268c5db09a11e36213897a8a8b1e3427284e10a891e361c6900d1c26384437d478592f60e343c286e3885e1b8a3c2c9b7094e1a0c2828517071a211439e817f175e1ec430789891002117c37691d68eff17a44bd465f86b20dfa2f4c421071a197c1f780ab0bd212ac39e8baf0ecf13bc4c4475f8a26143428285171af51cf6422817f123d1bee26f84e32109197e210838d0df6197c38bc7bb0dff1c748348627103e02f42cd840c8df710841c683ef096a26840c793308cbf197c4d0468b88ee269232fc421071a0fb41f7850d0a0a0e3c32f85e9091211a434586f3815e1612345c62f13a5197e210838d0d16263c32f871d20d2349c8ea46e381560fba345c68b069e1c7483481068d17108432fc809071e433499e919e8cb7427c40f444b8e3a41a48ea844b1f6119661c6838f095219648f0845a8cb30e341c793b68bd30e34993840b0b3b166c2a7c0bd0aa5111e22284471bc515161c68e2d1c5e137484244ef871a0e3c25784592466102c2eb859b017a1a2a1cec38d07ba0f2c7fa406f8a5601ba175c52f00963b34175439b886a488495840758c124e9a02dc04b0735012625693ac8073125c249803900b60124277839d0a9e16746fa80751cb615142b38469167d15166e88e330a8a3c9c38b8e670ac6398203ac54f00ea01222cec39d0a9e395c02484ef1bea19743328e670abe396a2bac63308d115c670586651d25153e01c804916a20cdc1fe83fb04d113c692c8d6e86330c6432c8e7a89d30d3c844881e873b10849b6804909de158c249859c872b171c8ee91650bd101d603a84ee812311ac3254049872a012471d804900720cb41998df11c6e0e74274855f0ac215dc7268dcd060e197404844e98a7200e4340867f039a196a1cec53900b600e4340867f039a0e74450851a873b37c419683330abe158472686fd1b990e560248e0f0092016c01c848d092e37c471b86650aea1f3c86287a51aa24a6c72384590a9d043632f86651c0901ee0c88d5080eb15749b64049821a016c02484e90a9a0e54278865300ea44843e691310a9a44ca03ac3950a8619fc01c929b09d2153402d86810926125c0e68d4d1bda01ec2358d7500ea49643f588a30f22372428d918d0ace47041788e2a80f70e542a1804900724a6c0e6805b00f635340c783f3198a01ac91586f322621d7c8898e2a872b13a42a6804900f6016c1ce83950dfe38942b887cd226249646ba86e3089235340c6920719891b8e7128497091a116402d803906662ca41f9818d1a9a1b8c6f6439589d20124095854d00b60e5422284471c0a338c6b08665031a44846c587c90f990e56274839d0092125c24684590a9a01ec02d803916520fcc37d818d072a381484c8d60872b1f5c3e790c507291bee24984970e7913a6024807b00b600e4249848d092e386c27484591d1a111459483f30df6063439ec46b16691bee6fd8e8d06663564371c2dd058e2c3a274c07b1c36012402d8039253613c490e8d59088e2ca427483f289e3150c27844e98ca6386c6ac8447031e360c8f184e91de507fe85a81fe8caf06446ac43eb888a42dc371404980b600e432b873d07d6385c6fc86611cf615347da87cf0f9a43143bd913100921d9c6aa8cd30df637547d791c71afd1bee92186fa8ecf153465c475fa2621a0433f88a10a36159c87b8dc88e7b195c73d8e770a8613c43338e808e6b)) (q (ReplayFast.packedGroup 6 0x4944d0402f884200ba269c4d3255500be2648029005e44e420b4745909a108c4bd473fa2220dfa39ec85d263e235a2b9c4c5071e05f42b947258016223a38bc38f0bc9114695587a308a11bfe0d491eb25551bee156865a8dc741dc9a1465b8bfa0b722f2c4c72141162622f860f0ab30e341c784b108b515163a2819c8a5f0d643df452b82c213be30c846e89c312d425b84b90f25137e368866e8737003c4c089650736265423b89d50f2222aa1cdc38d07362754229c6031a290e6e1c689a902b60e6c0bb817d02c2223c4a5834109b6419c06441f9844e07e2172c1b902050a0e141842d097e0b9427384ad001e1dfc4e542e5850610b41c683ef08a6143428282e50d861bca172c283085a14341c683ef08a61414379866b05ca002c4d444dd895a130435c84e688a70e34141839d885a0fb218dc8b520c61a92141c00f12f509c630a8674844722140708900843f12f4235409586d244fa045c369214d003e007838f031e01a69c089a080cf0dcc141400f87721434282838d043e0edc2c3838d043e0edc282850d0772160c1ce800f0d6e00fe00589ca80433c4c400400f871a087c1db850d07720e74941879b071a087c1db85050a1a0ee42c1839d0cd64a0c26f865300d21df404a851f0052008400786d10d0600fc04583c1205640a42e380671f3e497c7e482ef128d022e034838d043e0edc3be851f0052008480990110b8e019c7cc925f0ab23f12033c03d24fe14bc16287330fce179201fc38d043e0edc282850d0772160c1ce866b2506137c32980690efa147c171803f2022019c3c48f9880cf0e3480885050a1a160c32980290042497c18584ef058e062c7a8403f85c60e3410f83b70a0a14341dc8583073a19ac94184df0ca601a43be851f0052008401f83c1205640a42298f9f24be0c2c7e487cb03163d4a007c38d043e0edc282850d0772160c1ce866b2506137c329806906f6003c171831b0eca1d8c873877b00ce00fc1e0902b2052457c93f8fc904463e7a033c38d1fee404488b8fc504463e6401e927e801f14141c6821f076e14341dc8583073a0dec33584df09ba194c034800f084200cc0148021036e136425087bb05ca1c740c484e10326050c0af82bb063a1d8c3b49131061a019c7fb90130aae09c2033c21f00ce00fc0458113033513be80987f51f891386034821f071a3dc41e08f6c89bf01a410f838d1fca0f047ef44dd8a2e0254282850d0a2635ea034c38d043e0edc04a83b90a1a14141e583d70b06161c3298e3900d200149418ffd1ff61d7c2e383d707960e3423a85591f82088c7ca803d0a5e49fc16290d2876f29941e583e107ae3fe21cec38d00d1076e1de83c91db1003e00781da843f0ee4286838d076e087c9b0839d1dd9087e1c683b70a1a0ee410f83bd07aa0e7477043b793420edc1c693611dda141428683b90b060e3c26184dc876f2684282850d0772087c1de83d51dc2160c771838d071e0edc22c848909bb001423443b7843e11144c7439da50601a2172c38f2199087e1c68ed70772025403485050a1a3b4c1e48ed90b060014941821f08ea26844c7846f0316117a10fc38f0f2904962648124812b0e3428f8095001e0b941de83cb1982087a175c3d51dc10b9604a800f071a147c1728cc7043d0b9604a800f071a147c3be821e812b0e3428f809503b6087e1c7821e83b70e340ed8ed71dbe0eec77341db871a1b8c1c690010782407204ac38d0efa3342044c4b906ba1c92005c4ef001602541c681db05ca022421084e50f6e0ef472741db812a0e340ed842109ca0edc1de8e5285cb0e341c786fb0f06087e27084dd093502561c6838f0a8a10843c184e309be076c044849a801713bc1dc850d0a0a0e3410f858900161e0c007809505ca0f3c1ed8ff9044e08947ed91191f82160c94180051ff63ff416282ef124e251c9b890f085cb003c1c68ff507aa407c1138fe302ce0e347fa83d5203e1e0c1dc850d0a0a160c9418653000a408481182c50b8e0baa04ac4ef001e0e343c183b90a1a14141e183bd0792400c11382251fba059c7e18077073a401c37392830ca60014804900b0b8e0254177873f0f5e0b921cec6830a2614141c691bf0e76439c1ce881f200a200437685ad23aa0934655439da37e1cec3e3852b04b2484a007c39d071a1e92005c00b09de196c1e883bb07a616241c6838f1dbe409c113822522323f2437f8423001e063c9c08840801f049c0908f0b001e3ce237fc00b09de196c1e983bb1dbe162410f8767175e02a439e465b843e1d7c1c6871709b1002e1c6821f20020e347fb8589043e13bc1e283c707721434282838d0f063b5c8078227044a3f7c88c8fc50b060e34329866d000a404480982c505de002a2c4c21f09de0ee42868505071a162432d90011fee0f142c3900e8cb70ee428685050cb60eec1e88587204d196e1dc850d0a0a40741df85872071162610f84ef0cb60ee40c781910a1a14142c483cf07aa0ef42c3901e8b130e343c183b90a1a141437f8ff50792400c2c4866d000a117c237938b13351bfe1dc850d0a0a0e341e183db0b0e3fe232dc21f09de0e3432d86ff0f4b1e1476983c31da91e161e783bd1db91bfe77386ff07763b7a37fc38d1dad196e10f84ef071a229432d87bb073a1364371c3d3078e3fda1cec3d70739196e1c686fe8cb3) (q (ReplayFast.packedGroup 6 0xbdc9cc806a85ef00e46d782c505863a349448d5884330e6471d41ff8586195a037c0390666450201ec0391b5e37ec1998233007a0b6c74682c5161a0864035c0391b5e1384574825904ae144a01ec0391b5e335c1198dfb1c760bdc035889f062e07fc70d85971ab200f4748818b0e5d00f600580391b5e00f4340867f0ace146c29d806f1d090c5e6fd8337065a37641c78e910cce0e442b183171d1107fe00581cf007236bc6fd86810cfe19ec19992890a820b646ac851b0c1e185416185670ca6110c74881ff1cd9144e68784071d0913ae01c8dab04b213ac31242a98a0a09641548e708a1b00e465b825919b514163c98e5e860700e428283031b65141612c82571a25138601c833704ca101c37944558a52012c12c8f2c8607096c67b412995de0c0c12c81291bb90c0e24b848d08b200e46ca879504ee2f320efc0391b6e096474b411b89c23a4c181845503be33b401c8dc10236394a270c30308aa382c01c8dc103be33b41998e8109c2141475582db0cde0b1460083cb1ca5141600581df19da3a0401c8dc1007a1a0433f85350a0a146c2b08e531eb637a2282c4e11d5a077c6768e0b1d020c0c22a80391b82073c6f482ef0fea24c416183d71aca4a2471744e180160c0c70580391b821a0433f83330abe0e6c1018669000a146c75582db058a244a22ace0b0ca611541cd8ead0cba3a0222ac5711d010c0e729800b08aa073c0ef8e0b0072370434083370cfe0ccc1818e930ac2146c29a85370a663b3c75586d91d42099c162825916b90c0e22a80391b82077c676867f09260cb433e8333092e0c0c184811b0ca6201a181c0391b82077c676845506061c0c08d445585c600e46e081df19da37a472991170e820c3466e8e80873719fc33e917c844b2c2458583131629077e0ef8de90016073c74080391b82382c19683830d020cdc33f84930cfa125c729839b08aa138423485671f5e201c181851b044a194c33a853b0a823a4c75082671c5e09642988b6b061e2dea270ce811ca60e6c22a8e0b0e623ab432e8c67136a2caa22ace0b007237042498333092e11ac0c88d6505b20b0c5fe439b8016073c340867f07920ef47498e2f0ac214dc28d41df9d02382c0c78d911ca61b6c3f5873b21ce00e46e083c3077a39a471783fd07f634740ef8ea0871f0cb419986190df90e369778bfb18050ae61ab834109424df40cf4283801609a413380b721c10496005836f047e0ab43c58def03323c0c2f5803520fe4ce2069c36d1d3901a610185868067002c06680d28053002c29f9176801f002c03280708017141444282b9050626cc00584a11e56036c019838c80170a0c4d9838d024a14141c7800b111211dc43e8879098a11ac392818b0ab1002e14189b3071a0494007868b09720ae41ab80690942002c014814320be1c6c38e90650f7606ac26b80db0a1900a614189b3071a049401485890ab20e6a007c283136612e41c6812505720e3c2b984c508d6058426d90650eea1ee400784e108421152007c00f071a049415c897f060224d2286c42108350e3614189b3057214143af8069071a143438d87b909420d040cf84d7017a1084791450d85720a0c4d989d3100a4dd430c90650a1a136c0b0846f1341143644285058e2e2682180c34101910ae6014895e84f33cac13d92ba844710848cf403f8682197a014c1bd005100ce0348032805306dc014822321661b1401f42239202143428985170a0a20cc39e8223084217a2111c283136600a4092888506c21d7c11181ab20ca1ee422a402980522712019c4c9083d00be1b39272805300a430c802f0c32274c30e894725b22682017c06906da0c02014c6530a1a00a43db81b7005e43641b383830efa240414189b309420a0c4d9875f0a1a144c28b8505106601a420d841f0842130c26b86470f72201411180691e8a09e435189d2805f1edc329873d050601a41b4916f047e036c3e38957070600bc7d386cb0cf600cc840833a806700cc28b82b90b561d32017c1b70ca60a0c4d9850d0a2e192478786bb0d5600bc25087252676058499847c780d21cf48b780db06d206dc32983830f8e1df47d7850d0a2e0e3c9c086468f8f3e9c44284f513a51ede0db80690e7a022c48082831366221411184a109720d840d590650f720a0c4d98885097213d426b802f13a51ebe82d82771fad1e9e35d908c8f4b127c9ca479ba4fa1eea2c4c5050a2e0e342c4473d8e7a06f414189b306da1e6c21087a48e7b06f40db83830f36108414189b30f4e1c9425c84a100164c6439e47a78f36108414189b30d761e96250884d13a612dc26b87bb0e3a4c7c46647a389724c723cdc1bd00d20e349538f228f2b00e46d58d9b088a36e2375c6eb0d111e4e01c93588f2310842d7936e8f1b0d7c679477f9db61dfc7724789823a01c23bfc3bf1de11df635d803e8e8b036c05e812e8bd30e3488684190816102425f80d50b5626cc4e585e90e891dee986930a87f3050c05e819a843308641fc468b8d16261a3b3c34b04b6067a3b2c36d23f901a6034800f0f191d7e25b84b911251bce01c833704cd01a6034800f12f613861c686f280d316bc289850d024a170c3af89d3110a4b94406872906ca0a0c4d984e1071e06a40b080688ebf132c08084188de71bcc1f7422384462132379c50d0a0a0e3437983ec824b) (ReplayFast.packedGroup 6 0x192068c00b22ed02460058d02810f002c86a407b80164c9203bc00b01a101ce005916280df002c8a9406b8016442202dc00b0a3500d600580348097131431786ae808f01440fc403d893e12dc375403b80aa499a000c00b00b6012c023803b039e00f42b580390d0219fc249848d092e01cc00091c90a9a01ac15d806f0ace146c3e0851d043246143e6913124b2481c6b3818d196d01be24b8039092612348e4867f0cf611a463386710a8218542218f2908fd01ae01d84970072124c01e80730096011c2b5833300d618642348c6717fa4e5c338406b801600ec00084970072124c24691c9007a01cc02381cf0d0219fc6de85670a3614741d74001801600ec0258047039e00e4340867f09260ccc24b80010a824a2428d82d90ace11a45fe803d0a4a00ec03980470096000494483af1be20b0c6a84001801600f401d80730096011c0e7856b0d0219fc2498497000214f428d856708d219c46334001807a149401d8073008e01ac6ff8e3f1d3615348c282c50f9e1f34873913103c200048ac406b807a149401d807300b6011c037806b043215348c287cd0fa644c4186925900ee062c6b74077858a33746c5818d19c501be01c833305b6011c12c86f316b9016e0258047007600f401c8493091a125c6d58df90a4a38dc03991850f9e439c8918d55251239dc037927f03ba010c3ed840700ed012e023803b007a012c70b80391b56149433f867b1c6e01cc2989185057601bc3e790c521ce016c04384430c2a14ec03bc2591ce1012e023803b007a046c048852500e6012c6f68e0f0a9a46143e787cd0fa6439c898830d2246496466e8d4d1aea0634662404b80e6012c6f8854d0a4a04ac8c28f4b197e1f346a4818d226213c2039c67f092619f424b8653100e0c62025c5250cfe124c33e84970cca04dc03980770256391c03d804b0a4a19fc33d90c521ce016c04381e108860aec30a853b04b238fa03bc525199646143e790c517ad01ce039807680f71f3c7108e4d0cce201a03bc82d00f501ce41681370cca149433f848d0cf6125c298918505761f3c862805b088606446b080770c2a14ec03940918072124c24684971b3647242a680391b2e19940958f4b196e06446a140739aba358c2a58454808f00f4312803d0076011c2eb8091007214840398dab00de38dc2a6856d1c6e0f1401c8dab09d60772039c0470bae00e419982db07920f6c6d080731c660fec71f80391b42138412c8b62808f1cb402383c907b604a408684f70c4904a61e4800b0d0219fc3128e471c8615048a9410d808e19941e480390a9218947238da12512354487e90e92245011e73b8625001600e46d58525039e1a0433f85412512146c6aa85470ace448c18c856c807700f4023803b007a15ac01c8047045e2cb2048c70d021a37e2023c03d0ad6046c01c822b02522cb41968333031e0c1401c856b0456124c24b815d012211ac1998053065a0c1433f848d0cfa125c32884ff008d05762b5831902ba19c45a5415d892e124c23684e10ad600e4340867b23d22bcc18183fd0a0a0aa47d04129865a0ccc08d803d031e0c1401c856b045604a4048862502b90246249867d092e199c048415d8926125c2368b2a82530cb4199803d031e0c1401c856b0456123433d849705b611640948b170e6a38146f082ed1b1504a6312803c80ef199c308917f08b501ce03783c900d501be6fc82c51ced01ae72382c51be1011e8d79218807b00f4023867b0cfe046c035807300721a0419b81c500de04a429b853304ce125c2468459007219ec0ae807703be36ac6dc8d9b07ae1cd203bc497091a116433d8e0500ee1cd20efc1df04b239c470f8e9b07ae04da0efcaef15d20b1471283d71ced057601c8cbf196e14340ae8ce2825319fc340806f0252143c2c34129801619fc340806f0cf6146c2b0812909c207fc270867f0d0201bc0ef847d07fa0c0c57b41df8cfe1a040378b2c82530cdc8f2867b0cfe01ac03980390d02124c28f81290b5a047c1324129866e0cb4147803904ce2bbc09481de80df002c976806e838b19ec37a811a80ef37e46f683d7197d01ae00580390d0219fc19982db1d9e19b4035851b0ac208a42c5406b8a1e4e0a023c03d023600e433f832d0cf60ccc0c7819105b2071402681271e920c140358047043201ce33691ba808f125c249846d00720ccc16c807300ee011c71b8d7f1baa1fcc73d40779ade371470487f31be1011e1968333060a095c6bc8d6b1b1e01dc023425784ae37949128e4c84af0bc45f740739a9235546a38d3f1ac601cc02341c58072046c3408337091a19ec33e849704ca07fc0e24219807208646cb8db9058e350a10cd13d058a0b246a441ff8a6616b20e2c411081e14dc029921909ca473c22e40b398ea30145d78c6280fb2b1454d8baf157901be2bc83b080d719ac1cd40478cba486a01ec11b00720ccc6fd803d00d647b4115807d00de07fc16c800b007236bc6ac8047066e0ccc24b818f015202946c181411cda04cc01a80b31a1e099412b8cab16ba280c39981170e1e396c0a784e508ea2d82059c0b31cda356401c8daf038a02dc69b806d23b2386c27084071d0a0ff412c8e5b0222280a0ffc191007901be01e80391b5e07fc6fd406b807a00e46d78dfb00d6386c10c806f03fe2c32037c06f007901ae01c8dfb0666)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc0c1b4836b039e10049728277037a1d5a13bc27b04ee3cc2200c5ef101a1ca46148557101a1ca4614867706060d9c20081bd105510064068729185220241818351054e29ec20045ef86060dac44045eb87020c0a024c5c700920c74181836906ce0db41a888c7137a24f447c891d137208dc15383490cf21dac38d8d0d037a210a2e3c5d700921b1425986968b5b1c6c9a38efa8b270a9c1a28679046e1dac38d92aa8a5b0c0c1b4836d06d6236c459886511622304955871b20ca30a4200c1bd103501262878507039e07340248c9111290126200851906060db41b3850f0c9227041b5836d06ce0da42eb80490a5a273c4a184b7039a248c127c61d068a0c448b6824f1f2114b64de887f127a23e448e8345097608dc8b643038a5a232c0de85070cf6145400f802d01b216b4181452d83a2074c19d81bd0a59155e0de88248a5b007c013802d01b201c2268c1d103a64d8c9ad833a8803248c4e085dd138d0ff62d5936287e312f471e43eb853e232a1d7c1cf03a645a21cac0a925d90d6e0e78825061e20ac163883c847b164c11e431d83820b444e3895b037e2124491829f053a229c1a481cf03a60734976818f119623f48bd8943061b0c3c5b8929e85f71c7483483ae85af118c0c942d586ae0d6444842d3803e00b420180d885a31b0c3e242c782fa2cba131c5fb20d9077644884db1379071636990c68377190c7d341838c7e147208dc30f17c903d605281e50451024e30487e880c7081487840459d6e3abc75d81131df100ee0318f0300760da46f7823f066217ac08d8383008a0b7416c81e3039a04948ba926d015a170404940d188ee1342049c093168902b624a849908d1024e8ba849509320654049846914d5024e2d784950932461c56d816108e62d0c2fa825680df0a4c068828c80c7018c0228369070601bc04982631ecd024e1b4806f007641ec1698f9680df018c1b4803b20f6424c11f806f04ce07c402b835a80df018c1b4823f1a9e00ec84980451bde098c170853b019e035c20384010b460b1c08d81c5241203440ee855d05f60fc404a80f50bda06ea031c03b0f160da483d823f210e09940f78063060a03e487640658b561b2a031c23f04ca0da401d90910a7e353c849825722de02040454045847e00ec1b480451b7e3c0c19d404580760da46f7823f07060aec1bd8055023601bc133936303e2078c16882d7024a0cec24c849500ca018c90480d5030647941dc91370ca619ac234818b008a0ff41ca8093197a37cc08c8a508127024c6708cc719660b546724093863a1d8c3b49131061a024c1f59113015a39921f5c1191c610e566fb8e5519a235f473c811905e227ca022c499092a11a41f580451bee35f43828e78808b01147538e030e0a3622022c0030a4e01147be8e0c808b01142228e271bd635c416ac5570b8e0bc416a4045808a0e546c643eb99c233446638cc119ca14b41f5418386d208fc037826700760b4419d80652412078c16b90ab032a01546f7811b0bde0ff41f981830b8206ea2f7c23f00de099c1b4803b05a20cec032848f081248240f8805507ea056c90c41bb8376299a037c5a900dd17b61db939b0f0a115e0ed8ed283772ccc56d8b3080df0da401d859b000641ec849805506b500ee1b48383066619ec33f83370072000416d82d900761bcc132853b00de1834203866d08024c22037c33300720b641b48337007609942f582db0de614ec0a185d707060004340867f0cf619f4301845702aa046c03786cb037613942f68de3111644a44ed45ed80b615741f6403b83820ccc01c82d905b61a0419b867f0cf619f41b483830bda00ec149828d00de180436545ed866600e416d85d705b21a0433d867d06d20e0c36591cf23d2180418185ed00721a0433f822b23da082402d45ed828619ec6f18afa8bd318dc6c945c989860f922d8c7ed0351165e11091468b1f056c9d545898cee128c3a9457386822024406871d0e524b2c0cf4247848e4e822b8c42b081d15b686b841b02c216bc8c3456b8a6a43222acc5c122dd153603586b08a9718fc31c805a8a93128445d45458972381a294c23f0a5114c611f90d10a530a34848802904c914961a08545007d148638e90691b4d147e83284da8a3b1314357451b885a466a28bc42d09b9144e35c86968a1b130425686b100d61aca228c4a5029a1142282c5bb0b6a016a130c261067513de053809f006913c68c190cc801702dc02a800a89d70b845a8928e89c317b464990c70b42016a035c563218e165403544938c6225da246c13505ce0aac389816a88fb127426a4459a3aa163c313445589760e421d8c71b0ff20eba1ccc4a7241e0e6427443af8c4e207c1ccc0bd0b3615ba1c8c36520ca201445a86a501b616bc48b42ef9fd641341778fce871f1724333864c85ab47ec16a40ad878e4a8a005c00b01590d6e00588228633002c6a0431780164d5a182c00b1d3d0bde005926a8593002c88042c7801635b2162c00b0b610aa600585ee852f002c1ad428980162d2212cc00b24ad095e00588c8845f002c6994219801647d20ffc00b052d07f60058f8c83f3002c8fb41e1801637f20efc00b1b6903d600580f483bb002c0fe41c5801635a20c6c00b1aad05760058d9c826f002c684412b801634c2094c00b1ab5046e0058742821b002c14440658016) (ReplayFast.packedGroup 6 0x12e4566468b89b2135c25b84b915c611dc56641d186da12cc0e84665a47a180c937465f9f2e1b4232bc3272129194625f8429082d120624087ab0fdd09662af866b0b05007e00f82588423007c108450d803e14320e8c01f03a109de00f827684fb007c13e42a1803e0a82160c01f0581002e00f800a89ef007c27b4505803e14122a5c01f0a9501ae00f806a89c3007c2704027803e009a092c01f02490a0e00f82828067007c0194317803e0c5a2e7c01f0b9d0bde00f82f68593007c16442c5803e0b12154c01f05510a5e00f82968513007c1444257803e095a117c01f045d086600f821883fb007c0fe41f9803e07e20f0c01f03c1077e00f81de826f007c09b412b803e04aa086c01f0219024600f8090810f007c043407b803e01ea03bc01f00ed105600f87c080b7007c02d4035803e00d2024c01f0b2a158c20a85ce803f229c024824d003d193619584950d65191e985877b207a0f64775462b89724c6a312c80520ca12ec0d492c3140115d621a84c30ae9183e10380ff0521096636282588bdf12cc34d45ad826601b436b454d80da02d436f453185664ba228ac62b056a0c22287c43721d5001633780050ce914360cb80771e05141e1ac84b7127d1346136923d081908461b7823f051a084433d84d100ee065c99b44d18cf60dbc11f8f0321ea14c2249c0db02c2435a1fec14d0a490ebe26283ae84c318dc95b4039807209820edc3cb03b50ebe0be8b24872f0dbc6dd434989520d221cac4a90a35098e258826286b70d9c878415d8652057219bc6bd0925011e29c8046863b168c68f430d869e369a0ffc50f03fd0b6e1bb91b485130dcc14442d78a662792021c04324690b56299912a83f30dcc0fc415d866e0572169c42b2496023a160c4c52206091c2a542a1898a152c358427d898a09de1b681d084eb108c59641d3886a4e020e8c6bb0a9a1e9a0e7c6b7006d0736593829f15ed04761b686bf052904468388b5108a5031639f84d4805b0acc0b8917a804f1ae4286401f9196145428781cf03a2074c0e6802d018a4d8c132859b000609f4088801f0062170c1c082a104ea0474013427584ee3d1c13a8fd4854306f4410427d83a2074c33e836d067504464e381d1039a099405e93630b36154a062c02d1196256c06288fd053a2122018c67b067500b6018895b04de232c0e881cd005a1bcc00082650772101c0e781cd02220e5c6ca82a11b9104466d082a11c1d00c646580c506f600c44e381cd05b6248c13e831d0a1e141c0e781cd114e26bc4a18111192109f61a0830c83bb281445a40c583a2073406a8264805b0da4268401f8cf603142688105005a0e04169801e805b07741ba802c83bb077470e402d92b60a7447e4027804e00b40d7810283bb041413e82d303b909f608286c700630ff401841dd83a2073400f82650061007e0e881cd04ca007a088c1cf058e073c0e981110c620dcc18341118b5a1284491831d06820b549c3827d112207741bf91c30e4e1eec45681ab09ae0e54088835a83bb22449c382d509420d040e687750eee1de4832871d20d21dcc0ee81ab20be26ec26b816101b6050c21082d684fb248c2d682d51a564e1c33b8341039e07440e693750d4a18642f787750eee419438e90692386417c31389bb20f2207c16080bd0ed6095418583af1f020584132827d09b629da2f7cd2b26ea18641a081cf06fe470c185872702c2136c44045eb8c5e171e0bb846e8b5b073c0e98750849f175c127431d863a229c2878507039e0734648431d938e0c7416dc1d3039a479c16d459386860c5437187b08aaf166c59b452da46e0dfa28cc34106d5100645a928525c90fae23b847c86d712e4250837f241e1dd43bc80bd20ca1dcc0d584d701b610840974349897a139a181c49f09a9093e0a193aa81b312dc35240c5820a007c018403f8bce00fa024c01f072a00c64ad83eb1091007e0e981cd003e0b64018830306d206f444e889505362052018c19125d9007e18183671286007c341804906060da41b3836d0a2a143c28385190b8600c4324860f139e23f40e787af0c3a2702018c01f00920c0c1a8831d018a232c0188922818b0c0c1b488fc80630a9c1a486770a2a143c2838519046e1dc440187a51af5007e181836b003e0da4434886510d608dc1a2836710de218c1a882a706da224433c83951022070443f8721263d007e181836906da007c46d890b115a0e5414d885e803f0c0c0de84bb06ce0db41a8850f0a32073400f80310c92070406280d9080230a4428824f1035100615386790e4e1ca453d880d11a23eec4634031897606f400f830306ce031401880d991720a6c41540c591660a6c4124031837a19e41818351054e00c43938c2910b2206c9d18593107100c6181836706a2100453d93a30a59007e1818369005a19e41b38351003e00c40e688b11212237c4738821068a0a9c2ab93a311de057c06c88ed018a05342d6455786ce0da4473836d0a1e14640e68649049e240a200c94911aa36b4494404986060da41b3836d06d60d442e3804911aa276c494888b1292242411b8679068a0a9c3a48727185206f442c404980920c0c1b4836706da0d4433b85ef080224b446d894d12160d2411b82a70e921c9c2a281bd10bd10062f78049093e0c0c1b48351080222c40de882126fa3432200c5ef0bd6)) (q (ReplayFast.packedGroup 6 0x12dc250838b07124cb43dd84d70cf249540db872f06be1edc1b284a3037a20d423a883a86bf163c3ec81b70fda0e2c1c4873d265a202425b861914021a8c43d835f0e1d1fb62c786c50ce615dc00f472f8b1e1f640db86c50e7a0e2c1c484b7265a1c9c404831f068e1a8c30c866f0bfa21b445a90b3037a1cba3ecc78f07120e2c39e84a1096e19e43aa88010fb61c8c99687bb131a27241a781068f1f163c39e84b709420e2c1c4932d0f76135c21086790eaa20043ed872327461e3c0cf80bd0fb21a242cd90f28fb31fb444683650fb11fb60db858e8fb31cf4250858f096e0e2c1c4932d0f76135c33c84a30fb11e3e2c793a30e7a0e2c1c484b7265a202418f8347069e1a8c49586190f1e3d844d347e790121e9a3c4c6030c811c661af87a68b1f1f9c3f688830e7a0e2c1c4932d10124dd42508679096e49541ac877706820dfc32e87890e32163a3f6c73d096e12841c58389265a1eec26b84210e4e202443992e5116a16bc4aa87e981b633ea3f3c1b512ba1cf425b84a107160e2499687bb09ae1f6c3919365022e212a150c5b505411f9623b89968fc31cf441d847710a51f6e39e84a107160e2433c84b7090d1f660de885a8f4339044a2471f930a246c227c73d2556053438f87a1089d1f5e319862900b51f56215841c8fa7050c131431b87160e2418d464d88763612188c67d0c9a126a167c2a706220b3a3e7c5a70d351f3632a868688b712bc22d47cb884e467a3b1c4c90ec51f262138d188f8f18bc23747c1886a1724917800b22291ede43b847510e91ebe06d87ab884233ea3d3c6a50b5e467a3d2c6a900d51e163c288768f2b258423b89528f27185c47f4789802a00341c5838906ae1db437b877502d60bc41bf478588ee221a3a9c9a308ee26122c7c38b07121d4c2c7444f870a0e2c24e844e8efb19ec047477b8b5642423b4c313062a24e403a891a8ec71b54358475f81b617223abc29d11fd1d461c58389097249523a3c98512a61d0e26281d08e831b1435b89688e7f03cc169437986f2436a39ec1a513611c361c5838909aa1c343dc83210ed91c361c58389018a0c8c92a4277896209da381c4c904ed145e02992c4834b07040d2895c863747542539240849f41a438e91d5049e3ec20d2c1a512f20c6c28b4479897a46c218dc1a500021f1421484ab097e0c6c4cf845b912e10d40cc819708b605ec958445b810e00d41d4845a86371c34329898d08f21c0c26e831b13a10ec622a83b08e77000439ac08f05a603bc3c4473380b241ca386c9c30e62274433c838b07121f1436189c90372220c25384bb0e191cc635e87c48e5f209c47080e110d91c0e4e1898d0e062722396cf4d02d51c9619580268e430ddc013470f8c6e21c2228c5df08a11c2e156910e8dc334642cd854f222906960d285178372220a0d2c1a50a2e274421686e1133d1bde1c58389090e1cac0d446e189760d94240c56d01b606ac394880d23de10b48cf439586864d0a0ddc59b1a3106960d289c90e1e06fc0dd83950f8a1af41ab867707160e24253876d0ea61b8438d87270902214a1cac9c9037606fc38783570cee0e2c1c4839510c2129c3b687530e361c9c240d365021206aa1cac1a5139206ec38783b9099e1bdc1a1867707160e243a9870b0902163a0ddc4bb13a206fc387835703760e5428d861709161c8441f829d11e91c8631790cc872b0e543908c470626185c392829d10951c9647a8f9d11d11c864298617053a24121cac3950c2e20ec14e88f083771af40df870f06ae1c844cf898d10960a744e188ff188e06ec18989448e4313944cf84350b111c5e83287290eea20349a1865d25a11c3e0e0895c8e1719dc1c583890eda1d4c3fc88092196195450046e1868619dc1c583890eda1dd43fc93430cc6432a2c7c35709f613cc40487270eee28040d49217268516268cf86a9219912d6321846e834b06944e444a387160e24243872b0e4606ac085819e834b0e1c0d284a9133e38dc71a8896834b128c0d284b50382255225ac42d070e40b40e0896112a61af425a8968834b10b41c3898d133e40b425a85c901b60694237919f1ee21aa44eb92df1e3e253c7f282ed1f9106961ab8161034a41941d844b587160e2425d856d0b12036c39388b48947128c38184b5131913e60a180ab032512d6251870309f2175c2ee84b489f30d5c1a1867709f60054008800d000e13e47d88de30a5a1fe4400880306260c5483286ed029e189c385870f0e221d1c0b58771034a094413986e0896b267c2c789248947128c25a867707160e24253870d8eda0ec225ac4b5097610b41ca81c112aa25a421a90cd0e0b1aa420b44a3894607044a944a3870a0e2c2ed84a3089a1e843ff8fb08e070e141c585db094644ec31646fd89821af427346f7894e272237ac32f05090f661ec9017078240ba1ecc3d9079a3ffa375d065100a0772371c1e1083d1b7e0f1912e8db7130c7b0439187120e2c3a9431b894a1b6c1a08357097a12ec256867b08520e4438d819f017a15bc2cd80030936460c20b80db0b5e0c6a36dc4bb094a0d041c8871b0eea4aac0cf819d0602302c05e8143185615bc34692c68bc710a486e4235846a303c63f85e319451b662bc81e304ce0b5437b82430be2016a36bc36f25e91abe1ac834304ba127c1bf865d0cc640649ba46ab896e) (q (ReplayFast.packedGroup 6 0x1c4a008c7271012280494c861902c200ba003c0070022267c0da8e950eae212a008c01112b9010e21a85e4802b0dcc3218762800f001c4414011800e06dc44140078e7a12e4250838b0712001c00a8677069e121c3aa83910e4620043dd8fb11dfe2632006c5370a09001e00386770029001e39e84a1097200340038011063e0d3c37b8161134e10d4262846a802300441c4838b0e7a128425c87551002166c40f8015800e2722008c73d094212e41c4838b090e1c8c0cf80bd07221eec26b842121e50036003873d09720044250838b0712277433b834f090e1d541c8872310021eec0cf8fb10d12135c05e8eff0b3610848798996800f039c02184350962001c08584c5062201ac2344007802227440cd835701ce010c04681a5000e41943ba8af501920ebc00640078e7a12e425081a5000e135c21080e7098a0d5c02184db0356058406d91b10d52106a006c4b101262432003c3570086110c39e84a1002a003400387b90f761f0c832871d0dde136c0ce8af501921cb40a741a58d6e270a0cdc0e7008612c4085827d12b9042e00889d0811b12c40088341068e023435d8093125d02362588093121d010e39e84a10336042c021832106820232085c19b0e7a12841918357011b0f8c3a840438336039c39e84b9034212840d2835f07c60dec0e1808d01560c6c26b842100860e1423383f50cd61c1408543858e7a12840d281a103360d7c1f1837b011a070c055838522ba06721c2c73d09721284073819b06be0f8c046831b09ae108438d90650356036c86b404381ce1cf425c80430e36419484e81a880871cf425081a50342066c1af83e306f602340e180ab033a050c1b581a50342066c1af83e306f6070c04680ab1b8e010a046c38700221cf44c1896b0d6e11dc4be404383360d7c1c381a1034a0f8c1bd81c3020a1cf425c8011094213ec1c2800d000e13cc26d86f70e4e419438e87b9033e135c0218e291ae61974311818f0fe24a846614043884202f4082804300a602ac96284b3081d010e046926f00850e1e008873d08ea11ec4cb86b71321010e00684ed070e33246cf83dd0085023600884fb001a001c27983870772392c664865d011a47fc31143e380221cf43a087950d76042a1afc73d094212e426a87bb0e3a06740a1819f0f861bbc96a816116ce066c07381a1034a0d7c0e184a30d6e270c1f1895301922bd449b891906e648c21f1c73d097212841f1870d12b90f8e0d081a5038604144ae873d0972128426a87bb0f3e0e2c1c2844d0cc2175c227871d033a050c3e186ef0f7a1e5c00a800d000e0e1c064816b231a1be43ef83e3063624cc963891486371eec38e87b920ca0c6a251c011115e124e054819286bf004435d81bd021221820cdc73d0942066c73f87508337039c39e84b909420e2c1c4835f090e0e4439587230f76135c210819b063625740de84a309f20c7c37b8493035513e639e84b909420e443dd84d707120e2c2438723022e067a251c0110fc20474430431b83421cf40d2837b09b6417c0e1816109f1066e39e84a109720e241c5835f090e1c8c377872b0eaa039c27d800d0806066c1a5819d06364e4c1ab837f09b6094419282bd09190c6e008873d063611d43a38996863700444c1874312a109fe2a0869483371cf446184751179042e008873d0fca275a073c73d070e09fc073875306361adc728819b021609fc39e80e7097212841c58389090e0e4439587bb09ae163c1ab84db0946058441f8193015602a49bc458f8e7a12e425083910f76135c0cd827f01ce1d4c18d86b712aa06f441f84a306ba1e820cdc27f0e7a039c3a9831b0d6e12e4250838b07120c841a0848712aa1cac0de883f0a8a1e4a085c27f0e7a039c3a9831b0d6e12e4250838b0712050c2c7831f06420d04243839112aa1cac39187bb037a06ac0cd84d7021620fa2c7c1430e7a12e4250838b0712067438d876d06bf0e1c72840e786be039c4e14277899209da1afc011039e26aa13fc0e70e7a004425087511356268c35b8e7e81cf1cf425c84a1070a0e2c32980e70ea61d4426a83210f761f0c38e879f0dde06740a1827f0e3e25544c280c9089a24e42eb92c6863700444d5427f8e7a194c07384a10ea61d4413f80110d7626aa13fc73d0ea639fa073c73d09721284073895506820d5c3b4837f241e1c343ba877908f641943b989710356135c085883f01560daa073c4b100221c0c4d540118e7a128400a8011001a0e2c1c48679096e4cb43ed88090e4e1eec26b858f06be1cbc18d865525ca0d9445a92991402058430c878513463eec49c816b06ce01d4184871512360a9438483470ee2128c13f80e68f0b0e2c1c4873d265a202432a872725ca12dc25087bb09ae22d406d85af0f551956397831b09620d7c2c7873d09420e2c1c48679096e49543ed87230caa06dc049888710da11ec8ed88750286375a32ac58f036e21ea18dc58f0caa06dc18d465586be1cf425b84a107160e2499687bb09ae108433c92550eaa2004393880925ca22d450085af01b633ec4d3865513450c6e397835f0e7a12dc250838b071219e43aa880124aa221c446847b06363ec443a81430bae342a32ac6551f611cbe1af858f0e7a12dc250838b07124cb43dd84d7084219e492a872710121d4c0db87850e1f4b9445a85af0fd10d7e3c7858f0e7a) (ReplayFast.packedGroup 6 0xfec1ec804f0f423d647e78feb220e3dea3cfc0d709163eb413640b3894202cc85687a10f7d1ab63db8415099e070c261846b087a11bc3178b1d0e5a100c2508e950c9e1d440fe85c9083e435c1a885af22f210846798615000a02ca327c48b0ec6035c3568ea52692193a3b7cc6d175e2ffa356d25b21b5193e18e83ab00b5105626184cf0f6e1e7c32786d30daa12cc32f841508de1ab40fe81c28cbf065c93c45cb8c5e199c32f44118ede11b4208843b0ec510567cb9053264216ac06b90bd0756105430985cb08d11f3e7bc90250fd63f323dec4cf0f6e1e7e237879f0c5e1b423dbc4cf02ee070a3d5cc2701122b322fcc5f90f9d1e863c28c3a8f3f130c58e938108de122c33386330b3a1a6a3cbc9e113ce2ebc4f6473d8e7a1e5606780348f2705f425a4791848609a23c7c357273d00368cf83ef001a0fd21d9c4b907651e1e8c184728f0b0a743c0847717b11e0614e8be68eff0d643dc8e490f851dee23a8a488edf122c3fd476d8b32016a3b4c9e708ee27aa3b1c5a90b46016a39ec73d00691d5e2fe8f968eab2f6423b8be68ea70d8c5db475183be1d1e21e93808afb15dc2be805a8e83173433843d987b21dfa39ec07301751cbe9c0937f0f22460a396c63308dd175621d85d48e574dfc9c0452ba0ca201494c852b14011c7e0be91448e2b16cc237470d83c602749834709853a2faa382c63702fa4be237cc43b21991bde2d993808de30cf458845b382f616ca372d3050ff11b7614e8be88d7f4aec2d78b6701b64c0a35bcc4508ea30f2018c2b300611a7e643847518dd19869918c1a8cbb08fc1324655955e11dc55b4623853a2a422f3c435095e1e1a2d9c173006913ce00b840302010ed62a28bdc871706dc0d94017820206cc3638c8f002e04040d98a510d7612840db8b9719322b3c27e931085f3186434f8290802f04040d98381002e06dc01d823f0d8a1aec17c85ab1f2e2b644ab87ad18660ed40bc828285f32b3c64c8c0b192a0be461540178366040436286bb0d8e29440db8c8f270e12cc2d585e7094213cc56782e3002e135c2108441081232541cf83eb18ed005e25087b90f76419438e838b0a8a037c06e88f317c22ec494c91db026605ac0a4801689e7323c9c38acf0b661ee427984d70842346422045e78b56323c94b8acf09422f7464a8c7701c30d84070847716cd13ce2d987b909aa31ec5ee84f324c116ce83288050a8a2f7c5f08fbb177513ee86f92b505c111660f1908704da1a346cc4441884631921c5c545116a2f82191c20515ad0bd691d84088377167c04841b3989606ec56781b3020219ec528838b19320bd464a84550eea2acc6058323060230ac09284fa871710a426e42f582020b440d942cb842606320ddc1b90367323c080867b14a206ec62584590bce065416584210846319426584b30b563e5c68c8441036616ca165c4a1193212dc19184d70f761c749b280bd0ef507660f0829283af0d1440292e50aa2419430f88bf05ea058c16581d703b20e2a0ddca510376312c22c8d770bcd116625084588c4305ac00bd18d002d179e14f8b968b3b169c2d0805a89fb0d949be41018202325a0fdc5e706010406528810103f6070427dc623172d07ee08081c103f513ce64c91ad18550d7e2538573140107ee0dd810114a22cfc0dc81fb1896325456784a706be32642b98aa91fa230aa1afc3570b820e644ab8313185507ee0dc8b3f04de312c1a1899d159e129c1af8c99155215cc6158a0125ca397430f8621166e432c2c88527072106ee2d98a508203323c0808a5109e613ec27e865503f632540dd85db0b3919569a08acf0ba2326227ec1b7020113ee5ee829b172d13ce647810114a213cc0db803b09fa13ec08b8c0b192a4af431344f3820229440db8acf0ba2326453684f28ba312e424f836526fa189c08b810926d1040608081c28a0f0d0c8e1934288b30ae4567437585fa17448d3410194a216cc1ba8623172e08fc6258c8f167e35dc0808c99052616bc2df85b90a0e11646054623853e312a2d9cbdd053a312a2d6c347033d16766ed8b968b1f15048cc41f58cde07d433a454d8b5218320fdca51036e07ec25c8ace83f7127c56784d70f760d3c64a931b0e3a41a434383110f6223148ea85d716be050c9638b6f06ba02240b1816507c607ea27dc49f1d0e1eec26b84d909723ad4568844308f62afc21384fa87170e241c544fda16606dc35f8acf15b6326227dcac70dc22afa27cc423263513ce24f8bdd192a2b3c1b080e116ce11dc23d8c7718ca109c37044ed9c0e47ac98f406187460182251c34d0621121e25c86f10a890e462d987dd0721119e1d0840888b30dd40ca823f1a9e428c02d444f8cfe43d2003c0070b591136003854c87c7001c22c4017800e005a009c00700250e46003876e8717001c27e4389800e1b921c3c0070db90e162b792c521c50dce2b790e300364b121afc6bd0c2d0c8e14e8bdc837710842118b9718ee31940dd851085730ae40848117187d0c8615689f880cf0814033431f856a00e2033c06701b61e0218dc1e316e10c4681f90c107d50c0e2ce8cf884fb1dd43dc87f906fe0696181866320f1066e1b2867920ca201417a876a829f0ab4142410b894e1c6c3fc8767103d039e1948ec8811b001c2ee806d2116378c400813302921bb40b586272406)))) (q (q (ReplayFast.packedGroup 6 0x15840c144d381f2130c06d823f0b7e16e458e805b03fa134c0c992b10a9a202a269c4a102c216cc99d805716e229ca058c23f241202c4028914e88230da401d823f09864b7c22d90ed0bfe05ec0c942b78206008408e82b701b606dc2084471898600042118c6f18da2b0422d84b7116a0d3c62f81078e4e419438e90690f72041a208c275094229bc243936b07650ade010811d0d8a040c0db81850842089e2508a6f090e2c142e88b06830b130c20c4141a2f24792081c021020608fc1b481412146061406b80cf0b66078421e84c30eba11b412b831d0fad061685190910cba168c0f287d7196207820a0c369047e00048b780950aca081c0a080d7019e1cf42d9854d0eba064c3b1837d19f1050611f865d0a5202ec0f2875d0069040e0108001030a050403c81b71a7645348d081030d9e07f484382650b46066411382210fae0b1c33885cd07020cea0a0c185014a027439e81410cd632c20a0c2b7030a029404e873d004206dc362811d032205cc21e8141056604c40cb80010ca6130c658845b151e11c430c866707fe2a842d78411084631bc560926117a1104625084110896068c78d8f351e7e3cf41ea85231de5112e25080f7152e1e3454341a38972121c0d184d719e61eec5ed9249176910467ba8f771ed6111422542b7830a06440c280a5013a1cf40b9843d02820cbc15b826904bf1cb43b141af84da09943b1832f0ba9061601080010d8a04740c280db036e006c261845b035e19b4335857f0af20de490c853f082203f60b080fd08461dbc62f40fd89424cec07b8a9515162ebc54240f7894203f412f84b7158203dc551425f954a2ebc57241af836e006c69d8cff046608c40af808120ea064c007838109a60cea0c2c021023a061433581af01ae033c38a41af8af207bc9814185800233fc1198231247e079c0d780cf04be16cc0c983810a9a1cf40af820b256211bc24a81848a9b065c39b41af846633fc00086c5023a048c04784c3035e107c31981ee8a7f078c6cc908689df077c24d44d382fa45c43a04271a31e09c2225c0fd0f56461c54543798d9e01fc23743638fae19ca18cc57d07e90bde581848714dd07f6134853f04c907be8e585c30ec61e420efc497059a0cea0d7c6710a86060a0cac43b059a39bc02d41858fae310c7374183973a19c20bbc66b0ac2352c23740fd8d56135c3dc90650a8a2b2207bc4a108ea134a027c5bb030500862f282f70041010e6298477188900860f784030942133c02781c301ee1c2c0c2804301fa00843a98cf30b5e05dc3e58c3a82ef05dc27787be8043312462d802118b903de17b80f6822b0d3c08a40f7899e010c0f7854d080603f407b81c281fb10845e48c4518aa315c1b1834f096e04543d340f7832a013c8e981ef03be109c2e487cb1cd203dc07e81ad0d5a06bc8bc856327020c64327830483bf07bc20184a1009e474c02184cf026205dc2e3872d03be4e04327831d03fa16bc193835119e631749b989f908950bde2678f208447312423b8c5a822b202408a880c812712c404941ef8f7a133c02786d303860de498786d505ee07ba0c3c65f03c106060c381810e79080e0ad924e8087133c0e18e950085077e2e587d70c02080c33a4043808618b43978619099e013c11181c3094206140ef86d3080649ec2f58a4322a21f2a2f5c52f2096293c52e85db14bd077e31684cf009e070c021872f02ee04c426384a123a618cc235864f03be17aa397c4cf0b8e070a316c4cf0386013c111854d0e1516662af83f483df05dc09881fd03de377c86f860704321a342cc854b1a6917ae3978a588a9b17ac0e144858d521e82100c29d1605010e26781c30086133c10081c286e311d4560431b890a0faa0c2c7d105ee0ab41b8818525d24e340fe42019d2a0c6c3db8341009e15349ce82010f861bbc1bf829d0f020c4c5df4201809e15349ce8341094208043c2837f11761e041898c388403133c3698403009e1dd440282010fb215362a687d084031ddc83483410fb618b41008ca88fb7329c65284b702d11f666128c871f76320a3dbc31b009e1c2e2a683788637013c3ab870b0f760a74581831b17d11c2e027870b0bd64e743ab84a1053a2fac5818be9096e078c26b8b7108421f9a2a6c0f701fa04c417b803503de035c6ef82d91a0e0ac42d5854c862f12cc18b47a1863a152a3cfc22f05810086818847700410ae625082b88f072abc9558a988eb714e42c147519da2014c3c146ad835a11ba321c7bb0f861bbc28343fb87f6293a268c0d717421342309ca550f02314a027c04f0bcb133c111c0430385013e267804f038605dc2f2846f087610f43e585c90ac6193c0ef404f809e1ab41118a43080618448258a1f1496288c2a3cbaf14b5088e2678223038510560b9817b0b6601cc3ad42238d5a133c369804f148605dc23786a90c86105411184d8882b1eec3e1871d0dde10542a392ab1435151e9558a230602286220aca3714960c0451543fb944e2ebc52f43d9944229245d78a56875728f450e8baf148909ae24593808167035c2d58f97096642f47d683ab04d6184c19a9124809f133c0e187b7098611ac21d846f0d5a02cc3a8864f009e158c3e540b389860de420f87d12135013e74a87b7098611ac21d846f0c321ab420a84030c9e151c31f85630abe159c059919f0f3e) (ReplayFast.packedGroup 6 0x2cc859400b80e602cc201800b0042047c0db8185044201e48a687cb084e0c248d086cf03fa445497b820923960e0c30681912559061601080b3023e130c00592fd031e0e0c1b682db083d047e039800b023e1f2c21383e8823f0adc039827505ed03de0c78191013a113a039c02101664bf42618185036e006c69d838306560cb41b6824b01ee1f2c0578f1f046217ac18e807f00e503de01080b30706130c19481a301ee078c843811f240903de059802107060cac261832d04960db41a881b7030a036c97e8403001611c425083b301ee104a0d1c0210166100c1c1832b09860cb4125836d06a20c9c0db818501b64bf4005847103450616261841f056e172400080210166304426192fd0806002c22d8383064e0d440c28421034712842d78cf322f2472c30692b30896121c1d981a301122f02227d2e90e79104e34583b30f722a4c54b9389150d0ffe2f2846e87130ffc2c2431d8b2a15742e14309a2361b3c13242dba2a211ba150c2431b8508261b682a081bb037c06e8388827b108486b40b3899e0084005813d012a00ec1b480b30117022c18e823f0986082456c86cb1d1e0b6a104c23f214628b4104852303c102ce2678021001604f404a803b047e02cc365867b09662b6451681878986061a059c5c1027902568b780950aca161c01d823f0986156422d86cb016612cc56c865f040e1cf20afc21302bd04f609e8021036e0c2421082f6880b14cc95f43ff8abe11ba1f4c3f507de14dc89b430980420c24261818500f206dc0c7841710624682184c3e9061204f400584cf0d961f2c7cb840507e90fa60108381061204f400584c307ea0fbc8d19210861304f413a813d004206dc17bc4a105ed0ad6281858c844306dc8b9413d8042002c267838107d204f403c81b7031e45348d086cf0246421c132822103be113c18584b50c8a167436541df83be4e020afc645061504f61f4802102be00e621a8569036e006c21a838104da4e04866807f0b66452c8d086cf06120664843813d007109b6261800108b508b63b1807282bf0fa401083810016133c0db81039a76006c08187cb045a05f4113819320fe057a116c4c31a76006c2f58f1f239a452c96480ad04d9040e081817d0baa089e8d086cf0b560ad43654103845a089c056934d08c20ffc08142278a7208b420980010986089c2ff808104be4b248d1932104d517fe69d82690d9e446c285908719f9089e261823119fe118411345eb832611bc0af8461259114e603f853900ca46822f2c43b0c9113be261911b09dd17560408103268a097a15ac4c31d1e32d42da832f056a07f4144422d89861754040822d082d175613484170aca08b21ffc55f04bd0fa61f480af00020fa41ff80a5013a1cf40cb808e87d30ffc00584cf07d20ebe1d786cb0cf61736261845a810b035c06785b30326021c958846f010a13142b3935304d5172e21a856982fa4e022a1c01903ca09a41198561045114e62628d3d046214c68d1825e87ff0ffc298826782fa029413345318b9214c216cc18105b114c61ff800b099e13ee00084c302fa064c25a86cb096616ac32f8ba10e7a057c0f18cae87ff0fa4052809d031e1d1c39e43e98b92002c261841f045a47342b28e6304d10c2611982290af6436216cc30b06120acc105873c859b078c27d40fd898a0e04119823119fe079c3f18485041e02b407e4267813a099a136c1df08d109ae7cb86ca84d3436412f4267832214c439e425f84621d6c114422d846208a429c86e680e701cc141422788e610ec16681df1cde41d4116856903ce20ca0cac26d04ca16a419784850baa14140694055887a01cc0ef400b80420154859800a81fb0654239409f815e4bca005c055080601540108383065a130c22d800b084e015401092fd001603f410b84c3163a0ee40db85c9013e15dc3b185cb23420fa403f86e90f9e04647618ee50fd63b2a04fc67307ea18cc04f8763234103f62c0806880170154010800b084203f40db811d044d03f61c1832d0656023c261832925fa28b4034857f0af2097c07e8b1d03c61d8c133425f8986104c18e8b1d00b503f61c1832d0656023c261811d083e2c740f78763019e0ffc90285b30cbe011c68d40698ce61b7c2a1400b898601540108383065a116c02a802107060ca400580690ce6463c3198763240a09a49378057019e10242d9826a80170154010838306520c9c0c280fd23a6078c843826705b2002c12f40fd804201540db81851a76036c1c18329145a130c97e811d0a86057c2bf85791f56486436791a108161d8c245862901fa11b22a1c6730cea09c42a1912e8b0f19fc3b186f280d301a42c345cb8b9243341bc848b1a4501a631980688b0f19bc29a85870b8f15748cf43e987d201e4367840c8b7f12640ca454d8ec6420a081c08100f208c202ac055020614a626187cb084e2c742dc82570afa0e841f645238eba016a081c103056e130c58e852300f246843b1818f0e59148e02a8103056e008408e87cb084e0fd4335857706f207ba208c81f15bd0ade0db80208307065486641038b920156010800102060adc1b480b10822060c11f863702fa32c40c981e100aa2ef20c1c0210002040c15b83690162104413a818289a7142c2c341838d8a12840db811d271e135c3dd8369007608fc26184d30116357c27f86330aea)) (q (ReplayFast.packedGroup 6 0x7560ea8c9d061e323c25d833f135a4a2c0c187750eee0594402819b0e3a1d64500823b04724aac0eb87d318f903c619480f115aa0ca41ec8ca105122d1a1ecc3af0651091e0da8ad481e303c42658246838b0ea4205412ba74a0712031c4b3055a04ac34d869107b2018a095c3770c0e04aa1f4c1330296113218bc4c3048d06ee259840f106e06ea160c2c10b3e16943cf854b0bea1932160c4b30d36348418b86070b7a0b0210cc1470c41017626284b30cf610ac1f4865f01d603bc0198035081e102c41b805d0b3e017c10c854b0a3a1ad4346934a87d31314123c42b083104ae2fa812b045e43c4123821300f504ae25987a5048e04aa1d7c4c901e60eba1ecc59f0b4a04aa0fcc697218e14ec0fc43b38b4a0c5a1d7c5c10fa90eae33c88050ed6280430d848c872f03bc01a43818d1a49a2144c6f5072d039e19780e6848712c434d828904863e8a0f6c0a90db233fa04bc0970069079631881790152364c1028c330452079436b80e903da00d21b6c15102ae00d21b3c16122b90d4611792f0843316d410c85050a961932196c1e32209090612092d686573d0c01a432997360a645f141cb8392072c3b543238ba60e5218fc1e3210e14fc8f090de86131bac38d42f981b6465a0eac1d515650b3622c83f905990bde94c88b5140204cc072861d0c410b6e21683ee83f718740fd4031847e0dbc01842d9a6be0edc22b42d582660f8a0c2c5dd062a0612163c6bd25fd0ade0b084788553127c59b42898be6181414442a1848a00d214bc29914f900e601c843080cf0db403390b283db07b411742818b4e1a342d0829724a20a220ffc24503fd09fe19782dc84d7081417c8d9284d3078c29f83f905c1099e077809b025d097e2678818826f042c1a18e5d0336094c40f4125826e0ce4092425d86860d6425b825d0d5e09f43bb880520d21f349ba41038206032212cc6c525b5092e125931a811b422c3fc90652532023445a424b88421c7407b422d8f361362115c5750551089e29e827e844310ec2aa4217a3b6083e0a48145089908267d4805a83ff0dbc8aa40b381da00d2042c0f3010901ae1b081ab0352036c0b0841b221a01ac05941e798c24aac6014065885e435a01cc065020a00e20f2c36f0645077e33f850e835f002c27941ad847e1eb20d1c6690ad5018e1b78062832b0d3c2904185868214b20c1c3570b6105a61a78168830307840ff417786aa0d641ab8a96823f0d541ab8a90820741847dd40fd89420d0406240f790121c9c387409586ca0252059c4c30f0d02562619065100a06ac0d480db02c2106c8c185af0d4e11ca045c07b0d2d0216217841a80cb2f2414d8b808077474c300805a8073086c14f8b568043130c3be92a48017008401c83690706022c0108039007608fc26784c300161b2c03280950cf612cc56c80ff0cbe0a0a005c4c30016008401c803b0d8a14a40008084815b062c0e9408b8042047401c803b099e025408e83690b82022a04fce730f7501a61a78310808f4b7c10b4039801627ec01c802107060cac196808f00d2008401c81b707060db41a8800b0942011c69d801b0986036c97e80ad0842027c05785eb07ea01fc8d0831d082d027e521809e80d3008401c8383065a0cac201808f00d102b61d989e880d3008401c800b25fa01a42bc83d923a61d8c36c409f945e29649918a54808f172402340558d02225a023c021007200041c18327065228b407b802100720e0c1b683510656100c26180fd083e078c08f92c880730084267804700aa027c1b38177015e06dc01c8102813f01540238021013e02bc1c087cb1e3e473405682290462079c0f1857b0305027e04f8f1f0f9501560238021099e01540bb81b7016601e411340b3836e05dc0598081044d05de1b38177058e020410691a10d9e0c243b18f03063d05de31b81ad221e0c2c28a832f056602041068a2d04590156023805500f200841c0818f036e446c3678f03210e077a02ac001008e0084267838102ee150c059808108c209a414085610bfe33fc26381ad00aa11ca059c381000202cc114823104be1b2c0f1855f1f2e02b49a8417780420e040008047030202042308177015a08cc67f81e500aa11a424484c709dd060601086c50002002c11481e30986021622d83d8808f172401084cf008e02141338367041a060431b83af09f5060616c80d703ca08cc94181ae810b011c0428f1d260503f600584a109861064981808f084216bc67983fa810b011c267808501fa05dc2b0928304d503f6023823319fe079c01083810986107c2b290d90b7e020c235408580420e04023800b099e047426286bb1a7a1f8c07e820f0b060b54202808507b1011e0238267045208c40f381e504b2060418540b3898a0612023c4c300420e041048047083e158c8e24047899e00841c08209032a078c02881e70986000400585bf008e06dc22d809d031e064439e800f08da2a3c30c84b309420eac1fd879706ca1dec3df4047870208240ca81e3008e079c261848501a616d40c780b2832b130c115855b25063e5c0ca86cb0cd606bc06b809d03450656941811d032a160c06b85a920de03da104c4c30462156c118822903ce09640f184c30b7e11a20d1ccb10e790616118811d0a61047e1509200816708ac71181e70b7e152c23640738ac21672005c0210016) (q (ReplayFast.packedGroup 6 0xdac615407389420d8425c84d504f20a643dd8c99167e01cc5cb405d805e0d6c209805d08e20b9c2448203840609b2244c34106c21214652829917462d2c06a831e890b12e423b847b190a317c13e90650356136c239c0db02c20192173c361097212841a080fd1e564b5426a827904e6038c07287bb0f861c749b2905f008204cc242831305ce329433b877088e300bc25c8c5518a60d3c1888c4508e211ec19c8c3c88e30d3c24f895906c20aa625c92d516ce135415487ba867310d4261842f01560fbc1d286f701d61062047c08f06721cd2095c0ab0b920fbc07780eb08e101760178413099e11cc261867b09660c5c02e842b025603bc07586d30cbe00cc01a840b07460a643a88b8a890b05ac3898387128248b44e640738e3a01ca239c35b005e104c629847308ee024c622447389420d84230cb6701b60c5a1adc459159e11640178413099e0d6c36a8ab506aa2b7456f84a104ba2b847ce8aab0626311c678920f159202f42cd8e1887c7023c19c85cc86b7116401784130642133c095c05d02550c8614b8ab4805f00bc5d942a98e3a01ea0b2c4b907d20faa073d323253222d4036821880ef1c7410c402f805e116403b80e702ca09a60de81ae82cb059454881bd04d22fac5ab82a9084228545ec84230dc22f42134c1bd04d10aa61a784b9093e135c3dc87bb06421c748348bbf0c4e207c12a819a84d32fac5ab84b9022a4b942d7868308c211d408082690f962842134c4b9049634320b2c25917d1039e03b8a6d005d01de017845904d2039c239848502ee01dc0b284890d06133c368835b25be2efa0b2c47317d609a422c802f01ce11cc242807702ee123c26786830da212241a18e5d20f20aa42eb859b0cde19d40f686190dd2462427a88bf02c6059444d871b07c5123e24486830016133c368835b86b62f62244c489177e4b7c5ee4489835e12e416a811502d211d41ca8e730e4e136c17886a3160e2f54054858119fd01de2398459005e09a40738485152e01dc545907103c6298a03bc4b7035e04549ba8a8d0c3204c49548077063e298a242ca89157612145e285e7178d12165e5811525ca16bc24f8bc71ce61c9c3dd88b50f5e135a239c02f04d2039c5ee81af026218bc9548077063e2c0a229c0a92591039e134802f08b2133c23980e720e2114c3018b510d061b4478c800517a1039e242802f04d211642398bc900722f745ec84b9026205a489a8b5706ae042c5f59065117e2c0c26d8bbf015205840738157032500f625c849f007a13543dc87bb03361c7412a8626890b11645484473952212e45e4835708e641c42298b51007202a499a8161035241940858b5688e72a445ec8bdd179248b41ab8343097219dc5ab8bbf021605a489a906509b60b9c3b5825304a2154a1f4c4a106ae12e43dc87bb20ca1c741f44471874600d2236c0ab00190fa626d81ab07d2417a134c02f04d22fa21f4c3e926c909a65ee85fd0bde16942cf91d30fae19c402d8579160500be5f38269037a06bc0174461869a12e424f867709aa4c743dd871d20d227e40cf8689054a0ab412a8a0f06ba1d22017c459005e2a4425c846116ae1a0c236847b0202080c5e8446da63a2852230cb57069a0c445ec436b86260daa134c26917cd0b5625c82cd893e027c26a426988b200bc54884b9093e23ec5e483570686069613e831120ca136c0d5807b0e3a1c8c3bb87bb100606941ca407b80da0b540ce402f88b201ec5488be9005e06f43aa8093002e1ed2017c1bd005e06bc25c8a13263a2d52017c76517ce024c0de84a1097213543dd871d0f724194005846106ca4c8c3df88b5253218640368161005e2ee4472821916a5091e25c9065117e136c0d5920f0a4a058c236421986964e4c060819d0082086203dcbdd08b22a445f480930eaa01ea106c17d0c8a11ba03dc4cf08e21b4c04984b909661a6434b859f00f62f245f38bd917d60d5c3fb849d26461ee45df8625041a2c0a039c0a9059a09a49648cff048e17d4039447180ba002c01c432186421eea236c0410899118650b931d16b50966259825888b707ac98a4459836a06dc209c413007106566228c4b032a315222bd0690e3a0d3c31391d50d1202f40a1859b09d5023e0478001089f109c3e081d2883f1c74834841e82ab3edc0aa813f21f1112e21986e088630a645d242d380020b4a20fc767055104ae25985ab0255104e00581b287fb11ec23b8c6287f32e4423a8b8c87b32eb498f8a5e86b7180c61893a70cea19bc158925c832b12bc0ca4329894e19dc08584e92502483a159ce8303be1d8a155c17110250a261b78ec88033007400c818881473ba497083c91db9026e051809b0069091e8f981e3218e1a543a6904f0912123c2fa8e6f0d661ac42b1805a842319ec108878b01da1432078c20b01e1001e0039262841703542d584b30ae1039e83280e70c4a22d410580db006608ee05d8034826b04d41b284bb0d4605ac30d82ab0e250776404872703b908e6074932882a70acc0a992b8846712941fe41d7947e08ca078c0f1037a31420eac2ad1d9e1614905855f06b503c612380f1185e0f6465084b317360dec0ea8c0d0256167c2d28c8f03ae0c4c64e8b470bfa1f5c8e986710af2016a0ebcb9b07b203c46178ca103aa3034647809318fa12941ac833f2516483c3ba82510335) (ReplayFast.packedGroup 6 0x8de25c849f046d0e061ff8a73034e056c1648dcb0bae376a164c3ff14f908de26a87bb20d23ec42eb8456834f069c25c931d00324a5409e81a7097208dc17183690032128426a87bb0e3a040419782ad16ee01741ae83d916ce034c06d82c886e30ab4094928c85c74c745c24237834e12e425084d50f7641a409e8019042a08dc94a84a106ba2d9c06d82e306d20cbc8a442c9a28e46f211bc3690972128426a87bb20d21ee498e84b9044e0ab4764928d00d219f4094422796da40c45ba4215a63a07565be90311705069e00c810107fe29841b48383031e0644946832f055a0ac49048215051e45ac237413d86f6020a05cc5d71b95022637783ea80af47e42b083f480330dc433d83ff017200640ad818b0252116c02b82c9027a12849c7868b0f721eec402871d08260ecc98d846c80af2cd423b8b4080330dc405c819307fe4e3c0ea80190126058422d81db0942015c0448421046e089c5a882e10bea095c20d80db034e1c9c38e841308ee2ce2044c68b01121ee459190652531015e1ff84a106e202e40c9938f03aa0064049845b03b6133c0e1836902f604c40b0838f08420fcc02b85af230e2d3a02bc42105220a3c0f0832f21be09fc02b83810d1e103a1f9d1f90aca467a1c7c68b01121ee42958b2283b729a423b8a7080330ffc00c41d58326133c03a925302fa2d440e181d503b50dc626780b901060a861b48460846f10841f7858b046d09d65a8858f05c108de210864707ee09d44fa421586e247e2041c4cf07fe070a00cc01903ee0c9c157808283b7076c1f9841482530ab474581ff06d902e61ff84cf01720bcc0e140b982520ddc0e280b902a2055c0c586170b823e9c1648fed05420a4419782150e5635141c78d808173071409483ff06ee064c2e08fa71f5e08dc147832f066a49b40fb80b90031020e00c818903ee3eac041922882530ab4745867d03fe0db4936812924a50b2e11783770cfa003c165829082533e9c007812888b74e3c22d847d0f721eec402871d08260ecc98e846d95fa3eec575441388262be2230c6cb0705034651880d11455116e4fb931d15e107fe0cc81fe88a70c9c14743ff836a0ffa20ad37913ea4c745774413a63e27f21ffc1b71d2a06ca1fec0a703250fae5768aeb06022be21dbcb7d08ee2e0a1d9c9ff1f7627ca066c9ef26222a0a04dd387075e06ca030c0bb013610cc09780ed00c200d205dc24501d2033405d43718ace11ba1b5cba716e64c8c5d1435b95c22aac9918adc81a716f431f80d2867703cc2e4420389fe14041d940b986ee19f41018b9f0676152c05c80d285d7061c2e442d9a49a1eea0edd35f05b20edc0ed82ea85df0f1c81342cd8916103a154c32f1d9e3602150c2a121d909a6197845b02b9099e1a584a1033908de7d38faf2601080e19782b1045e0a3a0f8c627272628320f6c3ff08d507162678816806712bc07780eb0066071401a41d18cfa132424d416d885e099a005c04704d200bc023800b172e0a6c0de8a5080bb2ea402e932316ed01a65d6806917550396295871a80d301a45ca400b808e06f400540e1807a320c23d8c5e807b11dc23a8c6a803711ec5c4400b805e011c00d80e102da080c00584b903da128400583610972074452b8a09108e296408381ab0352036c07285c9007a11d452041d186c212e470384870e52041c210880d0f4e32a20b6c047003600bc07082590126128400584b903da002c1b084b902da29545048a5908ee0fac11b834b0cf24c8c5b392d50f721dac0728805026905b625c8e071f0a1c9c23b871d263e2e8a070c00b097200bc33e811d098a07442e684a101c205b40f6ca4909da2e3a0b6c34f0972041c188854514a903866428a5701c2329200dc04708b207c40de801a812f028404b401b8bce0964005811d15c207b400d83711591006e2e487cb084e006c91c816d2692122c9c090cd0316063c1fa86691b620b820f8c1bd03e10a5e6ed931d096e1aac2ed8ae283e307c4005820303da086e56e8477159107c657084c503a219f40058adf0b9a29f44f481ef9bb62b742ed8ac883db12dc4f4931d14f9065633e873480ef0d3c154403d89720d3c24f84d5007a01dc3dd4107869e041a039c3fd191611d4639405d972611dc5d4404780ba00bc02381b3189601cc64b8299172e035418f8b3e80e71d5c14c8b9680bf12343b5404788b200bc02e807323a6133c0ca805f043606bc06a836b026207c409586d106b607b40f7804725be2ce458f8b2d0c6611d4177421b86aa04c42f384a104360a640958b8f082a2e2a02fc4cf00be070a0f6c0a903da114c67f85610ec50656039819515be0a5c1b58ac9026204ac5608475064207c416684b715c10a5e0058296832b1d5c1904073956a0d8425c84a1082601cc0ca81ab01b617241b58c3d188a105623a8460832b31541a784a10e4e419438e9069032a1ee477f868680e7002c0398b8088271d5c5c0805f00e504ae215812a80bf04c421585fd09660c5c07780eb06da00cc01a82e100be102a1b5c7890e7507c68e9835b0b7616d4282803b0ec607c46ef84150f8d0d6e215919e85cf1fe440090650dda06a41b391d4834b10bc2364073897213b451c405d882600bc1ad84b906c201746258c95133a12841a08073034a325a039c341192a0d84039847708f631dc63280750156))))) (q (q (q (ReplayFast.packedGroup 6 0x28245c7835706f60d3c25c84cf022a0c4423a8ba3174e2e2c500861900d102fe2bf8d10812b00ec0418b9706f6097a044c34f0e3a41a4893819c810b0d5c1a786770972135479592d50f761c7422383e900f5020e01d8013141206f45c0405f974a00ee01d805f09420ffc042808901061eec45d8ae081130ffc01d8013075e27a2042c03b07fe2b7a02ec679088d00ee042805f0942004c52b8c85037a12e426a87bb0e3a4e4c06393770f72419413781470076025402e8088812b12e426a87c30dde1ee48328f2b09b6036c0b08ca5169a0c046e78c36807712e426a87bb0e3a4e4c1a587b9007609446548c23033630da044cc5d12c6033201dc4b909aa1eec38e93770286325c8e9862f043a16f42db822f00764a1c338408580be128425c84d50f76020e834834d0d121c743b3405f80be0ffc56483ff0026017c23b847513d2020c5678ac10156474c042842f01f5020e75a833b158501ce210871880d302ac26f82e725a5017e009806900e602fc02f8c8508ea295c64b8ca918da03cc04a406583d216ca02fc06900e6017c6228c870106042a02fc089097205a4083847505760d2c0328c651896326405583570216136c1bf88b505ce01b402f406581e6052c06184db02c2019434f81371841030e62b842b0ad9020e09b80831849017e33b834b1f62207c2ec825300bd02fe009806900e606f452b81bd1492022625c8475022a294452c8a41084e0d943d34073875e292423a8a5101122902034c069266601cc0798ca508ee11ec6468c61012a31e2039c073099e1b2c859834b026203cc05f8357090a320c095803c817f30ec1118095885e15b2039c34b097232541888c7680d34ccc02ec1bd0389006e295810080270414080809500d201cc25c84a1003613543dc810500ba194c137814b002614ac5d64013897213543dd90690e3a1ee483286771f62207c1a7862713f2149c06180bf054a03745bc8b6d06ca1efc95d88b52532176406f801281bb12e426a87bb0f720d7496a8b67088e1dac0b180dd0479025600d810503aa0172039c06909724c7400dc069020a133c04a80730036069c08090b303b61b2a0f7c3ff099e1b2c85981c283b717043e54073820a025403484b903b6040498d810500e604c426281ef190a11dc65241ef8842376c2eb8f830b82078420e41db820a040425093110e3601a415c8095099e0a842958222812b01a404a810503aa04140808ba509722e3c5d38475020e2e2c3af88b483ab040408e825e81f70fbc1fa853704ad025603480fb26820414080806909724c6c21084a126221c6c8e9813103aa025465441d589724c6c21093110e3a14442cd80f71f521a7c2be827507e903ee25093110e3a12e498d81d5020a03ea0eac2b9020a04040c0c42101ee315a041c2ad051101a61ff8a7d07fe2b7c082806901060ffc2888ac90b3611d47d481011582474c0988275084e0c620a5c6370e3d03ee97d81008113474c31780890439020e03483ff01060b2498e84b726822b82044c0fb045d01a61ff821b00bb052c25c931d00b9019e10291aa80bb12840a584b909aa1eec834871d01120da400c8101026201745d4834f13f2189c8ea8fb10d120cbc15880bd0286175c2cd8f8305c23ea40c081eb00b50176250814b097213543dd90690032019c034814f2646089c02e40678112052c25084b909aa1ee483287bb20d20404098801906d2019c1ae8b6701b617043078fed26520cbc1954077897213543dd8677069e0c44223807680cf12e40338227186d052e1ff8a7d03de2b7a044c4a1011212e426a87bb20d2052c14f821505c5052e25084b909aa1eec83482b903aa0b8a044c3ff011212dc06881c5052e2b92068c1c51505022625084d50f761c74834808901a24c7453f40d1a63a40c454040899596343453c401980320344044815b252e182498b82e08113022400c814b14860ccc528414b81120064068867b06e20ffc13784a113be12e426a87bb0e3a29440ed8a4b109e282c518826727260d740a3814b04a9076e250867b06e212e426a87b9100a0b041d940cda532113445a40898112006406684b903b604c411b81f12636108c13a8c6a846f006404481db0262076c23b847b04ea317a0f8c2750035076e64a847718ed069e15c83b6819b076c044c0cd09724c7404480d1003219ec1b884a105e60daa044c0cd09724c7406684b90032034433d83710fee02243e140cd967e04c400c80d107fe128487d82c9034e13643dd871d263a12dc06686bb0b824b8a0d3c42304ea2b02068c01903e2069c068801914860ccc08041a780e6056c0d3801880e7034400c8073046e322423a8101066631c211bc47708f604041998c6080e700640688237070212e40808131098609d439c8511263e4c6c2cd871d084203dc206807300a6170437143818202006c199c13104e9006e1fc8477003509d626180a703c20f9211bc0d103b70ffc0ed40d1803203440f8c15b034f4a34199838e81a3069c250801904de08dc25c84d50f761f0c38e81f101a2215c5068a4d04ce031c0a38143251a0ab4519835d04ab4b542268b6681a312e4250871d03e202f48348677069e27e48ea881f054a0ab40a1859b04ea0e0412a8771081a0d7421080d08703281c8188a0a846f0ffc4f481a7834e0e0425c8237263a2bea1c7c5cd0201) (ReplayFast.packedGroup 6 0x31541a680850ff2200483286ed18320d7404dc1a9012b419433b81ab039601ea042d3950bae43e2033c013008606f40ad84cf0152019c037808b1896026c042819302c2136c832810a810b02143ba90650129026e1ab84b9010602566e384da81170ab41028c331d16320401a80e9048a1eb2037c1bd02b618243da929713e2462c82e827f0da60c9c15882af03d608bc03782390165019e02180a9002612e40ad809300d2064c0b0806706ae136c83287750106042c042cc3706023292041d0650eea0d04041827d1745020e5d4830116ed019e02181bd0026024c26786d5086a12e40ad84a1170231541a690f90bae182c2fb86870ff241940d4929906ba307426283508087133c1ff801300c204440e1907103d6056c301827f23160da461882b1055e010a030c0610026019c33e838e80cf01840f740638cfa056c21a84c500c6433c2cd80030271018e0ad80d300c6019c82e82dd03d60ac4117876c80cf182c2fb820880c709a42fb827e80c3004c1ff84cf00a24e8c0e14051802618240ad8019231627c482e827f064e0ac415781eb0087095c0ec402d8cc23162014c1610105004e1ff802914fa004c016905900522e5c009802d018a00a41ff805d1702010c5d38b730972128426b8421068200b400985fd04de019438d905f26ca050c05e82e1096602549ae404386ae03142fe84b9099e1ee43dd90650e3a06ac0d4905f01b605840a1865b032609fc19381c301524522016c02d00522e8c23b8b8e805b12e400984a109aa1ee43dd90650e3a00b42fe80c500863cac26d905f01b605840a1865b05c209fc1938293051a15942cb81928087004c0168029008609645bf4043802600b40629059094200a412c8b8716d20d7435f402d8972128426a87bb0e3a00a4009802d1e56417c06d8143008601441568e8b258e494c93685f50595014615c802904de014445b8b6d02ca2dd2028c2b90f861bbc1808b91119e0fa2021c3410972128426a87c30dde4d0c3dd871d20be4d940208f2b016a1ee483284db026601b41ab82bb008605ac3898387039223641d588ce80870d043e186ef06021dfc5d5402d805200b45bf81bd002e42ca016c029005a12e425084d50f720dac156836f00ce3b2457e402d8052004c1798b80805300a4009802d07fe2b3c8e985fd040617bc2cf805b0fae19c42ae85790ac20aa4229926880772ad40de89e8805b0ffc014821b00760dec1ff80290942004c33d84cf00861b4c1ad82ad06de04a496381ff24a649b42fa8061005a084c73e818c805b0ab4745836f060e00b430c8da5006a14bc028906b14e9018633d8129055a49b4929836f00ce05f43d48192808700ec1ff80290026010c555922d159d010e1ff8add06a60dec18980fd0582026a01dc3ff00521284009803b0caa3ad40de836905e61da400c80612622019c38d880515ba3eec555403b8052004c01d804300c212dc98e83ff06de133c03181bd0da61a64259859f0116084c8d58ab080c70dbc1ff89e3003242cc033801680c30ffc5704043802600a41ff84a106b600ee1ff82f3156900a6021803b002609bc03080c5005230940428c8680530314137802908ea018c04280c2818b19ec09486fa818730ac04a8c20810b19e42508357067e019438d877527264ddc9a182510286196c1528771064a203c3948a0105e2136a032c4a105720d5c12381c90335018e34f8095193100a62fe84a10972135479587bb01b61c749bb81430cb60b8413f832705620a4c14680290bdd018602182b9067e00ec25c80130cf601840318c83190e292438b847b03f6136c62f8c2502c202ac094819280c3010c01d80130cf604f40428477007a329c64a8061186a0ab41b7817d00ce04a41fe81f680c304c405589bf057212841ab826f048e1c6c9c99377017a050c0c98061017601945a5408589420d5c19f84b90576135479580c525aa1ee43dd80db02c201b4402871d2726094404186790efe308c3b581351869020e6538b4f0626373c61c405d8d8a42ca021c03b0026010c02e8259188901761a584a1188a321c0de836914920064988814f0e360ba461240438076004c021805d08ea021404181bd189630f404ad1d30bfa080c2f7859f0fae15f43384085894212e4988931b0e3a09640c08c4a80bb0d2c25084b9263a13543dd871d27264ddc0638143028e1bec02e408384b228e202ec4b909aa1ee483287bb04de01740de80830cf20d9422380cc810717f460e82030bde0d742cf92d5189e1f5c84e405d84b228ec41780cc80870d2c250803b00ba11dc0218ca7037a0da400c8a55029e4c4494e8c3480bb00ec25c931d00ba29540de8c5280bb128404181bd18ae0d94991805c810712e425084d50f761c743dc9065263a296442380e680bb12e425084d50f761c741a58b6725aa01b410c805d12cd01a61b780668077004c01d82c118ed018e1ab84a10972135479592d50f86036c0b086ef19062ce41808dcf184900ee01d801320b2018c23b808280c70ae41ab834b0942416425c84d51e564b543dd87c301b6058438e86ef26ee050c03480630192020e1608c9480c705840318493163d01a600c8a551b9e0c04517403b8972004c01d931d20b20bcc021403b802600ec160805f837a312a01dc2c114a1004e01d82c9012a017c01d8013094209bc15d8083010a)) (q (ReplayFast.packedGroup 6 0x2a8c60b85d11829034604a806300261b141c18369005e0a6c5104095837a018a040c4b90dfd015e0408056810f12e416c84d480eb131458e81a480db31746248baf17f1018e04a80630086004c0368b81156a2fdc62a84b9175e311403a8a392636108421186e1187901d6043807480db025403180db0086004c33d8ab517ee03440368c4481a34aac030871b18a6419416288b518ad00ce2158032818f0d941b08bca816700bc9558bc4810f10ac07580ef0066021c1cf8439219d025602184cf0386018c04a84b901b60d5c0d5872720ca1dd439480f3018e03cc1ab84b901b606ac83287750e4e017c283939f01a202cc5d140d188622d62059c4b901b60d5c0d587270e3a128461f805f2556417c0a18421171e00cc21c80b2818f128438e936506ae0d0489a905f018e0a64128802f25564e7c15e83250cf21c045f48bd9039e2faa066c17102a5031e250841e812b018c02180f30129018e02184cf00c6070a062c0610a8d01be1a9806e81871c6c3fc830c817730fc13d936e80eb0004036c5cd1895001e071800680c701d4031806c81730ce462540639896018c16940b38bf643e2045c17b270101d6036808b00ea02e40598ba7032a2e5a059cb5709420c249b280bd1a4a02ca05cc06d00ea018c169829917b902ce0008735172d026e33d80838b9a2e5a03ac08b010601b41d7807480f7325423d8c6480eb018c000807500f609bc1ab84b90e7e326464b80b31a5630ac1358b3e80eb018c33d80750b9a319203ac67b017601ec250826f08f610ac39f8c99192a02cc2fd8075185501ee009808f181501d603a807b0c3206ec9ba80bd27222022045c06d010b010c0458adf08960004042408b8cf602162e68ace8107128404183570972135496a87bb0136058438e905f0286064c04580a915ed020e04180430129020e04184a106ae12e426a92d50f721eec3e18161100a1bbc04d86f1273e141c063808b174e2dcc1358af6810701b4041804300c62b02041c0430772000439f8ace80db020c0218c4500da11d462585c9187901b6250801300da311425c84d50f761c7400992ab17ed01b65578783010a1c7455d87bb08f901961a0835709724aac38d830920ca019426d81ab054601b4061874a81670d0437880650ee901be1a082a700dd022e1a084a106ae12e400980fd25aa13540b087b90f761c740ce819f02860af4161825103261dac05481f31b51020e041808b017203145c784a10972004c955806108ea1c743dd84d708422bdc5d18b8b015202ca062c0830172022c06280cd075e0342066c083011602e40628105190e0334068c29917b103364c5834109420d5c25c826f019a1dd43bb90650e3a136c0d5819d041e067a066c6f116723094142832f0f59031625083570972041495584750e361c7483287770f760a6426d81ab0de2031426b40c7818e2d2c6e78c34818f41645a681e5186d031603684250f32030e3838711038d02e60098c09011611d40098bff0b92302a059c58103ae42ea04dc3410942004c3dc87bb20ca1c7426d819d02c2050c2498b1281170d0425083570972004c07e92d509aa05843dd871d033a050c0c980a903e604b45898315061e4aac1618b3b16324b7c23140838086020c04a804301162b2402192ab00c21c743bb86f115ba29bc5558705159d022e0098a9d08ea2a7c2e48a9a8107010c041808b012b0c84548408b80860ebc2508ac92556018438e87770f761bc426a854915a64e3c55685e915c5021654c8aaf175e018455c82c5156d020e0098aa280f705e41b782ab006901d60ac83a908bd01be187832880c702ac1cf843307dd0186955871d0f7611dc18d845080bf004c5b14051a5562882021c1b507163a5422c403b832e10e40e840198576002a009c2bb0016004c00c81110c060ffc2f3804300ea022c041815503110066009806100be0ffc028807b15a2004c030805100f600ec250801900be0ffc56f825d075e2b4a028c05f07fe2b74028803b0032017c1ff84a115560c043bb871d20d21d9c208405180760064250837b00be0ffc5408a7f04ba034201dc0190026024c94b87b50c1212c433d806106f6056c267806f0199006602f83ff0032041401d40198032014408040198026024c00c805f07fe133c55a90b300c61b2a02fc0130086017c088808300ea022c1ff85e703120abc618408382b6180c13f80ed040e0a341938c3080f701a4059407581524cd2033c7f910024194376809a80bf004c15d8067010a017c03d807501060d0422180c7192d020e250834106ae12e415d815b0886372c2eb8b990d0e02e406187f880f7017c04280670576004c22180dd068201ec06987770e3a031464b407b80be0aec00980dd06820d5c03384b9088612845d2808309b606ac05c83570972025403d827d119d037604280670026010c0de815b099e19ec25886090f6a4a5c066c0cd0da5034e5a58301163d03361bb845f08ba2d4429e8491093210dc93282df045e1ad41ba865701761ecc076830480bf021402f8042810b019c15d80130086110c04980b3010a0d0457b8b4d018f02e4062c49f06ae12e408580c3812a147a05cc15b0e46200c05c9078816704c40ad82ad1d1605f438f815f1b96064c31e860b024e0284090815d0475021615d8013008606f404984a1086a12e40ad84431702) (q (ReplayFast.packedGroup 6 0x2e4622407b803e02ac0144047805a011c0da8aa2805b018400f81b515920ce45674029862a146200fc01b003e4b3c0148c6b037a00a4016801917fd00b60168029020a01ec61e802d06c20d1c25c802909421e3c18a877903063e1c3b9816101b6135c21090d718c901ee1a384b9094223ac5e183570f1e0c543bb8183241e3e1c38e8216805b00b4014c01f00364b3c014403d97ee0c045f84029837a00f40148c13011a32945d78c83011e325203bc1b515b900a6014803d8576011a014c47b036a0234014803d17ee128423d84b909aa1eec83480d0807b128425c84d50f861bbc1a0934306ae0c5403b8c1480532ad456f811f01822a8a00fc1bd005231bc0148c6b099e1b4c014803d003606d42508c3d15820d04081825d184231b4108801e807b06f40148c6f005231ac01484cf0da6006c01e8019003f25d45ff801f080631b201ec029005b06d45604029837a00b4653802d007a06d423d84a118ae2b8479584b906ae4b5406d802901f900b60de803d005a006c0da84b7000212846298add0682024c26a807b0e7e0382049c7b90efe3a6461a402d807a11ec25b801b036a128499184d50f721eec3e190690dde024c01680b506ca3a6403b8c36816b2ad412e8ade8127128425b801b036a13543e186ef0f761c743dc9065264609bc08280c506ca3a6494c88b51282306405a8c2b02ca2fc40498c24818b2ad41ad8ab304222a8a01ec1bd007a329c01e80c708f606d462b84a102ee03140658077195103160bb8315018203f425c8ade807b031c08280c5036a314c00084a115ba00f4017805100f61734070403d800212840098be700ca014401e8c82818b12dc250847b09aa1ee406981b5005e1bac06240d388f6128425b84d50f861bbc3dd9069156603468458c54818f006c26792e6816b2014832867909420d1c2d691db039602d40208145018d031625b84d50f861bbc55a80c50017002c55140cb80322a92063c2f7089900b60da847b211600b462e878f15c900b600d81b509422acc0168e99157103160bb939e805b2acc01640c1a73e41dc975409b80ba0e5a04ac43d0ded0236105801a811303cc11f80d5011207f4843812f04ae02ac2f881f4811303cc215841a810712c40fc8281048501f62538088807712bc01d407386ae031a031c0ef062d00c60cb803080bf18a41104013849a004a02ec0cb048101461aa8278808712ec38b401b80a2010c00d80131716109c3708ba480a3006c009809a80870ee4000801b0026020a00fd0970119004e00d8013003e113c21386e1192d007e00d84af012a007c250801300c61c0c2278d25017a4e4c52884fd193100f62e6807a8027004c00d8043007a00042e680d2807b025452080138026025400d868304da0402009c01f097213e404a803d14ae006c03184b10e06004c00f809500a2017425c84f90696128402f847b010e13540a487b90f764194402871d272603044238a591f760bdc51792271429017e25c84f914a9017625c84f91441014600f84b909f202544fd403d803e12e427c801b00c64e8c04a8a56803f006c0218095003e00f44f48adf0a22166c3e4403d812a018c00d8043274612c44f48add263e1c6c381880515c23eec55585cb159d007e04a801b00020e3c00f806304ee006a00fc09500862b044f48ae1084612dc98d401b80362e3c00f801b007a006c02f403d80c22e8a00fc01b00c6007c08e8b96803f006c00f805f174e12741b284b925561c6c38e9065100a1eec0d580d909ae036c2d7842119f62e5a00fc04314fa006e009801b00a2007c604803d09424c7c3918c851906200c3d8403d80c61d94021801b1592007c643931f007a1c6a028c01b012a018c0218a4915924c7c38d9065007a1514643934117b100f62958c76803f006c04a8a488037007c01e84b90036014402e8baf00c2329202ec013263a11dc6094051803e004c00d803d097202540628a250946288a00dc01f012a018c02e8063012a007c01e805100e612749888baf0e36006c6544073893a004c988871b020204742958c1680a3007c04a806300a2017608e810080a3004c04a801f007a28841fd92ab0e3614ac528403d8026010c00f8aa300862ebc56f401f807a007c03180430026014402e806109721274988931b0e3a108464a80f709661c0c653405d80c22b72028cc13154611dc3d1403d803e025401e806114a900f60098a20803f00f404a806300ba01cc028801f093a4c4438d90650769007e362801f0d261a642cf857706c501ce04a806300ba127402193110e362014567811d15c24b7c25b8aab00e64c6a02ec0630086004c4f48a2114a2047452c80e52555014602e8062807b034401e80430026014406f80dd0f4601f206ec0dd01bf014406880950086004c1a580e30972037c51183111449038e06289e080a30344028801300862ffc1a2806115ba037e24e814d010d014602880dd893a108c116405180c60254021801314a21d0c24e938509aa1eec38e805081a3010c0688063012a004c23a8bff1482034c08e8ac10d3e12e412592aa81a711043158abe81a3010c06880d3068a12740a68baf010e2b7a069c0d100c6004c3628feb003e034c319867305fe3b047dc846f0586062c7ac40d380c612740218765270e135492487ba81a30254031804300260344080811d1442) (ReplayFast.packedGroup 6 0x4452c86bd14aa129c3608a390b2600541a780978e3a41a4313868904b639cc50440118d06010400886c9011300bc5248baf002a28e40448a0913f600e409b814f145d0226044839506461dd43758a1481130d9425d8e7310121c9c0ee86a3253228541788125145d00be017804080231a7452b80410d9a29540088a49005f00bc5284011869e2ebc81f80150ff241a440280111fa228ba043c087008e02ac362808e810f021c62986c318a9021e36486c7194901de5208bd1053a30f203ac42d010d01c621484ab05ea15ba02ec4ff0c75012e2558408801f01c400783350006166c4b7401d892a12640cc85b308d5001e8e9804b052a001c282832723390016002801d0856171200ec0a90986027a002c01d01aa10ac09780f30102130c002805d0a12374c8cf92010aba08c4032405d81aa3c0c21582b30ec6035403a840c800b01dc21580d5037a0204261801d1e060014281850b03be017430886d5016a160c82890411dee0f7c044405d810210ec261862908d1007602e801d010101de06a842b00ee0cb4032407780ba055c0a88097013604ba03ad26f072500f600280aa802b005401e8aa2802b01d403b8015181502e621a84ad0cf612f4392849a80ef1f1403b4005800a03c205ac005046902ce0028e148157001464f40a1800a2e6a04fc0051679024e0028c7c81230014617408f800a3272046c005194102260028c6880eb00140e08c0c80ab0154836402f86ca12ec12788090e4e28040d48619056d00560028c0d097a2fdc00a8c130d861af460a8c17005e30242548435146a030a017c4a70682248403a8a2106be0a742b992e50aa202245f88e5d0c3e3ec440f85e1005d00f600281b91819005603a800517ee303400a8c170d723054510829f16c62c4c01e8685053a2eca01ec00517ee0d5c6068bf1007a0c4c3bb8c0b188e093c6044015802a2fdc5108089853a0a7c5d98b6315522c4a043c4bb0901021631f9044810712b436184e680b719fc340805a810306fc03ec005191d01ee0028ad480ef00146064075800a06fc606405580aa08aa035c6a926f6152a033cdcf007101960028b4680c700140874061853e2e8a028c4bf0935011e0028c50808700140bf4041800a294a019c00517c500be2c88390805b0c0452a401b8b820ddc7c74005800a006a014c29f14f9007e36e8a56803706bc00d40198ac20c2a009c0910ce5002e52482cf145d001e3178672800b06f4005801b099e001411f92cf01e600b2002c00500360174003801d1895001e00d8019000a00a425c84a100260414017801f069e19dc25c87b90f76419438e80b323aa189c1b08041039606a400381aa805f082c62a401f8d6e135200cc01b000a00a40059355085600cc741859b18ae12e400c87f9103e315200cc36520ca20140d582f925c90016005801b099e001496780f300320354105842b025e1b4405480a1015602240fa9073008616a420640198036002c00280f3259e08fc26780d5041610ac257812f0da2102c0548089247a0992002c029003e0064002401d803a04aa00cc00b015601841dc801b0856082c06a8105008e01ac01784250f3a43940288baf00fa006460581dd00ea305a028c3b90ca611fa023c00b00260414642807700ca006460a4005803e006c215820b01aa00a41ab84b900ce001402884c9008e041c0d580db0831011e00d80d50856002c105806700ba12e4250801918ee30243178063196200d4050835709a2011c2ab4051990e1a7c5d782d5182d0016014801b0016007c06a820b00ce00bc25084cf0d3a0c2451480510da2417c7d885d70892001462f402f805e2ebc5ec406b8972128400d8c3f09ae036c321812f013e02a458940678682128400d8c6d190a11d40358086803f006c215820b0052110c741859b011e0d5c1a084b90942325c33b881f09d21fe4033801f20ca011c3b581ab015209cc5814077995201d464b406186ae0d040304073990e053460b406b828632145a6814d065a3052021c27109a61852019c4c901aa10ac2578e83007620dc2d18033021a10742dd850505660cc499540298036002c01480f3259e08fc267802d81aa082c21586d1025e022405480a1015607d48e882648053006c042820b036a006456f8029036a2b22014cbaf1545007e15e82bf1bc5002e00d800b003e10bc07980ab01aa04ba00acbf703f62fc2005c1bd0016314c005802d0086007c217800b002a32943708baf1905005600a802906c2007c005801b00d630d43788777192a1c7419c92ab190501ae0418c830102058425a8c94805b002c01680438032304a016c01b003e02ac00a802906c21464187842f00ba002c2508013020a329c61a830900ca4d9464180bd019a05b401a83a507dd00a60058be6802b01dc005c1bd0032002c014802f00860d8400f84a1002a2fd419c8bf308ee2d9c23992d4802b0d8400f80ab0036133c28c831300d611dc0168c0b067200545f6402d805a3022035c34106c20182016c33901062fba005c029036a002a014c1bd005200b2030c4a1010e0d9c96a4029803e018405580290119011e3fc880120ca1bb40d587450b5900a61ab8028808706f4021401d803a0252021c4cf0da6011c039802f00322fdc2508341182e12e412e805101763054021842100d6302a039c04700e601ec030801f011b)))) (q (q (ReplayFast.packedGroup 6 0x1fc2cc81ec816300142168024808b0014022802480ef00140128077008b10b40224077818203e4002802500ee04140c781b3097e10b42d990cd05b6105c21d83a704ad01de082846f0365015e03c800a805f10840228117023200940588123007e32b400284ab00ae102c0178eb30746108402281170232030403b81e1027e3ac2033c1e1005e019c32840b18182108402280b7020a073406b80c9016200d2064c42101fe0112058c02b036501de1768b1e808b4374002402580de009403b80450162354c00540b1804a01bc01b81cd00ee02c4060823f051e0c9c1bb925b04ca032c02180c90b561b340b740cb806e03040e6823f004a01bc03b80b1051e0c9c132858b00a2032691e926f0cca49d2058c00b080a479203bc037018207340128005020a032403b80b10516178a058c105039a02c406040c9847e0df41324077847e0a44948826480df10a40024051a1c60012012c037004a035c0e64025820a0314064800500a200940f084290f8a194403b800a80a3032405b80350002014403740c9809a3912063ceef1de2028477240c58bc60012061c0151672177c5a540c184022c9a00cc019043d02fe7398808817748e41b9401b87ae006a05cc3d5003502d61e9801a81670f4400d40ab87ba006a054c3cd0035028e1e5801a81430f2400d409f878e006a04dc3c50035025e1e1801a812b0f0400d4093877e006a048c3bd0035023e1dd801a811b0f8400d408987be006a042c3db003500ae015809481031314042405b80b6173a03ec731000901ee1e7801a80ef050435e858a80df065c0174067887e095a032c2e50009018e207805f89560012028c13f0275013e48b8004808f12fc002403f807e326a021c5ed07ee006a020c4ad000900fe08c81131e0d002e1fa800b0037006c61e803783820012013c5c10ca1006e00d802d06f601da00dc02d00360a7c003401b971600cc560801b007e04141bd81b3000a0ddc013803700021304042823f095617047d389170c7215340c34037800a0b1c63580370eee1c7483483e3071a3ec40f34037806e005200dc01b18dd00fe00d8005007e06fc5234037800a1bc43c78036807f001c9678b8a806f31ac19b8c20803700f414f8b8b006e31b4596801b005a0dec00a81e300ee0c0c18f401b807a00fc019801b18422b0414e8bd115522cb200dcbaf006e0014378801b0eed00fe01b803f00662b1201fc037007a0a745e9803f18422aa4598403f806e00b4002837b061e1bc411981b30eea0fc4630403d805a001a01bc033006e31ac016800514822b040fd829d18422f4422a877515662cb40a78014806f0b44002403383720012016c1bf0009006e6328c5f049e31b200cc48b2761004e11f801a8023081407a81e0800b018c003803d094e006400a80b3008e0d0c008809106a600cc002808f019213a4907877704b639cc050400580ca004c0028019002a02a405f802c800b02cc0028046806702cc00c8015008e004c00880910626023c03280a9017e00b4002c03305320012016c07d043a474c11740198166011c0088091007a01bc0024013811a0064059803d008e06d403d8011012204dc002c005014100460598013038600f4009807b0166011c1ab8011002a2ebc0c2808101260984047401980c6001a009c175036a001c01981b7053a011a008c043000e06f402382ad005a01ec1ab80110032004c04684bb253222d450086a502c218648a2827b006500b6021802c8033010c003915b007900460218007002200f2009d22d00f900464fc87268017002c009801100323b7a017c4ab00a100b60dc81b50081006600983c51dd9004e005801107b60f0c770401187be0f74177400b81464b841f083cb203d00160df8004800f001c4f481b90081001e02081c1000e010451c833d0016296425d801114aa0c540c1803f046629440b0861908f22922008c041005e295c361802f14ae28e40038041002228bc5288013276a292408d85d72581004e0178a57000e002c52c8a3914a212ec1ab8161031606a4131872724922922008c02f14ae004401b8a48802301040178a57095a002c52c800725561c6c8329299116a058406d801100ce27ea008c4e10bf2142431a80190025002e0038041098229440058a55058e18bc01c801114ae2ebc7b08a488023010435e8295064e12b402f804f218d002e5288a3906ae001c020818514ae1ae47ce80b90015001e00889fb012e282400a800714b2022452a81fb145e0ab40168a570682053c95984cd142a18240a18309211e292204bc00714b2022452a81fb145e00544fd814f05322852003c041038228e40038041002a070404b84ad0d721c8486385f514a200e4027c0410d72013c2ce40978022010404b8007800e295a04bc4ad0a25022600a8041036200b452b402f800e28e2016c007002328e40e08040800f001c1ab80110d0601045d78185149229540178a59098249dc51786f10eee093c0804007894e0d3c00a8097002a0d5c00886830e4e1ddc00381a9005a296404d8a50805b1c9c1ab868300221ddc00381a902c220241bd808903ba1a8c0168a150c324514517409b82c23e7451787c70059001e1bd84bb14b204047ce8617145e00e4003802c8023129c1a780410022296435e86c114aa28e42c9801501361ddc0648a2f055a32d4528409b8082) (ReplayFast.packedGroup 6 0x42c467f93670031010e016835706f603640218c3925be06ca021c02d06f60c3c00a81b303c6000c67c4011808e160401f87cb01522c741d082570099002e023803d00de020c56f8a6f01c60a7c3bb8a7d053a2a4400580150de22ebc5558ac9019a00440d6400b805a08fc1bd81b3000604c4841800b0e1a29ba007c03d00b22b74007829d17ce012c653837b019603545a586cd0eea2aa42d58c3519f21bc4021404b80c200f2007c02d00b20dec025800f1949012e02c837b0196012c35480de80b300dc55a805f18a601bc06580e1010e039c62b405380de007a026c7090079012e01e86830d9a3e9c3c0400f81ca184a005c0350e7a02dc031400180de012c005851700a200b4000800e8017017c03780e101be01dc005404b803203249b3802b005a032406280df016e01e42e08064801b028c0064009806e0022024c05f05d5003e1f6800e808b01bc41b404180de103a010c0410041010e0f180148063028c1fa4007805a00c4003403f86ca01d201cc05f014d00c65d3829f18ad00a60168038804700dc00dc02d0365006602f806f0811003e00c80888003000400d8033009a017c062840900f21b3c299800f00cd006e00d80950036008c76b808f1dbd008e00d809f016a3fda002c18f005a00a40118747006e0014011802d0052014c72280c4800b0f9c27b8013000a033c01f402380de004c02c40198046021400c40238046025c03d8ff8805301bc04e80a5031e004c9c08747059a00d405b80c48047400c048901e8033022405080b91fe9002600c928700320024098801f0026031c01480310abe0e6c9a9808d22c207b42f78022806300cc0168013018e11a421d84f100fe0de40644029805a006400f80c701a600a42378469031e10ec30682e10062012c2c5808103c600e2018c0c708d210ec006402981a619f4098855f011a16149a78023815e05ec1f780c708ca068c170806d21dd00660048013018e00b40c8818b27020064237848b093210ec2af916b03da024c1f7853700d6016c1b68d1f00460b32004c1310026031c004817d0f2608349c0801908de122c24b8499005206441f7853700b60e2436685ef013232bc114836d04920bf2014c20d02fa4a1c9a78584803f02b406e8435002603448678541003e0e9401486db03a6157c0be85b300d64d4a014c4350061007e21a80290061004e06380030026007c21a8641217e0344000802902720644022401f804e16942d580d30cf6017c019802d003e126421d918301be012412b831d08de02ac05d4027818e017c0618003006e00b4366808b0a6614f42d48043106e02a4013873900ae0b5a045c037018e017c06180030d9a022c00f843b1ba61d8a045d0a9233d01ce1f783ed015e491a036c05f0332126a02ac5c7009500c69c0818f001500a6063808d08d1007e02f802d018e022c00f8001001e126a00fc08b0196017c001802d018e1f2c86693810b120eb4007856302fa0ad402d40138a76000c065868d07c6432437c860c800700f403e80330b36007c009800300522b845378359006213a400a8baf061e2b2455586e10011000e00f803d0b3601b4009803d053e007c2cd800300fa2e9c5a7809b01821964018814300aa01ca04dc0c700be030a036c553103e04243724013803e00f403e80c7010600cc01b859b25be004c0368ab50a22039c5c3406d80fa166c1f1806d01ce2ad2036c03100d9007e0638083006e315401e80c7010600b400f829f169a2e9411f80c7010600cc56f807d19522aa461b809b047e1dd437880150b4616a409890870e1a1d3c3ca409ba0ca201424188b50802036c143841c812702342374089811240047fb809b201d0226044901d012640e2044c08f0166409a002c0890009006600c8004817702ec002406780ce0012013c027000901c6038800480eb01d4002408381060012073c3b100090396390800481c70bec00240e18dfa001206fc651000903761a4800481b30e6400240d588aa0012069c4dd000903469d5800481971f1400240c98ade0012063c4bd0009030e27380048183138c00240b1800a10a425585a508cd02ae0c783f481530e7400240a78a360012015c02b0009012e2c5804b0b05028e216800480af0014214800982fa015c3b0800502fa015c00490e280af05f405192a90c6e467c86b807700ad028e2e58569087a00d40028385016e178a04ac0ab012e01ec769408d8b16012c8524045808a025472c808d19990256055808519a901160228cd081130b3410f407f84ae467a03bc58b0dce012e037804b00ee3fa42bf853500ee012c0028537201a410481d93b3088a198c641404b800a139400285330a6e012a00dc01b20023b540518ff48037006c76e80911dcd006e00d8095203901de2998537084201660258004808b39540448e6a807f073400340318a9e0c7a015c00b09ca031c01580a30152410a017c6a90f9500ae772902f011a40b2012c1ad047e16ac018828280270304012801303990096017804501f20094082802b036500be058802f000a12fc03b8025007e04140d9403f8c520fd42be85b9082d00be058804500ee0014012864b097a01fc07c802b0b320b6c02c935303da05cc2d9818b005e00fc87783a505c2059c061822505863d5a015c0a7005613da02cc64b097a166416d81ed00b216ca03fc64b00f2)) (q (ReplayFast.packedGroup 4 0x2fc01e8aab15be32bc012400f801e00461ac800c801f00143ba88050d422b82006c00515c1001e0018005062a0c4c003803d155601a400a4009a19a10ec237818f0019001e002803314dd00061f18000800b001c01b801b00b201bc02a80050055001e00480a3001e034c01b8023007e001a007c059006e032c366800f005a013c2e08028801f003c02c80a3080e0174039400f8146011c00980c88013032c01b805900be002400785ab1f2e006402080530e65003e02c80090d9a000400880df0002017c0228505001e010a008c059007601bc06b80cf002200d403b80c500f200aa004c05900de013402f81a100121b3400e8017004e1f2c2e4804900821aa4025401d81ae0e8c028400980b216ac00c83a301623e5c0378017000a007401880090041014e029801680b3194c001c0330005013633e867b0d9900b60168070809700b41bc403d8c4600f200bc02d002d011e01681008087011c0ef4011808e105a007c1230079002e14f803c80070164007806f00fa011c041800b0022000c5a780e71699004600580110dba00f2008c0e70099000e023803d0106002c001801101ce0a7c5d34011807a0a7c5d24003808e00b41bd80830016004465480d515521dd461b80032269004600580e70085000e18781b3002a00141f180030022) (q (ReplayFast.packedGroup 2 0x1401b80030016001c051800d0c3a006c02b8aaa800f000c00280370016003430e801b0c32001c96c8aa6800f016401b8005001a0d6400d801f1592004c00380bd00c5001e2528007241d002e0028037156a001400585af159e01bc8cf400b8006001400780110016003455986a114de29f400a81e30602) (ReplayFast.packedGroup 0 0x6600dc00d8003000200e401780088007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35017 : (runProg 6 (evenMask 217) (s35017,get4 s35017 0) p35017).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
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
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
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
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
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
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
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
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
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
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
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
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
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
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4257 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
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
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [60] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [60] 0 0 (by decide))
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
  have Z6027 := (m.poolC false [3, 63] [60] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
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
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6255 := (m.poolC false [10, 33] [60] 0 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6375 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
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
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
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
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 58] [60] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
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
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 58] [60] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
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
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  intro h14 h20 h24 h43 h56 h64 h76 h80 h92 h94 h99 h102 h103 h108 h120
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have u101 := (R u109 (R u103 (R u102 Z1899 102) 103) 109)
  have good : Claims4 f s35017 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3878,(R Z7741 u108 108),(R u1 Z3 1)⟩,⟨(R Z959 u20 20),Z4799,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u102 Z1966 102),Z5614,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨Z2987,(R Z6520 u92 92),Z2987,Z2987⟩⟩,⟨⟨(R u65 Z126 65),(R (R Z4238 u56 56) u120 120),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1186,Z5220,Z1186,Z1186⟩,⟨(R (R Z2267 u12 12) u43 43),Z5845,(R (R Z2267 u12 12) u43 43),(R (R Z2267 u12 12) u43 43)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z6652 u64 64) u108 108),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u103 Z346 103),(R (R Z4408 u56 56) u120 120),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1404,(R Z5330 u20 20),Z1404,Z1404⟩,⟨(R u113 Z2507 113),Z6064,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3373,(R Z6958 u64 64),Z3373,Z3373⟩⟩,⟨⟨Z554,Z4584,Z554,Z554⟩,⟨(R u80 Z1642 80),(R (R Z5460 u56 56) u120 120),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨Z2674,Z6270,Z2674,Z2674⟩,⟨Z3633,(R Z7490 u92 92),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3994,(R Z7773 u99 99),(R u65 Z23 65)⟩,⟨Z1018,(R (R Z4834 u56 56) u120 120),Z1018,Z1018⟩,⟨Z2030,(R (R Z5668 u56 56) u120 120),Z2030,Z2030⟩,⟨Z3017,Z6554,Z3017,Z3017⟩⟩,⟨⟨(R u76 Z178 76),(R Z4276 u20 20),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R u24 (R Z1222 u20 20) 24),Z5242,(R u24 (R Z1222 u20 20) 24),(R u24 (R Z1222 u20 20) 24)⟩,⟨(R u45 (R u14 Z2333 14) 45),(R (R Z5865 u56 56) u120 120),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨(R Z3233 u64 64),(R Z6688 u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u80 Z384 80),(R (R Z4453 u56 56) u120 120),(R u80 Z384 80),(R u80 Z384 80)⟩,⟨(R u29 Z1472 29),(R Z5360 u20 20),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u49 Z2524 49),Z6106,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3456,(R Z7084 u92 92),Z3456,Z3456⟩⟩,⟨⟨Z724,(R (R (R Z4680 u43 43) u56 56) u120 120),Z724,Z724⟩,⟨(R u102 Z1750 102),Z5502,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2769,(R Z6368 u99 99),Z2769,Z2769⟩,⟨Z3710,(R Z7533 u99 99),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4028 u43 43),(R Z7816 u64 64),(R u1 Z40 1)⟩,⟨(R u93 Z1076 93),(R (R Z4864 u56 56) u120 120),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2133,Z5716,Z2133,Z2133⟩,⟨Z3043,(R Z6586 u99 99),Z3043,Z3043⟩⟩,⟨⟨(R u14 Z255 14),Z4342,(R u14 Z255 14),(R u14 Z255 14)⟩,⟨Z1317,(R (R Z5273 u56 56) u120 120),Z1317,Z1317⟩,⟨(R u109 Z2411 109),Z5990,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3300,(R Z6770 u99 99),Z3300,Z3300⟩⟩,⟨⟨Z455,(R (R Z4497 u56 56) u120 120),Z455,Z455⟩,⟨(R u29 (R u14 Z1503 14) 29),(R (R Z5405 u20 20) u43 43),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u113 Z2556 113),Z6178,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3505,(R (R Z7157 u64 64) u108 108),Z3505,Z3505⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),(R (R Z4710 u56 56) u120 120),(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨Z1822,Z5531,Z1822,Z1822⟩,⟨(R u103 Z2833 103),(R Z6400 u64 64),(R u103 Z2833 103),(R u103 Z2833 103)⟩,⟨Z3763,(R Z7588 u99 99),Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z87,Z4047,Z87,Z87⟩,⟨Z1128,(R Z5193 u20 20),Z1128,Z1128⟩,⟨Z2187,Z5772,Z2187,Z2187⟩,⟨Z3067,Z6616,Z3067,Z3067⟩⟩,⟨⟨Z308,Z4371,Z308,Z308⟩,⟨(R (R Z1359 u92 92) u94 94),(R (R Z5309 u56 56) u120 120),(R (R Z1359 u92 92) u94 94),(R (R Z1359 u92 92) u94 94)⟩,⟨(R u80 Z2476 80),Z6018,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3323,(R Z6850 u99 99),Z3323,Z3323⟩⟩,⟨⟨Z512,Z4543,Z512,Z512⟩,⟨(R u29 Z1567 29),Z5438,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2605 113),Z6224,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3575,Z7312,Z3575,Z3575⟩⟩,⟨⟨(R Z907 u20 20),Z4771,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1838,(R Z5576 u43 43),Z1838,Z1838⟩,⟨Z2963,Z6440,Z2963,Z2963⟩,⟨Z3824,(R (R Z7696 u64 64) u92 92),Z3824,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3882,Z7745,(R u1 Z8 1)⟩,⟨Z969,(R (R Z4809 u56 56) u120 120),Z969,Z969⟩,⟨(R u102 (R Z1971 u101 101) 102),(R (R Z5634 u56 56) u120 120),(R u102 (R Z1971 u101 101) 102),(R u102 (R Z1971 u101 101) 102)⟩,⟨Z2991,(R Z6528 u92 92),Z2991,Z2991⟩⟩,⟨⟨Z154,Z4244,Z154,Z154⟩,⟨Z1193,Z5224,Z1193,Z1193⟩,⟨(R u109 Z2313 109),Z5850,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3182 u64 64),Z6660,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u24 Z356 24),Z4414,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R Z1409 u92 92),(R Z5340 u20 20),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u113 Z2511 113),(R Z6074 u108 108),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3385,(R (R Z6991 u64 64) u92 92),Z3385,Z3385⟩⟩,⟨⟨Z564,Z4656,Z564,Z564⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5466,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2678,Z6282,Z2678,Z2678⟩,⟨Z3641,(R Z7500 u64 64),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4000,(R (R Z7779 u99 99) u108 108),(R u65 Z27 65)⟩,⟨(R (R Z1036 u88 88) u92 92),Z4839,(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨(R u103 (R u102 Z2058 102) 103),(R Z5693 u43 43),(R u103 (R u102 Z2058 102) 103),(R u103 (R u102 Z2058 102) 103)⟩,⟨Z3028,Z6563,Z3028,Z3028⟩⟩,⟨⟨(R u76 Z184 76),(R (R (R Z4300 u20 20) u56 56) u120 120),(R u76 Z184 76),(R u76 Z184 76)⟩,⟨(R u29 Z1266 29),Z5253,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u109 Z2356 109),(R (R Z5871 u56 56) u120 120),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3242,Z6704,Z3242,Z3242⟩⟩,⟨⟨Z392,Z4462,Z392,Z392⟩,⟨(R u93 Z1490 93),(R Z5375 u20 20),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2528 49),(R Z6128 u92 92),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3465,(R Z7088 u108 108),Z3465,Z3465⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),(R Z4688 u43 43),(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R u102 Z1756 102),Z5506,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u102 Z2779 102),(R Z6375 u108 108),(R u102 Z2779 102),(R u102 Z2779 102)⟩,⟨Z3729,Z7540,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4034 u56 56) u120 120),(R (R Z7829 u64 64) u108 108),(R u1 Z44 1)⟩,⟨(R u93 Z1088 93),(R (R Z4885 u56 56) u120 120),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z2152,Z5737,Z2152,Z2152⟩,⟨Z3047,(R Z6594 u99 99),Z3047,Z3047⟩⟩,⟨⟨(R Z270 u38 38),Z4352,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1327,(R (R Z5294 u56 56) u120 120),Z1327,Z1327⟩,⟨(R u109 (R u103 Z2422 103) 109),(R Z5995 u99 99),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3309,(R Z6809 u99 99),Z3309,Z3309⟩⟩,⟨⟨(R u14 Z476 14),Z4506,(R u14 Z476 14),(R u14 Z476 14)⟩,⟨(R u29 Z1507 29),(R Z5410 u20 20),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2576 49),(R Z6192 u92 92),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3524,(R Z7206 u99 99),Z3524,Z3524⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4715 u56 56) u120 120),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1826,(R (R Z5538 u56 56) u120 120),Z1826,Z1826⟩,⟨(R u113 Z2921 113),Z6412,(R u113 Z2921 113),(R u113 Z2921 113)⟩,⟨Z3769,(R (R Z7598 u99 99) u108 108),Z3769,Z3769⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4198,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z1145 u88 88) u94 94),(R Z5201 u20 20),(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,⟨(R (R Z2236 u99 99) u108 108),(R (R Z5779 u56 56) u120 120),(R (R Z2236 u99 99) u108 108),(R (R Z2236 u99 99) u108 108)⟩,⟨Z3080,(R Z6628 u64 64),Z3080,Z3080⟩⟩,⟨⟨Z329,Z4375,Z329,Z329⟩,⟨Z1364,(R Z5314 u20 20),Z1364,Z1364⟩,⟨(R u49 Z2490 49),(R Z6026 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3328,Z6857,Z3328,Z3328⟩⟩,⟨⟨(R (R Z535 u12 12) u43 43),Z4551,(R (R Z535 u12 12) u43 43),(R (R Z535 u12 12) u43 43)⟩,⟨(R u93 Z1581 93),Z5443,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R Z2626 u99 99),Z6242,(R Z2626 u99 99),(R Z2626 u99 99)⟩,⟨Z3586,(R (R Z7352 u64 64) u92 92),Z3586,Z3586⟩⟩,⟨⟨Z923,(R (R Z4780 u56 56) u120 120),Z923,Z923⟩,⟨Z1860,(R (R Z5582 u56 56) u120 120),Z1860,Z1860⟩,⟨Z2970,(R Z6448 u64 64),Z2970,Z2970⟩,⟨Z3852,(R (R Z7711 u64 64) u92 92),Z3852,Z3852⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3982,(R Z7751 u108 108),(R u1 Z14 1)⟩,⟨Z979,Z4816,Z979,Z979⟩,⟨(R u102 (R Z1975 u101 101) 102),Z5645,(R u102 (R Z1975 u101 101) 102),(R u102 (R Z1975 u101 101) 102)⟩,⟨Z2995,Z6538,Z2995,Z2995⟩⟩,⟨⟨(R (R Z165 u12 12) u20 20),Z4250,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨(R Z1197 u88 88),(R (R Z5231 u56 56) u120 120),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u109 Z2318 109),(R Z5854 u43 43),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3198,Z6668,Z3198,Z3198⟩⟩,⟨⟨(R u24 Z363 24),Z4428,(R u24 Z363 24),(R u24 Z363 24)⟩,⟨Z1417,(R Z5347 u20 20),Z1417,Z1417⟩,⟨(R u113 Z2515 113),Z6082,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3422,(R (R Z7021 u64 64) u108 108),Z3422,Z3422⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z4663,(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨Z1712,Z5491,Z1712,Z1712⟩,⟨(R u49 Z2682 49),(R Z6292 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3647,(R Z7520 u92 92),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4009,(R Z7789 u99 99),(R u65 Z31 65)⟩,⟨(R (R Z1040 u88 88) u92 92),Z4846,(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨(R u102 Z2067 102),Z5699,(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨Z3032,(R Z6570 u99 99),Z3032,Z3032⟩⟩,⟨⟨Z190,Z4314,Z190,Z190⟩,⟨(R u93 Z1287 93),(R Z5262 u43 43),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2361 109),Z5962,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3260,Z6715,Z3260,Z3260⟩⟩,⟨⟨Z406,Z4474,Z406,Z406⟩,⟨(R u93 Z1494 93),(R Z5380 u20 20),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2532 49),Z6138,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3491,(R Z7106 u64 64),Z3491,Z3491⟩⟩,⟨⟨(R u80 Z759 80),(R (R Z4695 u56 56) u120 120),(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R (R Z1787 u39 39) u43 43),(R Z5515 u43 43),(R (R Z1787 u39 39) u43 43),(R (R Z1787 u39 39) u43 43)⟩,⟨Z2805,Z6382,Z2805,Z2805⟩,⟨Z3735,Z7544,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4038,(R Z7841 u64 64),(R u65 Z64 65)⟩,⟨(R u24 Z1098 24),(R (R (R Z4890 u43 43) u56 56) u120 120),(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨Z2159,(R (R Z5743 u56 56) u120 120),Z2159,Z2159⟩,⟨Z3051,(R (R Z6599 u64 64) u99 99),Z3051,Z3051⟩⟩,⟨⟨Z285,Z4358,Z285,Z285⟩,⟨Z1341,(R Z5300 u43 43),Z1341,Z1341⟩,⟨(R Z2456 u64 64),(R Z6002 u108 108),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R Z3314 u120 120),(R (R Z6838 u64 64) u92 92),(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩,⟨⟨(R u76 Z488 76),Z4515,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1553,Z5418,Z1553,Z1553⟩,⟨(R u49 Z2586 49),(R Z6200 u99 99),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3550,(R Z7250 u108 108),Z3550,Z3550⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4719 u56 56) u120 120),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1830,(R (R Z5547 u56 56) u120 120),Z1830,Z1830⟩,⟨(R u113 Z2934 113),Z6420,(R u113 Z2934 113),(R u113 Z2934 113)⟩,⟨Z3797,Z7625,Z3797,Z3797⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4207,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u24 Z1149 24),(R Z5205 u20 20),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨(R (R Z2240 u99 99) u108 108),Z5786,(R (R Z2240 u99 99) u108 108),(R (R Z2240 u99 99) u108 108)⟩,⟨(R (R Z3102 u92 92) u108 108),(R Z6636 u108 108),(R (R Z3102 u92 92) u108 108),(R (R Z3102 u92 92) u108 108)⟩⟩,⟨⟨Z334,Z4395,Z334,Z334⟩,⟨Z1370,(R Z5320 u20 20),Z1370,Z1370⟩,⟨(R u49 Z2496 49),Z6034,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3341,(R Z6873 u64 64),Z3341,Z3341⟩⟩,⟨⟨(R u76 Z541 76),(R Z4567 u43 43),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u93 Z1591 93),Z5449,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R Z2652 u20 20),Z6254,(R Z2652 u20 20),(R Z2652 u20 20)⟩,⟨Z3596,(R (R Z7363 u99 99) u108 108),Z3596,Z3596⟩⟩,⟨⟨Z927,(R Z4785 u20 20),Z927,Z927⟩,⟨(R Z1867 u99 99),(R (R Z5594 u56 56) u120 120),(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨Z2976,(R (R Z6500 u92 92) u99 99),Z2976,Z2976⟩,⟨Z3857,(R (R Z7729 u64 64) u92 92),Z3857,Z3857⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3988 u20 20),Z7761,(R u65 Z19 65)⟩,⟨Z984,Z4826,Z984,Z984⟩,⟨(R u103 (R (R Z2025 u99 99) u101 101) 103),(R (R Z5659 u56 56) u120 120),(R u103 (R (R Z2025 u99 99) u101 101) 103),(R u103 (R (R Z2025 u99 99) u101 101) 103)⟩,⟨Z2999,Z6546,Z2999,Z2999⟩⟩,⟨⟨Z173,(R Z4256 u20 20),Z173,Z173⟩,⟨(R u24 Z1203 24),Z5236,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u109 Z2324 109),(R (R (R Z5859 u43 43) u56 56) u120 120),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3208 u94 94),Z6678,(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩,⟨⟨(R u24 Z372 24),Z4443,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R (R Z1437 u12 12) u20 20),(R Z5356 u20 20),(R (R Z1437 u12 12) u20 20),(R (R Z1437 u12 12) u20 20)⟩,⟨(R u113 Z2519 113),Z6094,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3430,Z7039,Z3430,Z3430⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4672,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1735 u38 38),(R Z5497 u43 43),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R Z2731 u101 101),Z6362,(R Z2731 u101 101),(R Z2731 u101 101)⟩,⟨Z3689,(R Z7524 u108 108),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4022,(R Z7797 u108 108),(R u1 Z36 1)⟩,⟨(R u29 Z1050 29),(R (R Z4855 u56 56) u120 120),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R u109 Z2116 109),(R (R Z5704 u56 56) u120 120),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z3037,(R Z6578 u99 99),Z3037,Z3037⟩⟩,⟨⟨(R u65 Z232 65),Z4322,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1304,Z5266,Z1304,Z1304⟩,⟨(R u45 Z2386 45),Z5978,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3293,(R Z6730 u64 64),Z3293,Z3293⟩⟩,⟨⟨(R u65 Z440 65),(R Z4491 u43 43),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1498 93),(R (R (R Z5399 u20 20) u56 56) u120 120),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2552 113),Z6150,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3498,(R (R Z7138 u99 99) u108 108),Z3498,Z3498⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z4702,(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨Z1818,Z5525,Z1818,Z1818⟩,⟨(R u103 Z2829 103),Z6392,(R u103 Z2829 103),(R u103 Z2829 103)⟩,⟨Z3758,(R (R Z7551 u64 64) u108 108),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4042,(R Z7848 u64 64),(R u65 Z68 65)⟩,⟨(R u24 Z1108 24),(R (R Z4900 u56 56) u120 120),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R Z2183 u108 108),Z5750,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3060,Z6606,Z3060,Z3060⟩⟩,⟨⟨(R Z294 u78 78),Z4365,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R (R Z1354 u92 92) u94 94),Z5305,(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6010,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3318,Z6842,Z3318,Z3318⟩⟩,⟨⟨(R u76 Z500 76),(R (R Z4537 u56 56) u120 120),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u29 Z1557 29),Z5429,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2590 49),Z6212,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3564,(R (R Z7277 u64 64) u108 108),Z3564,Z3564⟩⟩,⟨⟨Z901,Z4728,Z901,Z901⟩,⟨Z1834,(R (R Z5568 u56 56) u120 120),Z1834,Z1834⟩,⟨Z2952,Z6428,Z2952,Z2952⟩,⟨Z3813,(R Z7631 u64 64),Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4228,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u24 Z1157 24),Z5215,(R u24 Z1157 24),(R u24 Z1157 24)⟩,⟨Z2256,(R Z5841 u43 43),Z2256,Z2256⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z6646 u108 108),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u103 Z342 103),Z4402,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1382,(R Z5324 u20 20),Z1382,Z1382⟩,⟨(R u49 Z2500 49),Z6050,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3355,Z6893,Z3355,Z3355⟩⟩,⟨⟨(R u76 Z546 76),(R (R Z4575 u56 56) u120 120),(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u93 Z1595 93),Z5453,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2663,(R Z6260 u99 99),Z2663,Z2663⟩,⟨Z3618,(R Z7376 u64 64),Z3618,Z3618⟩⟩,⟨⟨Z933,(R (R Z4793 u20 20) u43 43),Z933,Z933⟩,⟨(R u102 Z1961 102),Z5607,(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨Z2983,(R (R Z6508 u92 92) u108 108),Z2983,Z2983⟩,⟨Z3873,(R Z7735 u99 99),Z3873,Z3873⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3879,Z7742,(R u1 Z4 1)⟩,⟨(R Z960 u20 20),Z4800,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u102 Z1967 102),Z5615,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨Z2988,(R Z6522 u92 92),Z2988,Z2988⟩⟩,⟨⟨(R u65 Z128 65),(R (R Z4239 u56 56) u120 120),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1187,Z5221,Z1187,Z1187⟩,⟨(R u45 Z2297 45),(R (R Z5847 u56 56) u120 120),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3158,Z6654,Z3158,Z3158⟩⟩,⟨⟨Z347,Z4410,Z347,Z347⟩,⟨Z1406,(R (R (R Z5336 u20 20) u56 56) u120 120),Z1406,Z1406⟩,⟨(R u113 Z2508 113),(R Z6066 u99 99),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3375,(R Z6960 u92 92),Z3375,Z3375⟩⟩,⟨⟨Z556,Z4587,Z556,Z556⟩,⟨(R (R (R Z1654 u88 88) u92 92) u94 94),Z5461,(R (R (R Z1654 u88 88) u92 92) u94 94),(R (R (R Z1654 u88 88) u92 92) u94 94)⟩,⟨(R Z2675 u120 120),Z6272,(R Z2675 u120 120),(R Z2675 u120 120)⟩,⟨Z3635,(R Z7492 u99 99),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3996,(R Z7774 u99 99),(R u65 Z24 65)⟩,⟨Z1019,Z4835,Z1019,Z1019⟩,⟨Z2048,Z5688,Z2048,Z2048⟩,⟨(R Z3020 u43 43),Z6558,(R Z3020 u43 43),(R Z3020 u43 43)⟩⟩,⟨⟨Z180,(R (R Z4292 u20 20) u43 43),Z180,Z180⟩,⟨(R (R u24 (R Z1224 u20 20) 24) u56 56),(R (R Z5243 u56 56) u120 120),(R (R u24 (R Z1224 u20 20) 24) u56 56),(R (R u24 (R Z1224 u20 20) 24) u56 56)⟩,⟨(R u45 Z2335 45),Z5866,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3234 u64 64),Z6696,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z386,(R (R Z4454 u56 56) u120 120),Z386,Z386⟩,⟨(R u29 Z1476 29),(R Z5362 u20 20),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u49 Z2525 49),Z6114,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3458,Z7085,Z3458,Z3458⟩⟩,⟨⟨Z741,(R Z4683 u43 43),Z741,Z741⟩,⟨(R u102 Z1751 102),(R (R Z5503 u56 56) u120 120),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u102 Z2770 102),Z6370,(R u102 Z2770 102),(R u102 Z2770 102)⟩,⟨Z3715,(R Z7537 u99 99),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4030,(R (R Z7822 u64 64) u108 108),(R u1 Z41 1)⟩,⟨(R u93 Z1077 93),Z4865,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2136,Z5733,Z2136,Z2136⟩,⟨Z3044,(R Z6588 u99 99),Z3044,Z3044⟩⟩,⟨⟨(R u14 Z258 14),Z4343,(R u14 Z258 14),(R u14 Z258 14)⟩,⟨Z1321,Z5274,Z1321,Z1321⟩,⟨(R u109 (R u103 Z2419 103) 109),Z5991,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3302,(R Z6778 u64 64),Z3302,Z3302⟩⟩,⟨⟨Z459,(R (R Z4498 u56 56) u120 120),Z459,Z459⟩,⟨(R u29 Z1504 29),(R (R Z5406 u20 20) u43 43),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2557 113),Z6180,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3506,Z7165,Z3506,Z3506⟩⟩,⟨⟨(R u80 (R Z827 u78 78) 80),(R (R Z4711 u56 56) u120 120),(R u80 (R Z827 u78 78) 80),(R u80 (R Z827 u78 78) 80)⟩,⟨Z1823,Z5532,Z1823,Z1823⟩,⟨(R Z2835 u120 120),(R Z6406 u92 92),(R Z2835 u120 120),(R Z2835 u120 120)⟩,⟨Z3764,Z7589,Z3764,Z3764⟩⟩⟩,⟨⟨⟨Z88,(R Z4190 u20 20),Z88,Z88⟩,⟨Z1140,(R Z5194 u20 20),Z1140,Z1140⟩,⟨(R Z2188 u108 108),Z5773,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3068,Z6618,Z3068,Z3068⟩⟩,⟨⟨Z314,Z4372,Z314,Z314⟩,⟨Z1360,Z5311,Z1360,Z1360⟩,⟨(R u80 Z2477 80),Z6020,(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3324,(R Z6853 u99 99),Z3324,Z3324⟩⟩,⟨⟨Z524,Z4545,Z524,Z524⟩,⟨(R u29 Z1568 29),(R (R Z5439 u56 56) u120 120),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2612 113),Z6228,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3581,(R Z7313 u108 108),Z3581,Z3581⟩⟩,⟨⟨Z920,Z4773,Z920,Z920⟩,⟨Z1842,(R (R Z5577 u56 56) u120 120),Z1842,Z1842⟩,⟨Z2965,Z6442,Z2965,Z2965⟩,⟨Z3830,(R (R Z7697 u92 92) u99 99),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3883,Z7746,(R u1 Z9 1)⟩,⟨Z970,Z4810,Z970,Z970⟩,⟨(R u102 (R Z1972 u101 101) 102),(R (R (R Z5639 u43 43) u56 56) u120 120),(R u102 (R Z1972 u101 101) 102),(R u102 (R Z1972 u101 101) 102)⟩,⟨Z2992,(R (R Z6532 u64 64) u92 92),Z2992,Z2992⟩⟩,⟨⟨(R (R Z162 u12 12) u20 20),Z4246,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z1194,Z5228,Z1194,Z1194⟩,⟨(R u109 Z2314 109),Z5851,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3183,Z6662,Z3183,Z3183⟩⟩,⟨⟨Z357,Z4418,Z357,Z357⟩,⟨(R Z1410 u92 92),(R Z5341 u20 20),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u113 Z2512 113),(R Z6076 u108 108),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3412,(R (R Z7002 u99 99) u108 108),Z3412,Z3412⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R (R Z4657 u56 56) u120 120),(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5469 u56 56) u120 120),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2679 u120 120),Z6284,(R Z2679 u120 120),(R Z2679 u120 120)⟩,⟨Z3642,(R (R Z7513 u92 92) u99 99),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4002,(R (R Z7780 u99 99) u108 108),(R u65 Z28 65)⟩,⟨(R (R Z1037 u88 88) u92 92),Z4842,(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨(R u103 (R u102 Z2060 102) 103),(R (R (R Z5694 u43 43) u56 56) u120 120),(R u103 (R u102 Z2060 102) 103),(R u103 (R u102 Z2060 102) 103)⟩,⟨Z3029,Z6564,Z3029,Z3029⟩⟩,⟨⟨(R u76 Z185 76),(R Z4308 u20 20),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1278,(R (R Z5254 u56 56) u120 120),Z1278,Z1278⟩,⟨(R u109 (R u102 Z2357 102) 109),Z5954,(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,⟨Z3243,(R Z6708 u64 64),Z3243,Z3243⟩⟩,⟨⟨(R u80 Z394 80),Z4463,(R u80 Z394 80),(R u80 Z394 80)⟩,⟨(R u93 Z1491 93),(R (R Z5376 u20 20) u43 43),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2529 49),Z6130,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3467,Z7089,Z3467,Z3467⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),(R Z4691 u43 43),(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R u102 Z1757 102),Z5507,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u102 Z2780 102),(R Z6376 u108 108),(R u102 Z2780 102),(R u102 Z2780 102)⟩,⟨Z3730,Z7541,Z3730,Z3730⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4035 u56 56) u120 120),(R (R Z7831 u64 64) u108 108),(R u1 Z45 1)⟩,⟨Z1091,Z4886,Z1091,Z1091⟩,⟨Z2156,(R (R (R Z5739 u43 43) u56 56) u120 120),Z2156,Z2156⟩,⟨Z3048,(R Z6595 u99 99),Z3048,Z3048⟩⟩,⟨⟨Z276,(R (R Z4354 u56 56) u120 120),Z276,Z276⟩,⟨Z1328,Z5296,Z1328,Z1328⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z5996 u99 99),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨(R Z3311 u120 120),(R Z6817 u64 64),(R Z3311 u120 120),(R Z3311 u120 120)⟩⟩,⟨⟨(R u14 Z477 14),Z4508,(R u14 Z477 14),(R u14 Z477 14)⟩,⟨(R u29 (R u14 Z1508 14) 29),(R (R (R Z5412 u20 20) u56 56) u120 120),(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u49 Z2577 49),Z6194,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3545,Z7207,Z3545,Z3545⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4716 u56 56) u120 120),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1827,Z5541,Z1827,Z1827⟩,⟨(R u113 Z2927 113),(R Z6414 u99 99),(R u113 Z2927 113),(R u113 Z2927 113)⟩,⟨Z3773,(R (R Z7604 u64 64) u99 99),Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4202,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1146 u94 94),(R (R Z5202 u20 20) u43 43),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨(R (R Z2237 u99 99) u108 108),(R (R Z5783 u56 56) u120 120),(R (R Z2237 u99 99) u108 108),(R (R Z2237 u99 99) u108 108)⟩,⟨Z3083,(R Z6630 u108 108),Z3083,Z3083⟩⟩,⟨⟨(R u103 Z330 103),Z4381,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1365,(R Z5315 u20 20),Z1365,Z1365⟩,⟨(R u49 Z2492 49),(R Z6027 u64 64),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3331,(R Z6862 u64 64),Z3331,Z3331⟩⟩,⟨⟨(R (R Z536 u12 12) u43 43),Z4563,(R (R Z536 u12 12) u43 43),(R (R Z536 u12 12) u43 43)⟩,⟨(R u93 Z1582 93),Z5444,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2628,Z6244,Z2628,Z2628⟩,⟨Z3589,Z7354,Z3589,Z3589⟩⟩,⟨⟨Z924,Z4781,Z924,Z924⟩,⟨Z1863,(R (R Z5583 u56 56) u120 120),Z1863,Z1863⟩,⟨Z2972,(R Z6494 u92 92),Z2972,Z2972⟩,⟨Z3854,(R (R (R Z7717 u64 64) u92 92) u108 108),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z3985 u20 20),(R Z7752 u108 108),(R u1 Z15 1)⟩,⟨Z980,(R Z4820 u43 43),Z980,Z980⟩,⟨(R u103 Z2013 103),(R (R Z5647 u56 56) u120 120),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2996,Z6540,Z2996,Z2996⟩⟩,⟨⟨(R (R Z166 u12 12) u20 20),Z4252,(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨(R Z1198 u88 88),Z5232,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u109 Z2320 109),(R Z5855 u43 43),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3205,(R Z6672 u64 64),Z3205,Z3205⟩⟩,⟨⟨(R u24 Z365 24),Z4430,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1420,(R (R (R Z5348 u20 20) u56 56) u120 120),Z1420,Z1420⟩,⟨(R u113 Z2516 113),Z6084,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3424,Z7029,Z3424,Z3424⟩⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),Z4664,(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨Z1727,Z5492,Z1727,Z1727⟩,⟨(R u49 Z2688 49),Z6350,(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3649,(R (R Z7521 u64 64) u92 92),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4010,(R (R Z7790 u64 64) u99 99),(R u65 Z32 65)⟩,⟨(R (R Z1041 u88 88) u92 92),Z4847,(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨(R u102 Z2069 102),Z5700,(R u102 Z2069 102),(R u102 Z2069 102)⟩,⟨Z3033,(R Z6572 u99 99),Z3033,Z3033⟩⟩,⟨⟨Z194,Z4318,Z194,Z194⟩,⟨(R u93 Z1292 93),Z5263,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 (R u102 Z2363 102) 109),Z5966,(R u109 (R u102 Z2363 102) 109),(R u109 (R u102 Z2363 102) 109)⟩,⟨Z3261,Z6718,Z3261,Z3261⟩⟩,⟨⟨(R u1 Z408 1),Z4475,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1495 93),(R Z5381 u20 20),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2549 113),(R Z6142 u108 108),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3493,(R (R Z7127 u64 64) u92 92),Z3493,Z3493⟩⟩,⟨⟨Z776,(R (R Z4696 u56 56) u120 120),Z776,Z776⟩,⟨(R Z1788 u39 39),(R (R Z5517 u56 56) u120 120),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R (R Z2810 u39 39) u56 56),Z6384,(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩,⟨Z3739,(R Z7545 u64 64),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4039,Z7844,(R u65 Z65 65)⟩,⟨(R u24 Z1099 24),(R (R Z4894 u56 56) u120 120),(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨Z2171,(R (R Z5747 u56 56) u120 120),Z2171,Z2171⟩,⟨Z3052,(R (R Z6600 u64 64) u99 99),Z3052,Z3052⟩⟩,⟨⟨(R u102 Z286 102),Z4360,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1342,(R Z5302 u43 43),Z1342,Z1342⟩,⟨(R Z2457 u16 16),(R Z6004 u108 108),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R Z3315 u120 120),(R Z6839 u99 99),(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨(R u76 Z489 76),Z4527,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u29 Z1554 29),Z5419,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2587 49),(R Z6206 u108 108),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3553,(R (R Z7258 u99 99) u108 108),Z3553,Z3553⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4720 u56 56) u120 120),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1831,Z5549,Z1831,Z1831⟩,⟨(R u113 Z2939 113),(R Z6422 u108 108),(R u113 Z2939 113),(R u113 Z2939 113)⟩,⟨Z3799,(R Z7626 u64 64),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4211,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u24 Z1151 24),(R Z5206 u20 20),(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨(R Z2241 u99 99),Z5787,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R (R Z3103 u92 92) u108 108),(R Z6638 u108 108),(R (R Z3103 u92 92) u108 108),(R (R Z3103 u92 92) u108 108)⟩⟩,⟨⟨(R u103 Z336 103),(R Z4397 u43 43),(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1375,(R (R Z5321 u20 20) u43 43),Z1375,Z1375⟩,⟨(R u49 Z2497 49),Z6038,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3351,Z6876,Z3351,Z3351⟩⟩,⟨⟨(R u76 Z542 76),(R Z4568 u43 43),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u93 Z1592 93),(R (R Z5450 u56 56) u120 120),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R (R Z2653 u20 20) u56 56),Z6255,(R (R Z2653 u20 20) u56 56),(R (R Z2653 u20 20) u56 56)⟩,⟨Z3613,(R (R Z7369 u64 64) u99 99),Z3613,Z3613⟩⟩,⟨⟨Z930,(R Z4787 u20 20),Z930,Z930⟩,⟨(R (R Z1868 u99 99) u108 108),Z5601,(R (R Z1868 u99 99) u108 108),(R (R Z1868 u99 99) u108 108)⟩,⟨Z2978,(R Z6502 u92 92),Z2978,Z2978⟩,⟨Z3861,(R (R Z7731 u64 64) u92 92),Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3990,(R Z7767 u64 64),(R u65 Z20 65)⟩,⟨Z985,Z4827,Z985,Z985⟩,⟨(R u103 (R (R Z2026 u99 99) u101 101) 103),Z5661,(R u103 (R (R Z2026 u99 99) u101 101) 103),(R u103 (R (R Z2026 u99 99) u101 101) 103)⟩,⟨Z3000,Z6548,Z3000,Z3000⟩⟩,⟨⟨Z174,(R Z4257 u20 20),Z174,Z174⟩,⟨(R u24 Z1204 24),Z5237,(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨(R u109 (R Z2328 u101 101) 109),(R Z5861 u43 43),(R u109 (R Z2328 u101 101) 109),(R u109 (R Z2328 u101 101) 109)⟩,⟨(R Z3209 u94 94),Z6680,(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨Z380,(R Z4447 u43 43),Z380,Z380⟩,⟨(R (R Z1438 u12 12) u20 20),(R (R Z5357 u20 20) u43 43),(R (R Z1438 u12 12) u20 20),(R (R Z1438 u12 12) u20 20)⟩,⟨(R u113 Z2521 113),(R Z6098 u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3451,Z7045,Z3451,Z3451⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),(R Z4676 u43 43),(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨Z1736,(R (R Z5499 u56 56) u120 120),Z1736,Z1736⟩,⟨Z2734,Z6364,Z2734,Z2734⟩,⟨Z3691,(R Z7530 u64 64),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4023,(R (R Z7802 u64 64) u108 108),(R u1 Z37 1)⟩,⟨(R u29 Z1051 29),Z4858,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R u109 Z2121 109),Z5710,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z3038,(R Z6580 u99 99),Z3038,Z3038⟩⟩,⟨⟨(R Z244 u101 101),Z4330,(R Z244 u101 101),(R Z244 u101 101)⟩,⟨Z1307,Z5267,Z1307,Z1307⟩,⟨(R u45 Z2398 45),Z5980,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3294,Z6740,Z3294,Z3294⟩⟩,⟨⟨(R u65 Z441 65),(R Z4492 u43 43),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R u93 Z1499 93) u94 94),(R Z5400 u20 20),(R (R u93 Z1499 93) u94 94),(R (R u93 Z1499 93) u94 94)⟩,⟨(R u113 Z2553 113),Z6154,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3500,(R (R Z7144 u64 64) u99 99),Z3500,Z3500⟩⟩,⟨⟨(R u80 Z813 80),Z4704,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨Z1819,(R Z5526 u43 43),Z1819,Z1819⟩,⟨(R u103 Z2830 103),Z6394,(R u103 Z2830 103),(R u103 Z2830 103)⟩,⟨Z3759,Z7559,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4043,Z7849,(R u65 Z69 65)⟩,⟨(R u24 Z1111 24),Z4901,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R Z2184 u108 108),Z5751,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3061,Z6608,Z3061,Z3061⟩⟩,⟨⟨Z300,Z4366,Z300,Z300⟩,⟨(R (R Z1355 u92 92) u94 94),Z5306,(R (R Z1355 u92 92) u94 94),(R (R Z1355 u92 92) u94 94)⟩,⟨(R (R Z2461 u16 16) u64 64),Z6012,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3319,(R Z6847 u64 64),Z3319,Z3319⟩⟩,⟨⟨(R u76 Z501 76),(R (R Z4538 u56 56) u120 120),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u29 Z1564 29),Z5430,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2591 49),Z6214,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3566,Z7285,Z3566,Z3566⟩⟩,⟨⟨(R Z904 u20 20),Z4730,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1835,Z5571,Z1835,Z1835⟩,⟨Z2958,Z6430,Z2958,Z2958⟩,⟨Z3818,(R (R Z7688 u92 92) u99 99),Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4231 u43 43),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u24 Z1158 24),Z5217,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z2259,(R Z5842 u43 43),Z2259,Z2259⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z6648 u108 108),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z343,(R (R Z4405 u56 56) u120 120),Z343,Z343⟩,⟨Z1386,(R Z5325 u20 20),Z1386,Z1386⟩,⟨(R u49 Z2502 49),(R Z6058 u92 92),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3357,Z6903,Z3357,Z3357⟩⟩,⟨⟨(R u76 Z547 76),(R (R Z4576 u56 56) u120 120),(R u76 Z547 76),(R u76 Z547 76)⟩,⟨Z1606,Z5454,Z1606,Z1606⟩,⟨Z2664,Z6262,Z2664,Z2664⟩,⟨Z3619,(R (R Z7382 u64 64) u108 108),Z3619,Z3619⟩⟩,⟨⟨Z934,(R (R (R Z4795 u20 20) u56 56) u120 120),Z934,Z934⟩,⟨(R u102 Z1962 102),Z5610,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨Z2984,(R Z6512 u92 92),Z2984,Z2984⟩,⟨Z3874,(R Z7738 u99 99),Z3874,Z3874⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3880,Z7743,(R u1 Z5 1)⟩,⟨Z967,Z4803,Z967,Z967⟩,⟨(R u102 Z1968 102),Z5616,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z2989,(R Z6524 u92 92),Z2989,Z2989⟩⟩,⟨⟨(R Z139 u99 99),(R (R Z4240 u56 56) u120 120),(R Z139 u99 99),(R Z139 u99 99)⟩,⟨Z1190,Z5222,Z1190,Z1190⟩,⟨(R u45 Z2302 45),(R (R Z5848 u56 56) u120 120),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R Z3180 u64 64),Z6656,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z353,Z4411,Z353,Z353⟩,⟨(R Z1407 u92 92),(R Z5338 u20 20),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u113 Z2509 113),(R Z6068 u99 99),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3378,(R Z6970 u64 64),Z3378,Z3378⟩⟩,⟨⟨Z557,(R Z4651 u43 43),Z557,Z557⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5462,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2676 u120 120),Z6274,(R Z2676 u120 120),(R Z2676 u120 120)⟩,⟨Z3637,Z7493,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3998,(R (R Z7775 u64 64) u99 99),(R u65 Z25 65)⟩,⟨Z1025,Z4836,Z1025,Z1025⟩,⟨(R (R (R Z2053 u38 38) u39 39) u56 56),(R (R Z5689 u56 56) u120 120),(R (R (R Z2053 u38 38) u39 39) u56 56),(R (R (R Z2053 u38 38) u39 39) u56 56)⟩,⟨(R Z3023 u43 43),Z6560,(R Z3023 u43 43),(R Z3023 u43 43)⟩⟩,⟨⟨(R u76 Z181 76),(R Z4296 u20 20),(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1254,Z5246,Z1254,Z1254⟩,⟨(R u45 (R u14 Z2336 14) 45),(R (R Z5869 u56 56) u120 120),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨(R Z3235 u64 64),(R Z6698 u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u80 Z388 80),(R (R Z4455 u56 56) u120 120),(R u80 Z388 80),(R u80 Z388 80)⟩,⟨(R u29 (R Z1483 u13 13) 29),(R Z5368 u20 20),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u49 Z2526 49),Z6118,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3460,(R Z7086 u99 99),Z3460,Z3460⟩⟩,⟨⟨(R (R Z745 u13 13) u16 16),(R Z4684 u43 43),(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨Z1753,(R (R Z5504 u56 56) u120 120),Z1753,Z1753⟩,⟨(R u102 Z2777 102),Z6372,(R u102 Z2777 102),(R u102 Z2777 102)⟩,⟨Z3725,(R (R Z7538 u64 64) u99 99),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4032,(R Z7825 u108 108),(R u1 Z42 1)⟩,⟨(R u93 Z1082 93),Z4866,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z2150,(R (R Z5734 u56 56) u120 120),Z2150,Z2150⟩,⟨Z3045,(R Z6590 u99 99),Z3045,Z3045⟩⟩,⟨⟨(R u14 Z261 14),(R Z4345 u43 43),(R u14 Z261 14),(R u14 Z261 14)⟩,⟨Z1322,Z5275,Z1322,Z1322⟩,⟨(R u109 Z2420 109),Z5992,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3303,Z6798,Z3303,Z3303⟩⟩,⟨⟨(R u14 Z465 14),(R (R Z4499 u56 56) u120 120),(R u14 Z465 14),(R u14 Z465 14)⟩,⟨(R u29 Z1505 29),(R (R Z5407 u20 20) u43 43),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2558 113),Z6182,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3517,Z7168,Z3517,Z3517⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4712 u56 56) u120 120),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1824,Z5535,Z1824,Z1824⟩,⟨Z2893,(R Z6408 u92 92),Z2893,Z2893⟩,⟨Z3765,(R Z7590 u108 108),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4194,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R Z1142 u88 88) u94 94),(R Z5197 u20 20),(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,⟨Z2231,(R (R (R Z5775 u43 43) u56 56) u120 120),Z2231,Z2231⟩,⟨Z3072,Z6622,Z3072,Z3072⟩⟩,⟨⟨Z317,Z4373,Z317,Z317⟩,⟨Z1362,Z5312,Z1362,Z1362⟩,⟨(R u80 Z2481 80),Z6022,(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3325,(R (R Z6855 u64 64) u99 99),Z3325,Z3325⟩⟩,⟨⟨Z529,Z4548,Z529,Z529⟩,⟨(R u29 Z1569 29),Z5441,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2614 113),(R Z6232 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3582,(R Z7319 u64 64),Z3582,Z3582⟩⟩,⟨⟨Z921,Z4774,Z921,Z921⟩,⟨Z1856,Z5578,Z1856,Z1856⟩,⟨Z2968,Z6444,Z2968,Z2968⟩,⟨Z3843,(R (R (R Z7698 u92 92) u99 99) u108 108),Z3843,Z3843⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3885,(R Z7747 u64 64),(R u1 Z11 1)⟩,⟨Z971,Z4811,Z971,Z971⟩,⟨(R u102 (R Z1973 u101 101) 102),(R (R Z5643 u56 56) u120 120),(R u102 (R Z1973 u101 101) 102),(R u102 (R Z1973 u101 101) 102)⟩,⟨Z2993,(R Z6534 u99 99),Z2993,Z2993⟩⟩,⟨⟨(R Z163 u12 12),Z4247,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R Z1195 u88 88),(R Z5229 u43 43),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u109 Z2316 109),Z5852,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3195,Z6664,Z3195,Z3195⟩⟩,⟨⟨(R u24 Z359 24),Z4423,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R Z1411 u92 92),(R Z5342 u20 20),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u113 Z2513 113),Z6078,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3413,(R (R Z7008 u64 64) u99 99),Z3413,Z3413⟩⟩,⟨⟨(R u76 Z593 76),(R (R Z4659 u56 56) u120 120),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5470,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2680 u120 120),Z6286,(R Z2680 u120 120),(R Z2680 u120 120)⟩,⟨Z3644,(R Z7514 u92 92),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4003,(R (R (R Z7781 u64 64) u99 99) u108 108),(R u65 Z29 65)⟩,⟨(R Z1038 u88 88),(R Z4843 u43 43),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u103 Z2061 103),(R Z5695 u43 43),(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z3030,(R Z6566 u64 64),Z3030,Z3030⟩⟩,⟨⟨Z186,(R Z4310 u20 20),Z186,Z186⟩,⟨(R u93 Z1281 93),Z5257,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2358 109),Z5956,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3244,(R Z6712 u64 64),Z3244,Z3244⟩⟩,⟨⟨(R u80 Z397 80),Z4466,(R u80 Z397 80),(R u80 Z397 80)⟩,⟨(R u93 Z1492 93),(R (R (R Z5378 u20 20) u56 56) u120 120),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2530 49),(R Z6134 u99 99),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3488,Z7091,Z3488,Z3488⟩⟩,⟨⟨(R u80 Z755 80),(R (R Z4693 u56 56) u120 120),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1762,Z5508,Z1762,Z1762⟩,⟨(R Z2782 u120 120),Z6378,(R Z2782 u120 120),(R Z2782 u120 120)⟩,⟨Z3732,Z7542,Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4036 u56 56) u120 120),(R (R Z7832 u64 64) u108 108),(R u65 Z62 65)⟩,⟨Z1095,Z4887,Z1095,Z1095⟩,⟨Z2157,(R Z5740 u43 43),Z2157,Z2157⟩,⟨Z3049,(R Z6596 u99 99),Z3049,Z3049⟩⟩,⟨⟨(R u102 Z277 102),(R (R Z4356 u56 56) u120 120),(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1329,Z5297,Z1329,Z1329⟩,⟨(R u109 Z2424 109),Z5998,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨(R Z3312 u120 120),(R (R Z6830 u92 92) u99 99),(R Z3312 u120 120),(R Z3312 u120 120)⟩⟩,⟨⟨(R u14 Z478 14),Z4510,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R u29 Z1509 29),(R (R (R Z5413 u20 20) u56 56) u120 120),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2578 49),Z6196,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3546,(R Z7208 u108 108),Z3546,Z3546⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4717 u56 56) u120 120),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1828,Z5544,Z1828,Z1828⟩,⟨(R u113 Z2928 113),(R Z6416 u99 99),(R u113 Z2928 113),(R u113 Z2928 113)⟩,⟨Z3793,(R Z7611 u64 64),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4203,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R (R Z1147 u88 88) u94 94),(R Z5203 u20 20),(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,⟨(R Z2238 u108 108),(R (R Z5784 u56 56) u120 120),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3089,(R Z6632 u108 108),Z3089,Z3089⟩⟩,⟨⟨Z332,Z4384,Z332,Z332⟩,⟨Z1368,(R Z5316 u20 20),Z1368,Z1368⟩,⟨(R u49 Z2493 49),(R Z6028 u64 64),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3337,(R Z6863 u108 108),Z3337,Z3337⟩⟩,⟨⟨(R (R Z537 u12 12) u43 43),Z4564,(R (R Z537 u12 12) u43 43),(R (R Z537 u12 12) u43 43)⟩,⟨(R u93 Z1583 93),Z5447,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R (R Z2650 u20 20) u56 56),(R Z6250 u92 92),(R (R Z2650 u20 20) u56 56),(R (R Z2650 u20 20) u56 56)⟩,⟨Z3591,(R Z7355 u108 108),Z3591,Z3591⟩⟩,⟨⟨Z925,Z4782,Z925,Z925⟩,⟨(R (R Z1865 u99 99) u108 108),Z5591,(R (R Z1865 u99 99) u108 108),(R (R Z1865 u99 99) u108 108)⟩,⟨Z2973,(R Z6496 u92 92),Z2973,Z2973⟩,⟨Z3855,(R Z7725 u92 92),Z3855,Z3855⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z3986 u20 20),(R (R Z7753 u64 64) u108 108),(R u1 Z16 1)⟩,⟨Z981,(R (R Z4822 u56 56) u120 120),Z981,Z981⟩,⟨(R u103 Z2023 103),(R (R Z5648 u56 56) u120 120),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2997,(R Z6542 u108 108),Z2997,Z2997⟩⟩,⟨⟨(R (R Z167 u12 12) u20 20),(R Z4254 u20 20),(R (R Z167 u12 12) u20 20),(R (R Z167 u12 12) u20 20)⟩,⟨(R Z1199 u88 88),Z5233,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u109 Z2321 109),(R (R (R Z5857 u43 43) u56 56) u120 120),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3206 u94 94),Z6674,(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩,⟨⟨Z366,Z4431,Z366,Z366⟩,⟨Z1426,(R Z5349 u20 20),Z1426,Z1426⟩,⟨(R u113 Z2517 113),Z6086,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3425,(R Z7030 u64 64),Z3425,Z3425⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4668,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R Z1733 u38 38),Z5493,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u113 Z2708 113),Z6352,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3651,(R Z7522 u99 99),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4011,(R (R Z7793 u64 64) u99 99),(R u65 Z34 65)⟩,⟨Z1042,Z4849,Z1042,Z1042⟩,⟨(R u109 Z2110 109),(R (R Z5702 u56 56) u120 120),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z3034,(R (R Z6574 u99 99) u108 108),Z3034,Z3034⟩⟩,⟨⟨(R u1 Z195 1),Z4319,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1293 93),(R (R Z5264 u56 56) u120 120),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2382,Z5974,Z2382,Z2382⟩,⟨Z3263,(R Z6720 u92 92),Z3263,Z3263⟩⟩,⟨⟨(R u1 Z420 1),Z4476,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u93 Z1496 93),(R (R Z5397 u20 20) u43 43),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2550 113),Z6146,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3495,Z7129,Z3495,Z3495⟩⟩,⟨⟨(R u80 (R u76 Z808 76) 80),Z4698,(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,⟨(R Z1789 u43 43),Z5520,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u103 Z2827 103),Z6386,(R u103 Z2827 103),(R u103 Z2827 103)⟩,⟨Z3741,(R Z7546 u108 108),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4040,Z7846,(R u65 Z66 65)⟩,⟨Z1105,(R (R Z4898 u56 56) u120 120),Z1105,Z1105⟩,⟨Z2180,(R (R Z5748 u56 56) u120 120),Z2180,Z2180⟩,⟨Z3055,(R Z6602 u108 108),Z3055,Z3055⟩⟩,⟨⟨(R u102 Z289 102),Z4362,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1343,(R (R Z5303 u56 56) u120 120),Z1343,Z1343⟩,⟨(R (R Z2458 u16 16) u64 64),Z6006,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R Z3316 u120 120),Z6840,(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩,⟨⟨Z495,(R Z4531 u43 43),Z495,Z495⟩,⟨(R u29 Z1555 29),(R Z5425 u43 43),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2588 49),(R Z6208 u108 108),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3555,(R (R Z7264 u64 64) u99 99),Z3555,Z3555⟩⟩,⟨⟨Z883,Z4724,Z883,Z883⟩,⟨Z1832,Z5550,Z1832,Z1832⟩,⟨Z2942,(R Z6424 u108 108),Z2942,Z2942⟩,⟨Z3800,(R Z7629 u64 64),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4215,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u24 Z1154 24),(R Z5207 u20 20),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z2253,Z5788,Z2253,Z2253⟩,⟨(R (R Z3104 u92 92) u108 108),(R Z6640 u108 108),(R (R Z3104 u92 92) u108 108),(R (R Z3104 u92 92) u108 108)⟩⟩,⟨⟨Z340,(R Z4399 u43 43),Z340,Z340⟩,⟨Z1376,(R Z5322 u20 20),Z1376,Z1376⟩,⟨(R u49 Z2498 49),Z6046,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3352,(R Z6877 u64 64),Z3352,Z3352⟩⟩,⟨⟨(R u76 Z544 76),(R (R Z4573 u56 56) u120 120),(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u93 Z1593 93),Z5451,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R (R Z2654 u20 20) u56 56),Z6256,(R (R Z2654 u20 20) u56 56),(R (R Z2654 u20 20) u56 56)⟩,⟨Z3614,(R Z7370 u108 108),Z3614,Z3614⟩⟩,⟨⟨Z931,(R Z4789 u20 20),Z931,Z931⟩,⟨(R (R Z1869 u99 99) u108 108),(R Z5602 u43 43),(R (R Z1869 u99 99) u108 108),(R (R Z1869 u99 99) u108 108)⟩,⟨Z2979,(R Z6504 u92 92),Z2979,Z2979⟩,⟨Z3866,(R Z7733 u99 99),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3991,(R (R Z7769 u99 99) u108 108),(R u65 Z21 65)⟩,⟨Z986,Z4828,Z986,Z986⟩,⟨(R u103 (R Z2027 u101 101) 103),Z5662,(R u103 (R Z2027 u101 101) 103),(R u103 (R Z2027 u101 101) 103)⟩,⟨Z3006,Z6550,Z3006,Z3006⟩⟩,⟨⟨(R u76 Z175 76),(R Z4258 u20 20),(R u76 Z175 76),(R u76 Z175 76)⟩,⟨(R u24 Z1209 24),Z5240,(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨(R u45 Z2330 45),(R (R Z5863 u56 56) u120 120),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3211,Z6682,Z3211,Z3211⟩⟩,⟨⟨(R u80 Z381 80),Z4450,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨(R (R Z1439 u12 12) u20 20),(R Z5358 u20 20),(R (R Z1439 u12 12) u20 20),(R (R Z1439 u12 12) u20 20)⟩,⟨Z2522,(R Z6100 u64 64),Z2522,Z2522⟩,⟨Z3452,Z7054,Z3452,Z3452⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R (R Z4677 u43 43) u56 56) u120 120),(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R Z1737 u38 38),Z5500,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R (R Z2757 u38 38) u56 56),(R Z6366 u99 99),(R (R Z2757 u38 38) u56 56),(R (R Z2757 u38 38) u56 56)⟩,⟨Z3692,(R Z7531 u99 99),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4026 u43 43),(R Z7807 u64 64),(R u1 Z38 1)⟩,⟨Z1065,Z4861,Z1065,Z1065⟩,⟨(R u109 Z2122 109),(R (R Z5713 u56 56) u120 120),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3041,(R Z6582 u99 99),Z3041,Z3041⟩⟩,⟨⟨Z247,Z4331,Z247,Z247⟩,⟨Z1310,Z5270,Z1310,Z1310⟩,⟨(R u109 Z2409 109),(R Z5986 u92 92),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3296,(R Z6763 u64 64),Z3296,Z3296⟩⟩,⟨⟨(R u65 Z446 65),Z4494,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1501 29),(R (R Z5403 u20 20) u43 43),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2554 113),Z6156,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3501,(R Z7145 u108 108),Z3501,Z3501⟩⟩,⟨⟨(R u80 (R u76 Z820 76) 80),Z4706,(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,⟨Z1820,Z5527,Z1820,Z1820⟩,⟨Z2831,Z6396,Z2831,Z2831⟩,⟨Z3761,(R Z7560 u64 64),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4044,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1114,Z4902,Z1114,Z1114⟩,⟨(R Z2185 u108 108),Z5752,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3062,Z6610,Z3062,Z3062⟩⟩,⟨⟨Z302,Z4368,Z302,Z302⟩,⟨(R (R Z1356 u92 92) u94 94),(R (R Z5307 u56 56) u120 120),(R (R Z1356 u92 92) u94 94),(R (R Z1356 u92 92) u94 94)⟩,⟨(R u80 Z2470 80),Z6014,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3320,(R Z6848 u99 99),Z3320,Z3320⟩⟩,⟨⟨Z505,(R (R Z4539 u56 56) u120 120),Z505,Z505⟩,⟨(R u29 Z1565 29),Z5433,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2602 113),Z6216,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3569,(R Z7291 u64 64),Z3569,Z3569⟩⟩,⟨⟨(R Z905 u20 20),Z4731,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1836,(R (R (R Z5573 u43 43) u56 56) u120 120),Z1836,Z1836⟩,⟨Z2959,Z6432,Z2959,Z2959⟩,⟨Z3821,(R Z7689 u92 92),Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4232 u43 43),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1161,(R (R Z5218 u56 56) u120 120),Z1161,Z1161⟩,⟨(R (R Z2265 u12 12) u43 43),(R (R Z5843 u56 56) u120 120),(R (R Z2265 u12 12) u43 43),(R (R Z2265 u12 12) u43 43)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z6650 u64 64) u108 108),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u103 Z344 103),(R (R Z4406 u56 56) u120 120),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1401,(R Z5326 u20 20),Z1401,Z1401⟩,⟨(R u49 Z2505 49),(R Z6060 u92 92),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3359,(R Z6931 u64 64),Z3359,Z3359⟩⟩,⟨⟨(R u76 Z548 76),Z4579,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u24 Z1617 24),Z5457,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨Z2668,(R Z6266 u108 108),Z2668,Z2668⟩,⟨Z3620,Z7390,Z3620,Z3620⟩⟩,⟨⟨Z936,(R Z4796 u20 20),Z936,Z936⟩,⟨(R u102 Z1963 102),(R Z5611 u43 43),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨Z2985,(R Z6514 u92 92),Z2985,Z2985⟩,⟨Z3875,(R Z7739 u99 99),Z3875,Z3875⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3881,Z7744,(R u1 Z7 1)⟩,⟨Z968,Z4806,Z968,Z968⟩,⟨(R u102 Z1969 102),Z5633,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2990,(R Z6526 u92 92),Z2990,Z2990⟩⟩,⟨⟨Z141,Z4243,Z141,Z141⟩,⟨Z1192,Z5223,Z1192,Z1192⟩,⟨(R u45 (R Z2312 u13 13) 45),(R (R Z5849 u56 56) u120 120),(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨(R Z3181 u64 64),Z6658,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z354,Z4412,Z354,Z354⟩,⟨(R Z1408 u92 92),(R Z5339 u20 20),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u113 Z2510 113),Z6070,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3382,(R Z6984 u92 92),Z3382,Z3382⟩⟩,⟨⟨Z558,(R Z4652 u43 43),Z558,Z558⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5463,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2677 u120 120),Z6280,(R Z2677 u120 120),(R Z2677 u120 120)⟩,⟨Z3639,(R Z7494 u108 108),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3999,(R (R Z7776 u99 99) u108 108),(R u65 Z26 65)⟩,⟨Z1031,Z4837,Z1031,Z1031⟩,⟨(R u103 (R u102 Z2057 102) 103),Z5692,(R u103 (R u102 Z2057 102) 103),(R u103 (R u102 Z2057 102) 103)⟩,⟨Z3026,Z6562,Z3026,Z3026⟩⟩,⟨⟨(R u76 Z182 76),(R (R (R Z4298 u20 20) u56 56) u120 120),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u29 Z1255 29),Z5247,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u45 (R u14 Z2339 14) 45),(R (R Z5870 u56 56) u120 120),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z3237,Z6702,Z3237,Z3237⟩⟩,⟨⟨(R u80 Z390 80),(R (R Z4456 u56 56) u120 120),(R u80 Z390 80),(R u80 Z390 80)⟩,⟨(R u93 Z1489 93),(R (R (R Z5369 u20 20) u56 56) u120 120),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2527 49),(R Z6126 u92 92),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3462,Z7087,Z3462,Z3462⟩⟩,⟨⟨(R (R Z746 u13 13) u16 16),(R Z4687 u43 43),(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨Z1754,(R (R Z5505 u56 56) u120 120),Z1754,Z1754⟩,⟨Z2778,(R Z6374 u108 108),Z2778,Z2778⟩,⟨Z3726,(R Z7539 u108 108),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4033 u56 56) u120 120),(R (R Z7826 u64 64) u108 108),(R u1 Z43 1)⟩,⟨(R u93 Z1083 93),Z4867,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2151,Z5735,Z2151,Z2151⟩,⟨Z3046,(R Z6592 u99 99),Z3046,Z3046⟩⟩,⟨⟨(R u14 Z264 14),Z4350,(R u14 Z264 14),(R u14 Z264 14)⟩,⟨Z1323,(R Z5292 u43 43),Z1323,Z1323⟩,⟨(R u109 Z2421 109),(R Z5994 u99 99),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3306,(R Z6805 u64 64),Z3306,Z3306⟩⟩,⟨⟨(R u14 Z466 14),(R (R Z4500 u56 56) u120 120),(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R u29 (R u14 Z1506 14) 29),(R (R (R Z5408 u20 20) u56 56) u120 120),(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨Z2575,Z6184,Z2575,Z2575⟩,⟨Z3522,(R Z7169 u64 64),Z3522,Z3522⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4714 u56 56) u120 120),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1825,(R Z5536 u43 43),Z1825,Z1825⟩,⟨(R u49 Z2895 49),Z6410,(R u49 Z2895 49),(R u49 Z2895 49)⟩,⟨Z3767,(R Z7596 u64 64),Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4196,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R (R Z1143 u88 88) u94 94),(R Z5198 u20 20),(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨Z2234,(R Z5776 u43 43),Z2234,Z2234⟩,⟨Z3079,Z6624,Z3079,Z3079⟩⟩,⟨⟨(R Z323 u39 39),Z4374,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1363,(R Z5313 u20 20),Z1363,Z1363⟩,⟨(R Z2482 u108 108),Z6024,(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3327,(R Z6856 u108 108),Z3327,Z3327⟩⟩,⟨⟨(R Z533 u12 12),Z4549,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u93 Z1580 93),Z5442,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2616 113),Z6240,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3585,(R Z7323 u99 99),Z3585,Z3585⟩⟩,⟨⟨Z922,Z4777,Z922,Z922⟩,⟨Z1857,(R (R Z5581 u56 56) u120 120),Z1857,Z1857⟩,⟨Z2969,(R Z6446 u64 64),Z2969,Z2969⟩,⟨Z3847,(R (R (R Z7704 u64 64) u92 92) u99 99),Z3847,Z3847⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3886,(R Z7748 u108 108),(R u1 Z12 1)⟩,⟨Z972,Z4814,Z972,Z972⟩,⟨(R u102 (R Z1974 u101 101) 102),Z5644,(R u102 (R Z1974 u101 101) 102),(R u102 (R Z1974 u101 101) 102)⟩,⟨Z2994,(R Z6536 u99 99),Z2994,Z2994⟩⟩,⟨⟨(R Z164 u20 20),Z4248,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z1196 u88 88),Z5230,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u109 Z2317 109),(R (R (R Z5853 u43 43) u56 56) u120 120),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3196,Z6666,Z3196,Z3196⟩⟩,⟨⟨Z360,Z4427,Z360,Z360⟩,⟨Z1414,(R Z5345 u20 20),Z1414,Z1414⟩,⟨(R u113 Z2514 113),Z6080,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3417,(R Z7015 u64 64),Z3417,Z3417⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R (R Z4660 u56 56) u120 120),(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5490 u56 56) u120 120),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2681,Z6288,Z2681,Z2681⟩,⟨Z3645,(R (R Z7515 u92 92) u108 108),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4005,(R (R Z7786 u64 64) u99 99),(R u65 Z30 65)⟩,⟨(R Z1039 u92 92),(R (R Z4845 u56 56) u120 120),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R u103 Z2063 103),(R (R Z5698 u56 56) u120 120),(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨Z3031,(R Z6568 u64 64),Z3031,Z3031⟩⟩,⟨⟨(R u76 Z187 76),(R Z4311 u20 20),(R u76 Z187 76),(R u76 Z187 76)⟩,⟨(R u93 Z1286 93),Z5261,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 (R u102 Z2360 102) 109),Z5958,(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩,⟨Z3258,Z6713,Z3258,Z3258⟩⟩,⟨⟨(R Z402 u88 88),Z4467,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u93 Z1493 93),(R Z5379 u20 20),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2531 49),(R Z6136 u99 99),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3489,Z7093,Z3489,Z3489⟩⟩,⟨⟨(R u80 Z758 80),(R (R Z4694 u56 56) u120 120),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R (R Z1786 u39 39) u43 43),Z5514,(R (R Z1786 u39 39) u43 43),(R (R Z1786 u39 39) u43 43)⟩,⟨Z2787,Z6380,Z2787,Z2787⟩,⟨Z3733,Z7543,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4037,Z7835,(R u65 Z63 65)⟩,⟨(R u24 Z1096 24),Z4888,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z2158,(R Z5742 u43 43),Z2158,Z2158⟩,⟨Z3050,(R (R Z6598 u64 64) u99 99),Z3050,Z3050⟩⟩,⟨⟨(R u102 Z283 102),Z4357,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨Z1330,(R (R (R Z5299 u43 43) u56 56) u120 120),Z1330,Z1330⟩,⟨Z2435,Z6000,Z2435,Z2435⟩,⟨Z3313,(R Z6831 u92 92),Z3313,Z3313⟩⟩,⟨⟨(R Z483 u12 12),Z4511,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u29 (R u14 Z1510 14) 29),(R (R (R Z5414 u20 20) u56 56) u120 120),(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u49 Z2579 49),(R Z6198 u99 99),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3547,(R (R Z7247 u64 64) u92 92),Z3547,Z3547⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4718 u56 56) u120 120),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1829,(R Z5545 u43 43),Z1829,Z1829⟩,⟨(R u113 Z2933 113),Z6418,(R u113 Z2933 113),(R u113 Z2933 113)⟩,⟨Z3794,(R (R Z7617 u64 64) u108 108),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4206,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1148,(R (R (R Z5204 u20 20) u56 56) u120 120),Z1148,Z1148⟩,⟨(R (R Z2239 u99 99) u108 108),(R (R Z5785 u56 56) u120 120),(R (R Z2239 u99 99) u108 108),(R (R Z2239 u99 99) u108 108)⟩,⟨(R (R Z3101 u92 92) u108 108),(R Z6634 u108 108),(R (R Z3101 u92 92) u108 108),(R (R Z3101 u92 92) u108 108)⟩⟩,⟨⟨(R u103 Z333 103),Z4394,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1369,(R Z5317 u20 20),Z1369,Z1369⟩,⟨(R u49 Z2494 49),Z6030,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3339,(R (R Z6868 u64 64) u108 108),Z3339,Z3339⟩⟩,⟨⟨(R u76 Z539 76),(R Z4566 u43 43),(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u93 Z1590 93),(R Z5448 u43 43),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R Z2651 u20 20) u56 56),(R Z6252 u92 92),(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩,⟨Z3595,(R Z7361 u64 64),Z3595,Z3595⟩⟩,⟨⟨Z926,Z4783,Z926,Z926⟩,⟨(R (R Z1866 u99 99) u108 108),(R Z5592 u43 43),(R (R Z1866 u99 99) u108 108),(R (R Z1866 u99 99) u108 108)⟩,⟨Z2975,(R (R Z6498 u92 92) u99 99),Z2975,Z2975⟩,⟨Z3856,(R (R Z7726 u64 64) u92 92),Z3856,Z3856⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3987 u20 20),(R Z7758 u64 64),(R u1 Z18 1)⟩,⟨Z983,Z4825,Z983,Z983⟩,⟨(R u103 (R (R Z2024 u99 99) u101 101) 103),(R (R Z5649 u56 56) u120 120),(R u103 (R (R Z2024 u99 99) u101 101) 103),(R u103 (R (R Z2024 u99 99) u101 101) 103)⟩,⟨Z2998,(R Z6544 u108 108),Z2998,Z2998⟩⟩,⟨⟨(R u76 Z172 76),(R Z4255 u20 20),(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1200,Z5234,Z1200,Z1200⟩,⟨(R u109 Z2323 109),(R (R (R Z5858 u43 43) u56 56) u120 120),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3207 u94 94),Z6676,(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩,⟨⟨(R u24 Z369 24),Z4432,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R (R Z1434 u12 12) u20 20),(R Z5353 u20 20),(R (R Z1434 u12 12) u20 20),(R (R Z1434 u12 12) u20 20)⟩,⟨(R u113 Z2518 113),Z6090,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3427,(R Z7035 u64 64),Z3427,Z3427⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4671,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R Z1734 u38 38),(R (R (R Z5495 u43 43) u56 56) u120 120),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u113 Z2720 113),(R Z6360 u92 92),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3656,Z7523,Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z35,Z4012,(R (R Z7795 u64 64) u99 99),Z35⟩,⟨(R u29 Z1044 29),Z4852,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u109 Z2115 109),(R (R Z5703 u56 56) u120 120),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z3035,(R (R Z6576 u99 99) u108 108),Z3035,Z3035⟩⟩,⟨⟨(R u65 Z221 65),Z4321,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1299 93),Z5265,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u45 Z2385 45),Z5976,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3291,Z6723,Z3291,Z3291⟩⟩,⟨⟨(R u65 Z434 65),Z4487,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1497 93),(R Z5398 u20 20),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2551 113),Z6148,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3496,(R Z7136 u64 64),Z3496,Z3496⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),Z4700,(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨(R (R Z1791 u39 39) u43 43),Z5521,(R (R Z1791 u39 39) u43 43),(R (R Z1791 u39 39) u43 43)⟩,⟨Z2828,Z6388,Z2828,Z2828⟩,⟨Z3756,(R Z7550 u108 108),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4041,(R Z7847 u64 64),(R u65 Z67 65)⟩,⟨(R u24 Z1107 24),(R (R Z4899 u56 56) u120 120),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z2182,(R (R Z5749 u56 56) u120 120),Z2182,Z2182⟩,⟨Z3056,(R Z6604 u108 108),Z3056,Z3056⟩⟩,⟨⟨(R u102 Z292 102),Z4364,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1353,Z5304,Z1353,Z1353⟩,⟨(R (R Z2459 u16 16) u64 64),Z6008,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3317,(R Z6841 u108 108),Z3317,Z3317⟩⟩,⟨⟨(R u76 Z499 76),Z4536,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u29 Z1556 29),(R (R Z5427 u56 56) u120 120),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2589 49),Z6210,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3563,Z7269,Z3563,Z3563⟩⟩,⟨⟨Z900,Z4727,Z900,Z900⟩,⟨Z1833,(R Z5566 u43 43),Z1833,Z1833⟩,⟨Z2946,Z6426,Z2946,Z2946⟩,⟨Z3811,Z7630,Z3811,Z3811⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4227,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u24 Z1155 24),Z5208,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z2254,(R (R (R Z5839 u43 43) u56 56) u120 120),Z2254,Z2254⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z6644 u108 108),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u103 Z341 103),(R Z4400 u43 43),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1380,(R (R (R Z5323 u20 20) u56 56) u120 120),Z1380,Z1380⟩,⟨(R u49 Z2499 49),Z6048,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3353,(R Z6882 u64 64),Z3353,Z3353⟩⟩,⟨⟨(R u76 Z545 76),(R (R Z4574 u56 56) u120 120),(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u93 Z1594 93),Z5452,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2662,(R Z6258 u99 99),Z2662,Z2662⟩,⟨Z3615,Z7374,Z3615,Z3615⟩⟩,⟨⟨Z932,(R Z4792 u20 20),Z932,Z932⟩,⟨(R Z1870 u108 108),(R (R Z5604 u56 56) u120 120),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2982,(R (R Z6506 u92 92) u108 108),Z2982,Z2982⟩,⟨Z3868,(R (R Z7734 u99 99) u108 108),Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3992,(R Z7770 u99 99),(R u65 Z22 65)⟩,⟨Z988,Z4831,Z988,Z988⟩,⟨(R u103 (R (R Z2029 u99 99) u101 101) 103),(R Z5666 u43 43),(R u103 (R (R Z2029 u99 99) u101 101) 103),(R u103 (R (R Z2029 u99 99) u101 101) 103)⟩,⟨Z3012,Z6552,Z3012,Z3012⟩⟩,⟨⟨(R u76 Z176 76),(R Z4274 u20 20),(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R u24 Z1215 24),(R Z5241 u43 43),(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨(R u45 Z2332 45),(R (R Z5864 u56 56) u120 120),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3232 u64 64),Z6684,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z383,Z4452,Z383,Z383⟩,⟨(R u29 Z1468 29),(R (R (R Z5359 u20 20) u56 56) u120 120),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u49 Z2523 49),Z6102,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3454,Z7082,Z3454,Z3454⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R (R Z4679 u43 43) u56 56) u120 120),(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u102 Z1749 102),Z5501,(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨(R u102 Z2768 102),(R Z6367 u99 99),(R u102 Z2768 102),(R u102 Z2768 102)⟩,⟨Z3708,(R (R Z7532 u99 99) u108 108),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4027 u43 43),Z7810,(R u1 Z39 1)⟩,⟨(R u93 Z1070 93),(R Z4862 u43 43),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u109 Z2128 109),Z5714,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z3042,(R Z6584 u99 99),Z3042,Z3042⟩⟩,⟨⟨(R u14 Z249 14),Z4332,(R u14 Z249 14),(R u14 Z249 14)⟩,⟨Z1311,(R Z5271 u43 43),Z1311,Z1311⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z5988 u92 92),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3297,Z6766,Z3297,Z3297⟩⟩,⟨⟨(R u65 Z447 65),Z4496,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1502 29),(R (R (R (R Z5404 u20 20) u43 43) u56 56) u120 120),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2555 113),Z6172,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3503,Z7146,Z3503,Z3503⟩⟩,⟨⟨(R u80 (R u76 Z821 76) 80),(R (R Z4709 u56 56) u120 120),(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨Z1821,(R (R Z5528 u56 56) u120 120),Z1821,Z1821⟩,⟨(R u103 Z2832 103),(R Z6398 u64 64),(R u103 Z2832 103),(R u103 Z2832 103)⟩,⟨Z3762,(R (R Z7587 u64 64) u92 92),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4046,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1127,Z4903,Z1127,Z1127⟩,⟨(R Z2186 u108 108),(R (R Z5770 u56 56) u120 120),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3066,Z6612,Z3066,Z3066⟩⟩,⟨⟨Z305,Z4370,Z305,Z305⟩,⟨(R Z1358 u94 94),(R (R Z5308 u56 56) u120 120),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u80 Z2471 80),Z6016,(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3321,(R (R Z6849 u99 99) u108 108),Z3321,Z3321⟩⟩,⟨⟨(R Z510 u78 78),(R (R Z4540 u56 56) u120 120),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u29 Z1566 29),(R Z5437 u43 43),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2603 113),Z6222,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3574,(R Z7311 u99 99),Z3574,Z3574⟩⟩,⟨⟨(R Z906 u20 20),(R Z4768 u20 20),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1837,(R Z5574 u43 43),Z1837,Z1837⟩,⟨Z2962,Z6434,Z2962,Z2962⟩,⟨Z3823,(R (R Z7690 u92 92) u108 108),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4234,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1164,Z5219,Z1164,Z1164⟩,⟨(R (R Z2266 u12 12) u43 43),Z5844,(R (R Z2266 u12 12) u43 43),(R (R Z2266 u12 12) u43 43)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z6651 u64 64) u108 108),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u103 Z345 103),(R (R Z4407 u56 56) u120 120),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1402,(R Z5328 u20 20),Z1402,Z1402⟩,⟨(R u113 Z2506 113),Z6062,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3372,Z6951,Z3372,Z3372⟩⟩,⟨⟨Z551,Z4580,Z551,Z551⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z5458 u43 43),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨Z2669,(R Z6268 u108 108),Z2669,Z2669⟩,⟨Z3632,(R Z7396 u64 64),Z3632,Z3632⟩⟩,⟨⟨(R Z957 u20 20),(R Z4798 u20 20),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u102 Z1965 102),(R (R Z5613 u56 56) u120 120),(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨Z2986,(R Z6516 u92 92),Z2986,Z2986⟩,⟨Z3876,(R (R Z7740 u64 64) u99 99),Z3876,Z3876⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35017 ok35017)
