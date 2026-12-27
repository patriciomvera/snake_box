import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H4_R1_H2_R1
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
private def s34476 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342663) (lf 135250937036836) (lf 57349)) (node (lf 828746454143238280) (lf 7084333429808762830864) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1548443) (lf 7084333445201925619756) (lf 1548443) (lf 1548443)) (node (lf 942147) (lf 1130538756467507222) (lf 942147) (lf 942147))) (node (node (lf 13355901063) (lf 9664225296) (lf 7305793449980110340134) (lf 13355901063)) (node (lf 88859811120685952352403462) (lf 7379472332187444281368) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 11953940565910847266882) (lf 9371909855430677545006) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 15638241481) (lf 936849887965347896) (lf 15638241481) (lf 15638241481))) (node (node (lf 87420906365067) (lf 117660831105064) (lf 87420906365067) (lf 87420906365067)) (node (lf 131404458745999) (lf 7895981168451274506268) (lf 131404458745999) (lf 131404458745999)) (node (lf 14027415749) (lf 139652339056726) (lf 14027415749) (lf 14027415749)) (node (lf 17114783987) (lf 6789068426640514777096) (lf 17114783987) (lf 17114783987))) (node (node (lf 99516339658901) (lf 14227767363) (lf 99516339658901) (lf 99516339658901)) (node (lf 9002857885867424645268) (lf 8264961087021922041886) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1108003719927611542) (lf 738675560569667598) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3244301) (lf 107761669537806) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1335431) (lf 3490145) (lf 114362363281476) (lf 1335431)) (node (lf 85837127663780156267462668) (lf 8264961079325340647440) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4362575901) (lf 7822239236948668891180) (lf 4362575901) (lf 4362575901)) (node (lf 1876069) (lf 16846225512) (lf 1876069) (lf 1876069))) (node (node (lf 110511187370117) (lf 13087473688) (lf 7305793459875714990136) (lf 110511187370117)) (node (lf 57728185999399) (lf 100065759117336) (lf 57728185999399) (lf 57728185999399)) (node (lf 127008023060679) (lf 139650057355316) (lf 127008023060679) (lf 127008023060679)) (node (lf 1957999) (lf 1062957274601717828) (lf 1957999) (lf 1957999))) (node (node (lf 44531361898509) (lf 954857684640227372) (lf 44531361898509) (lf 44531361898509)) (node (lf 385041) (lf 100066027552796) (lf 385041) (lf 385041)) (node (lf 1062970472298741900) (lf 1130494775062216712) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 2023657) (lf 129751499767816) (lf 2023657) (lf 2023657))) (node (node (lf 30238650343447) (lf 684626310882066448) (lf 30238650343447) (lf 30238650343447)) (node (lf 105015777091735) (lf 8265096195010743402526) (lf 105015777091735) (lf 105015777091735)) (node (lf 1549291054011318296) (lf 1130534357884059662) (lf 1549291054011318296) (lf 1549291054011318296)) (node (lf 3490077) (lf 134150351650836) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4630814725) (lf 3162487) (lf 135255500439656) (lf 4630814725)) (node (lf 999903581552459926) (lf 9371954874934276915216) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4362592311) (lf 8265096202707324796972) (lf 4362592311) (lf 4362592311)) (node (lf 15906676901) (lf 1130512369127571492) (lf 15906676901) (lf 15906676901))) (node (node (lf 13624270987) (lf 10469531676) (lf 9076897063737167347768) (lf 13624270987)) (node (lf 11611234443) (lf 123155503644696) (lf 11611234443) (lf 11611234443)) (node (lf 44535120453641) (lf 123157516910646) (lf 44535120453641) (lf 44535120453641)) (node (lf 909393) (lf 1098987171132375110) (lf 909393) (lf 909393))) (node (node (lf 114358941237388) (lf 878307492533633076) (lf 114358941237388) (lf 114358941237388)) (node (lf 12282388627) (lf 9371900838335818137628) (lf 12282388627) (lf 12282388627)) (node (lf 1744981) (lf 1107970729612066824) (lf 1744981) (lf 1744981)) (node (lf 210015244697662) (lf 7305739390291907379208) (lf 210015244697662) (lf 210015244697662))) (node (node (lf 100615582834823) (lf 7822122127965194256400) (lf 100615582834823) (lf 100615582834823)) (node (lf 31339772813353) (lf 900815587817930792) (lf 31339772813353) (lf 31339772813353)) (node (lf 9224371956932425629850) (lf 1130512368053829652) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3260711) (lf 90170020102166) (lf 3260711) (lf 3260711)))) (node (node (node (lf 2617319431) (lf 3408255) (lf 9002839860469435924516) (lf 2617319431)) (node (lf 88255274414891845003001860) (lf 7379409281792660979736) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 17114325175) (lf 7822284274044454305838) (lf 17114325175) (lf 17114325175)) (node (lf 108203214782563847118569510) (lf 936839992360697894) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 9731940485) (lf 1008913529518686238) (lf 9003083079038570184784) (lf 9731940485)) (node (lf 1062944631225090188) (lf 774704900767809564) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 110514274869385) (lf 7896161332227578953792) (lf 110514274869385) (lf 110514274869385)) (node (lf 7852433461) (lf 1130538761970434152) (lf 7852433461) (lf 7852433461))) (node (node (lf 15944596496389) (lf 12885450816) (lf 15944596496389) (lf 15944596496389)) (node (lf 99517816152213) (lf 7895981169550786134046) (lf 99517816152213) (lf 99517816152213)) (node (lf 1098999269653250196) (lf 936833944040112140) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3260675) (lf 8707908112678497615880) (lf 3260675) (lf 3260675))) (node (node (lf 1253401) (lf 864770297587630096) (lf 1253401) (lf 1253401)) (node (lf 12953526455) (lf 12885426216) (lf 12953526455) (lf 12953526455)) (node (lf 15101321375) (lf 828747553654112278) (lf 15101321375) (lf 15101321375)) (node (lf 3375425) (lf 8560117995003019984918) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 90119) (lf 3178841) (lf 114360350015526) (lf 90119)) (node (lf 101165338640520) (lf 8264925050528321617936) (lf 101165338640520) (lf 101165338640520)) (node (lf 1564827) (lf 7895990184446622285868) (lf 1564827) (lf 1564827)) (node (lf 1990885) (lf 16845684774) (lf 1990885) (lf 1990885))) (node (node (lf 22541666230281) (lf 954870333050617872) (lf 8560181054193896308774) (lf 22541666230281)) (node (lf 1035927981531652258) (lf 8264916047727113371672) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 14295834821) (lf 7379562419573154644020) (lf 14295834821) (lf 14295834821)) (node (lf 15906726091) (lf 1130533261190987832) (lf 15906726091) (lf 15906726091))) (node (node (lf 96217938927759) (lf 139651063988264) (lf 96217938927759) (lf 96217938927759)) (node (lf 1071961176664260750) (lf 7379481341585722294300) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 15906513093) (lf 1130480481410842632) (lf 15906513093) (lf 15906513093)) (node (lf 17114783959) (lf 7231799291609604079624) (lf 17114783959) (lf 17114783959))) (node (node (lf 117110136316053) (lf 15033172035) (lf 117110136316053) (lf 117110136316053)) (node (lf 31339772698647) (lf 7896071241543333707806) (lf 31339772698647) (lf 31339772698647)) (node (lf 5839167561) (lf 828747553117241358) (lf 5839167561) (lf 5839167561)) (node (lf 3244303) (lf 135249460641806) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1597587) (lf 3228003) (lf 135253084520516) (lf 1597587)) (node (lf 990895282651873428) (lf 8265006115321614434320) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 499765) (lf 7896071249239915102252) (lf 499765) (lf 499765)) (node (lf 7047258149) (lf 16375832692) (lf 7047258149) (lf 7047258149))) (node (node (lf 900799099506311300) (lf 963877532842246168) (lf 8707755016679445807160) (lf 900799099506311300)) (node (lf 7046766629) (lf 7379562404179991855128) (lf 7046766629) (lf 7046766629)) (node (lf 1035945575462789314) (lf 9371954894725486215220) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 140203773452463) (lf 1098986071620747332) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1140957193) (lf 1008900885470511148) (lf 1140957193) (lf 1140957193)) (node (lf 4362444817) (lf 9371765730346996776988) (lf 4362444817) (lf 4362444817)) (node (lf 6510223377) (lf 1130511267736879112) (lf 6510223377) (lf 6510223377)) (node (lf 2007225) (lf 6789140484234552836104) (lf 2007225) (lf 2007225))) (node (node (lf 47830836371475) (lf 7084234350616960499728) (lf 47830836371475) (lf 47830836371475)) (node (lf 100617327796375) (lf 9371954882630858309662) (lf 100617327796375) (lf 100617327796375)) (node (lf 1810635) (lf 1130485979774369812) (lf 1810635) (lf 1810635)) (node (lf 3440927) (lf 8560027921910960783380) (lf 3440927) (lf 3440927)))) (node (node (node (lf 11074084997) (lf 3342711) (lf 135256305746036) (lf 11074084997)) (node (lf 319523) (lf 6641530511643681980440) (lf 319523) (lf 319523)) (node (lf 4228309039) (lf 9371954890327439704108) (lf 4228309039) (lf 4228309039)) (node (lf 9003074085041038983332) (lf 1071946881670430756) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 9887580933094851559428) (lf 1008913529384468508) (lf 8560226106682844512324) (lf 9887580933094851559428)) (node (lf 15771984011) (lf 9371909843336049639448) (lf 15771984011) (lf 15771984011)) (node (lf 5436416069) (lf 9371900852629469298742) (lf 5436416069) (lf 5436416069)) (node (lf 860241) (lf 1044949473161969744) (lf 860241) (lf 860241))) (node (node (lf 1543675923) (lf 963877534721294388) (lf 1543675923) (lf 1543675923)) (node (lf 64324987412517) (lf 783713199668396062) (lf 64324987412517) (lf 64324987412517)) (node (lf 64327135043605) (lf 698140415009931276) (lf 64327135043605) (lf 64327135043605)) (node (lf 17114718431) (lf 9002839845076273135624) (lf 17114718431) (lf 17114718431))) (node (node (lf 118208171532435) (lf 6420178585559972954128) (lf 118208171532435) (lf 118208171532435)) (node (lf 31339772715033) (lf 1008901980485435432) (lf 31339772715033) (lf 31339772715033)) (node (lf 6510321693) (lf 1130533258775068692) (lf 6510321693) (lf 6510321693)) (node (lf 3244331) (lf 129752439291926) (lf 3244331) (lf 3244331)))) (node (node (node (lf 4764852231) (lf 684626312694005776) (lf 8560181053094384680996) (lf 4764852231)) (node (lf 125906229436549) (lf 8264852997332330070040) (lf 125906229436549) (lf 125906229436549)) (node (lf 1581121) (lf 109962840309806) (lf 1581121) (lf 1581121)) (node (lf 15638257831) (lf 1062940781927301158) (lf 15638257831) (lf 15638257831))) (node (node (lf 95118293049477) (lf 95668450738216) (lf 95118293049477) (lf 95118293049477)) (node (lf 1433647) (lf 10469310492) (lf 1433647) (lf 1433647)) (node (lf 128107132035269) (lf 116561655005256) (lf 128107132035269) (lf 128107132035269)) (node (lf 16443547861) (lf 1108016360619688046) (lf 16443547861) (lf 16443547861))) (node (node (lf 29139004465157) (lf 963875879145463872) (lf 29139004465157) (lf 29139004465157)) (node (lf 103916265447573) (lf 95668115193886) (lf 103916265447573) (lf 103916265447573)) (node (lf 7986667591) (lf 1130533258238197772) (lf 7986667591) (lf 7986667591)) (node (lf 3326211) (lf 78074720927756) (lf 3326211) (lf 3326211))) (node (node (lf 31337759301641) (lf 963849490866176016) (lf 31337759301641) (lf 31337759301641)) (node (lf 12416622745) (lf 954873077803057192) (lf 12416622745) (lf 12416622745)) (node (lf 1843297) (lf 891797948437413910) (lf 1843297) (lf 1843297)) (node (lf 3547567) (lf 8560181045397803286550) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342681) (lf 107764488110136) (lf 77978150488493595035746308)) (node (lf 221203) (lf 98965710602256) (lf 221203) (lf 221203)) (node (lf 2056371) (lf 7379508371979579588652) (lf 2056371) (lf 2056371)) (node (lf 1990887) (lf 13154607172) (lf 1990887) (lf 1990887))) (node (node (lf 79791760605869319544422404) (lf 1144021517400522768) (lf 9076689888258703278118) (lf 79791760605869319544422404)) (node (lf 2751782949) (lf 95667712540696) (lf 2751782949) (lf 2751782949)) (node (lf 15369674949) (lf 8265006135112823734324) (lf 15369674949) (lf 15369674949)) (node (lf 9224444023324234301610) (lf 1107986673805738040) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 711647915559436422) (lf 878300894926897196) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 4362461229) (lf 9371729701549977747484) (lf 4362461229) (lf 4362461229)) (node (lf 15906611397) (lf 1130484879457419272) (lf 15906611397) (lf 15906611397)) (node (lf 16577650871) (lf 8707538817509052563464) (lf 16577650871) (lf 16577650871))) (node (node (lf 117110136283269) (lf 1008922877850550356) (lf 117110136283269) (lf 117110136283269)) (node (lf 65424633159703) (lf 7896107270340352737310) (lf 65424633159703) (lf 65424633159703)) (node (lf 5839069209) (lf 891797947900542990) (lf 5839069209) (lf 5839069209)) (node (lf 3277077) (lf 6789077440436839301140) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1409359877) (lf 3178857) (lf 135253218738246) (lf 1409359877)) (node (lf 1288046537603203086) (lf 7896107262643771342864) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 12953559221) (lf 7822320301741961707564) (lf 12953559221) (lf 12953559221)) (node (lf 7852564517) (lf 16846340214) (lf 7852564517) (lf 7852564517))) (node (node (lf 1138699) (lf 1144021517937393688) (lf 8560226100085774745656) (lf 1138699)) (node (lf 3825541129) (lf 8265006119719660945432) (lf 3825541129) (lf 3825541129)) (node (lf 1035945575395639430) (lf 7896071254737473241142) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 139654017663150) (lf 936857584546742342) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 10035389073414974177288) (lf 900815593925050414) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 532521) (lf 109961632350236) (lf 532521) (lf 532521)) (node (lf 123709085524113) (lf 1130517864806744072) (lf 123709085524113) (lf 123709085524113)) (node (lf 2089211) (lf 7231871349203642138632) (lf 2089211) (lf 2089211))) (node (node (lf 84023517546404981246148614) (lf 7895891089861657165840) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 7010591510958326464662) (lf 900814488306286632) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1827019) (lf 1130493676355878932) (lf 1827019) (lf 1827019)) (node (lf 3195173) (lf 7231952420594004721684) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13221601413) (lf 3375485) (lf 8707610890496253411364) (lf 13221601413)) (node (lf 1368227) (lf 7895909108658213191704) (lf 1368227) (lf 1368227)) (node (lf 8523341871) (lf 7379517380278345973806) (lf 8523341871) (lf 8523341871)) (node (lf 7047274567) (lf 1107975678689460260) (lf 7047274567) (lf 7047274567))) (node (node (lf 86321394720907) (lf 819741998096760862) (lf 8781587036667273412678) (lf 86321394720907)) (node (lf 7315234853) (lf 6420178592157042720796) (lf 7315234853) (lf 7315234853)) (node (lf 4899512329) (lf 109964048269376) (lf 4899512329) (lf 4899512329)) (node (lf 16443662515) (lf 1130534362313244752) (lf 16443662515) (lf 16443662515))) (node (node (lf 14161191059) (lf 900819985864613942) (lf 14161191059) (lf 14161191059)) (node (lf 64325255864341) (lf 10603528222) (lf 64325255864341) (lf 64325255864341)) (node (lf 134705007206597) (lf 1130493675819008012) (lf 134705007206597) (lf 134705007206597)) (node (lf 2089153) (lf 8560172030501967134728) (lf 2089153) (lf 2089153))) (node (node (lf 118209782210711) (lf 7379409277394614468624) (lf 118209782210711) (lf 118209782210711)) (node (lf 35737953443865) (lf 954862082686615592) (lf 35737953443865) (lf 35737953443865)) (node (lf 15101305045) (lf 1107970730417373204) (lf 15101305045) (lf 15101305045)) (node (lf 3178809) (lf 7305649325995941199894) (lf 3178809) (lf 3178809)))) (node (node (node (lf 9597689991) (lf 107212047712272) (lf 7231952430489609371686) (lf 9597689991)) (node (lf 1026919682161262724) (lf 864774695634141208) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 581699) (lf 116559910174766) (lf 581699) (lf 581699)) (node (lf 16577781959) (lf 1098969578946330662) (lf 16577781959) (lf 16577781959))) (node (node (lf 6346382602072256233604) (lf 100059182333987) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 25841409253391) (lf 1144000075715117084) (lf 25841409253391) (lf 25841409253391)) (node (lf 1044949476249747652) (lf 7896161336625625464904) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1103514964915290292) (lf 8559919828922833928200) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 83418980840614172431630340) (lf 13422362691) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 103915996881045) (lf 9371729702649489375262) (lf 103915996881045) (lf 103915996881045)) (node (lf 135804116164807) (lf 1130537656284774412) (lf 135804116164807) (lf 135804116164807)) (node (lf 3547567) (lf 7305658327697637818380) (lf 3547567) (lf 3547567))) (node (node (lf 1677893641) (lf 6715389541134645952528) (lf 1677893641) (lf 1677893641)) (node (lf 499739) (lf 14362001448) (lf 499739) (lf 499739)) (node (lf 123709958095056) (lf 1044920335768289302) (lf 123709958095056) (lf 123709958095056)) (node (lf 3260741) (lf 9076843001849941131286) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1335429) (lf 3539291) (lf 130854232637496) (lf 1335429)) (node (lf 1269899) (lf 7084369458605781860368) (lf 1269899) (lf 1269899)) (node (lf 9224227824150015983770) (lf 8264952087519248678956) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1925315) (lf 16845946950) (lf 1925315) (lf 1925315))) (node (node (lf 110510650499207) (lf 878301993096364056) (lf 9076843010646034153510) (lf 110510650499207)) (node (lf 3825541159) (lf 98966247473176) (lf 3825541159) (lf 3825541159)) (node (lf 12027736550504451858498) (lf 7896107282434980642868) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 892973) (lf 936856485035114564) (lf 892973) (lf 892973))) (node (node (lf 783713206178758790) (lf 900827139401121836) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 3154452497) (lf 7822230220953321111580) (lf 3154452497) (lf 3154452497)) (node (lf 990906280788394124) (lf 16845438984) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 9372058511608756486326) (lf 107761266884616) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 7822230218758660702340) (lf 1144031966183538774) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 93696104703966975552176150) (lf 117658348077086) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1549291054145634376) (lf 1044920335231418382) (lf 1549291054145634376) (lf 1549291054145634376)) (node (lf 3408153) (lf 114359142055956) (lf 3408153) (lf 3408153)))) (node (node (node (lf 2483134469) (lf 3285391) (lf 134154378182736) (lf 2483134469)) (node (lf 105014031999119) (lf 123154966773776) (lf 105014031999119) (lf 105014031999119)) (node (lf 12685058205) (lf 117659287601196) (lf 12685058205) (lf 12685058205)) (node (lf 15638241477) (lf 1130504672546062372) (lf 15638241477) (lf 15638241477))) (node (node (lf 9597722763) (lf 878296495806578716) (lf 8707908139066776682552) (lf 9597722763)) (node (lf 1400875) (lf 7896107267041817853976) (lf 1400875) (lf 1400875)) (node (lf 57729259987013) (lf 8265042165009354391606) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449976913) (lf 1062958374113345606) (lf 7449976913) (lf 7449976913))) (node (node (lf 114908697043081) (lf 954870335063883822) (lf 114908697043081) (lf 114908697043081)) (node (lf 3691421747) (lf 123155772080156) (lf 3691421747) (lf 3691421747)) (node (lf 14295916691) (lf 1071941932593037320) (lf 14295916691) (lf 14295916691)) (node (lf 208914457788476) (lf 8781397851398063046664) (lf 208914457788476) (lf 208914457788476))) (node (node (lf 118207768879251) (lf 6420169578360718196752) (lf 118207768879251) (lf 118207768879251)) (node (lf 9076653869361651826838) (lf 1144008871808172072) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 2056403) (lf 1130504671472320532) (lf 2056403) (lf 2056403)) (node (lf 3326245) (lf 9076626827968315326484) (lf 3326245) (lf 3326245)))) (node (node (node (lf 7231862348606289805445) (lf 3506557) (lf 7231952429390097743908) (lf 7231862348606289805445)) (node (lf 29140078370853) (lf 6420178589958019465240) (lf 29140078370853) (lf 29140078370853)) (node (lf 12953575583) (lf 8264961095818015064110) (lf 12953575583) (lf 12953575583)) (node (lf 7449927719) (lf 882796796832153638) (lf 7449927719) (lf 7449927719))) (node (node (lf 10537246859) (lf 13087522846) (lf 9076843028238220197958) (lf 10537246859)) (node (lf 130304812884133) (lf 7822131141761518780444) (lf 130304812884133) (lf 130304812884133)) (node (lf 57729796874249) (lf 116561118134336) (lf 57729796874249) (lf 57729796874249)) (node (lf 9224480056519836713138) (lf 1071984265065775208) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1220629) (lf 1008913531129298998) (lf 1220629) (lf 1220629)) (node (lf 93091568025198314593337364) (lf 7084324430306089467934) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 990909030104334484) (lf 882790748511567884) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 3187075) (lf 7674737322161552801800) (lf 3187075) (lf 3187075))) (node (node (lf 7896026205551489900690) (lf 774698303698042896) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 106115288719541) (lf 900819985864507432) (lf 106115288719541) (lf 106115288719541)) (node (lf 14832803997) (lf 738675561106538518) (lf 14832803997) (lf 14832803997)) (node (lf 3391803) (lf 8781397859094644441110) (lf 3391803) (lf 3391803)))) (node (node (node (lf 10134610055) (lf 864770297789153296) (lf 8707691956389057855526) (lf 10134610055)) (node (lf 56628003282983) (lf 1143997876691861528) (lf 56628003282983) (lf 56628003282983)) (node (lf 1630403) (lf 7896161322331974303790) (lf 1630403) (lf 1630403)) (node (lf 1908841) (lf 882806692436803640) (lf 1908841) (lf 1908841))) (node (node (lf 25840603766799) (lf 1335336) (lf 25840603766799) (lf 25840603766799)) (node (lf 131403384971431) (lf 7084324429206577840156) (lf 131403384971431) (lf 131403384971431)) (node (lf 1044949476249731208) (lf 117661971955796) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 13798732086116386390102) (lf 8559928836122088685576) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 99516339626131) (lf 963880284506996808) (lf 99516339626131) (lf 99516339626131)) (node (lf 9002857885867424759972) (lf 7896017198347805163550) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 135804116066455) (lf 698140415144149006) (lf 135804116066455) (lf 135804116066455)) (node (lf 3293449) (lf 81373390077966) (lf 3293449) (lf 3293449))) (node (node (lf 84122774184073) (lf 7822194185559232315408) (lf 84122774184073) (lf 84122774184073)) (node (lf 11584834534455200006170) (lf 1144031961552699432) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 827427) (lf 1130534358420930582) (lf 827427) (lf 827427)) (node (lf 3211591) (lf 108862657576996) (lf 3211591) (lf 3211591)))))) (node (node (node (node (node (lf 90117) (lf 3244363) (lf 101166210285606) (lf 90117)) (node (lf 84122707067016) (lf 7379481334988652527632) (lf 84122707067016) (lf 84122707067016)) (node (lf 2056381) (lf 7379481350381815316524) (lf 2056381) (lf 2056381)) (node (lf 106994141370981130044981282) (lf 11007123492) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 13356032135) (lf 13087408144) (lf 8560172046994641551398) (lf 13356032135)) (node (lf 100617059360903) (lf 94568200896536) (lf 100617059360903) (lf 100617059360903)) (node (lf 11953940559313576148996) (lf 9371954891426951331886) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 128108541542600) (lf 1130517868027969592) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 96216999387275) (lf 123151745089571) (lf 96216999387275) (lf 96216999387275)) (node (lf 855780147877691534) (lf 9371720694350722990108) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 15906463941) (lf 139653010145376) (lf 15906463941) (lf 15906463941)) (node (lf 16577880279) (lf 8707529810309797806088) (lf 16577880279) (lf 16577880279))) (node (node (lf 117108525703317) (lf 14228676692) (lf 117108525703317) (lf 117108525703317)) (node (lf 1499191) (lf 7379562407478526738462) (lf 1499191) (lf 1499191)) (node (lf 1108007568553853078) (lf 1130493675953225742) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3326221) (lf 114358739402766) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1597575) (lf 3514795) (lf 127556503011396) (lf 1597575)) (node (lf 103914386137229) (lf 7379562399781945344016) (lf 103914386137229) (lf 103914386137229)) (node (lf 532541) (lf 8264961094718503436332) (lf 532541) (lf 532541)) (node (lf 7315726437) (lf 15838961772) (lf 7315726437) (lf 7315726437))) (node (node (lf 110511187435657) (lf 954846689523949592) (lf 7674728341350577111096) (lf 110511187435657)) (node (lf 57727112241161) (lf 7822239225953552613400) (lf 57727112241161) (lf 57727112241161)) (node (lf 118210990497927) (lf 7896161325630509187124) (lf 118210990497927) (lf 118210990497927)) (node (lf 8523735147) (lf 1130533261996294212) (lf 8523735147) (lf 8523735147))) (node (node (lf 1140973577) (lf 954870334929666092) (lf 1140973577) (lf 1140973577)) (node (lf 4362444841) (lf 7822239228152575868956) (lf 4362444841) (lf 4362444841)) (node (lf 1712209) (lf 828747552714588168) (lf 1712209) (lf 1712209)) (node (lf 2023609) (lf 130851011411976) (lf 2023609) (lf 2023609))) (node (node (lf 47830836387863) (lf 6346364587667236257808) (lf 47830836387863) (lf 47830836387863)) (node (lf 101717107859607) (lf 9371900839435329765406) (lf 101717107859607) (lf 101717107859607)) (node (lf 1558296054108602394) (lf 1107970730014720014) (lf 1558296054108602394) (lf 1558296054108602394)) (node (lf 3522845) (lf 135249863294996) (lf 3522845) (lf 3522845)))) (node (node (node (lf 78582687194285503361908741) (lf 3252619) (lf 130857722298476) (lf 78582687194285503361908741)) (node (lf 999903581552459918) (lf 5829873772398985314328) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 4362592303) (lf 9371900847131911159852) (lf 4362592303) (lf 4362592303)) (node (lf 16443547845) (lf 1044925283906158628) (lf 16443547845) (lf 16443547845))) (node (node (lf 7453250302387237781643) (lf 13087506460) (lf 7674737355146901635140) (lf 7453250302387237781643)) (node (lf 15772000427) (lf 139648178307096) (lf 15772000427) (lf 15772000427)) (node (lf 7047028807) (lf 139650191573046) (lf 7047028807) (lf 7047028807)) (node (lf 7315726417) (lf 1130537660177088582) (lf 7315726417) (lf 7315726417))) (node (node (lf 114358941237384) (lf 900818886352986164) (lf 114358941237384) (lf 114358941237384)) (node (lf 16308953267) (lf 8265105201110486532124) (lf 16308953267) (lf 16308953267)) (node (lf 7852433477) (lf 1130538755527983112) (lf 7852433477) (lf 7852433477)) (node (lf 210015244632126) (lf 7674674271766769500168) (lf 210015244632126) (lf 210015244632126))) (node (node (lf 118207768879239) (lf 9371648630159615164432) (lf 118207768879239) (lf 118207768879239)) (node (lf 31339772813337) (lf 11677319208) (lf 31339772813337) (lf 31339772813337)) (node (lf 1810525) (lf 936833944576983060) (lf 1810525) (lf 1810525)) (node (lf 3309863) (lf 101165136543766) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4764803079) (lf 3441023) (lf 9076626836764408348708) (lf 4764803079)) (node (lf 99517413499013) (lf 86871619387416) (lf 99517413499013) (lf 99517413499013)) (node (lf 12819226783) (lf 7896071250339426730030) (lf 12819226783) (lf 12819226783)) (node (lf 16040927463) (lf 1130517866820010022) (lf 16040927463) (lf 16040927463))) (node (node (lf 95118293082253) (lf 1144001175226966046) (lf 8781713156148537688168) (lf 95118293082253)) (node (lf 1062952877763674252) (lf 783712100156768284) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 128107132035271) (lf 8265096213702441074752) (lf 128107132035271) (lf 128107132035271)) (node (lf 13724904574675183108148) (lf 1130534364192292972) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 29139004497941) (lf 13087801408) (lf 29139004497941) (lf 29139004497941)) (node (lf 134702322573477) (lf 8264916051025648255006) (lf 134702322573477) (lf 134702322573477)) (node (lf 1761367) (lf 1044920335097200652) (lf 1761367) (lf 1761367)) (node (lf 3285391) (lf 8781695088973470040072) (lf 3285391) (lf 3285391))) (node (node (lf 13745439023113) (lf 900799095143464976) (lf 13745439023113) (lf 13745439023113)) (node (lf 12416639129) (lf 963875879145439272) (lf 12416639129) (lf 12416639129)) (node (lf 17114587351) (lf 1130504671606538262) (lf 17114587351) (lf 17114587351)) (node (lf 3408193) (lf 8781478923887937257494) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 155655) (lf 3211609) (lf 127554489745446) (lf 155655)) (node (lf 101165338624136) (lf 9371729694952907980816) (lf 101165338624136) (lf 101165338624136)) (node (lf 2056383) (lf 8264925065921484406828) (lf 2056383) (lf 2056383)) (node (lf 1876163) (lf 12349300792) (lf 1876163) (lf 1876163))) (node (node (lf 79790579942186610048679940) (lf 963849490866397200) (lf 8707755006783841157158) (lf 79790579942186610048679940)) (node (lf 1035923583015338118) (lf 9371720692151699734552) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 15369576645) (lf 105565196386356) (lf 15369576645) (lf 15369576645)) (node (lf 15906726059) (lf 1071957876786708536) (lf 15906726059) (lf 15906726059))) (node (node (lf 96217938911371) (lf 783720896249823267) (lf 96217938911371) (lf 96217938911371)) (node (lf 1071961176664227982) (lf 95667980976156) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14027366541) (lf 698136016694919176) (lf 14027366541) (lf 14027366541)) (node (lf 17114783927) (lf 7305586267904576503816) (lf 17114783927) (lf 17114783927))) (node (node (lf 99516339626117) (lf 15033983072) (lf 99516339626117) (lf 99516339626117)) (node (lf 65424767508519) (lf 8265006123018195828766) (lf 65424767508519) (lf 65424767508519)) (node (lf 5839167513) (lf 1130504671069667342) (lf 5839167513) (lf 5839167513)) (node (lf 3522833) (lf 8560036925811680657422) (lf 3522833) (lf 3522833)))) (node (node (node (lf 7158066364012550996100) (lf 3309923) (lf 114362497499206) (lf 7158066364012550996100)) (node (lf 990895282651873420) (lf 9371810759746200797200) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 4094009373) (lf 8265006130714777223212) (lf 4094009373) (lf 4094009373)) (node (lf 7315693637) (lf 16846323828) (lf 7315693637) (lf 7315693637))) (node (node (lf 900803497552822404) (lf 1008913529116033048) (lf 8781541992974418231352) (lf 900803497552822404)) (node (lf 31338833158153) (lf 105563317338136) (lf 31338833158153) (lf 31338833158153)) (node (lf 963880284776317062) (lf 7379562420672666271798) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 139654017663206) (lf 1130537660042870852) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 44531361882121) (lf 1008913530458210348) (lf 44531361882121) (lf 44531361882121)) (node (lf 532525) (lf 105563585773596) (lf 532525) (lf 532525)) (node (lf 15101206729) (lf 891797947497889800) (lf 15101206729) (lf 15101206729)) (node (lf 16443580601) (lf 8560027915313891016712) (lf 16443580601) (lf 16443580601))) (node (node (lf 30238650327047) (lf 7379382255796850196496) (lf 30238650327047) (lf 30238650327047)) (node (lf 135801968418967) (lf 783720896249823272) (lf 135801968418967) (lf 135801968418967)) (node (lf 2056413) (lf 10403086356) (lf 2056413) (lf 2056413)) (node (lf 3490079) (lf 6789149498030877360148) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13221568645) (lf 3449251) (lf 6789149506826970382372) (lf 13221568645)) (node (lf 352291) (lf 6715317487938654404632) (lf 352291) (lf 352291)) (node (lf 4228309023) (lf 98967723868206) (lf 4228309023) (lf 4228309023)) (node (lf 1892455) (lf 1130534359360454692) (lf 1892455) (lf 1892455))) (node (node (lf 9887652990688889487364) (lf 1144021518205829148) (lf 8707908145663846449220) (lf 9887652990688889487364)) (node (lf 8633859947400709554314) (lf 9371954879332323426328) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57729796874309) (lf 8265105215404137693238) (lf 57729796874309) (lf 57729796874309)) (node (lf 7986913395) (lf 1130531063778312272) (lf 7986913395) (lf 7986913395))) (node (node (lf 82814444134824463330082835) (lf 1008913530995081268) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 64324987412501) (lf 819741997224230942) (lf 64324987412501) (lf 64324987412501)) (node (lf 102762974726246480931749908) (lf 10403020812) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 140203773386943) (lf 9076626821371245559816) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 118209782145171) (lf 6641539514444890226704) (lf 118209782145171) (lf 118209782145171)) (node (lf 35737953542185) (lf 819754091852234792) (lf 35737953542185) (lf 35737953542185)) (node (lf 761941) (lf 1071941933398343700) (lf 761941) (lf 761941)) (node (lf 3424565) (lf 130851950936086) (lf 3424565) (lf 3424565)))) (node (node (node (lf 2617434119) (lf 878287698908119056) (lf 8707908128071660404772) (lf 2617434119)) (node (lf 810742502000967812) (lf 9371657641756916432920) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1441187619047702584) (lf 7822320302841473335342) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16577847527) (lf 1130533259983028262) (lf 16577847527) (lf 16577847527))) (node (node (lf 10537246853) (lf 107214061027368) (lf 10537246853) (lf 10537246853)) (node (lf 3154436111) (lf 954848888546983964) (lf 3154436111) (lf 3154436111)) (node (lf 114912455598217) (lf 117661166649416) (lf 114912455598217) (lf 114912455598217)) (node (lf 16443547829) (lf 1130538762373087342) (lf 16443547829) (lf 16443547829))) (node (node (lf 46731190509573) (lf 963877535526600768) (lf 46731190509573) (lf 46731190509573)) (node (lf 101716973625493) (lf 7822203200455068467230) (lf 101716973625493) (lf 101716973625493)) (node (lf 5839052823) (lf 1071941932861472780) (lf 5839052823) (lf 5839052823)) (node (lf 3350935) (lf 90169349013516) (lf 3350935) (lf 3350935))) (node (node (lf 1677910025) (lf 1143993478645350416) (lf 1677910025) (lf 1677910025)) (node (lf 12953526425) (lf 963880277192015912) (lf 12953526425) (lf 12953526425)) (node (lf 193520556802128) (lf 1130512368188047382) (lf 193520556802128) (lf 193520556802128)) (node (lf 3178821) (lf 9076734915458884042774) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1106053) (lf 3359067) (lf 108863999754296) (lf 1106053)) (node (lf 1286299) (lf 7822230214356251344912) (lf 1286299) (lf 1286299)) (node (lf 1400987) (lf 98967589650476) (lf 1400987) (lf 1400987)) (node (lf 1892547) (lf 16845930564) (lf 1892547) (lf 1892547))) (node (node (lf 79791760605869320014209030) (lf 711652308504789016) (lf 8560226090190170095654) (lf 79791760605869320014209030)) (node (lf 31338833174565) (lf 7822203197156533583896) (lf 31338833174565) (lf 31338833174565)) (node (lf 14295801989) (lf 9371810779537410097204) (lf 14295801989) (lf 14295801989)) (node (lf 1941613) (lf 1130538758749208632) (lf 1941613) (lf 1941613))) (node (node (lf 783705509597364358) (lf 864785690750451747) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 3154485265) (lf 6715425576528734748700) (lf 3154485265) (lf 3154485265)) (node (lf 14832672909) (lf 698140414741495816) (lf 14832672909) (lf 14832672909)) (node (lf 140204310421719) (lf 90169080578056) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 6641530511650192507012) (lf 1144030862041055299) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 93694038668630720082395158) (lf 8265042151815214858270) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 6510256201) (lf 1130512367651176462) (lf 6510256201) (lf 6510256201)) (node (lf 3162391) (lf 101165002326036) (lf 3162391) (lf 3162391)))) (node (node (node (lf 2483101701) (lf 3211625) (lf 127557308317776) (lf 2483101701)) (node (lf 1288063580369010710) (lf 9371846788543219826704) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 12953559213) (lf 7896107278036934131756) (lf 12953559213) (lf 12953559213)) (node (lf 6778560549) (lf 747687708499165220) (lf 6778560549) (lf 6778560549))) (node (node (lf 1006739467) (lf 878288799225069596) (lf 8781587028970692018232) (lf 1006739467)) (node (lf 7046897705) (lf 9371810764144247308312) (lf 7046897705) (lf 7046897705)) (node (lf 1646665) (lf 8265006136212335362102) (lf 1646665) (lf 1646665)) (node (lf 139654017630382) (lf 1130517868967493702) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 79724190736521) (lf 900815587818102830) (lf 79724190736521) (lf 79724190736521)) (node (lf 335889) (lf 9371846795140289593372) (lf 335889) (lf 335889)) (node (lf 123159329702032) (lf 1044920334828765192) (lf 123159329702032) (lf 123159329702032)) (node (lf 2056435) (lf 7674593206973476683784) (lf 2056435) (lf 2056435))) (node (node (lf 84023517546408279781031942) (lf 8264825971336519286800) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 9076653869361651925158) (lf 11543085096) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 2056415) (lf 747682760227078164) (lf 2056415) (lf 2056415)) (node (lf 3227941) (lf 7305739396888977145876) (lf 3227941) (lf 3227941)))) (node (node (node (lf 11074183301) (lf 3391869) (lf 8781397866791225835556) (lf 11074183301)) (node (lf 1400995) (lf 8264843990133075312664) (lf 1400995) (lf 1400995)) (node (lf 8523341855) (lf 100067235512366) (lf 8523341855) (lf 8523341855)) (node (lf 7047274535) (lf 1130538757407031332) (lf 7047274535) (lf 7047274535))) (node (node (lf 95117487743115) (lf 864777994370547742) (lf 9076734941847163109446) (lf 95117487743115)) (node (lf 7315234829) (lf 6641539521041959993372) (lf 7315234829) (lf 7315234829)) (node (lf 57729259970569) (lf 7822320312737077985344) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577880275) (lf 1130537660848177232) (lf 16577880275) (lf 16577880275))) (node (node (lf 12013723795) (lf 13087719478) (lf 12013723795) (lf 12013723795)) (node (lf 64324987297813) (lf 1008893184392364062) (lf 64324987297813) (lf 64324987297813)) (node (lf 121510330671253) (lf 747682759690207244) (lf 121510330671253) (lf 121510330671253)) (node (lf 1843393) (lf 8707745983091911983112) (lf 1843393) (lf 1843393))) (node (node (lf 118209782145159) (lf 86871082516496) (lf 118209782145159) (lf 118209782145159)) (node (lf 11511056563710617616408) (lf 963869282075574312) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 1843421) (lf 1130538756333289492) (lf 1843421) (lf 1843421)) (node (lf 3211577) (lf 8560027923010472411158) (lf 3211577) (lf 3211577)))) (node (node (node (lf 10134560903) (lf 878296495001272336) (lf 7305739406784581795878) (lf 10134560903)) (node (lf 8412526040113556504708) (lf 900803493189976088) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 614467) (lf 117659421818926) (lf 614467) (lf 614467)) (node (lf 16577781927) (lf 1130537658029604902) (lf 16577781927) (lf 16577781927))) (node (node (lf 1171471) (lf 107215269134376) (lf 1171471) (lf 1171471)) (node (lf 61026049810447) (lf 6420241642551826022428) (lf 61026049810447) (lf 61026049810447)) (node (lf 936859236700815496) (lf 9371900862525073948744) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 2023543) (lf 9076428662987640897544) (lf 2023543) (lf 2023543))) (node (node (lf 86321931657363) (lf 13423370312) (lf 86321931657363) (lf 86321931657363)) (node (lf 134702859460757) (lf 7379508364282998194206) (lf 134702859460757) (lf 134702859460757)) (node (lf 118211661586583) (lf 1107970729880502284) (lf 118211661586583) (lf 118211661586583)) (node (lf 3178761) (lf 8560036924712169029644) (lf 3178761) (lf 3178761))) (node (node (lf 3825410069) (lf 7084324422609508073488) (lf 3825410069) (lf 3825410069)) (node (lf 516147) (lf 15033172008) (lf 516147) (lf 516147)) (node (lf 843877) (lf 1130531059885998102) (lf 843877) (lf 843877)) (node (lf 3293509) (lf 91270471270436) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1597573) (lf 3318163) (lf 134152767569976) (lf 1597573)) (node (lf 1286173) (lf 100065222246416) (lf 1286173) (lf 1286173)) (node (lf 1548349) (lf 9371756731943835041836) (lf 1548349) (lf 1548349)) (node (lf 1925283) (lf 13959913552) (lf 1925283) (lf 1925283))) (node (node (lf 110511187370119) (lf 864774695835664408) (lf 9003083055948826001446) (lf 110511187370119)) (node (lf 2751782921) (lf 8264952076524132401176) (lf 2751782921) (lf 2751782921)) (node (lf 12027664485213765386246) (lf 116560312827956) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 15906726061) (lf 1130517868833275972) (lf 15906726061) (lf 15906726061))) (node (node (lf 1187857) (lf 11544059948) (lf 1187857) (lf 1187857)) (node (lf 385065) (lf 8264952078723155656732) (lf 385065) (lf 385065)) (node (lf 1062963874826322060) (lf 738675560167014408) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 2023669) (lf 108860778528776) (lf 2023669) (lf 2023669))) (node (node (lf 7822230220957683957892) (lf 1144037463741677664) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 93696104730989123407757334) (lf 123155906297886) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1549291054145634328) (lf 1130531059349127182) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 3375389) (lf 127553281785876) (lf 3375389) (lf 3375389)))) (node (node (node (lf 4630618117) (lf 3178869) (lf 135253889826896) (lf 4630618117)) (node (lf 122606218043535) (lf 139647641436176) (lf 122606218043535) (lf 122606218043535)) (node (lf 12684992669) (lf 123156845821996) (lf 12684992669) (lf 12684992669)) (node (lf 15638241445) (lf 882795697320525860) (lf 15638241445) (lf 15638241445))) (node (node (lf 11476770955) (lf 878300893853155356) (lf 8781695115361749106744) (lf 11476770955)) (node (lf 3154485291) (lf 9371846792941266337816) (lf 3154485291) (lf 3154485291)) (node (lf 40136939708425) (lf 9371846809433940754486) (lf 40136939708425) (lf 40136939708425)) (node (lf 909421) (lf 1130533262130511942) (lf 909421) (lf 909421))) (node (node (lf 79724123619464) (lf 1008901980485435427) (lf 79724123619464) (lf 79724123619464)) (node (lf 12282405043) (lf 139648446742556) (lf 12282405043) (lf 12282405043)) (node (lf 16309215443) (lf 1130534357481406472) (lf 16309215443) (lf 16309215443)) (node (lf 1711431637323710524) (lf 9002758780282980319240) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 87421443301511) (lf 6641530507245635469328) (lf 87421443301511) (lf 87421443301511)) (node (lf 9076653868811560468630) (lf 810743593928343592) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1728667) (lf 882790749048438804) (lf 1728667) (lf 1728667)) (node (lf 3162407) (lf 8781587009179482718228) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1105927) (lf 3539325) (lf 7305739405685070168100) (lf 1105927)) (node (lf 88253503491431971867082756) (lf 6641539518842936737816) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 17114341567) (lf 9371765740242601426990) (lf 17114341567) (lf 17114341567)) (node (lf 7986798663) (lf 1130511269750145062) (lf 7986798663) (lf 7986798663))) (node (node (lf 11610988683) (lf 954849988058832926) (lf 8707908152260916215888) (lf 11610988683)) (node (lf 130303739076749) (lf 7895918118056491204636) (lf 130303739076749) (lf 130303739076749)) (node (lf 7047028745) (lf 117660629778496) (lf 7047028745) (lf 7047028745)) (node (lf 2007157) (lf 1130534363923857512) (lf 2007157) (lf 2007157))) (node (node (lf 15944596496403) (lf 1144014369366499382) (lf 15944596496403) (lf 15944596496403)) (node (lf 93091568025198314593222676) (lf 7379472335485979164702) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1098999269653364884) (lf 1130511268005314572) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3195139) (lf 8560181037701221892104) (lf 3195139) (lf 3195139))) (node (node (lf 7896026202252887867526) (lf 783705503087001616) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 101717107974297) (lf 12214255656) (lf 101717107974297) (lf 101717107974297)) (node (lf 1810589) (lf 1130493676490096662) (lf 1810589) (lf 1810589)) (node (lf 3506491) (lf 9076545764274534137878) (lf 3506491) (lf 3506491)))) (node (node (node (lf 11208351879) (lf 878307490117713936) (lf 8781478932684030279718) (lf 11208351879)) (node (lf 88858040197222780681601030) (lf 6420241640352802766872) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1663171) (lf 8265096203806836424750) (lf 1663171) (lf 1663171)) (node (lf 7047028777) (lf 1130511270958104632) (lf 7047028777) (lf 7047028777))) (node (node (lf 25840603750411) (lf 1597480) (lf 25840603750411) (lf 25840603750411)) (node (lf 131403384971407) (lf 7379472334386467536924) (lf 131403384971407) (lf 131403384971407)) (node (lf 1486246156182241290) (lf 123159530176596) (lf 1486246156182241290) (lf 1486246156182241290)) (node (lf 13798732086116386258998) (lf 5534689829625983565832) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 117108525670547) (lf 1008916280780783688) (lf 117108525670547) (lf 117108525670547)) (node (lf 9002857885867424759956) (lf 8264952079822667284510) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1108007568553951430) (lf 1130485979371716622) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3326217) (lf 90169483231246) (lf 3326217) (lf 3326217))) (node (node (lf 101715094462613) (lf 9371720687753653223440) (lf 101715094462613) (lf 101715094462613)) (node (lf 1564861) (lf 1144037459110920232) (lf 1564861) (lf 1564861)) (node (lf 942183) (lf 1098963531296833558) (lf 942183) (lf 942183)) (node (lf 3227975) (lf 114360215797796) (lf 3227975) (lf 3227975)))))) (node (node (node (node (node (lf 155653) (lf 3342667) (lf 107763280150566) (lf 155653)) (node (lf 101165338640532) (lf 95667175669776) (lf 101165338640532) (lf 101165338640532)) (node (lf 1564851) (lf 95669054717996) (lf 1564851) (lf 1564851)) (node (lf 1892581) (lf 16845668388) (lf 1892581) (lf 1892581))) (node (node (lf 7305658333200028598407) (lf 954842291477176336) (lf 8781532975879558823974) (lf 7305658333200028598407)) (node (lf 127005875364007) (lf 7822194189957278826520) (lf 127005875364007) (lf 127005875364007)) (node (lf 97926681115941660810297348) (lf 100067638165556) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7449976939) (lf 1044936279022436408) (lf 7449976939) (lf 7449976939))) (node (node (lf 87420906365063) (lf 123158389325864) (lf 87420906365063) (lf 87420906365063)) (node (lf 1071961176664260774) (lf 6715398554930970476572) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 13624713357) (lf 9371909876321398472788) (lf 13624713357) (lf 13624713357)) (node (lf 16577880247) (lf 6124994647185017716744) (lf 16577880247) (lf 16577880247))) (node (node (lf 99516071190661) (lf 14362001475) (lf 99516071190661) (lf 99516071190661)) (node (lf 31339772796967) (lf 105563719991326) (lf 31339772796967) (lf 31339772796967)) (node (lf 9076798001593970114710) (lf 747682759824424974) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3162383) (lf 127552879132686) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1204363) (lf 3539297) (lf 129755526299716) (lf 1204363)) (node (lf 846763051944411276) (lf 105562780467216) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 4094074925) (lf 105564659515436) (lf 4094074925) (lf 4094074925)) (node (lf 7852597349) (lf 15973179502) (lf 7852597349) (lf 7852597349))) (node (node (lf 684626317392527492) (lf 954870333587488792) (lf 7674737348549831868472) (lf 684626317392527492)) (node (lf 3825541157) (lf 8264961083723387158552) (lf 3825541157) (lf 3825541157)) (node (lf 127007083520135) (lf 8265105214304626065460) (lf 127007083520135) (lf 127007083520135)) (node (lf 8523735087) (lf 1071964473856475204) (lf 8523735087) (lf 8523735087))) (node (node (lf 44531361898505) (lf 963864884029186092) (lf 44531361898505) (lf 44531361898505)) (node (lf 3020234769) (lf 7896026204447548293148) (lf 3020234769) (lf 3020234769)) (node (lf 6510223433) (lf 1130504670667014152) (lf 6510223433) (lf 6510223433)) (node (lf 16577798329) (lf 135249057988616) (lf 16577798329) (lf 16577798329))) (node (node (lf 47832447000599) (lf 6641512492847125954576) (lf 47832447000599) (lf 47832447000599)) (node (lf 135802102669479) (lf 8265105202209998159902) (lf 135802102669479) (lf 135802102669479)) (node (lf 1827037) (lf 1130538755930636302) (lf 1827037) (lf 1827037)) (node (lf 3359007) (lf 6125057704176870785044) (lf 3359007) (lf 3359007)))) (node (node (node (lf 9463472261) (lf 3277175) (lf 135255768875116) (lf 9463472261)) (node (lf 8191210140077751713934) (lf 702645107438092312) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4362592287) (lf 8265105209906579554348) (lf 4362592287) (lf 4362592287)) (node (lf 16443547813) (lf 1062939682415673380) (lf 16443547813) (lf 16443547813))) (node (node (lf 1155085) (lf 954870333855924252) (lf 8560181070686570725444) (lf 1155085)) (node (lf 11745452171) (lf 7896161310237346398232) (lf 11745452171) (lf 11745452171)) (node (lf 4899528713) (lf 7896161326730020814902) (lf 4899528713) (lf 4899528713)) (node (lf 893033) (lf 1107994370387132486) (lf 893033) (lf 893033))) (node (node (lf 114358941221000) (lf 12080144436) (lf 114358941221000) (lf 114358941221000)) (node (lf 8929043885775664726162) (lf 9371909845535072895004) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 5704818709) (lf 698136016963354636) (lf 5704818709) (lf 5704818709)) (node (lf 1720444884563640382) (lf 8707691939896383438856) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 118209782161559) (lf 711647908646338576) (lf 118209782161559) (lf 118209782161559)) (node (lf 35737953558569) (lf 954858784151683112) (lf 35737953558569) (lf 35737953558569)) (node (lf 6510321749) (lf 1044920335634071572) (lf 6510321749) (lf 6510321749)) (node (lf 3326247) (lf 108861718052886) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1543626759) (lf 3506559) (lf 7305793448880598712356) (lf 1543626759)) (node (lf 125906229502117) (lf 7822131139562495524888) (lf 125906229502117) (lf 125906229502117)) (node (lf 17114325167) (lf 8265006131814288850990) (lf 17114325167) (lf 17114325167)) (node (lf 16577798375) (lf 1044926383417786406) (lf 16577798375) (lf 16577798375))) (node (node (lf 10537279629) (lf 94568939094056) (lf 9003074085033454960744) (lf 10537279629)) (node (lf 8707709974640019669132) (lf 810733698323644444) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 114912455614601) (lf 9371900858127027437632) (lf 114912455614601) (lf 114912455614601)) (node (lf 16443662549) (lf 1130537662727225452) (lf 16443662549) (lf 16443662549))) (node (node (lf 46731190542357) (lf 954868679756480547) (lf 46731190542357) (lf 46731190542357)) (node (lf 134702322573461) (lf 7084333437505344225310) (lf 134702322573461) (lf 134702322573461)) (node (lf 5839151175) (lf 1130531059214909452) (lf 5839151175) (lf 5839151175)) (node (lf 3293443) (lf 9076842994153359736840) (lf 3293443) (lf 3293443))) (node (node (lf 31337759301653) (lf 9664004112) (lf 31337759301653) (lf 31337759301653)) (node (lf 106115288703129) (lf 1008911876090232872) (lf 106115288703129) (lf 106115288703129)) (node (lf 14967038111) (lf 882790749182656534) (lf 14967038111) (lf 14967038111)) (node (lf 3506497) (lf 9076626829067826954262) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 548871) (lf 3277145) (lf 130853024677926) (lf 548871)) (node (lf 237595) (lf 7084360451406527102992) (lf 237595) (lf 237595)) (node (lf 1466539) (lf 9371729710346070769708) (lf 1466539) (lf 1466539)) (node (lf 1876131) (lf 16845832248) (lf 1876131) (lf 1876131))) (node (node (lf 79791760533807327459983364) (lf 963877532305375248) (lf 8781541983078813581350) (lf 79791760533807327459983364)) (node (lf 1035927981061849222) (lf 7084333434206809341976) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 13490495621) (lf 7822284277342989189172) (lf 13490495621) (lf 13490495621)) (node (lf 16040943819) (lf 1130534360702631992) (lf 16040943819) (lf 16040943819))) (node (node (lf 96217938911367) (lf 783720904101576748) (lf 96217938911367) (lf 96217938911367)) (node (lf 8781505959233624260750) (lf 7822203199355556839452) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 15906611409) (lf 1130481580922486792) (lf 15906611409) (lf 15906611409)) (node (lf 16577781975) (lf 7674521149379438624776) (lf 16577781975) (lf 16577781975))) (node (node (lf 117108525670533) (lf 17046683715) (lf 117108525670533) (lf 117108525670533)) (node (lf 65424767508503) (lf 109961766567966) (lf 65424767508503) (lf 65424767508503)) (node (lf 6510272585) (lf 882790748645785614) (lf 6510272585) (lf 6510272585)) (node (lf 3490067) (lf 9002839848374808018958) (lf 3490067) (lf 3490067)))) (node (node (node (lf 1089541) (lf 3408231) (lf 127556637229126) (lf 1089541)) (node (lf 8117414155484147122316) (lf 109960827043856) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 499757) (lf 9371810775139363586092) (lf 499757) (lf 499757)) (node (lf 7315693605) (lf 16509747227) (lf 7315693605) (lf 7315693605))) (node (node (lf 900803498022609030) (lf 1143997876691820568) (lf 9002902921859335503928) (lf 900803498022609030)) (node (lf 57728185999397) (lf 7822284261949826400280) (lf 57728185999397) (lf 57728185999397)) (node (lf 1035937878814244998) (lf 105565330604086) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1144045712696983726) (lf 1107993270875504708) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 5435957261) (lf 1144008871808360492) (lf 5435957261) (lf 5435957261)) (node (lf 368657) (lf 7896071240443822080028) (lf 368657) (lf 368657)) (node (lf 14027399313) (lf 1130512367248523272) (lf 14027399313) (lf 14027399313)) (node (lf 1908921) (lf 8707601867903835865096) (lf 1908921) (lf 1908921))) (node (node (lf 47830836371463) (lf 83572547584016) (lf 47830836371463) (lf 47830836371463)) (node (lf 105015642742935) (lf 810742494416699432) (lf 105015642742935) (lf 105015642742935)) (node (lf 1810587) (lf 16845537300) (lf 1810587) (lf 1810587)) (node (lf 3522847) (lf 7305658332095684329492) (lf 3522847) (lf 3522847)))) (node (node (node (lf 10000375941) (lf 3187075) (lf 7305658340891777351716) (lf 10000375941)) (node (lf 417827) (lf 85772107743256) (lf 417827) (lf 417827)) (node (lf 8523341879) (lf 7896017207143898185774) (lf 8523341879) (lf 8523341879)) (node (lf 7449944167) (lf 1098968479434702884) (lf 7449944167) (lf 7449944167))) (node (node (lf 9887652997286160605194) (lf 86865915215902) (lf 8781695121958818873412) (lf 9887652997286160605194)) (node (lf 1417261) (lf 711654505716105244) (lf 1417261) (lf 1417261)) (node (lf 44535120437257) (lf 9371909859828724056118) (lf 44535120437257) (lf 44535120437257)) (node (lf 16577896691) (lf 1130533262801600592) (lf 16577896691) (lf 16577896691))) (node (node (lf 10134659219) (lf 1144013269854871604) (lf 10134659219) (lf 10134659219)) (node (lf 31339638464533) (lf 864777994169024542) (lf 31339638464533) (lf 31339638464533)) (node (lf 134704470319301) (lf 16845471756) (lf 134704470319301) (lf 134704470319301)) (node (lf 9408965512754617893054) (lf 7305793433487435923464) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 100615985488007) (lf 6715326490739862650896) (lf 100615985488007) (lf 100615985488007)) (node (lf 35737953542169) (lf 900818886352863272) (lf 35737953542169) (lf 35737953542169)) (node (lf 6241820701) (lf 1130534358286712852) (lf 6241820701) (lf 6241820701)) (node (lf 3359031) (lf 135249997512726) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4764917767) (lf 711647910458277904) (lf 8781695104366632828964) (lf 4764917767)) (node (lf 1026919682631049378) (lf 774702701744554008) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 106115624304824) (lf 7896107279136445759534) (lf 106115624304824) (lf 106115624304824)) (node (lf 16040911047) (lf 1071947981182058534) (lf 16040911047) (lf 16040911047))) (node (node (lf 11610988677) (lf 98959536488483) (lf 11610988677) (lf 11610988677)) (node (lf 7449468967) (lf 963856087935942684) (lf 7449468967) (lf 7449468967)) (node (lf 128106595131529) (lf 123158724870216) (lf 128106595131529) (lf 128106595131529)) (node (lf 16443416757) (lf 76974940848136) (lf 16443416757) (lf 16443416757))) (node (node (lf 46732801187861) (lf 1144019866924638272) (lf 46732801187861) (lf 46732801187861)) (node (lf 134702591025317) (lf 7895990176750040891422) (lf 134702591025317) (lf 134702591025317)) (node (lf 7986667543) (lf 1130534357749841932) (lf 7986667543) (lf 7986667543)) (node (lf 3375365) (lf 114358605185036) (lf 3375365) (lf 3375365))) (node (node (lf 3825410071) (lf 6420241635954756255760) (lf 3825410071) (lf 3825410071)) (node (lf 864792845495992472) (lf 1144024264971190312) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 15101321425) (lf 936833944711200790) (lf 15101321425) (lf 15101321425)) (node (lf 3195205) (lf 8707908120375079010326) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1138821) (lf 3391835) (lf 114361557975096) (lf 1138821)) (node (lf 1302683) (lf 8264952072126085890064) (lf 1302683) (lf 1302683)) (node (lf 2056363) (lf 7822230229749414133804) (lf 2056363) (lf 2056363)) (node (lf 1892515) (lf 13288128539) (lf 1892515) (lf 1892515))) (node (node (lf 79791760605869320014209028) (lf 774702703288090648) (lf 9076734924254977064998) (lf 79791760605869320014209028)) (node (lf 22542605918217) (lf 7895990173451506008088) (lf 22542605918217) (lf 22542605918217)) (node (lf 8412670170696942895236) (lf 109963242962996) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 893035) (lf 891820488761327684) (lf 893035) (lf 893035))) (node (node (lf 783713206245908618) (lf 864785690951942188) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 385069) (lf 7379508363183486566428) (lf 385069) (lf 385069)) (node (lf 15906414733) (lf 1130485978969063432) (lf 15906414733) (lf 15906414733)) (node (lf 140204310323415) (lf 91268592222216) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 7822122132367603810436) (lf 1144030866671910996) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 93696104730989123407855654) (lf 9371846796239801221150) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 6510256153) (lf 936833944174329870) (lf 6510256153) (lf 6510256153)) (node (lf 3277079) (lf 107762072190996) (lf 3277079) (lf 3277079)))) (node (node (node (lf 4630585349) (lf 3260777) (lf 129756331606096) (lf 4630585349)) (node (lf 1288063580369010702) (lf 116557896908816) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 12953559197) (lf 9371846803936382615596) (lf 12953559197) (lf 12953559197)) (node (lf 15906709733) (lf 1130494776941264932) (lf 15906709733) (lf 15906709733))) (node (node (lf 2885787659) (lf 89620666974236) (lf 9002947957855609290808) (lf 2885787659)) (node (lf 7046766601) (lf 109961363914776) (lf 7046766601) (lf 7046766601)) (node (lf 44535120453701) (lf 109963377180726) (lf 44535120453701) (lf 44535120453701)) (node (lf 1144045712696983726) (lf 1044943975603830854) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 114908697059469) (lf 11678277678) (lf 114908697059469) (lf 114908697059469)) (node (lf 532497) (lf 116558702215196) (lf 532497) (lf 532497)) (node (lf 14430150867) (lf 1130531058946473992) (lf 14430150867) (lf 14430150867)) (node (lf 2056427) (lf 8560036922513145774088) (lf 2056427) (lf 2056427))) (node (node (lf 87421443301523) (lf 9371630615761105649680) (lf 87421443301523) (lf 87421443301523)) (node (lf 9076653869361651925142) (lf 963864884028997672) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1826971) (lf 1130494775867523092) (lf 1826971) (lf 1826971)) (node (lf 3260709) (lf 7674674278363839266836) (lf 3260709) (lf 3260709)))) (node (node (node (lf 13221666949) (lf 3416479) (lf 9002758795676143108132) (lf 13221666949)) (node (lf 1466531) (lf 9371648634557661675544) (lf 1466531) (lf 1466531)) (node (lf 12953575607) (lf 7822239238048180518958) (lf 12953575607) (lf 12953575607)) (node (lf 7986864231) (lf 828753601303609382) (lf 7986864231) (lf 7986864231))) (node (node (lf 9731940491) (lf 900806791725080606) (lf 8781695123058330501190) (lf 9731940491)) (node (lf 59926403915789) (lf 7379409283991684235292) (lf 59926403915789) (lf 59926403915789)) (node (lf 7047094345) (lf 7896107289032050409536) (lf 7047094345) (lf 7047094345)) (node (lf 16577880243) (lf 1130538760359821392) (lf 16577880243) (lf 16577880243))) (node (node (lf 14161207443) (lf 954870335600754742) (lf 14161207443) (lf 14161207443)) (node (lf 93089501971846011145191444) (lf 1144001175226744862) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 134704470204565) (lf 1130494775330652172) (lf 134704470204565) (lf 134704470204565)) (node (lf 17047486656) (lf 8781532959386884407304) (lf 17047486656) (lf 17047486656))) (node (node (lf 6715326495144419672198) (lf 7822131135164449013776) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 11511025036863824265240) (lf 1008905279020367912) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 15101304989) (lf 10403102742) (lf 15101304989) (lf 15101304989)) (node (lf 3277113) (lf 7674593214670058078230) (lf 3277113) (lf 3277113)))) (node (node (node (lf 11208302727) (lf 783715955024183312) (lf 7674674288259443916838) (lf 11208302727)) (node (lf 1368103) (lf 963853888912687128) (lf 1368103) (lf 1368103)) (node (lf 680003) (lf 123156980039726) (lf 680003) (lf 680003)) (node (lf 15503777959) (lf 1107976778201088038) (lf 15503777959) (lf 15503777959))) (node (node (lf 17043571204107) (lf 109962102112296) (lf 17043571204107) (lf 17043571204107)) (node (lf 61026049777679) (lf 6641602571436743295004) (lf 61026049777679) (lf 61026049777679)) (node (lf 1044945627757707400) (lf 8265105225299742343240) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 69826975260727) (lf 78074452492296) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 99516071190675) (lf 954873077803057219) (lf 99516071190675) (lf 99516071190675)) (node (lf 134702322458773) (lf 98966650126366) (lf 134702322458773) (lf 134702322458773)) (node (lf 135804116164759) (lf 1130538755796418572) (lf 135804116164759) (lf 135804116164759)) (node (lf 3211529) (lf 7305739392490930634764) (lf 3211529) (lf 3211529))) (node (node (lf 3825410057) (lf 7379472327789397770256) (lf 3825410057) (lf 3825410057)) (node (lf 516123) (lf 17046683688) (lf 516123) (lf 516123)) (node (lf 942181) (lf 1130533258909286422) (lf 942181) (lf 942181)) (node (lf 3342661) (lf 101166076067876) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1138823) (lf 3375457) (lf 135252279214136) (lf 1138823)) (node (lf 10478164998020038606868) (lf 7822239221555506102288) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 4362575925) (lf 7084369473998944649260) (lf 4362575925) (lf 4362575925)) (node (lf 1990851) (lf 16846028880) (lf 1990851) (lf 1990851))) (node (node (lf 84122371432581) (lf 900803493190197272) (lf 9076870032243798425638) (lf 84122371432581)) (node (lf 7046766631) (lf 7084369463003828371480) (lf 7046766631) (lf 7046766631)) (node (lf 12027736542807803314182) (lf 117659824472116) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15906676909) (lf 1044942876092203076) (lf 15906676909) (lf 15906676909))) (node (node (lf 9346855575561) (lf 13087637548) (lf 9346855575561) (lf 9346855575561)) (node (lf 4362461201) (lf 9371756723147742019612) (lf 4362461201) (lf 4362461201)) (node (lf 1062970472298791052) (lf 1130493675550572552) (lf 1062970472298791052) (lf 1062970472298791052)) (node (lf 16577896681) (lf 114358336749576) (lf 16577896681) (lf 16577896681))) (node (node (lf 7822230220957885309060) (lf 5756068777307456864272) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 93696104730988573316399126) (lf 139648580960286) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1549285556453179416) (lf 1062934733740933134) (lf 1549285556453179416) (lf 1549285556453179416)) (node (lf 3391773) (lf 129752305074196) (lf 3391773) (lf 3391773)))) (node (node (node (lf 2483200005) (lf 3195253) (lf 129757942218856) (lf 2483200005)) (node (lf 855771350710796430) (lf 8265096187314162008080) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 864795044384964764) (lf 139649520484396) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 16443613413) (lf 1130511269615927332) (lf 16443613413) (lf 16443613413))) (node (node (lf 13624254603) (lf 878301993364799516) (lf 9003083065844430651448) (lf 13624254603)) (node (lf 90068884478223274941366282) (lf 116558433779736) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5436416071) (lf 116560447045686) (lf 5436416071) (lf 5436416071)) (node (lf 7449944145) (lf 1071965573368102982) (lf 7449944145) (lf 7449944145))) (node (node (lf 936828446616682632) (lf 1144021519413788718) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 12148170899) (lf 7896161312436369653788) (lf 12148170899) (lf 12148170899)) (node (lf 14430134419) (lf 1098963530357309448) (lf 14430134419) (lf 14430134419)) (node (lf 2089087) (lf 9076545756577952743432) (lf 2089087) (lf 2089087))) (node (node (lf 100615985504407) (lf 6715317483540607893520) (lf 100615985504407) (lf 100615985504407)) (node (lf 1515577) (lf 819750793317302312) (lf 1515577) (lf 1515577)) (node (lf 2056395) (lf 1130511268542185492) (lf 2056395) (lf 2056395)) (node (lf 3211559) (lf 8707908119275567382548) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1006706695) (lf 3359103) (lf 8560118002699601379364) (lf 1006706695)) (node (lf 88255274414894044227608610) (lf 6715326495137909162008) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 12819292335) (lf 7379562416274619760686) (lf 12819292335) (lf 12819292335)) (node (lf 7986798631) (lf 891803996086911014) (lf 7986798631) (lf 7986798631))) (node (node (lf 86321394720901) (lf 954870333990141982) (lf 8781695128555888640080) (lf 86321394720901)) (node (lf 846771849111306380) (lf 8264852999531353325596) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 114912455614661) (lf 123158187999296) (lf 114912455614661) (lf 114912455614661)) (node (lf 7852679221) (lf 1130537662458789992) (lf 7852679221) (lf 7852679221))) (node (node (lf 29139004465171) (lf 1144021519950659638) (lf 29139004465171) (lf 29139004465171)) (node (lf 101716973740197) (lf 94568603549726) (lf 101716973740197) (lf 101716973740197)) (node (lf 1098995421161226388) (lf 891797947766325260) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3219847) (lf 8560226073697495678984) (lf 3219847) (lf 3219847))) (node (node (lf 7896026205551489900678) (lf 810727101253877776) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12416639157) (lf 963870381587218472) (lf 12416639157) (lf 12416639157)) (node (lf 15101321431) (lf 747682760361295894) (lf 15101321431) (lf 15101321431)) (node (lf 3522875) (lf 7305739397988488773654) (lf 3522875) (lf 3522875)))) (node (node (node (lf 13355835527) (lf 900799095143424016) (lf 9002839861568947552294) (lf 13355835527)) (node (lf 88859811084653856798556166) (lf 6641602569237720039448) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1728707) (lf 9371900848231422787630) (lf 1728707) (lf 1728707)) (node (lf 13282128667113555558440) (lf 891813891691561016) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 81604190059559036492267526) (lf 116561319460904) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 131404458746023) (lf 94568469331996) (lf 131404458746023) (lf 131404458746023)) (node (lf 1925323) (lf 139652204838996) (lf 1925323) (lf 1925323)) (node (lf 13798700558169410289718) (lf 81372987424776) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 117110136283283) (lf 1144024264971190339) (lf 117110136283283) (lf 117110136283283)) (node (lf 9002839869819446395028) (lf 100066161770526) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 999917328870719638) (lf 10403037198) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3178765) (lf 91268994875406) (lf 3178765) (lf 3178765))) (node (node (lf 101715094462601) (lf 6641611572038928285712) (lf 101715094462601) (lf 101715094462601)) (node (lf 1548467) (lf 6641611587432091074604) (lf 1548467) (lf 1548467)) (node (lf 843843) (lf 1130537656955863062) (lf 843843) (lf 843843)) (node (lf 3260743) (lf 127554355527716) (lf 3260743) (lf 3260743)))))) (node (node (node (node (node (lf 548869) (lf 3424597) (lf 108862791794726) (lf 548869)) (node (lf 828746454143238280) (lf 7822203192758487072784) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1564843) (lf 7822203208151649861676) (lf 1564843) (lf 1564843)) (node (lf 1925349) (lf 11141341222) (lf 1925349) (lf 1925349))) (node (node (lf 1122313) (lf 954842291477438480) (lf 7674737338654227218470) (lf 1122313)) (node (lf 819750800901554310) (lf 7895981166252251250712) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 11953940565910645915652) (lf 8264961099116549947444) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16040960235) (lf 1130531062167699512) (lf 16040960235) (lf 16040960235))) (node (node (lf 96216999387271) (lf 139646432993320) (lf 96216999387271) (lf 96216999387271)) (node (lf 1071952929991475342) (lf 7084333436405832597532) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 14832771269) (lf 698134917183275016) (lf 14832771269) (lf 14832771269)) (node (lf 17114783975) (lf 6789077433839769534472) (lf 17114783975) (lf 17114783975))) (node (node (lf 117108257235077) (lf 14362894422) (lf 117108257235077) (lf 117108257235077)) (node (lf 34638441930791) (lf 7822284265248361283614) (lf 34638441930791) (lf 34638441930791)) (node (lf 6510272597) (lf 1130494775464869902) (lf 6510272597) (lf 6510272597)) (node (lf 3211535) (lf 130851414065166) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1597579) (lf 3162467) (lf 134153572876356) (lf 1597579)) (node (lf 990878240020267148) (lf 7822284257551779889168) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4094074909) (lf 7822284272944942678060) (lf 4094074909) (lf 4094074909)) (node (lf 7047258181) (lf 16846274670) (lf 7047258181) (lf 7047258181))) (node (node (lf 7379382255801213173892) (lf 963853888912908312) (lf 8560181064089500958776) (lf 7379382255801213173892)) (node (lf 2751766537) (lf 9371765728147973521432) (lf 2751766537) (lf 2751766537)) (node (lf 127008023044231) (lf 9371909858729212428340) (lf 127008023044231) (lf 127008023044231)) (node (lf 140203773485231) (lf 1130534361507938372) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 5435957263) (lf 963877534184423468) (lf 5435957263) (lf 5435957263)) (node (lf 368681) (lf 8264961085922410414108) (lf 368681) (lf 368681)) (node (lf 53331750363153) (lf 882790748243132424) (lf 53331750363153) (lf 53331750363153)) (node (lf 2007273) (lf 6125057697579801018376) (lf 2007273) (lf 2007273))) (node (node (lf 30238650327059) (lf 6715299469142098378768) (lf 30238650327059) (lf 30238650327059)) (node (lf 135802102669463) (lf 9371909846634584522782) (lf 135802102669463) (lf 135802102669463)) (node (lf 1810643) (lf 698140415546802196) (lf 1810643) (lf 1810643)) (node (lf 3408159) (lf 7231862348601457147924) (lf 3408159) (lf 3408159)))) (node (node (node (lf 10000343173) (lf 3309943) (lf 135255903092846) (lf 10000343173)) (node (lf 303139) (lf 6346382606463792283672) (lf 303139) (lf 303139)) (node (lf 8523358271) (lf 9371909854331165917228) (lf 8523358271) (lf 8523358271)) (node (lf 15369543845) (lf 1130533259848810532) (lf 15369543845) (lf 15369543845))) (node (node (lf 24740957921293) (lf 963877533110681628) (lf 9002902928456405270596) (lf 24740957921293)) (node (lf 15772016811) (lf 9371900836136794882072) (lf 15772016811) (lf 15772016811)) (node (lf 57729259986953) (lf 8265096208204882935862) (lf 57729259986953) (lf 57729259986953)) (node (lf 893009) (lf 1130538759688732742) (lf 893009) (lf 893009))) (node (node (lf 1204243) (lf 963869282075697204) (lf 1204243) (lf 1204243)) (node (lf 1482805) (lf 774706000279437342) (lf 1482805) (lf 1482805)) (node (lf 7852433429) (lf 698139315498287116) (lf 7852433429) (lf 7852433429)) (node (lf 17114783983) (lf 8781478916191355863048) (lf 17114783983) (lf 17114783983))) (node (node (lf 100615985488019) (lf 6346391609265000529936) (lf 100615985488019) (lf 100615985488019)) (node (lf 35737953558553) (lf 963865983540641832) (lf 35737953558553) (lf 35737953558553)) (node (lf 794717) (lf 1130531059751780372) (lf 794717) (lf 794717)) (node (lf 3162411) (lf 114359276273686) (lf 3162411) (lf 3162411)))) (node (node (node (lf 2617368583) (lf 3539327) (lf 8560172045895129923620) (lf 2617368583)) (node (lf 125905692565637) (lf 7895918115857467949080) (lf 125905692565637) (lf 125905692565637)) (node (lf 17114325151) (lf 9371810776238875213870) (lf 17114325151) (lf 17114325151)) (node (lf 15638257863) (lf 1130531060959739942) (lf 15638257863) (lf 15638257863))) (node (node (lf 11611021453) (lf 107213926793256) (lf 11611021453) (lf 11611021453)) (node (lf 1062952877763625100) (lf 819740897712603164) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 128106595147913) (lf 8265105220901695832128) (lf 128106595147913) (lf 128106595147913)) (node (lf 16443662517) (lf 1130537662861443182) (lf 16443662517) (lf 16443662517))) (node (node (lf 46732801155093) (lf 954868679756505152) (lf 46732801155093) (lf 46732801155093)) (node (lf 103916265447589) (lf 7379481342685233922078) (lf 103916265447589) (lf 103916265447589)) (node (lf 5839151127) (lf 1062934733606715404) (lf 5839151127) (lf 5839151127)) (node (lf 3318163) (lf 9003074032256896827400) (lf 3318163) (lf 3318163))) (node (node (lf 1677910037) (lf 954842291477217296) (lf 1677910037) (lf 1677910037)) (node (lf 12953526453) (lf 13422362664) (lf 12953526453) (lf 12953526453)) (node (lf 17114587295) (lf 1130511268676403222) (lf 17114587295) (lf 17114587295)) (node (lf 3522881) (lf 7674737329858134196246) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 548883) (lf 3293529) (lf 135251071254566) (lf 548883)) (node (lf 253979) (lf 7379508356586416799760) (lf 253979) (lf 253979)) (node (lf 1466523) (lf 7084360466799689891884) (lf 1466523) (lf 1466523)) (node (lf 1925351) (lf 13153894427) (lf 1925351) (lf 1925351))) (node (node (lf 79791760605864921497911300) (lf 1008913528579162128) (lf 9002902911963730853926) (lf 79791760605864921497911300)) (node (lf 8486322024707295297670) (lf 7379481339386699038744) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 117111478853765) (lf 7896071253637961613364) (lf 117111478853765) (lf 117111478853765)) (node (lf 16040943787) (lf 1130537659237564472) (lf 16040943787) (lf 16040943787))) (node (node (lf 6420178585566483398790) (lf 810742494416699427) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 3154485289) (lf 7895990175650529263644) (lf 3154485289) (lf 3154485289)) (node (lf 15906513037) (lf 698139315229851656) (lf 15906513037) (lf 15906513037)) (node (lf 16577781943) (lf 8559964864919107715080) (lf 16577781943) (lf 16577781943))) (node (node (lf 117110136348821) (lf 963886881576763476) (lf 117110136348821) (lf 117110136348821)) (node (lf 65424633258007) (lf 7822320294045380313118) (lf 65424633258007) (lf 65424633258007)) (node (lf 6510272537) (lf 1130511268139532302) (lf 6510272537) (lf 6510272537)) (node (lf 3195157) (lf 82473304375316) (lf 3195157) (lf 3195157)))) (node (node (node (lf 872488965) (lf 3424615) (lf 130855172161606) (lf 872488965)) (node (lf 1302559) (lf 7822320286348798918672) (lf 1302559) (lf 1302559)) (node (lf 499741) (lf 109962706092076) (lf 499741) (lf 499741)) (node (lf 7852564549) (lf 16510050422) (lf 7852564549) (lf 7852564549))) (node (node (lf 900803498022609028) (lf 1143997876692082712) (lf 9076689898154307928120) (lf 900803498022609028)) (node (lf 57727112224777) (lf 7896071238244798824472) (lf 57727112224777) (lf 57727112224777)) (node (lf 8486466154191170060422) (lf 7822284278442500816950) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 131407344877742) (lf 1130538759554515012) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 5435957257) (lf 900815587817930787) (lf 5435957257) (lf 5435957257)) (node (lf 4362412049) (lf 8265006121918684200988) (lf 4362412049) (lf 4362412049)) (node (lf 15101206673) (lf 936833943771676680) (lf 15101206673) (lf 15101206673)) (node (lf 135256306679992) (lf 6789149491433807593480) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 47832447049751) (lf 7822104113566684741648) (lf 47832447049751) (lf 47832447049751)) (node (lf 135801968320663) (lf 864785690750451752) (lf 135801968320663) (lf 135801968320663)) (node (lf 1827027) (lf 738675560972320788) (lf 1827027) (lf 1827027)) (node (lf 3178789) (lf 9076545763175022510100) (lf 3178789) (lf 3178789)))) (node (node (node (lf 11074117765) (lf 3219847) (lf 8560036937906308562980) (lf 11074117765)) (node (lf 1351843) (lf 7822122132363240767512) (lf 1351843) (lf 1351843)) (node (lf 4228243487) (lf 8264952088618760306734) (lf 4228243487) (lf 4228243487)) (node (lf 7986815079) (lf 1130537657895387172) (lf 7986815079) (lf 7986815079))) (node (node (lf 9887652997286160605188) (lf 810734798842003486) (lf 8560226107782356140102) (lf 9887652997286160605188)) (node (lf 3020201997) (lf 6346391615862070296604) (lf 3020201997) (lf 3020201997)) (node (lf 7047028805) (lf 9371954895824997842998) (lf 7047028805) (lf 7047028805)) (node (lf 16443662547) (lf 1071971070926241872) (lf 16443662547) (lf 16443662547))) (node (node (lf 12013707411) (lf 878307492667850806) (lf 12013707411) (lf 12013707411)) (node (lf 64325255864357) (lf 900806791724859422) (lf 64325255864357) (lf 64325255864357)) (node (lf 117112149942421) (lf 738675560435449868) (lf 117112149942421) (lf 117112149942421)) (node (lf 2089185) (lf 7674728314962298044424) (lf 2089185) (lf 2089185))) (node (node (lf 118208171532423) (lf 7084261372214724771856) (lf 118208171532423) (lf 118208171532423)) (node (lf 31339638497305) (lf 12080021544) (lf 31339638497305) (lf 31339638497305)) (node (lf 761885) (lf 1130537656821645332) (lf 761885) (lf 761885)) (node (lf 3424567) (lf 6789140491931134230550) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4765048839) (lf 89619861667856) (lf 9076843009546522525732) (lf 4765048839)) (node (lf 1026915284114751620) (lf 810731499300388888) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 565315) (lf 9371846805035894243374) (lf 565315) (lf 565315)) (node (lf 16040911015) (lf 1130534359494672422) (lf 16040911015) (lf 16040911015))) (node (node (lf 11611119757) (lf 98960543219752) (lf 11611119757) (lf 11611119757)) (node (lf 7449468943) (lf 1008892084880736284) (lf 7449468943) (lf 7449468943)) (node (lf 128107132035209) (lf 139651399532616) (lf 128107132035209) (lf 128107132035209)) (node (lf 134705544077493) (lf 6124949611188743929864) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 83418980732527781374738436) (lf 1144021520621748288) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 134702591025301) (lf 8264925058224903012382) (lf 134702591025301) (lf 134702591025301)) (node (lf 65426780905495) (lf 1098963530625744908) (lf 65426780905495) (lf 65426780905495)) (node (lf 3514795) (lf 135249326424076) (lf 3514795) (lf 3514795))) (node (node (lf 31337759285257) (lf 6641602564839673528336) (lf 31337759285257) (lf 31337759285257)) (node (lf 516157) (lf 14227767336) (lf 516157) (lf 516157)) (node (lf 15101305041) (lf 1130517865746268182) (lf 15101305041) (lf 15101305041)) (node (lf 3227973) (lf 8781695096670051434518) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1204357) (lf 3490139) (lf 127555697705016) (lf 1204357)) (node (lf 1269907) (lf 9371756716550672252944) (lf 1269907) (lf 1269907)) (node (lf 2056347) (lf 7896017206044386557996) (lf 2056347) (lf 2056347)) (node (lf 1990891) (lf 13288824902) (lf 1990891) (lf 1990891))) (node (node (lf 84122371432583) (lf 819738699561877528) (lf 8707908129171172032550) (lf 84122371432583)) (node (lf 57727112241189) (lf 8264925054926368129048) (lf 57727112241189) (lf 57727112241189)) (node (lf 1630279) (lf 7822320306140008218676) (lf 1630279) (lf 1630279)) (node (lf 893029) (lf 1130512371275055172) (lf 893029) (lf 893029))) (node (node (lf 783713206245908614) (lf 900814488306475052) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 4362461225) (lf 98966515908636) (lf 4362461225) (lf 4362461225)) (node (lf 1062970472298791108) (lf 10402988040) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 140204310192311) (lf 101164197019656) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 7822230220957885309074) (lf 1144031961552699459) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 93696104730989123407855638) (lf 116558836432926) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6510157849) (lf 1130517865209397262) (lf 6510157849) (lf 6510157849)) (node (lf 3326231) (lf 108861583835156) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1409392645) (lf 3309929) (lf 130855843250256) (lf 1409392645)) (node (lf 10551816850382935736334) (lf 117657408552976) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 12685058221) (lf 116559775957036) (lf 12685058221) (lf 12685058221)) (node (lf 16443580645) (lf 828752501791981604) (lf 16443580645) (lf 16443580645))) (node (node (lf 2885804043) (lf 107212853018652) (lf 9076734934150581715000) (lf 2885804043)) (node (lf 57728185999369) (lf 7822320290746845429784) (lf 57728185999369) (lf 57728185999369)) (node (lf 4899528773) (lf 7896107283534492270646) (lf 4899528773) (lf 4899528773)) (node (lf 7449976937) (lf 1130531063107223622) (lf 7449976937) (lf 7449976937))) (node (node (lf 114908697059465) (lf 13087653934) (lf 114908697059465) (lf 114908697059465)) (node (lf 1466419) (lf 117658213859356) (lf 1466419) (lf 1466419)) (node (lf 16309199059) (lf 1130533257969762312) (lf 16309199059) (lf 16309199059)) (node (lf 208914994659388) (lf 8707610875103090622472) (lf 208914994659388) (lf 208914994659388))) (node (node (lf 100615582834835) (lf 5829873768000938803216) (lf 100615582834835) (lf 100615582834835)) (node (lf 9076626847213796245654) (lf 1008900880973791272) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1728715) (lf 828747553519894548) (lf 1728715) (lf 1728715)) (node (lf 3309861) (lf 8560117993903508357140) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13221798021) (lf 3441021) (lf 9076545771971115532324) (lf 13221798021)) (node (lf 1351717) (lf 6346391613663047041048) (lf 1351717) (lf 1351717)) (node (lf 12953575599) (lf 7896026214343152943150) (lf 12953575599) (lf 12953575599)) (node (lf 7449927751) (lf 1130504672680280102) (lf 7449927751) (lf 7449927751))) (node (node (lf 95118293049483) (lf 10603749406) (lf 9003056051943247773766) (lf 95118293049483)) (node (lf 130303739125925) (lf 86871887822876) (lf 130303739125925) (lf 130303739125925)) (node (lf 5436416009) (lf 8265042170506912530496) (lf 5436416009) (lf 5436416009)) (node (lf 16309182643) (lf 1130533264412213352) (lf 16309182643) (lf 16309182643))) (node (node (lf 7748434236364146507923) (lf 963877534855512118) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93091568025198314593337380) (lf 6420241643651337650206) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1098999269653364932) (lf 828747552983023628) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3162371) (lf 9076680864566774104072) (lf 3162371) (lf 3162371))) (node (node (lf 7895918115861830975622) (lf 9371657637358869921808) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 11511056563710483300376) (lf 1144013269854748712) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 1810645) (lf 16845553686) (lf 1810645) (lf 1810645)) (node (lf 3359035) (lf 8560036930209727168534) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13355786375) (lf 878297594512916496) (lf 8560118003799113007142) (lf 13355786375)) (node (lf 30239724216359) (lf 1008889885857480728) (lf 30239724216359) (lf 30239724216359)) (node (lf 1614019) (lf 139649654702126) (lf 1614019) (lf 1614019)) (node (lf 9076870068535266164902) (lf 1130538757541249062) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 17043571204103) (lf 109964249595944) (lf 17043571204103) (lf 17043571204103)) (node (lf 96218744414351) (lf 6715389547731715719196) (lf 96218744414351) (lf 96218744414351)) (node (lf 1044949476249747592) (lf 9371954905720602493000) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 69826975031351) (lf 6124958618387998687240) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 117108257235091) (lf 954873085252239432) (lf 117108257235091) (lf 117108257235091)) (node (lf 6936804533563976614036) (lf 7822230222052832739358) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 135804653068487) (lf 698139315632504846) (lf 135804653068487) (lf 135804653068487)) (node (lf 3260681) (lf 9002839847275296391180) (lf 3260681) (lf 3260681))) (node (node (lf 10330428896601853558792) (lf 94567664025616) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 417819) (lf 1008923970718318632) (lf 417819) (lf 417819)) (node (lf 827459) (lf 1071941933532561430) (lf 827459) (lf 827459)) (node (lf 3162439) (lf 107763145932836) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1204359) (lf 3408225) (lf 108864805060676) (lf 1204359)) (node (lf 10478164998020038606860) (lf 7896026197850478526480) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 4362575917) (lf 100067101294636) (lf 4362575917) (lf 4362575917)) (node (lf 8929278100447367282850) (lf 15570526312) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 110510650499205) (lf 10201096216) (lf 9076897053841562697766) (lf 110510650499205)) (node (lf 31338833174537) (lf 7379517368183718068248) (lf 31338833174537) (lf 31338833174537)) (node (lf 98531217821732469624815622) (lf 123157382692916) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 130307833233580) (lf 1130531062973005892) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 1140973581) (lf 954857684640038947) (lf 1140973581) (lf 1140973581)) (node (lf 532527) (lf 7084369465202851627036) (lf 532527) (lf 532527)) (node (lf 1062970471896088716) (lf 747682759421771784) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 16577896633) (lf 127552476479496) (lf 16577896633) (lf 16577896633))) (node (node (lf 1237015) (lf 5829855753602429288464) (lf 1237015) (lf 1237015)) (node (lf 101717107957927) (lf 7896161313535881281566) (lf 101717107957927) (lf 101717107957927)) (node (lf 1549291054145536024) (lf 1071941932995690510) (lf 1549291054145536024) (lf 1549291054145536024)) (node (lf 3440925) (lf 130851816718356) (lf 3440925) (lf 3440925)))) (node (node (node (lf 4630683653) (lf 3309941) (lf 130857453863016) (lf 4630683653)) (node (lf 999886538786652302) (lf 9371900831738748370960) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1564735) (lf 7896161321232462676012) (lf 1564735) (lf 1564735)) (node (lf 15906676933) (lf 891802896575283236) (lf 15906676933) (lf 15906676933))) (node (node (lf 11476787339) (lf 900827138327379996) (lf 9076870042139403075640) (lf 11476787339)) (node (lf 11745468587) (lf 117657945423896) (lf 11745468587) (lf 11745468587)) (node (lf 57729796874311) (lf 117659958689846) (lf 57729796874311) (lf 57729796874311)) (node (lf 909417) (lf 1130534361642156102) (lf 909417) (lf 909417))) (node (node (lf 936828446616682632) (lf 864790088998453300) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 16308936883) (lf 8265096193911231774748) (lf 16308936883) (lf 16308936883)) (node (lf 8929188018558074372242) (lf 1130537656016338952) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1720444884563640382) (lf 7231952413996934955016) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 118208171548823) (lf 85771570872336) (lf 118208171548823) (lf 118208171548823)) (node (lf 35737953558581) (lf 864786790262095912) (lf 35737953558581) (lf 35737953558581)) (node (lf 1663131) (lf 891797948303196180) (lf 1663131) (lf 1663131)) (node (lf 3227943) (lf 8781695095570539806740) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1543577607) (lf 3383707) (lf 8707691955289546227748) (lf 1543577607)) (node (lf 88255274378863047984037892) (lf 7084261376612771282968) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12819292319) (lf 105564793733166) (lf 12819292319) (lf 12819292319)) (node (lf 6912794663) (lf 1130512369261789222) (lf 6912794663) (lf 6912794663))) (node (node (lf 95117487743109) (lf 963857187447791646) (lf 8781713142954398154832) (lf 95117487743109)) (node (lf 1062952877763674276) (lf 9371657643955939688476) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 128106595147973) (lf 139650862661696) (lf 128106595147973) (lf 128106595147973)) (node (lf 7852564533) (lf 1108013062084804712) (lf 7852564533) (lf 7852564533))) (node (node (lf 46731190509587) (lf 900825483422752832) (lf 46731190509587) (lf 46731190509587)) (node (lf 101716973740181) (lf 7822194193255813709854) (lf 101716973740181) (lf 101716973740181)) (node (lf 9003002017000365523092) (lf 1130512367516958732) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3227907) (lf 8707800026287440527368) (lf 3227907) (lf 3227907))) (node (node (lf 7896026205551422750854) (lf 819734300642836496) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 106115288719513) (lf 1008906378532012072) (lf 106115288719513) (lf 106115288719513)) (node (lf 17114603743) (lf 1130494776001740822) (lf 17114603743) (lf 17114603743)) (node (lf 3350935) (lf 7674674279463350894614) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11208417415) (lf 900799095143686160) (lf 9076626837863919976486) (lf 11208417415)) (node (lf 88859811120682653817520134) (lf 7084324427007554584600) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1613893) (lf 8265105211006091182126) (lf 1613893) (lf 1613893)) (node (lf 15638257865) (lf 1130512370469748792) (lf 15638257865) (lf 15638257865))) (node (node (lf 9961448974183116652550) (lf 117653516083240) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 131403384938639) (lf 7822194192156302082076) (lf 131403384938639) (lf 131403384938639)) (node (lf 1663115) (lf 123159664394326) (lf 1663115) (lf 1663115)) (node (lf 13798732086115580952630) (lf 6124985639985762959368) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 86321931657349) (lf 1144024269602144328) (lf 86321931657349) (lf 86321931657349)) (node (lf 9002857884217955877012) (lf 7822239229252087496734) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1108007568553951382) (lf 16845488142) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3195149) (lf 101164599672846) (lf 3195149) (lf 3195149))) (node (node (lf 101715094446217) (lf 6715398548333900709904) (lf 101715094446217) (lf 101715094446217)) (node (lf 1548459) (lf 6715398563727063498796) (lf 1548459) (lf 1548459)) (node (lf 843811) (lf 1107970730551590934) (lf 843811) (lf 843811)) (node (lf 3293511) (lf 134151425392676) (lf 3293511) (lf 3293511)))))))
set_option maxRecDepth 524288 in
private def p34476 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x49de1748118a4eb11c432d8569093d49ce23385e70481495e41b867c8f771eec92b527190361f0a937c5b10a2d49b63bd87df10021272935c67d24d3479c418526785da09f28f8c46f0c5e150c242458388f213848f845818b0216bc2c1518581064612932c5350afd498e36686430c3d49862a28484a20b11dc882525f8722495a92ec65b0ade127a92dd23700c620dc92cc0910ef3206c3bc43b980e602aa1dbc3b7080a0ee28eac24723a9495e124924ca4ab0ba408b52538f7e1e264218788a4a3005c00981d4a49f092414f827d24060242926c65300d609fa254c4790951492e3e0879590721e521c0c07d09590df61c083fd06f949262e892478bba17c28afc08322bd49160df85e50afd490e0c185d90ab507760fa81f11f2507660ee801f03b1490692092431ffa0aac80b5243855e0adc7fa52419e3e3c5c1568f12a47f093c027826a9f1f48fc7c981ed1f1d48fe0f981e71f8548f60a68192a47717442f85239804a036488552378ca219f291ac64704e548ce16a8c14a463153c2e0522f817203c2916c45d076148ae0a681d6a453181430386aca44f1cc408b425f848e00e416a825ea44b02e408951ef87f247bc428521f82f6487a147c673051d488e22b91c88fbb219c1fc87e90fb90e5e1cb922190c61f3e42587cea43f1764876422b842608aa90ec5e10be120f6427883ca43702e408852198e8e1aaa90bc253058200aa8fdc06323f548561c5827ea427115c236521185d21aba907c0210c3d483632f849d88e21272905c47100de127a904c33b0831481e200841305b94816128866f0c3d480e3588772851719bc03a828a8e931d2408b4ef3825a04bc7795201811e1ec63d891ff909e1dd28fec6b1106147ee238849d011e1fde3fb884d0ee547e600f8025022147de15f8302a3eb14a44f251f39d1e0d346e748079096201a8f8c04b092947be42f87d6a3db1084235448388de120a8f5c471093147a63d791e7909a1fda8f2d1e520160a447fe51e585520a747f951e38b5a16fc28c51e187162f628efc24704bd477618186aea3af1ccc8eb51db88de189c2658482a3b31e043d951d78d9e17028eac34d0c5200f413051d38c4e133c33e47bb87aa1eec42687d0a3a34744096811f1f0547467b481271ed9473e0a68194a20f117c88351cd8bae122428c51cb841e112c0d082328483085412051c9857e0c220cec20d0a8e08720cbc197002e0672057c24f009219141b68270815b02bc00980aca38f01cc056475d8eea1d6e008875d0eb512c604084b0a38b17ac3a191c390ba20728cbc00d0002465a258c4790af219c425851c188ca1d328dfc63b0d0546f6314825ea377094414551b784a246da8dcc2510cea0a2a8dbc3a3051915462a685510b8146d61288669051546660068001233146ce376872ea3630cec1d951afa3461f4a406c02503ad1d8e3b1880d0b3946b60a681da8e9b1cc43a651ab90721f52143c251050d46a623b824f00ae00aa8a5c5350b8120fe26f919e8017002c000914a8f1f213c3c747678ece20fa6cfcda11b3e17028d3c81b0fe5452e0b8914b0b39469640591a3909e1ec28d0c4e3233f199c8c8519d8a8a2ada8cdc14f08311ee6029837503311dae3b587b88187086406151998c4e19f48a48484a32f16748a68484a32b20d48c9c8391019456606081108f4b45643d244ab88f212aa8c8c4790959463e128918ea30b11e48c247718f5a17ac3b88824a31f0a34334867509e945e68bc87a4a31b1a84184518b903a17aa8c4c02503a9461e34386aaa30b19d425651838ce60a328c0c251051d45fe0a681d4a2fb14ac2f847a18baa1e828bdc43b045145e642f881ca2ef06340bd802aa2eb05dc0c3802a8453176411451738bae15628b8c479096145be8ad85eaa2db11e433a84b0a2af084c8ab516b84a219d414751698ba614ac28c51678a6a157a8b2c7ef0f03210c3c05155842645523c8c8390f21458e2e98518a297452c3c75161909e1fb28afc675051945763ce881ea2b7214c40f515990be21428abc5db22ab10d411551538fe6206c3db5151886644928a7c59d229b1fb48a5c84f101543be2ed90eea2931fb44278832a28f085410c8110a28b44e48a1c6870d3d45063e5884b10ad44fe33586aaa27b0afc182513b8c22185c35551398c0a181c35551378ede216289ac0c50d264492899c1910926158288bc42b222d44c642e8850a25f10cc236512d87ca43d2895c3bb081a0c32894c0eb0455449e12982550831449615f82e2a2471eec42687eaa24313fc2e0511f80e202a400a8110a23b443c23547c78fc61e7642a879c8eb31d643e382bc84870434121511b88f611f42e0511982b21b6c2ad51178b9e1a6439c51158676444e15f84370831444610685cf0439443e42987e2a21b10e40c090eca21708ac1138439033144262e78736a20f08540de8240a20b190c24a46b38f5e1ac642687ba822f1ac430786b2822b045400e81168fcf1dc43f348278eb2209c301510383820822880c14d005543fe10a8242a1fb14d42ad485390aa214a87dc7e121f3217c3d250f790ca1eae41187aa90bb217c42e50f5886211b2879c43705bd43c642e885f0fc143be10980ef0f4310ec115476f8ede1e82114c213030608a2876c213045143ae10685c908420872874c20f088a08ca873c4fd0a2d) (ReplayFast.packedGroup 6 0x1dc42653099ff612ac426530789fe030a96ece3f1c821702895c45d225541963b287c28243048498348558c6a1a0a090c85525ba01140908ffa90ab01cc832884b25ba012c42a8ffaa0cb4194983c07325ba005c0ed81d708be012c02290ff0b4a4ade2d88518a0cb3fec96e804b008a4194090c09d145a3dec0908f6aa0cb01cc25592b720d2132c83252dd80e64b7405581fd1fe94bce03382eb0ca609f2836c6c90d8241b296ecffb00e612ac93c8ff919d615a48008be723064b4614c8ff2a56f12fc25a906686e70dcc2ab525d80d24972894d129241949e625e8ff8a4e3198c341874f2271498e068802aa4bb483432f82eb2251496e4308853222d494e2f090fea49f0e0c38c51bd8baa089a899c0ff24a609f2894c8010f8a09f2885c2b30532413a42fc66f2375215626484bd20c9213e3c88010909b135425e9068895f19d4257484b8cce12ba3c9c1e70f2506762e4819c908b446c96e484383ce4ada41cc061249d20be263925a905b084c88540958ca60252415c05d25a120a633186829047018493c45f980d617e2410c47724c5206e0379270903311c492e4817848e46f240ac5d722650876106821c846b083c11a48138bb644a212ec24704b9096e123825a84c3091c130421f841a087a110c20d044112062378480890f11bc2434237841e08da119c20f046508c6107823085030924140427b849209ea24fc471093d09f6124827c8487118c12147e9899e4bca3d6c7e90f591e8e3f487a28f171fa43c547c990461f220a5c82302951f7e41188208ed31f7c3b447838fbe1e0a3bdc7df0ef51d9640d8764901f206c40747ff90361ffa401c84b10051f2e42587ca8f1b21543c6476190aa1d823ecc85f0fb11f3642f87cc900b20e4422476d90861db215ec84305791dfe427877e8eaf21343ab4661905a1982401c82f0cc1180e41586028fb720a430145a39032168a3ecc8130b451f2640b85a28f1b20542d144fb900a13ea3b6c80309f50fe63ed83f88ec31f641fc42bd8f920af20a5c78d0295010e3b6804280231d84008475f8ebe00423abc75700211d963b280108ed31da400853058c2e1a7a956c21325594c0e33684a8a53301a494c53018baa487293fc06f24fd4a4e2629292870311e41c05235849e48d212fc62d04bd4836037920ca3ab0ab48ea52ff88ae44ba8dbc07f236d4bf633491be8f43084c3d04157842e055a36cc7330db10b2e12982ca85130944144422584260892113c213044d08b6109822c84e7093c1394271849e09c2136c24f04d909be127826e8d231cd434844af88f212ba1a2c255068914fe23e853e84d7093c135423f842a08fa122c215048908f610a823ca21310bc884518380fe460a962c671258949f603f927ca2d7020c8b552fb881a101c1d944998ca211c49358498a5f306d401551c7820200aa8a4c4cf22910b9e0fe91c684ff194c12492e704fd0b8617083ff05cd4b262709190a49b01dc8b8524b80d60924964924b249949862679260a5ef19c48c852f5816603fa979c03f24c14bc603b91158cda4642146c45d22290a2e03a8251051619bc17c82fd05194bbe1a38198a5db01d494847c58fbe1f121b4c2a106d10a36146839f08314bae2f191c0a29300fc8e9914924c14ba603a80aa812b0a8404a92e7a3fa19f2972c0a5002a044a8c1c251075e460a95ad2b503614b8e12883a50ce60a2291cc5db24714a461289290a5c30d1c0b8526188de189c93052df8ad22faa969c47125a54b768eb85c102aa14fa918c08322d9154e2a99230890b11bc24252db849209fa1b4c2490ca60da296cc65109394b5e08e808e851f01fc12883af051d457e128915ea5ab00c40f88090a5a715ac24f52678492499a8afc3a322bd4b463299278a59f02f42e052cd8252023a948c673252148663439218a59747fc04852c98292079c0d852b383fe4aca2bbd203011515c62bb8570a58f199c2599190a58b11e40408579095d4b0e2eb855aa583199c256c47900ee12b23c2c84d0f091f5e42f87d707f11f563ea88390eed49e6124829b24f11e5e3ef8796a57f1dec3ef8801093711c424d52bd8c2e1aba3f6c46f03e61fb295dc4790cce139c25652b984a2457a3f9c6fd0fe61f12423c711076d15860fc80aa8abb15742d385608fdb151401f859d1016203c427881b0fda211c24285f50df94ade0a485450362167495ac7970fbe2042959c04701554ac63888580892b11dc24a52af81fe1e243fd52ad8bb2089a955c5b70b6215ea954c40d06054a9e1ff8302a54b11541d883fd08d91e4e01f8545029212140d887eb109a1e4a951c38d0df917e62fc85f306d30e2413f435f86d20d7c20c528f80c64a3c048409584920252950c36f032d4a7e0a481b0a53b184c30a802aa5370ba4089527188e20e4492e927f0a2749c43ff45058a2614142e045718ae2170294cc65709394a5e0e28208a52b1aac380861ea527018c93a521589be1a0a3f9c7df10911d9e3b387f2907720ec420c84d1081025632e92148127024c0008094a5230e94146528f8ef61f7c400920ca51b1a1c35751ad83f646b2945c6630d5d4a263a38116a50f1e743d35285858e10628ffd1ff0fd91bfe111819a8df71bfc2fd86faa50700d48f85281849219741c8827ea4ff092432f827ea4fb19a48db527b84a20a3293cc2eb04f9)) (q (ReplayFast.packedGroup 6 0x174c2f840df81be51faa41c2bf08ca0c22a40c6a50e8551fe069802aa8fb13fca3dc51d28f31464a3bc63f092951d63e48858a8e7156c2db851ca8e348843a0546f8312156aa36c5d50f4243b402680d702e600aa8a0c42922821cda3d4c7cf0f5151ae03d8308a8cb10eca3254698bbe17c2a33c53902ad51962ea9422a8c70fac236545f81c60894a2f82e2a8c3517416e545f85ba05fca2ec64104e1516e21785cf28b31a4c39c545783020deaa2ac5350af9514e36d837a872b09dc1ca5451a6161472a27c18906f5513603d802aa89701c408c544986d6014c13854258282051416e80712849511e22a83e108d951162f09106a8871bdc19c873ea857118ca15544188a61d04a1fd0f7046950f633884a8a8771a4c171543982c608728a0d14106b150de0c790eca86b44c439b54338f922192a18c457061150be37b8740a85b05b4110542b8212494aa14c1090611509e89c88288f3319a414441f78f3207daa12c0490155508e071822a8f331e743cc542188aa0f6487a541f80a609aaa0ec453046e1d04a0dc19f0de60ed2a0cc63b04d9505e2ea822aa82b020425547f780c2131432f80910fee127aa09c633272950460fc922aa81f0a94a00540d83e6151401f914f0909502e31d9409809209baa03c84b09ce0714055484b89ce212aa02c05d0246022aa01c1ef27261ec4049540180824eb48a991f0a20301e488053ff8cbe09f29fed395025248029fdc77901254fe60a78344a69301ec9a453f7806604a490093caa7eb179412053f3a6920bfc0e88118a7e307d49f7c12901254fb608d91faa7d701f488a53e98cc646fa965c03503ea4b2c8f853238a924c8a42fc07b10bd4f9e329867ca7cb194c8e946ff809a1bfc0cd912724c54f8e059827b27c303f40d3875aa57b184495e53df806213449ba53dd809e09ba12dc34d04b5485631c9214a783191c9e053db854e18c41a9808b27b31ec413053b580a64ed2977c63325dd4f5e2f290fea7ab004c13853d38da20d1237fc04d0dfd4f46323805726d54f3e029864506ea09c29e6c12323f54f2e3149394a79300bc8fd468f8d1e0b2a9e3c03501214b5e017805d25ad4f160a6836b03314f0e1b68270a783015c24a47918f22098292bc77924ad4efe3199374a77b015c9b6455580aa15529ddc03523f54ee63189394a4cf196493353b7859e032a9dac63b06d609c29d9c083107d4ec632c8822a75b0d3c9d653af8102467a9d0c66727414eb63188260a75718cc24153a98cae00bc09591fa8d2313f434853a78cce1a0a9d2c33b076946be8d783d48f231e440b853a3811e480c13e53a189c60e029cfc07f26d90476017811d273b017494c87f701194e6e3ab877d01954e6625a925ca72f01c409980b925354e5601c82cf23bd4e4e01f9391869a09829c7c06b07124b6a9bec04109724df41305357a6ae20ca9c6c33b08ba0ed29c5c5a50afd4e2621b9124a70f039c28d53858372055a9c1c07303fa02aa9c0c04900ea4db29bfc63b04dd47f614e931d23fa474a9bed1a3106648da9bdc5af0be14de6020863326ea0d349bbc7f50ed609829bac54509094dce0fc80a4a6e301cc05443d7869a47548d783d6a6df44c43a1536d8cd218ec9b5d27b237609c4146826ea6d3191c1385367886611b43eec40705c51cfe3ee873ea6cb012c27580a8a6c7191c1375361a5a615ac3b1c7630ff94d7e03981fd01494d76024826aa6b7012c054535980ea02929abd1a304c14d5603b84e701514d4e03b92ba8f231e443da5351809613b40544bdd877a0edc1c48bdca69f01c4052534d83024d2e21c85db21d94bbe020848504c2150497745218ca60a8c13e451b8a3616a429051298cbe01bc1769128a537197c03786b1253609f29a4c2ff0cde46028e3c14d238e48aa42fc2ff10bd4cfe99f91eaa5a701b49694f7b8d9647c437e88050fe104860908f7aa68f0f7c236534580d24a6417792aea6870cec1bb47fb858e187a3c4c157005517d62b686fc824304840938ffa824304849a29343092e4d1c23f84f100ea19a493d838323760ba425985f50e4240022fac0690cb649d42b487f90ff61ff48b08789100a03fc37e80030bea120a9a3d34702423fdc2768ffca68f1b247fd40bb8d1e02ec16553459ef63fcc7fd812726860484259934509da3fdc034920d05d61fec3c480ff00061fe48b091f124ba0a647fa872b1ffd4d1609084b32686497414e8ffca2cb18ac059803b05a6032c8b28482a68704849a18ffb0d923ff29a1c4e71ff14d062308418a67f464c3fe533d87fe08aa1b4c06b06d14cee1b78556a67319b48b853378fd64cd68f3920ca4d7194424e862724d54cce23385e721fd4cc6313867ca29b4534240532f8ba6145a996c831246d4cae313827ea653458441991d2a64f05f40ab53258c4a19f28edc03b23b54c8e3178484a643069424f531f94e62fac0d18b4ea63b0bac13e4011a35600423afc75f01fd4c6e1759132a63310d4876531788b208f298acc73035e314a989c0750151442e1a08156a0bb442c82e829d20954c462ed82268ebf1e243af530f8bae4c362ac85b70a314c2e2d885f0909b178411f4121a4f221340908ceb1f833fe42b58fc08aab1554882527980ee12aa425c07710952136426807724f14c262f38244909b21344259279a4f23fea426cffb2612) (q (ReplayFast.packedGroup 6 0x4a46a24d6f828a451a6a4c0b3023e4d12326c66b24310e9615493ca86df12340154009842e08641b780091a0e349c8d48d1b05524f2c35f91a31a7220cc10c82172352346c1548629246e1b2469583a51a5d002670882b506fe085c1098219235200246a7862900661934419883723461de413094e3068e07840f581f11a92351c3d9c0552479193610c82172352353c31486bf246e1b246b58d5d1ac20e9626e91148013002410c821723521b242848ffa801304a401782b5059e4f2c9fb87b300121e04065436f86de0dfa1bac063093d0dbe32682b506de1dd43bc9161106e546c8e9436f8c9a0ad41ba862706de458441986bf23a6544c91b864b0ca635bc7388d5d1d7a3b1472e92d7074a4d246c84e718b6a16ec10c91711ce239d42bf8ee91ae64fcc96b8da29ce312c490c8d6b2a2a37da6b7ce8b24323a421b7c2b5006a189c3f4848523e21504705836f02524fbc04781e11ade01841098e71254236ca6b7d41306df084c6a38d6f06de065c0f081fb0122017c6a454138426085409493ef011e07840f580632826525c0cb836f1bf5504e6df915f1b4d4fc610b821300a60652326c3751a0e348c01d864d05520a7468d8d1f27e21fa48f88d0f279e34f29f8d2911a82193c2da85bb0fd6479c35f8d390cde46dc689857f25a645c4695464d8c9a193c3298d412522347a326c03b0c4e085c109867d229220cc6879161234612148f894130a8234f468d836f00a6066a1bac627042e084c159864d0cfa4524419883722c2468c3bc951f1a0e343c01d9413090a47c468d85411a7a014c1ba819a8c9b0acc325864d0c9e54843ba93f12a3e5472a90d1612a35547e01a81f527de538a9f8cd3927e235aaa8dc64f0c9a192c313951b1a72547690c8d40aa3700d424155198d0e4812a8bc47708f213d299dc217042616b42dd81952676064aa8ac1eb27dd544e327867caa23098c16e550d80c60aaca86550f853e54360fa8090a53b085c10c929caa171c0439386d8aa13104c2048219042a198c33483050231541e3348682aa0b0e2c5e54ec19d82097a1bfc37f1c45246e02f81e301150dfe48d85bf0b5a0dfc025851ea9fb02cc08f80ca86ff0dfc68b54f59c2e12e470f437f86fe352aa77c65f29cd0dfe1bf86c51c3d3b063db877927dd0dfe2df85ad0a3a53d4153862d272a1edc3bc94ef123600b410c821523420dfc9fe92d700c601846c894fd1cb90dfe39384c508020b4c20982e31d82095c20085ad081e16ec2688e9500aa0dfc6df855b06a6151c60a5503898a135c75854fb890647fc04754f5a9ea04a4169808729de100420982e329f639a44ec86630b7e16b43638ffb0a3e14b4a80c6390d0553ee2df82170b5a08648d4851ea9eb53bc48d840108260b8c20794fb077a53d402994190e4e0deaa7ac85f1b0202cca7a54ff84320854a7ec2ff023153d6158812905a600b4a7a87750efe032a726c7271c9953eea77866302520b4c200841305c6085c10c885f24f653ec8d4941925fa0f742598d8922ca39e2a7dc66324f6100420982e30b6a16ec71b927d25223764728857f0ada07ac1f18a86a9f30e8c92854f7842e08540f081ef03c638dc6ec83a303a953d6094802d0b7e16d42d685bb03ea50140458d8100c64b749d0851ca9e701546d754f1a9d604ea94fc05f03c64a7aa74c219042a53a2a77c6bb1c4953b6a7682ef05d639b2a76c5bf0b6a16b42dd8d8505da367aa75c219042a046293bce5905d636326b3c217043249da48dcd670802104c17182170432246c16882d324ee353aa73c219042a04648a382e902364e8aa72d203011d49de137824f0c1600aa48dc40108260b8c48d4eb9888a11aa48dc2170432246c48e802a9d4339142768e699cd20a441538d1e9cd338cc14d8d1a9c8b3914154829d1c65391672182911cc9367609b91469acf100420982e3042e08646b38d9d0056093c72282cf12353676200841305c6539c7348d670432085423b84791d423ae401d865f00de539472282cf0c660a448ef87af0d624c7413e92771b3953a609b810ea9cf16fc10b85ad0432094401584770a3d5396305826ea9c7086410a8093280a046c0888d448ec715a43b19274a7a319d404193d084db0db413654e188fa11e42be54df8c7e18f42ab54dd8bca1c440e8857ea9b71cd434685c0a9b3094c1288302a9af176406080b90b82100c11554d58b9250e2a69c1c9039e00aaa68c3750615533e23b847b0a2d533622f85e503a20902a65c4f909e6199c8b854c98b9252daa63c45f037a08f2a62c5e5037e08faa61c5e5037e0902a60c45f039a08f2a5fc5c9296e52f68ae85ea8f171e2c41254bb81d608b2a5cc5b70b6215faa5bc42b018e087aa5ac0c5296703cc0a054b183020df2796cf2d20d60a8c828430b8c8a09ca183c30b080e0c1a956c1832559526e21c949aa8eb51d439c54af83061562a56c1c3041152ae2ea910ca953039411354a788ae0c12a52c6730511528e29e8156a94301ec143549f8d4a52762298742a9370604112545382b2514aa4cc45722591b4e369853ea92f0e8c03f917ea31b03cc8c6549580fe0a1aa49c64104d952460729156a91f1c8c2c0548d8dc24502916c2832459522e04e8144a913111c3a0534788aa4d1aa43c4290dc21cdaa42c43b01c608940b9817f012e485ca2f547f8a5e) (ReplayFast.packedGroup 6 0xdbc6838d0f1a35341e1b78d071a7234ac004826d1d0a104c20085b50b76095c16782dd1b7e0a947348d2324fa4a4468985851a8215bc61c4dbf86de1004209825705ba341c1678bb286df09b469c950304da3ba40048d391d0a085c10c836f1aba36fc14d82a71aa64ec46a74dbf80c6085c10c8dbf1a9e46a48c78d591ca3023c3ba916129c536fe1bf86350826100412b82dd0d82450c6b5436f84da36fc72882a70802104c12b82dd042e086447288e717620dbc8f14e519b7e00bc1368ee9001234e4742837f0b7e104c10b84010b6a16b42dd821929d60b7496e80632a460ac473486b32a3a094493e9291100237642c28e510ef615bc046892729ee00aca7991e2aa4718d49d49522a9d716fc13694eaaa4b086410b93b1a35213cc97e4dbf84da002469c8e850b7e085c2d68219059e36fc3b991e72762343ca8ec5bf0b6a16b42dd92dd1c6e018ca8e927d2522376440c8e50a7630b3c166826d06fe002469c8e850c6a0ac49d893a92a36548e8a18e48aa3b4834719551b8b7e53ae10b85ad0432343aa71ce7109054ec616785bf042e16b410c8d0f1c7d36fe16782cd04da3ba40048d391d0a4ec4031806100be397471f8de91ace49f40298e7d1b7e0ac40f78092a76300bc1368ee9242b0c9c0474ec99c923a2c9da8dca9d0b16fc10b85ad0432358c74282cf24293a166b18d331d923ad477485bf042e16b410c8e85242b343c7214e8580c613040178219042a0a9c9d4808f27fa3b643ba85f30efe53f46cc94e702320bfc7324e718be647ea69cc0091a72387a714c2511a4d36de26884d71d3134f60fa8db69a7309b42df85ad126e1462693c635081e16ec343861f0e561c9436c4d0fa3521462685c08f2406499a2bbc0610aee499a5ddc1f1012524de33392148fdb04ec4ed426d801209b470f43d385623a12136c3d306fe104c200863504da0b7449b8d07177654746958d390cae086410b91a91a4e00ec20984090d0612cc6a48d0b29d60c1493d838329c61a0c25985691ef634f439593cf1a461fb46874bbb9a72086410b91a90826102433486670cca4a7468f830500a60bb46878d411a56349c2da85ad0b7615ec2ac85450ad231e249bd51b1c52104c1e98409061224dc334866729da548414d8bc2926f546c7148e7108260f4c20483090432085c200826d05ba46a48c7824f06fe18d410985ad0b7654748dd94ed126e00ac13180530ab2548414d806115c62eec0478bc50ee605b43588dcb276235daa90cd531cda39746a48d84926f53b449b551d89c61a0aa8dc219042e1004209826d05ba46a41bf863509664e9ca684e298802104c13682dd07a6102471484b325fa53c618294eaa31f00bc01a8d589c534e8410c82170802104c13682dd23520f4c7088e171a9600d40318129231e53c43fc880122c21dec04782b11c161cac9418e28a9e338949d08e170cae085c10a83750ac6075c2b58dd4a31f4e8470b80630432085c8d48e11006a104c204821503c202343ba916102320c1497e918f07c64a0c10593cf1c513a462a2876284db0dfc284826d1d220f4c1bf850904da546c31a8413081253c4a838304a9e30f4ca7894eb2a39546e296951b1ce2104c20483092a3b54748da94ecaa3b27b419389daa637195c8fd46b3854e0ac471b426d87a634e4683837f0c6a104c10b840904321a7c30c861b0c1e00ac359951d1a3e0c1432c94eb1a1602cc08f806726360a64734826d1a4554761e9837f0c6a1a7c3078413081254728ecd1d901951ace20984090d665476a8e951f861246eaa8ec6832a3714b48a346b39a4e34f43178d390826102468f830505da53ac685811f00ce546c68f8d1b1cd24e543599266aa3734f469385ad0b76014c687855f0d0615242968a06aa2b0f741bd53f1854a4fc2a71c7211a814fc63968d2287a70dfc34383d327e64fc2a68c4c509a23a52a09c033005e353a9f9c6350d3d4fc60048e1e92d7014ca6843d380120f4c70f487b8cc61aaa1e9c3d312d616ec331840108260b741bf8641049e1a1c20787270db2187c43d86aa994722342c3888890f7198c1bf840108260b743208219042a1d44341852d022239c4438833110f525ae331837f0d0e100420982dd0c82086410b91a90b5a103c2dd82150e4a1c742ab896b04e20dec9f886ab04121c2438581de92d7198c127801b25290f4e004837f0d0e100420982dd0c824fcc10c82172352093c2d685bb1a4e34cc33191a11a560f4c015861f00a6098c68785590a8a328c68f806f0e4234ac10985b50b7635042bd896a994734ac10985b50b7649ec42f87051a1635042bd806912d715a43b18ca302c62cf21e9d1a11a56198c10c82172352190400d896b1a3e49ec138885f07ba0d1c68580690e42348c1c18d2b042e16d4204840f0b7608546a0857b076a15a493a81d712021ff40f0833123560f4a4b5c01b1a5619042da85bb04e2504c6a0857b0ad22404198829912d60f9c69154139a4e16b42dd87250e3a348c2ab8d3d0532150c47e53f38432085c8d484b3222a4fcc4148d32a7e712cc9f984bb10523ad29f9c4b310523a72004c37f00124fcca0985090966445426d8d2b0972349aa09c00928261354697541389b600229f9c00909b61afc69c53cb8d7e3af29a4c5091ab14a8632891fa9dd304bc0948d609d2304a46a54e718246)))) (q (q (ReplayFast.packedGroup 6 0x346e68d826d1a2e19a439688f49a371cb431a86b306de00240098271004609b468b824f0826102420785bb076a23d403d828906121a1c30f86e70db123d614d88f486df013c1b746b384da1acc68d826d27e11ace39686b29b13104c20492e328d64a42683c60f0d3d04766f08d891cfa355c0f5811c9087341c4218d329b47013409e4d3984da345a683cd071cca0a547214d0785460abc71948439a3e0a5c68d43a7838a08121b7c64105b609ba136c3a71c0e01d41b7800904da341a1d3c36f0532382a1b7c5b50b760dbc0f081ff03fa0e9c6e28251252234e42bf8da3108612bc7348dd51c2e36ac7088e2f00da3a42421c2511a7207f40ff8217043212cc050929d005649ec23c83831baa385c6d5806d1c2215ac4214da38cd20f8c93d471f8e3e15fa6b7d147197f04cc00443a786de07f4038807500ee35bc2da85bb0afa104c204840f11ca1c9418683bb074e381c65f8d911d8a3af417a83910ada315a65fce25042a37946d1856b072232fa6f2c2f51b674c545b443a78b6a104c204830d0b7615f46bc8ddd1bd237dc6ff856905ea31ca1b7c413081216b42dd836f074e004c038807500e60c0c6ee8d79053a0a441758df11bb24ed405794251b4e37ec2af8de50a9231c21d3c36f042e0854004804501564a741368e451baa075c0ea83a71b65391672291b71bb20aa46f8426d85b609b26d9c5b50b76139c2bd436f86de3676009804500112b1631a93a68c37085c10c86190c3600aa1b7cd9d158a39d41b7807100ea01dc0cf85b50b7636ca1b7ce751b3a2b140cf85b50b7602ac052836f02663a8472284e71b6715f499d8db305220482750c19f042e16d42dd821904a24a4401584790b0a0484154872d1c3d39d66ce8ac51cea02ac69c82511d4139d60cf84130b6a10242dd807100ea01dc1818e4511ca1c942c28121052253b472e8e7529eb15bc6394d9d958a19046ce826ea9e7149463454f18cd61abaa12c5ad0b7613b42ad94769b3b0b6c00480710812104c03a8303018e3674472942529da02645024d9d9b3a0022a12c413080250940564ac5958a04e400480751b8b1cb46b74ac58a12067c2da85ad0b7602b405284ef09ca01d42be933b0ab236cc14e8e9d1b8a2b1475a4db38b7616b42ac85b5033e15f472e8e591b662b162b5854503ce2b12a77c1fd29f24d7a9e1c645278553a617494e8a9d707c441747918c620d4c3c854e98d6209f20d3c1a70ee5538e09c804501514ec614b8be6a753085c10c8251010600aa945c6330082480690091dea4ef16fc10985ad043203c40288516a4c30a5404751db86d6156a899c2f50cb244ca0d3c2490f0a1ac413e827b01fa17f40d38756a37309bc7fd51a99d9e499c7304ee98b9e10bc39c4e85a1f611aa72ac083237136fea768a049b3b01d46b7ce1f053a381a693c29b056a399247ac2b11ca9239e26093a891cb008401186631a4d22d631a8828909f0e4462b4171909e05c2437c7090af50dfe0f5856b0fed031e0048d4b023e04a46be80711a2d00261bf836f0a1236fc6b7836f0012104c2008e85049e094416e8e4511ca239c06382cf1b3a09446a9840929b2351417588e8818f084c45a8615049e353c063886f0a5a464477488f49d0b00247428047005a36fc8d48d4b1c2236ac1d287b7234e49828d4c0491c053a166df8009042e086401588fb05660aa414e91a9014a182c74251a99b7e086410b802b11f6182c1b780090a5a0a7415482b31d0a02aa774c4b91c7d3a1694e8e031c0e382c13883db24f539a6a7a8e109b7f387c6b7c36f00120dfc2098401081218d427786830cc619a494e8305009253a416e94ed1786104c2048305064e30126accbc1064e300a1b7c0090b7e16b41b782511a721462473c8e71ab134be47d802a9a0f380c1528e0a86df34bc1b7490d8b7e16d42d685bb1aba0b3c96e436f8802104ca8d82dd1c3600241bf84090606341c48694ed126a39146a082cf1ace0e943db91a706de476c93b436f80960dba6b3cd9905d639926a0ce3305d6360249ac68725152436683840908260c0c49a84012a360b740048d410c2a24341678e3f2592478a6a0c00923c634e610b821908ee012c0154d078812104c181951b1a0d24d6a8d8413081234bc18189351a0f354c6a28d4f05220bac5e14935882634bc2df8d070802546c16e8e1b001216b428c840908260c0c49a82170432012c94e802b0c3634e435794ec9a7324c475088e8926b085c10c84b51a72012c94e802b0c361abca7689349a7338ec6c68e59059e0bac6024d2f8802104ca8d82dd001216fc2d68d4b1a5e1464722804b1c060b3c1b74d2f86fe002431a950923c613b43414d2b88261024a784d078b7e16b423b851891cf0b3c71d436f842e086447288e7005509b60248d668013104c2048219042a09b41b78d2f1dd2341c7678009060a398408c82ed027e2812689c34f1759002613680091a723a143348d07082610248dd8d6f0611341e136836f1a5e002469c8e85042e0864683829b054e39849d88ffa9a0f344c1bf8687001209b469c8e850cc61abc1b78d2f1d62018c6838413081234ac18194ef1cc134ae1bf800904da34e474284130802348ca9282dc9a471a1c9f94d1384da34e41b795031a5d343e14d865f23f5341e10b8219282646a48c7436f84da16fc10b85ad0432) (ReplayFast.packedGroup 6 0x1b3400c951e8ed723c40f792590f6d006600c86cd0ed6004c016811d228e046c70b8817a63638923b5c01300120144a6846cd810a004c004881b1c4515de2bb80190026002471180850c6a047436680130012014472c8e5d097600b47368d2b0cae4f346c245778032004c0048051010a0474711827500c253442bb8d2b29da1dac3b986b124ce09f432f8ebc8ed7004c004804d005a023c04881f1121915de009881b001100660098009010a388c3b5881700c2199c027804d00a200b400c80130036388c31a811d1b6e15dc4118daf1b8604bc415c08f0eea45849d5482380a236dc030811d25aa1dd43b991610d62499c9ef804f1c4618cc724881b8c6a1b3634380ed0d3d15de6db8061023a388c6dd8e3b1d3207c409792d50aee4f6c3b98ea51d521ac4343861f0d9a3ab432e882329ce36323b5c085002646843b5481983e246723b5c76b010a004c004804f009a014408e881b025e1cb440c481b810a004c004804f0ed6381c028802d023a206c41581f101261dd48b091a31a3639e49df8e369a37004c0048051009e00b468d8e3b2646393268dc11d11e24eb43938ea891eb18cca0148f18c664e4a415c5bb0026199c00d8e230b6a49f47148d890afe45b240dc013001201346d548199d32370c7fd93791d01205e33384e310a91dae00992c7010b021426d8e1e89b3093c027802a810b387c0428e230d92136401a87ec89b3021436488170d921dac042811d1c46206426c805b00fa143c4158e6089b32064364876b010a388c40d84d91cc2018447844d98826102435984d9060523c632988f09057365409194e5105523c608e8e230826102435994e70605206e40c86c9010a047447894ed1036017447a8bbb8246023a47ac7730d62148447a48198d921dac04288191776020c091881a9777020ca7f8bbb1a17048c6ca4bbb8a1e388a486c1231aed2066042876b08f24ea4027804d0cea189c08e8e231032243435f8dcb2a2648646e8490d823a2eec3ba91610fd123c6079881b8d7e16fc2da85ad0b76367c26c8ece9033004c10a8833106e45848d18779090a023c049805f03c220646d394f91a792066a7b816704c11e1e0308e068ed7021471187870ed600d428a8e10902f1fb4711476b823a388c1098219102e1b2440c811b0a1e03c447882cd05b61fd43b58ffa90331b2440c881a91e31ad43f6481b9c46143c75848179c460474009804d01c2205c8b086b50d921fb240bc817042e08543ba87f9011e024409181e11c2e194424f8563228e075c6bb81e31af1205e10c821500c6018402e8e5d1b220bfc087476b8ed6205a3c3c0850f0e388c09786bf0a1e3b3a3c3c0850f0e4f2c40cc11d25411fb628785151d311e1e71180350d7e145475244d9826a451a042c009010a01ec26c88f5023a0024042807b09b2388c3c38dc50fda206401786bf1ad52066004805b018e047404787730d621484176811d0ca6031c8fd8ebc8fdb002402d80c71ac6399476c802f1a1513663c38e231b8a02147118687001201e403d878700b6031c08e84d90fda357472e8de9005e023c3b986b10a42497c17494f11d891fb608e80c70012016c3c3808500f601e4711868709b2352c328811d2791136675a8d631cca37c4017865f1036023c76f877329d253c2042c7870012016c063811d1c46021475a8d911aba02cc26c92d70ee61ac43c292f31cba03fc17482ef1d7a19bc94640858012016c063811d010a131c32893c90ca2131c08e8d4524da1fb235ac62709050216004805b018e04746b18d99005e131404787730d6202146f8807f1cca03f632f8822810b388c6cc8d63001213146a48ed90d0e031c02d811d005e023c3b991e701fa19043c38023010e067c40c80851dbe19bc90288f105d21c0435a48f1898a016c08e802f011e1dcc3c292f481fb1e1c004805b018e047471184130812085490394131b8a023c3ba87732346479c48684711a360ba4181828300fe03f47218d631b3237c412393fd059e02cc3ad85f3168e06a424f40fd88e2031c004805b023a504c04787730f0a479c328849f1baa36046a78dd9016603f40d481af11e21d5a6eac0c70012016c08e86511c464fdc36493bb26923582486ceb5121a205c71f4dc5898a3ad426cc4d909a63ac42848e949a3704749038d1a9a73360494c8e489a372ecc18a8bc291eb399435f8e6c834f36546f68d611cc21fb401780b305d6069a3f6d2d71a951e1e004840900fa104c0418303018e021c08e878729da1fb2472d16f0e711e1e204800900fa104c04183031c461ace343866d0d5d0f4e73082eb1b290476711811d1a72349c3c3836f0012020c08e8d390f0e0dbc00483d31a4e01ec03f84130b6a10242dd82b51d6a37c46cc86b31b120c2476c85851dbe0bbca7a4787856a0a9c72146b38d0e047420785bb1a4e0f4c15a82a71d6a36647218063024619041b780091ac6008c009802f01664814138826f06da0b3436c92e305d203fc3c3877f29f90f4e15a83d2823b18d4359824f06de00240118d1b0cca0474136c687252904761368d171b8a04741588e8a823b09b43598d171b8a23d408e84b325f90476359836f001209b468b8dc511ea01ec04188e5056204726e2c7251a37346c472c26d0d660dbc68b800900fe23d4472800900f2102403f84130606031ca76813b1409)) (q (ReplayFast.packedGroup 6 0x4ab2685c70b076932fe21c822882e302cc01b8170958b068c11949e98bd6471440e86a121f2488c0798234926716942d789318dda51ba497c1bd08be0ec2486c305061202e4a2648e98b9e087a43ac0550aa651da417c5db045520ae23393088a23140c28885c0904718f4a8c439b806a189c41786510c4e48dc01a8833106245848f384850b160dd21ccc39b07e60e6240dc0330c5220ba0a7c14f27a514860308520902f1394a7147ed8c820b641374787a2c2468c977475b89da4b02366c2a1265517fe039814d03f2076a289d2d30a264e3a2dfc5bf056a0a6c7c545bf9dee0a7477c44d9842e086426c44098cda1aaa1e9c5e90ea909fe1c4827e84db01e40ef41a780f2046200cc0191a2e069c1368071197d09b671181a704da17fc03a807300ee046c1e98509081d0f4e2da85bb0afa10242098303023a388c2df85150d9a3ac41e98ded0ad62f1a366c05b023a388c25e84d51b22357472e8eb50166206c8998ebc8bff12cc6ce8009253a143c28a91910b7f16fc75884c91d2916fe25b84bd1d31103e70884b71c2d09b60d3811d04da367410b82191a5e102412894d911d2381c1758d7c84db104c2da84090b76085403b809900ea01cc04b83030afa2f0498f8816834f367408e8e23042e084c10c81a7096609b4004850f01e21e1c28a82cd0b7e09440158d6f081e21c22dfc26d0012085490d826d001236747118787034e12cc28a8219042603c4166850f023a104c10b84090606103c2df8d4110ea21dc01545bf823a069c2598e231b3a09b4004850f0a2a086410980f1059a1d6c2bb84e70d9a3a72207c5ff0aee103a136c1a70966367408e8e230b6a16ec03b8075013601c4039857d0b7e031c13687870a2a1d6c09045bf8812104c181821513b626844e289e90346205a0d3c11d034e0024063840900ea104c038830313b616fc03b8e231ace1fb44f148179bba0bac6bc47ed9cd2142426a83d28b7f069c0048e2310360024038840900ea104c18180c71b7d069e6ce8e23042616d42dd82190a1e03c43c38515059a069c94e805b00ee01d403880730afa04843ad8e690cc616fa3adc219042603c4166811d0aee1d6a0d3ce231b3a14540d380a88aef18cc2bb41a79b3a388c10c821301e21a6c166850f00b601dc03a8071034e16fa356c63300821ab23c3c21304320b6c078475b9d2a396492e8d8c8d9b1b2474c4577808215da356d32306a64dda30dc65f00de1ac4908827c8b7f04742df8e230426086407882db0c3516fe2df85b50b5a16ec7368ea51d9e3af49cc8d9e8c3753b42098409060a281420785ff00421ebc35892672352049c6c245ff9d32049c6c6440f9ff6049c6c04021808218cc8ef40199c46006401094d10a12540a136c50f018d02161c88c52804300642598e23158a021200cc0191c46021408e8413042e102410c80210fda09b423c93a909c64e8418186b329da24c4015805b0102143c2048413060653b44978933081e031c04787750ee61ac43c285ff24ce354c6c28ddd0eb61cb41d88c508bff16fc2da85ad0b7635ac7368d9f27c637da010c02104db17fc70b41a7882610248ee40218042006408e8e2308f24ea428a86ad034e451c08d87871c2211e49d48219042e00ac127826d006a023c3ba916129ce17cc24141a788f200649d481a700c201746c241a7881211e400c93a908260c0c10c82170d5a00ac127861b0042021471185150cce047435781a68d5b00840428e230a2a11e400c93a9023a104c204805b00fa0c0c356836f034d1ab6333928c834f342c0d386c11d3246a401a94e4834f39240d38ea484db38cc72c81a7806620aa010c11d003217fc00480c70042016c0118eb12752020403e81a6804300240108023018e006471180850c6a021c209840904da205c33393a900fa0c0c09f8a0329da1a1c35686cd0c3d205e00485ff010a388c40d881684db478c2ff8019010a388c26f826d102f1b0475e45ff810a047471180630bfe00bc01887ed102e031ca098d471ac24ed46ab81f501261dcc8f392751ae6199436092191ad5205e2ff80331c060dbc71147ed8a12143c8c745ff9c4617fc28787ed0bfe018c08e8e2310460dbc40b8d0b011e1dcc8f38d3900c60474047877522c2388c8fd86570a2a4eac7524817823a085403d921b0236205a411c413081208541828d1b10464fb408a48239a36342c8fd47ed8bfe388c0428635023a1a1c34f850f0a2a0b3416d890d1c46143c33186870d5e0ba43f682ff1046342e0978d0a8fdb388c28a850f00c60474695812f1cc21fb49ff9123275534ae031808f25161dcc72c86b127fd24360318ffb1c7604bc728482380c604740478775234639c48ef47778046483a2ffce23010a00642ff826d8012008431a866300461a1c30f840f0b7609b436c86e704e2481c34f426d804218d4331802304d91d6e05993e08bff018c08e80c7011e1ddc8d5877323ce1ac43ba800908e2006471180850c6a16fc20985b5081216b42dd882306122434334807f23f617cc2ff86571ad6367c6fb93fd016634e43ad827102920a241a38ec9070607a41ea4823818e002403d88229a37195c32f8e6c921b125ca9094ed27fd208e68791fb0cae39b240dc021004618d434386630c3e1aac366c40f0b76542a2bbc48322a6477a00cc013010a104c20485770cd2) (q (ReplayFast.packedGroup 6 0x63e37685d9031d4f76a7393dd06ed4be622990f910ba4be2a73c3770c8a0dea719c33b1c65063e0c790fc9d433a8420c54e590ba3512a6bc07903a953462f28244a21f443c88454bb88b243faa5bc5d70a2d52962f281d10489525e3b788648ebb1d74048548788b244b239dc7a30e754b1e96383b4a7db16e42d58558a0ef4fb483b8f16a90b2f241928c0aa807198ca0154818f8e11aa0b2c5cd02ca0872a39c297200551be0388075060551360e0922c9cdb39b4a26543b886e0d74a1d546d8c26186435553ff8b62035c06153e5866a4ffc9f2845719b941de15a829b20ed51ae14c8f30a7cb0cd49ff93e508b633729f2c33527ca3372a2cc42f22213b3e29d87030dce3b3a9f2d3ff08b2115419993e4a8af1c8c728530988a64c24a4e53ff866a4ffc66e50f788a643da96bc42f25ad514e19d83b0a89b319418c8be49cd301cc73453e1818a4f8239dc85b0e7550ee16b8418a7ff0f9c9ff5439848201e487f5437814a506c0238224a85f214442e8d90a84b16bc120542385da411aa0dc0450149504e69282b31a69504603981d4a80719943a6473f870a1cfa9ffc335086e11b466e4e1f8bb2387a963c673258d4ff60389224a7ef114c6c881af26114ea622793a8a7e34fc4155829f1fe54fc678a82931e254fb69f682a1053e3c7a9f6d00b056e3c529f2cbc917be2d4c5fd8449275107de21781f722210d861b084188e7f11241c582f10e7d4b9603892e4a7c7056410353e18ede23a29edc33b0e160eca96ac07303b51f3e21792d487331f3c1cc53cd808a0b7287bc2bf060644f407986a121ee08d29e5c45908d9463e2f3918ea7930c24181866f277f01d493d53bb896619f29d5c04706f94ea63528e8121ef43dca4e53a78a8e1cda726c5d91c994e66a52916b050e01fc2c0537186764a74146873326e14e4e22083c708d54df62eb9472a6ef4ddc1e883c717bd4dde55283c514ed4dd62118736a6e30cec146845d0e6a37ea9b1c6ed03120df29a4c66b0e314cee35491c0a65719cc728532380e201e4101531f9c7e219a98ed2b90b014c560e184a30b014c2687b8232a5f33514a0d82329d8b169c2db851e84ab095476252f58e7a1d5269cc4471a714636a4e918d04694bce4299458a5df44dc47452eb8e16067c1da52d790a61e742e788e90e7203143499388a5ab214c3ce84370b9e350447487392507103494152c780f646ea886c5c322194a8639a82c308314a7621b82650dd60de269cc85110b634e471f529583764be2948c07101514a2e0778224a5070314a1d526b836a519a92cc20b26e20812926c535248548e62e78738a46b0cdc3eb521990a61ce2908c217067a444a8d4c5cf085e46a410e520f8d023ad276fc10d1dbd481e131818506f947f60c594baa3c703e42278234a3bb09dc80151a9a26e44228d0d0ff017239d28cec5e7220d463e20c90ff017e39d28b6c443088a2dba8b2d4d30481454e0ed8240a26713fc73a5127818a23a2891c66f1f1701fc8dd4ef9881a0ffc20987fa9def10341ff83789dbf042c0154ed982ea00aa665caa51996068c5c04ecf867e1b6275ecebd0d3d24ae1bc837b00a609ba494c9291256187a764c70925d53b1619e802a9c0f1a7413286810dd6381a75ec63d0c6a1cba75ac6eb0e5d38962eb84891c4a155a758c1891c053ab60bc802a9d530cbc1948bb69d4b0c1474883089d4313f427f82ca9d3b40cc7fd829720113a6602884f88ff7449c3fd84189d2b11142208b809d2301ec93d4e8b8eee187c01381129d0303e411a4e7d84ca0b8273cce85239539d612090ff00f2044a738c02503b539b6197831d179139a6038882a9ccb0cd466e4e6189f249342784e5d80ea0a1a72cc35d083139462f384670e9939360c7822c9c931aa430f4e458dda380a6abc5d91aad1a4616186909c87110488e4e3f8fce11aa71dc445046938de35386909c67117c20c4d73887235ca714c1af046538962db85169c3f10dc0c780ef0459385e0c4855c9c17063c7014e0789161922701c4890ab937fe88b85cf226e52da6fdc61f0e1e0a141d9470f8e0a1c3c30f4df7887243b26f8c2a727f937b668d94849bd300f49ed4de18ca647f21cdc4b90735377627795068a27197c289481989a220626ecc21329ad3756030950e9ba31314a864dcb85524fda6e2c63326f91b3626786cc9b8712e49354dbf802a48e26a7c6ed1a9d36ee22894809a5f17646974db78c4a544a6d7c535295d246e018891a9b57047c8b24da78872515a6cfc4272871367615093e484b700f412d4d9980724eaa6cac03f26e90846033931c829708440a5475984961d6215ec24b05791db6239876c89f711cc27d4d91889a50ba474c42f11d1205e03b88169b1b01049d54d8980de4ffa6c2c5cb290d360626892829afb00fc99141fb83f6525a6bcc073282135de21d94229ae71764a1b4d6f853a4bca6b5c45924a5204e1098812848708541214365886a08a20a7c365029d359e23c93a89ac7015c9b144af810612ba6b0c0572469357622c94c29aaf43b411580b922ed354e0c6822c9a9f0cec0c795149a97108c2e3873710a243e442e82351a8f0bbca4e4d4588a61d026a0c42f0b9e1e74429821d28a6442269ec5cb02ca10bc10e4d39a1f22174119838d0e8134be0c786ed0ab534ae21d946c9a37038ca4d4d1781ca) (ReplayFast.packedGroup 6 0x4c9e29c9326abf714e40ef4e33842a38ca517ca2f1355504ea0982b1056a3a1a479c8f311d60c7443855f98842087aafbd2c50e5d57d62cb8593135d57ce2ca8a26936316344d853858a7a4e12af8d5f115f20c7457955f186520c4c58346378c6e18ec1bc54718c7212521cec44d28e20e72670d5f1155a163c67055f18b2a161c55755ef933e57b62ca89d4abd70fa410555e98bb6145aaf3c4231d7157963b8823081c303840155327867a4c9aaf1c64128114e1619e9384abc3358c2af55df8246049c78e55dd9ca2119c9628240abb70fec3a64ed9808e3b6405555d9877a11aa776c123023e3bb2aebc1ff03fa1e22ae9c077268301240545179a2f208ca72cc04925210d9e1b38e589edb1cc419d934093e7574c4f9412d825a3db40948f1c825b04b40978eecabab0cf40ba8156ab8f06fc2be55c580f201eca29430fab8a0c3a600c07702852ebe17782eb20192d963ef85ea93e72d645b28313139d0c3e60089f3061e2eba600cc01177e0c9450055c5ab8e571218bc3172baa0c741978b48862f27244e78317138957565b28319169920be072882eaba7574c5ab831d138d574e18883291391574622295cf8bd645e411a55cd853a3622ae5ce8504690c3e187831313c157262d38156ab8b57144f6832313b5571e194831d065e2eaa517c595145d39c600e8e70ab8b0c4418b89d893e70c6418789f2a31b217487c82bf08ba4632ae1c5d91aed570600f8013033556fe0d78236aa671b94a9955bd889e2b12addc2e300a65172ac3d175041548e6217879d10a623a491c80c52b0d56e68988738aa6f173ca9b9116ab2b0ce4aca4ccb83820a0c1db4ba5974a332a6d7c5d91b5d1dae01a876aab6f02443d891deab6b1764115427380fe4602136cd6104e6190428b410f821e09b2a6bc10f29ad54e6a9c8bdf17aa0efc5f2474581d205fc11243ab87561d12a42c015290956ce00a8013022156c602480a4821f009400f810ea44313d4299474582a61b5636a8344872b113437b874524420e52a16c4270b9a50b2ad7c2871cba01fc10055ad841a083c56e559d8bb605fcace544f8dda513aad5d42f222d56a60d78396ab4f070c03882088f531ea411b51658bca4592945c43b2515559e0d09566aaaf10cc22b9556ab4b361467d4d538bb210ec0748d52ab470a5c7ae55a1889a1d12740c4511d0147761e091dcab3f1794932555988ba55621acc41d06b156760758226ab3706f4102559988461ce2899c5b12265565e2258453199d565615d84250ec12e965d28ac0ab274b0c2db9588aa8b0304ac45111aa8a4442ac4c5d70a3e562428e5591804a007c089558f89260162ac6c70924c9562e385874cab13122429955878d260b821aac42702c60d546cf55858e2e4992ac1d1350fc51b5e36b853d068956062298e78a63f111c98f557f90ce1d0aabed0f910ba4632abdc6e10b96059c8a05569a22244240ac9568aaf3550c89b8d8490cf10bc4335577879a52046cf486790c2219cabad4431c7d518e22c9462aae7340c3528c74aae306941cb556f86820ed2832c47120c920e6262865f107155b6333861eaad70ff41da54a588be5292832c06f20ca3622ab4c6db21f9559e22587cd21f20e4c11b954d84ea03cc1815443885e553229bc5390a6e0d12347c41905f70bec34752c788921a94a2152a5837a4a921cbc44d0dee0e5c6c8492fa98e06f4963892eaacb0b74ab1c6412ab555861418302aabf013caaec63b04e1556e0248270aab343e442e92f9081a4632aabc2bf226a21843d3918caaab1c440e288471caa1602aa9c63b05c1554635c8738aa9f48b42db91ccaa9b1e7442991112a970d4488455498dd21b9472455478cd23a42aa2c3532211550e21385cd02da0872aa0c5cf02da5232a9fc44108d544d621785cf0f3a214c89a518d88a64632714c44b1c5144d647491350e7154f60da8344aa77015c9b443558f3e1f2c1aa5539aa72321c1e58cb2aa730f041e28c90aa6f21643b78d9eaa6b005c00f80a4aa671ba430f473b8b9e10bc39d88e8a8e751cc80b553188fa11dc2ab552f809e01341bb552d8b6243faa72d4e50fc139263538e48aa5719bc355552980260652a93c37b00a60de2a92c309060a01ec90d5523804e006c078552188a608caa8fc453046954761f38754a7cb175c28f85b70abd37de21c8df6a1eb118c87a53ddaa1201241bb4df783024f74a4d426984d20f9c6fb5377a6ee32cc55883c917c93aa621892129bef37dc134d3e504d137de7548439242637da754d3e51d51546e03b80a8aa2b0b1406c9306aa1f18d468388549d5330ec6ff8b3884d33aa41348c2a974b06940d08ba4aa1b14d4916c48922e507360e6922caa1718f434f4269864a2f920c5c18b04d20df298fd31f0e85094e1298251060950fea4e8453287d54261bb94e704dd1d1637b8744aa0f0cec37586e71bf54a1639a9284aa0714d42eb84890aad53fe42e94ff0d425272a7fc44b041e43e442e8235071e03cc3eb82b9061153e60e681c7005553dea78807f060553d62eb90fc871f11346a2838f046553c6184830329db19bc93d514b8bae452a789cf1f1e2a0a5c78954e988ce4682a42c01302251a3e05f868ea3fb176c21c91fc9d5b14f42e04df786423ab26dfcd730872084c2ed934d102636fc6fb4eada7ca52126fbcead1bed))))) (q (q (q (ReplayFast.packedGroup 6 0x102c12287251b2e1b046d047258e62045c2d9840b082216e417587251db619941dd85851b651c9617585b30b722da45e18a910532068c3608e8318e63b2c39285849b3712fc76840858d7a12cc20a8403010a02b409c8e191b3612e47098d630a120b8a6cdc6bd1ab601c403a8073010a12cc05681391c32105401184031b3637cca0582e30a1212dc6f34d9b9c123864205841506061cd439985b3082216e41278de51b3618ec30f86650cc60eec2c28da52cae36826f2c40b082a0c0c20585b3048a1cd439984110b72093c710863b0c3e199433183bb0b0a379471340858816356c038807300ea008c35e8735082a1ccc208824f20ca364c72f8deb23b63adc31d861f0606199417583bb010a3b1a8edcd5b00e61af46f580751cbe102c20891db077a0a841c483b117b541962619064a3b71af425985ab0b72593cb2d93c1015e476a832cd5b081601c42d9807300ea1af420a85b90606419471086650cc615be2c283e9081610441dd85b3048a15bc6ef8de31af60bac14c8bc28adf15bc6c38d8b2b5e36922b7d66f1cae39dc737856f071a0bbc62b566f9bca3a3477595af853215bc5ee5065881610546ad807100ea0c0c04b80230e6a1ccc127861f04ca44b41874d5b8d7a12cc6ad84770c16184cb2786831d6e12dc74f4d5b8966012405484150b7a356cb3a8d8fa9c604dc0614d5b809212cc05581e101521af420a8403081610442dc824f0056051cb3a94e3026e59ec1a38ed902ae07f40db93dd29e20b8cad785091ab6397c6af8d931d2e3704124806708de59ba6adc4b71ab6363c72d8dbd1cf600dc059824905d60a6483256758966012405586bd0b5616e440b953b12624f0240bc817099212dc75948179d2e12f474d46bd896659e435e804900ee02acae98479082a16f41279675102e04dc061802b2cf641c493c567b882a100c13582710c820b8ab3ad6751c2659ccb24866d0d923b42b3cd6752cda136c74f82dbacda0b6c6b146bdacea34a4b24866d1a7659b469a86bd1a6259de6b184150806142428582e2aceb133cb39d66d1c4159c612483470156078423784150b7a04dc09c8d9b1aca030c033802b1db2051c6e3966f8a8a05c2b36c24f0c7655b2b35c2f518a53da639a873308f23da28f5c56923d559a639987310ce60ebc38c53c580a64f12b33c6c90d8a34c42848d36accb135469842dbac9219b476d96651aca0b6c35d8ed6accb59243368edb082a100c06282e30a121b04765556d8e6a1ccc23c956cacc73bac35b9044acc300bc095808ea8db1cc4a36565f8e6a1cc420453c789a64f1ab2bc3910ade595ab2ed65d1a52131474b565d896e1344696565b898639fab2cc4cf09aa3a6ab2bc2ed18ad3b4635f8ed0acab1c342bd565389863862b28d651097e132c74b56519d6612e474d564f8986133c74b56498e6a1ccc12784770c8e187a998c4790e6a1ccc12796490c3e192c33693312c9b1afc753564b8d7e3b8ab24c6410c8a592432986c51cd5592636293251dc9591e32886531cbd59167048d6f1afd590e31386251d55590629593c0ac7f0b448ef52d980d24b629a0c07526813fce21a82248dfb150c31786e28cb715a432d86fc85473c4c15782a31fe5368e0238da2ac7b1a948e256338a5203e4b19563b885a1a6447256338b8e573aadbc43322694eb63f1819d8f3a214c0ce9108a543178422c8240a2270b4415395b68a270a4c28945fba6c215ac2fd859d0dc620f440547d3886e444c95086ae8ac301cc02385608f631ec49d647d1866a27fa2fcc38907aa1f443e986b10bf11f4e3e987d1107a1ac4b1947bf842253f43c087beac7313f428e52cd805e0a6c966526180664982b1bc1eb0ad61672b1ac0610536023a905c65f241558ce37185fb271d58c602093ac9f6b0d4c7da53f1a7e23fd480182951e2d58be4298ee8a38717ac8e18d44ac5b16dc2d48556a29b45342ce562b8bae155ab14c0752375589e25796258e224ae2a94c01f2a51459622c9164ac47174487e5621802a004c0509586a50f51649438232ac3f367c9438ac4aae30ce4ab8561d88c6179c9998241036a3b7ab0dc6670951586633f84f0ac2f17244df5615884e08729eac07b236908de229823685130a24143860527a94a961ef92a4a7b70f749ed54af8bb252ba40dc2af1035382e3768e0a9ba300cc6e855bf889656fa935c17724d538de1638e369a9f10e46a754d5884e5352936c41300321a4c20082e293d301bc936490d88a627a2129c253121951d62119474a8bf10eca2f4bdd833e2f728e3c079238d1e4e23787929a9711446a548e58b8e2392556caad19a616545544aad8b2e164c556538588424e12b09ca450b1e2bb2b08cabb0b1a2b22b07c55506ed58362168736a9030714958546ba92e43aa4bcd46b12f2161c4bb5219884648629b1c3e926c551ae2c68593131d4e16a40821ea0e305d49c24f3fa8d641c414d8f3ea8d70ac4a35560b888a2b12afac07f245547b622291eca2f345e42f54f698cea187a77ad2f910a13bb67768ef502523da2518ca8b0b2e30d24d8c9b11356163c5184a2fabea28bab04c9e70b2a2682b03d1830af5577eaef8ef5025e3e0ab02c2af052a424ab01c40507f60de2b00c181041506560a88194abff111c8e249b18b2e26c205fc0bf083157f600b833d02fa5422726c4391c99) (ReplayFast.packedGroup 6 0x1aac08b866f060515be099941a812b02546cb436b9a1a31a20d9c6c51b91025604280950d7a19440d993cf1c26474c8a4883123ce4b4c6d4836b1ba6460c9068db486d719448f541b38d7a194404a856f092e021439985ab0e6216e412785572c861fc4755867d106220d435891e723564b4c6f386450a8e36f40d984f51a5223ac9498375068e0dac75785630b1639ec47b83d50c0a493a322ceab0b7216ac2ab8085080610445f484f5009206cc6de87fd0c8a39ea3fec415081634149af81372c891fc635e8095073616e42d585570ca202143f885430a8a34fc6e781b323a637f441891e725a51fc635e8095010a19448cc8dc28c8b0dec1a88bd0812b15bc24b80850e66025427a87fd1d3e34d403187f10c8a4f3c9f68dc70de220640f8854506da081c3b18e871dc20a7c8c18e668fe315bc3fe8e9f012a34d401a80851dba150c6c087eb0fe21fd48f391930ef64a4cb1b8ee11be6460c7338dd50e463a1a3fec0950ffa0ad469447fd8ade025439994130ffa19149e7836d27da1bc23fec56f012a125c27a80850e6616ac2dc85570ffa190415a8d3f0a860a744bb8d212a321afc69d47fd812a1b142ccc2b51a6d02562b78095279e02bc71087fd0b320acc6dc47fd8ade02540578dcd1c411666042856f012a02bc71086510fd21fac8f385990e3647ac74945998ade0acc710400b83e615a40058762812b15bc04a8e20836701cc02484030b5607e4ad891cf027208aa04ac5b90b56155c0248085082a102c3289643012a3aac0d992d31bfa1664682829d1ce5166604a8598836702143fc91611b2a373c0d9859985663a3a0d9d44906d622343208d5b283d02560d980950b321c8c0428651053a395c72d85431b6516660d985990cb738241508e0c8b33166414e8dde8b330124042841508161cc49af813702720c0c08b829d1aaa361c6a48e6e812b06ccb2185b90b56155c04285990cb6150c2a38eaf1bce36f404a81fd2789196e0d985990b66125c2dc857b0b56155c024856f010a1cbc6bd856919e2196c6f38de526bd196e2b480850cb6202c404916123ce47c400092748cb716cc24b85b90af6196c3fe4d7b853a39da3fec049010a33c46fc859c8cb7016c03880731af637846ef4599ac86194404292d30ff21ff48b088050b32150c24045999d5e396c36583910cb506ce32885b90b56155c2b7808500ea06cc2cc92d30ffa201472c85430a8e3abc6de86cb0cb60e0c1c693bf1cf61814a244e598ad616cc24b85b90af60124042936119e237e439745998b66125c2dc85ab0aae590c0d9857b00ea01240428415081616646828e011bce15a42a18cf11bde37e60f08de5014937be2b491970ec5379602487310a6204e43aa83e72cf5341603a935f074604dca788e5c8b3316e42d58557036615bc39741b38ca20214976918303664b4c2cc41b38ce64efc1c185b9092e16cc8c1857d25da1bcc29180850e621fe43fe91610f2a464c682806d1b9a150c8f88005036537361598e7a9a0b460c97685998566378a0d9c56b1a0a16640d985c7238536ce0f693609b370e0c2b185fe91ef479c39a873311ee187c339920d1cb523ae5f486e117992236024836b03fe54d40cc487187660a7c8f040959cb6025473d47d58e6a1cc4a95409580de02523bbc1371cb11af6710856f8d7a14b435e856f0c761cd4399824f0cfe187c2d984970b721bcc2bd856912020ccc446456f8d7a15bc31d80850e6a1ccc127867f0c3e1ddc00d955d0faa1c8475747d5806a1c841a3806310e249ec1c183dd1d260ac40fa83d50faa0242438c415081639dc14d887128da0c8418288ea9a9b3b9c9e78dcc8d7b1af46a6863b1052021420a840b0e624bf41828d7f1b360ccc5014d9b8e621a941998a329aff2fb43528bc09a9b18ec4148e269a1b1a9467746bd810a15bc08d8e13006a343c97e8e088adf18ec04286bd06de343427788290ade04dc7138d7f1a9235322b7cd0d00925574277856e9a1b1af41b787350e6234a46848d9b0a5a21ec01d863b010a1cd420a87330816093c69d86571a92343433f8e8b1d4a0e0c39087271a8634fc2b48f7a9b3718ec0428415081620a497e8d3b1a420c141768bc10532366a35ecdb30d7a34da6d9c04909de502caae8d5b0adf396405680a900e616cc24b863b1052105420585b90e424bf4186856e9ab710542018d5a8d7b34a431586bd1b661c846a14db39a7e34a431d8497010a1cd439985b30b5616e412786f30aae15ec2a1856919e2263c33f861e9b371cb469246bd9a5202149e78d110e561c746928d430ad25032042c0850d7a38642628d189b2f16f42d5851906de145a40bc8171a5a135c7594817898a12f469840858d7a0124042955d2a76205cb278eb69ab704e417148178d7a0214a9d80492aba205c25c8e20902f593c74f40858d7a021440b8d5b00ea02146f28db300e2366c6cb4db3897a398a6cbc4bd1b2d366e25986bd1ab60214b248d9b015a102c20a807100ea0c0c1758db3140a2f0c197829918be0f947414de58d7a356c04296491b36102c20a807100ea0c0c7598d931cbe0bac6d9c1271409366e205841500e201d418180730e62025c08b8d9b1d6636863608ebe9b37102c20a83030e62045c6cd87251bde1b046fc4725881610541818731022e1c9473186c11cdd1c962d98731022e)) (q (ReplayFast.packedGroup 6 0xa34770889112793b8623093da9dbb3afc2a4840f08ee11f44ac88bd12ae52bc2c389549db7028cb004ebf8e7611a420787549d6f1c847284ea5a1de1a7a74cc5dd0af53a2e2ee857c9d0f39644b94e8388b24f5a737c45723ed396673784c31cb212cc309860b08ee1a0c8114e6f88ee396423c901e9cb312dc72c4e678c5a58fa010c2d10041398e23194c29bf316948764ddf8bc6170239dc5e30e75261e22591789157152446145ad88c643fa207c549081e1754461440f9bf2152420785ad1156377c73186190c2611e423b85f109e21aac2ee87211cce261c36090469ccf186430986ab08f21b048174e6388f211dc81585f109e21774390903b130f15a44c34e1d8e4e54c26fcc52b1157103c4b945ad842622fc29585b50b5a17c2207c47908ee22ac70e840f1bf1387623c8e19097238747104df99bf211e470e8be89bf311ec23e85ed0bde1702455c8ab08f211dc6fc45498a9211e423b8e1d1cc6407c26190229cc7152425b85491cb311e470e84cf205938762598e118c26182c3414df9897a407a6f2c47908ee379480f84bf2045379625a84cb2059328e6f2945892df092c12687609153113cb19489191220c744b745498a92262c454897290df118c120473b88f211f443745498e76173c2f58ca308ee207c3ce88530a92516447491091dd2056406286db0d264f944c14ca399461cec45589730b9e11f46fc910910b21dbc3ef945902b248b42f589909bf3328c36d89831be7175ca984ca38e76173c6518dcd8bd6207c69ec79d10a651642a3910899471cec4c588ab915611dc2f685ef1c26384488d49298ede22c60ac9458915711dc81048a98a5622aa39dc73b12e52266223846a8e772264291847708f213cc011801b1152029439d88ab8ba6373239dc52311561864309860b0c3a11dc39d89911a7a1e8c42d8ee9222e1a4c9c389289153148c23b8479113213cc0518dcd0ba6223cabc873b1321223e447826912952266291847708f213cc44c873b114b22944c785950a5222c445448a58b0e163c45285291163028c65148998a4611e423e88991be637342d2857b0a4611dc23c84f30e12265429485951122028c4584df38a461cea44cc52311321cec4c148998b2a2264217819c913311e423e88611be61bcc6a28741089a23642f294e12b8e074444c4df38a4611e423e857b0b4a37326f2d1371dd115263ce885328b215248844de18db605648d44ddf8e62177c88d4dcd88f611dca6785190d2637260628dc7a5de3ba239dc47b08ee11f42eb8557296e146436d8693018a1cea6e1c0451d3136a631691129b431a1c34583089b2f19a4a804d8780ea4aca6b3c05f1acd35ee35891e726424b6a6b6c063006648026b3c03303d20aac0484d6583fa4b526adc42d0d32171c39c4d559aaa3f142b690309aab15ac2b48fcc9a9b35347ca85431f4135362a38545204d34d60738d6297d32fa481984c320552fa626a84bd20592f4615482a5202d25de15290b091ef0104242409580ae02146b393d0810b021404a8e1c91cf54ec37693c0906b19cc3974095acee025240cc42f223a3ba2392c4e124f110261ee91b285b73afc2b48eea810b1b2416d8095010a13b4710408585b659cc04a96492a76015c04293c10812148c40c81890ac202ac03880750e4a377c6f1829917cd206620184110dda0dea204c09527820b6c32385b906db02bc40c42db86da0254b2486c905b63adc3318da086db125c29180952c9254ec32384770e6a1ccc2d585b9106a19a490288f709ee4f04473941306da1022473c6c90d8e3b5c76d836f11ce359247bc095106a592433486c91a6920d604a9649106a599c3608d350cc634ea41ac6c7010a04bc36486c112ee3b8c737883506de23dc0178d0e92ef0254b24864b010a1cc43318ed71cce0dbc6b2802f24aa166247bd1291ad921ee6758cef196a4fdc5c64835853639ba40cd44925851026a24855a812b02542918d96812b025470e84090d2620d447b88191d6e34d435d887a903318ecb368d2d09de502c4148d5b10323afa47bc8351c3a025447b8eb70e5a02544bb867f012a102439a87310d761aac75f4977810a46fc438ce7f0816104433286691d8e21c472f48f7acda20d4710488d80e64dca43dc4e525e2389a41ace1d0d8a102240cc0490d42021420a840b26824a4472f8d93061a0bd4634480985da1482204c09508123a5c75d836f1abe00ec4048eb710321afc75f4819903234b4af182cd06de357c01d88091d6e189c04286b50fde45843c0883329fa364c42f8e5f053a4f9a40cc36f1abe00ec4048eb7010a1cd439881290d7e3afca958e5f0d6a47fcb1a480986de357c32080850e6a1ccc12788091a5a04a440c8e5f0cd24bf430f852d1105206609487350e620a6c03096350ee61ac4933887b1d7d2026042841508161cc42778ddd1052397c75f83051afe0a643968e7e8813021439a8733049e11e4b3684091d3e3b5c1b786411aca3da430f803b1cce192c3368edb05da166469a804900ee1394ae9967104e1166614d812900c24e8a204c7350e6210242cc47f1a65247c22ccc24f0fe21ff47b48641230a13942cc47fd853a38223f8d64d010a093c3f8964b0c823da499847f19066458404286bf1dc60dbc6b6803b0fd247c46a646bd8e6a198c39886aa8c8b1cd420a840b0e62) (q (ReplayFast.packedGroup 6 0x3b8a48cc3cd11b1241600d845d057e0cec1469211043249b4a97802b2b8a5582480c40d07fe0dda47dc0571ac64e249b440e18036035407048c98036037493148b99f863c5c0f18f929157006c6d1802b114303440c9488999c2222244cc01b0c82546226cc01b09b20022444cce319ce162c558488391063c7c14d900a91070ad414e8f1490e70f6c9c6486b8212531a3b5c85d1b75186620e83cd08d516162319428865f17942d6401b865e16142f4801b0ea9184e21088988a930aac3b5401b915643bc00d402388aa008a23ec3d9236111e6228963c88ef115c89e440f81c60b72165c1a1130d006e2a487531316006c45c840f01df148cb1d402988560592011c3d92749006e077801b004611dc01484350bb643b40cc802787ce3aa2011d4910ea603bc23b847d120a176c21a86190052008c00d80270596044c45090ed033211e42f293171c66076a23cc98b0b2a222223bd4910bb2387401180ef00360294207875308f211dc910460ba0ba0a94a39447baafa462a207c91d0ea6262c20788ab10d621ca207c47d08f6241420788c888f71864305847b08ee169434f8516881f23ec30984b3081e182c23c801b08ee408481590372372046c6c680410fd61fd48f3877b25323e0c0998f1d00c64852309c9730c26182c44148fb88ee253c28d48dd886a4d1a23ec47d0b561864305869f299d11f672c87531316148c23e963b123111f630c860b0d3e16ac29688dd08fa545c01185ab080643b4205846d03fe50da23ece1109de021430c860b0d3e11f47238d370e5a23ec744447d8e4e11f247dc2ab11f511f63a98085080616cc2d58411131611e423b847d2a62248c396872106f215ec4ae8587120125760428e3d0a86393a491c699124525664298d5a929710544a548838d06220a4abc0e70a312526153829105523cd2493d04b05363ca2480c9011292096449345ad821216b24aac43328c5254eadc949c90d711ec23b886a929f1864305869e91bb006c23d8477004e145c28f852d01e1222644488dc9297021416f493988ae0c0c1ff9212911324e44548888881f1864309840f0d55250621a872d2425232630c860b08ee548c34f851a90d7176c464473b886a11b2207c40f1316161639d858508ce179c07786190c2600a4011886b12821abc728870b22a525062c2893d82124cca46cd60b21f63ae22c2c5850ea221ac45588d9084610a44a048d988f611dc07285db0a3e1464349852311c9220e6f2847908ee408481584b92065161607787510052008c2c2802900460f7445b873b03ad16160ea888308f211f42f187090b09220e46c88a1127a43ec441493d92c621dc4a94883a396220c222894e9107472c562895690d721cc435893c90e714a4441486b866a1524b1d886b21de21ca49ec75112c52446154897692134574a6a49058426176c88d48fd889e587a479c08526d523863768e169197450442d83f31c7d1a3e1a2868e9193039428c48c781ca3932462cee922625272461c5db01ca08b245fc2a71f9d223e218888e917b119ca6148bb8bb652a245bc33b08c2342a459c4bb1e3d22962338e749123028c10547c78f8e0872447c33b07b20dea43bc4232725187619d83d908aa0ec218bc5290bd503be0778963062e0cbe207898a862f1d442e38e87062e10a419785490c3a17ac40f88531b0a1cdc46286db1be5187623c84770a4613cc051852910d50cbe3058317068e0fac23c861d08ee11f4a5786f1065e24244ca86e10b0e406c4cc83c129022572197c31707d6182c00d834704e211f423b94af10ee0cbc370888f11fa3fd412c90ef12450cbe18b847d08ee52bc2e384290e6e21643ef832f1aba2362447c60b00360d1c13881e11cb211e423b834f0dbe1b847fb88fd11ba0f044aa914d037a3f0243bc4530b8e21dc197881d103e43e442e8853046635146c2856d131d21de229847910ee43e442e82331a8a067c379858090ef21446c28982862f03bc4b1854907d60c5c207894b10ee232218bc5490c32182c23d8477062e148c4618ea52bd10c5e2a488c3269a43bcb1d891081df0c5c211840f08f611dc23e888f1296171c2a48ebf117652bc197881f10a61ce434986991222176c077851e911f22442118549111e22dc1e5953f08d63ae445e844711664674465489188460c5c44788910b8e3afc23b847d295e0cc447e8d8522b60cba448c40f129624141e5953f08d63ae44ac844711c246744cd488f862e103c23b847d0fc6214c455888f129652bc6c28990911f22ac3f287df0fc6214c75f847d0b8e4dd436d9243065f25e423c84770bd6148c44784f2862f3afc2a4840f08ee0cbc46488c70b8e0c5c3f1885326ea1b6c2c38e1711890c5e1978549116e108c18b83c52a7d223e4528978865f0fa423e8d2f10ee0cbc36d801b2962182c1378181251521de1a3840f1cb225ec76d888e865f3afc21185c726ea216c3f383172a7e0f14480858711f90c5e1f485491dba224418b8331116d0c5e19d834708d2103c00d8213087206046d383772a12566c36d80851a360a34447831711e6352c197887691230cec2a48e590c26182c011801b112222fc4bf8213087206043988ee126d60dda448c47908ee2244051852d09e522462348549112222dc197886a91230cec309860b0046006c1098439030254241bb808526d6) (ReplayFast.packedGroup 6 0x142c1bb8d111a6e3424172834d05aa2eb230ac4db1a49162626d8d208763021420884030db60de432d840b09b634741a784c30b1234b496283b11a2a0e245e54513a26235121ebc98b05b509fe1df953e84bb0b6c087873104ba25cc314861504fe158438d86bd1cee395c6da864f23aa07cc8a487b523460f5c72d9193106611a402586430cfa1d5424a84c30bd2150472f85130b351af6706827f0ac225cc30a8dad0ca618a48ea81f3069a45243da91a3235620cc1ea93e707161354261871b1d8e3b5475785092cbe598a13fce0912e618547068dd70c5216cc2dc838900d60da4366827f0f7a130c8d191d50e3615fc709855524f23702289c5632829097616d810f010a16f42d985ab0b7225fc12e8e391c6a0a8428983530ac2376c1c4806b0d9a09fc71e84d509863fec96e965f0a12392c35b8e468a27021471c8e350542144c6ed81ed07121eea289c0851c9e104420183790cf216f42d985ab0b7215842ad8db10a8e325c261872f258a4b7212ec10f05b619e4289856106a61af439792c504ba39cc2a38db48d7b16ac2dc84110ac2156c1a9808508060de433c8c972bee1af212ec2db0ca6043c289861512fe1af49f388331062468c358826104ba000418a827c8d7b0214208840306f210542d585b92c9e1354261804b1d663b0c1dc850903f23aec2ad8dc10a16151c6af82e52465144e08782db0a2601dc33c92f70e5d144e087851305b5185615682971cad144eb298e191c1a38242898dd68c1b3b0c1a78e7e8b13350c0428d1d1a4a102c2088d2107660a4ca82457783ea20e216dce210b12043c35e8727010a105420182db0c7218d416f85b90b56155c04285770c1a1ff430a8e4f1c7a134447547fd8b7216ac2ab8e8f0ffa23aa30ac61505a23a8c77284d1281d18565d88bad069e1344755460d8aee02146928d1d0c1a344c69f4577810a247469282a51a390b6e16d86150d050b6e00d87330e6a20a4390956d0c3e19a44c1857727e615dc20a840b0cd20c142dc85b30af61cc44ae8871102e142c4b1891d17722eac5da86a505b5247604282a7056238e2438c669082a102c182895d0e6235644388d0d1239260e20a840b10520c1439380850e6259741b58e8d1c963b9ca078ea68ffb39ec2688d248d7b021420184110d791626710810f010a100c20885890d7b1c9c1bc4589821e38842c480730e4e100c2d585b90d7a18e402584951306156a35ec0730e4e1ff42dc85ab0aae384c7158543192e12dc8cf8e188b131c9c08787fd0816100c23685b30b561cc42dc82410e4215fc3aa85f11332155c35e8c89191e162464646bd810a1cd420a84030a5e1af44cd86350a1e0b7434f499b810a10542de8403081616ac16f851f063e54944fe832917f9266628585770a12258c2978c0f066a27ba4cac3c72b011ff61a3872706a6011c20187210ffa01cc4c1c1f9247a20bc05347fd8e4e102c201846d0b6616ac3988411076a1d542f8897b0816100c23680850ffa260c70247fd8b7216cc2bf841108160ed46f18e571d261ff41c8856d026e32c419a8a1e93070d3c7154353810a0d4c71c8e4f06a236c21a9d1f3069e0d4c6dc497b8cd24efa427c0851ca60d346e947fd882a102c1818e931b16395c2b682eb109d1e266cc91ff2cc1043e4c1810f09b61ca44bf87230f12043c3fe897b106e1de44cc965f13292666042841508161cc41828bc11afe3824725832109970184930410f8e5a043cb2f8644821f132c087964f0a12130c4c8c6c51d75043e3c484cb2c8e1ff404285b3081616e4394872312fe15ec4bd88331062468c35891e71322350c73b8e531d8e35bcae6927f074a4b4c6d282e9070635d470081372342043a4c8c5b90b6615ec3fe89910b7216cc2bd808512f620cc41891a30d624b7c7208e5f074a35bc92f8d5f1b2637ac09c804500e207f4053499193224b7c6964995810a38147188e190c524a4c93495128f13132c3c489910e46461468c84db0b6616e42bd8beb1c32018c042839b0ad2394c7578dcb0a1635d24c8c08505520ad468e47898e4602146c387891c0a38c46d68e130552193c8a4498f850a1aaa3c4c01b1b0e01d412884150b7a102c20885b900964d946828d8f0f11262e0428e09276238124c1c72d1c4125fe04286290c4a393a4bdd3e70cfa193c73b497989b659924bbc56919d5191671386bf1c4118360428d1d05a234da265c72d099618343228ecb0d8e3b5a322c60d0d9219124b1c08512ee258c723497785a20b3c6b446458d8a3b32306c5770e6a18fc34f4577810a105420182dd0a2a252a265c72d1c42132c04286c91ff60aa47688e9b010a3fec39a860d1a62134c2bb82cd2a163b4c6c69161106636dc3918ed48aef134c04285771ff518364bb840b244e191430694d922864fac16696510aed25de2de85ab0a3119164bb86450036011420885b9026602e4aeb80a692ef01c43224973810a3812265c72d09963a7cb2c8e9f010a38f41548ea305a2105420182df1761132e39684cb0d8a1b1c76544cb810a3b347238ed70552132c394801b1dae021439a87330c923b944b9864b0ca6187c1288e6a92e7021472380410fe1258e1698d5092bb34ec35d8d36929f0a441538d20923b021420a840305be16e42d9857b1a760b6c48e84c51865248e68086a518e524760428e4b05a2)))) (q (q (ReplayFast.packedGroup 6 0x79c10e470f87ba1c3a6f2cd1b28bd0b5e04282d69233107448c405b810a016a6f1c0612599376e1e195709baf02149de4dd3810a4e7a6e7c08526d9264603089909a530f8c694488d808e2232647c5e5191d11f622a847c916f0f7445b4dc5897e4b6220ac4070829370604293809b7f18ecaad46918d361a426dec4e525e136e60428e349a3b021468e4db7885e55a239fc2f50e7d126622e84988e1f11743874bdd84ea2f726dac085287518861ee86209b6300e46f848f5855623d26d6c5e72bb90d9e04283668c870fa4a274415882a190a6d3c7e10c3136969b18d6311c1368e90c87e29b27119420c440f8876103a6a3cd472a3d363e01c91d923bd362e19c95a885db2ebc7c382ed1ef9346612782511a321cb48f24d1984a2093c68c82a525a1360e8f185290ee135fe2e285ea9aeb14a4b1e4d7187c65552151c2a31ad71cb49f843c5885e0f142354d2f8a5e34ba6b4c5d32439357e2f0947e9ab31e74a6a4d5785a60b447b54d51867255ea6a5c5c726e9350e887846a9a7f08d4079813e9a77356c15d91ee9a630f9c23645318a6248ea697c5d328a10a8e1518f1320160a547fe4d2d8f3a214ca2191111fe91c7e2e885350e3e43f2695c3392a8134a60e288469a4b109cabb4d218bc656321a6c34d23aa07cc8d74d1984a2093c68acff50522400a689c45d057e0c24109843b08320d041a1889901ae03a40154d118cb64cca686c5251459342e29489ac9a130c2430a8302929756dc40f478b8f1617aa306c33b120a1ccc042894b0c1a0de2682ce85046533862e5878c9963118c9294c9788c6042411e48a58bce2292644c4350baa505c64490ec8c3f43fca1c861e991f14f40e4857e8e271c54389826099134a844bc8d6a91330afc44c4c0f857e472444cc303224a226416e4bfd87d208123e3c4210f8e184a5e5c79d10a655a23d9c55b0f66155a5ddd0f921d12ee62238a1f883a173cabb49fd8f3a214ca2c91190e6d266e1d18e5c85af0b5c16c84189333028404d802a93230a6c933498b807612124c1c035099a0184a7d497f85a6032a4bcc0b9009a006a4bbd0ff07f608aa4b9c60f07ba0cec30886050931258e1be8d6327c9257615f913d07f60b7a48ec05d177523de03e84aa91d735bc901940491431a1c33682608aa3475c2a886f090e340ec7c481251e49213e43088650f3a1eac11a8171a8b205c44744839836e0704070401b8036440241ac01b2c39208e00d91649043006cb1042558036095240bc01b2b0d1ff600d8ed88ff7006ca9947bb803653e23c3c01b25291c3e00d95068dff006c72446cd8036552235ec01b1b7d196e00d8ede8c9f006c3fd464380363be2310c01b26e1187e00d8d5684a7006c129461580365462306c01b1045167600d8d2a8933006c6fd441180361c3a1ebc01b29a50dde00d917486eb006c8bb435380361bfa06fc01b01bd0b9600d8dec85b7006c8e342d58036485a147c01b2409098600d861e8057006c015425d8ca6018431482ab0066097496d826101220f0c9ab93e684c318a492b425d8ca618a415592e6836704dc948410f80ee4b22053c12523f5016e029936c8003006c00081b305aa097412882db0cf2043c39a87330b6616e4053872f0ce6460cb13861f0afa098431f828f00b63a3435b8e88851f1cc489c40a784a216cc2dc86430e363da42bd80a704c3021473f82ad1c81029e02d89771d25016e15680a719d5000612e9185003606cc16a825d04a20b6c33c810f010a1cd42de87330b6616ac2dc800125ba19440538261068e0b94339861f104218841a9923700aa20c48f392d306ea127c6ed8d1d00b601a414783af029a07e46c18edf22fd0b962dc85bd010a16cc2d592dd014e38e4399872f0c8615543788db10a8207cc99f859c84c3097400085b90b7a02142d985ab25ba029c08782db03660b5433c840308220984379857b1932583c39742618036097400085b90b7a02142d985ab25ba029c16d82d504a21cd43998e530ce6187c3108498814f02142b185690ad6394cb348dda8003043c0d982d5010a100c20880010aaa0ddc5e6801b05b618a4087825d05aa1ccc39a825103660004321861f0aaa19cc05382610ad21262130ce7f069a3702053c84f1d25000600d82db021e09740d982510cf21cd439980010c7e20d430f4001821e0b6c314825d05aa19e40538e891d763b943289237069e20cc41891a323ce1cbc13092d3000237d424f85632cd1029e04284110806043c1bc82db0c5209740d982d505ca18341a98651246e01544198831106e468c8f3877904be4b4c706801b04a20d3c6e88d711bfa34fc03f814d03f200ac45080a685cb02142088403021e0de416a8bcc83670b5416d810f05ca25cc31481b31cf63a5c1568651246e20cc41888372346479c3bc91d525a637446de8de70ac234a20d9ce0d0c520ab4a0081b30c2a0e6c761858907ad18563148d2d246e20cc2c4d1611b1906ce0d98e1887af20cca89871b1d8d06ce1569379280218a439986511b8a48dc1a38833106245848f388f725a615041eb8dcf0de218f40d943d79bae0ec60a681f9008e1e1a172d18504b90b5612e82db05aa0b6c12e84c309aa4614759850913210b568c2964e84bb0b6c0878085082a100c208865b04ba0f5c4bc85890c2a0ec426d8d1d1a7e133c69485550a12) (ReplayFast.packedGroup 6 0xc409193b3201e00e414d900100ae20fc9e080810a823f340f1814912361dd43c792e12ab9029e053903b09d218e428490451052049e35d9046814f019c7c480690c723e8c09380a71052125c71784b309da3c940188d0f03e2403c04687750ee6468c8f3849d093617cc6aa807f24fa375c80e9001054a4e42053c0671f12049c7d19047014e12cc27693451e4a000c0f8939c814f019c2918f89024e029c09a804b2626050498980750cd209449df80ab07c620e410241359f12049c2918f250286130451640a79f12411c177900f060e00e450290011a6a0502045c4c1014d019e7d1806700f201c403e807b1f9a3c94818900f00620a6c1bf4067907e40c4033900101163c947178dd7201e3e8c0f88031098a0a6c947408b9c5e375c80780570eb613b40558dbf036640c481d84bd07d21d6c81884ed0c72407414c91291052411a033cfa300ce40ec28593a109d23dbc818808b1e4a012c0d9408b859e00f4153812903e2018c6f4808b20921dd48d1825b0e564072033cfa30072403c033813504ae4d6c7924257854e04bc26b89e2826b3e8c01e84b309da137c7929031054e04bc98d885f208d019e291803d1b2e12cc27684df1e4a051481881f100c636a412b4039807240c409a8f2500ce40a43ad904105ce0baa25fc04b17c50b9e09a8f25007240c403390290eb60b9a033c067097e40ea033c0671f1204d4792803920621b0482393eb09ce1a1a25fc0671f1204d4792803920624e84173cdbd2082097e35f904680cf04d47928041007240c403b806720761b2495d904080cf04d4792825f1ede019c01c9031052236f482392670f7a468c733850f2089097e319829104230b3c08f80b31b1d04d6108902909a2097c8208211205218cc0198061007240c41488db11ede04d47c493a1207604bc4c14135824604d212fc211205200e481886c504be1afc82282e90d66411a108c061007240c4148821120820b9c9338d6f208e3e249f583a589ba0bae364903a85cf00cc3de91a3074a399c7b782578a2a4112108c03300c200e4818829109be084412b8f8905d624743ba877323461ac4733827d208a17cc28a93951edd095e01c903127424fac81d8bd7208d084601c903104223e249d084d72075084601c903109be199c043829104ae03cc09184d72076142c7b7813b059e215417089d8826b0a4431981351cce0844822425f80c20a4426985210d62366a108c50f130640ea09ac7b70ef2134448e4039826a00e42628f24807304d401c84b7205100e609a82110072097a108c1350422097e25e903a842304d4259865f00de0a44284850b208a3dbc12f87af0d62499c13e904705d2045c3a78532826b12fc32f806f0522095c09a8f250c3640ec01c84ef042240a4284850b208a0b847b78d5704be27d43d786b1064209f2108c4bf026a3c9430d903b09de00e424b829117f2344c173901c826b12fc32f806f0066084481d81351ede36c409485990c5a26441749045126a411a108c033097e197c0378291225204bc82384cb0cc61dd43b991a30d62399c13e904505d24a3209ac2910a1640a409a87eb1b1904d632f806f0d62499c13e8211208e0ba47c48117026a02e408a929b00f249ca25fc06f208218a425f89e91e4a1b246d887bf207527a682084bf0c3640ec4f483a5266a1eba25fd0410cbe0a4425984c7097e12e4792903b205200e44f4804b01520e9403887af1f121ac410849e9a082130c3dfcf6f0cbe01bc14887bf1e4a00cc6cd86b101fa14847c482e9026a02e408980791f9a35ec4f480909b3700cc31487730f5e023c19691de8f7f18a4148932d0d624e5c6b78f888c37186c343c6c92081186e148925d1f1201c430d8f6f272e04cc3f58d8d26a240a230dc2912252411c36490410cc60a4436390450d0e1c9c30d90490f5e4ee201cc65f052204e409b8f6f1f120b3c01c87be9a27344c9bc8fa29a27197c03783b10f7a1fe496d8d9b24152fe614885811aaa2faa5f1c07709c202a25ebc12f1323132c90189908f131e242a48f6f12f23e8a5e9c1f103d63e8c4bc8fcc8e0b1c141a183b48a0b084c2f185350a0a36ba53cc52b296d29be26892ca8fab005c00981da8c1b0124974439f87460e7c0ab401188ba536415f830305061f5468991c90c1a303c35080e724da10642198011285652945eb94c714f22f8c5e98a711be629ba5f1d61315dd2f4e5f18bd50b1e2f4a5f1cbb917ca163c5f14a7997f62fe42c78a789be7111cabf4bd7927a004622e94d9057e0c0c1418c0f0faa039c936841908662f845a8845d29b20afc1818283181e1f54689801115d24bac5eb874f17e52f5e2e788ed9bd643a2008c45d29b20afc1818283181e1f54073926d0832106c68991c90d42004457892f910a223b4577852f028123b62e395ff07ab1b1c39c401188ba536415f8303239218341418c0f0d422f5c22283832612527497c886510ce1e6c3f087ab11da23bc47494590c26547c0598149006e07941ea806500212f5e2e7844508ba536415f83030506039c93691c90c1a0a145eb8d2514f204ec89d9139013a342447982e08fab117415f83030faa4722488c9111ff5303e22e83fd06820d0c06f8c0e8c1b10dc3064df1814608226f6c6db10a24dd26f5c7a721f2214c40e95990d8e17aa6f3c4210fc21f8c87c879d21d2)) (q (ReplayFast.packedGroup 6 0xc42b1802100b63c9403a93bf008e212c8da845d1aaa05340fc888d1af20ea401582db21fe0b142d785a50b621064061822311560dcc8e7405b804240ec01790291c5e021c01a84cd00d23f3402f80bf20024ed402d93cf203a01ec82481e910e218bc046877522c2120a05fc0691f9a008481d80bf01931cb480e40bf805e40a426680350192022a034c0310ac619a403f806922e240c2034ce2f00fe016c800927d203a0ac40179029004240ec266808704a2125c03187891f1213cc0344021806200bc81480bf1e4a008427190311aaa018c93e901d056229bc04540c99ace0aac3d84021817e3c9401790290062158c2579031097619a442a904504a238bc6aa927d00fe407402d8021056207d48008f891d82095a05fc0310ac613bc42585611aa902c601790290e56360482440918e564122018c72d006101a681d812501e600bc81484cd010e050c4f1403181223e2403480311e4a008680e82b105de19a442a9045005e40a425d8035123a1dd43b991a323ce008494c900127d2411a048c06900623c9480e8669005e40a4717807b10be016c82382b12002024481d93a110aa40c482284bb00c6195c01091e9093d024642f9047005e40a401a84cd025e4c6c177406980623c9480e8e2f096601a4818808300b60ac4800802f20525004045c727209101a60188f2500c612cc80e802f2052126c3fc880122c21dec6c08dd120924f3c800403184a201d402391b505d200c42b0814d111a12cc273802b0236040c81880b11f1201a4957849a806301d48da8669277e11747178dc120023f349c683b5006212cc273903100da00bc814849b0b121fe2018c04704a201d433493bf068200ac8da8e2f1b82400401790292626040c60782ef092e12dc2c08beb19320964619402f9c5e00c402a802f1e4a022c8188091208218e42768555209202fc80786691b8237746c3807523764efc800903b203a02ac2b0887329020d3c25e8d55193102fe0458031012241040178f2509da15846aa85811f9a00e480093b5203a0a645ee4091805e3c9417380be811f48dc818408b805e3c943ad810e805f023c82080911f9a00bc8188081107d00be018808f2082022c80093b5203a38bc02a80911f9a374c807829f00c209240a681f5049e05647168e3108e2131407e8f8900f225e400d8f6f0162030401793ef0eba15dc3fb87750ee6158c2b2877f0d6249fc1c18387070a077c0a5823b0aa64f04274903b02560324065842b05760fe207ec08b2002023c8208e2f006201540488fcd1ba6403c26293b5203a0a7c0fa80fd02464fec3e140918062023c820808b20024ed480e81f5010e067c10480910b0235541588a74812300c40479041011640049da8087033e082480e81f50c72015426f883f2766155424a801f201e41242a0829f0bf20d1c6b090ef0325022e0479041011640c49d9823881170a9c2628063092e00cc0458fcd1aaa07ac95f8090811700e480782510062023c82080630066021c02a814d24fa01fc80e802b1ba207ec05887750ee641243bf91a30f0a1554274903b056e3e24438808b01fe17cc18a91de856f09444bc8f6f1de64eda0fdc631006637441a782ab27b1023e17580bf096600c428585091ede41140479001055e3b040f081eb03f63f3212ec039200107ee0a680550912142c283882d239d023e04781350061023e05f84b3203a0adc01882fd1ede023c807865304ba378c8008779279e0db2047c0bf096607ec81880631b96023c80042fd83f60dfa12dc25b2001023e15a81fb2062018c32880bf096600c47178e310c8e1afc823837f1ede00bc09486c5011e41143bc8615106e4c94824896b0da21b3c28882d70e960bf408b437f810e02fc33c850b09ed0db641b93252091095e4bc8f6e83f70e9405fc0bf077a19e401885550e5d02fe018901d017e04d480040bfa03a00e480782571e4a0dfc05f803100aa0db47e6915f03f646dc03f83a30c0a46b424a85e50a9e59521bfc1e110360f8c95c903086db136c0f58a7284af00c46c382398072403a05fc031017e407409a9001055e0a5c7928d87201d04d63239448817f00c402a82b7055a0a847929001201e183432393c1031209c2053d185201d019e0898239017d00c6033904100620b9c033803106fe400432380572782029c1b691b304e1029e1bf90012782150409a903100ce410426180a71f1200c4038864700ae153482486250e5e4e0c13880ab1f9a0d1c0f085fa826b095c018c0a71f12019c01890312082130409a849c89830bac82040319e4a019c82082eb00ce410415a84c11f4600c403394eb2081130603390410c461424822449d89ba0e021bfc0a71f12019c01c900f2082217c12f42e789d60baa108c6c52081029e053900100ce410410882e71edd0bbe8c2903084230aa4314821085cf145408f40a780ce41047d180a7006e3dbc12dc36f023f1b1482240a78c8e015c03390411c5e029c792811f00ea23cc337825e823f029c79280672082403c6b787bd0f861dfc3ff82572062371481d85090a1641147b7811f016625fa12bc067021f410408781358cda097a053c06720823e8c0f88135014e0e9481840a7856a50143b991e7014d04d615a94050ee6479c475900f230a40c4053c6c51b8a4114284903a80cf3e8c0338f89014e40c426f875b1e4a) (q (ReplayFast.packedGroup 6 0xe1c396829f20250e963338f1b0e4e1cb41c386650cd2198c33383ad20e6423c8469091054a1b2c36086bb209a421c8458dbf0a120dbc1a39081074a3dc21d6c299052242ac85690af20b61b0435d86cb1b7e429485483470a120dbc8508f75074b18bc2a186fd0ece262a1cdc46522790e1e33f8be6870b19fc65a437f8a5252fa1bbc3910ada32da1bac6cb0be9048e31e868902510186091806080bb048c02e4373824625e21b6c12313310bf6091883885df048c45042eb82461c4a173c1231a210b6e0918972859f048c30f42bb8246322215bc12312090abe09188c881c3048c070401b8246006a153c12310690a2e091882284fb048c4104261824655b212fc123102d097609187fc84b7048c3fd425782461eea129c1230f0d0946091870e849f048c37f424982461b3211cc1230d79088e091865a8423048c31041fb824612620f1c1230821054609183d68297048c1bb412f82460dd206fc12301bd04ae091859c8253048c130402b824600aa093c06b250104962e985f10b62345c07294791a5d048e68c88f8823f089411383fb021f169412040ff8e12394207ec52d028903262ea9246817f3cb405f9097052a3d8205fc2af052e3cda058c439105d02be2288d74814f11442e38d74812314a4b1d408f886e3db2030c7fb00c1022e29a92652c4a15f2034c72d1105019e211899480c317641ba90fc807f4ae4b034039875a0ea420c4031829201943ab402f80ca02cc3af4021804241040179029099e00c201acdf9048100c601090410d7e411c08f8021005e019c01f84f50072403c8148f25006a00c482086b305fe3e2448e877522c21ad201cc02f205200c401090410c4e4f9c0338f25005e40a40109041007240041278061006220c441b86b10ef235bc9e38de31f122f4c7b74067807e008482080670ca240c427282ea80cf00c401790290042410431380670d7e1b24823903b1b7a023c017902900424104313883322c212142a0883123ce00c401f84e520621fc46ca92d320923e8c7e681f9076205343dc900080cf00bc8148021208200ec7b7804104b500c601090410062411412f8021208238bc71882b5053a0aa41598f25201e400480e80490fda0a2a01fc03f1e4a019c01082b52081019e03388370ef220c43588069206200bc814803f1e4a00d40109041123a3e249f58381208e19d4404900e80d300bc814803f1e4a00841cd904080cf00bc81480212082189c91b867d206200848208653014d00fe5f38021208200fc1549000807f019c01f900f0042410401780490566407405793831b0e35542ae8d4d0b0233c2033c03f014d017e1a094a280bb011c2b0802b02a215fa01fc02120820a7401790290042410401f8f890c4e35bc358883127cd00fe01c9001007e1ddc81d403f80421a1a018c21100430084807825d00623c949a990312816093c01f8021201e00bc814805f1f464ed49e7805d2092158c2c0862f0a86482c039814d111a1fe406f916100d1017e393803f005e40a402f901d209218bca06856300cd017e0188f2526a640c401f8021201e00bc81480af00bd01a64c58f6e80cf00c47928021201e4d4c818803f005e40a402e8fa30e4e017e82493371af9017680e8021201e00c479293532062197ca058dbf086e00fc01790291c624f3c82485431b663f342ff8d7925f638ca01fc0311e4a00bc81484b3096e4b04818403181920084807802f205200d4018803f0f861de46ea4031806240040179029096612ec8188667237d00fe010900f005e40a401a803f00ba1fd201fc021201e0a7c030802f205200d402f85f30c5609f401f904480bf00bc241902880bb1dec6ea405b80f2019ca6b403f85d200848078935284500c611c802180b6400401f805f00623c94017902900423e8c09182a71f124e8481884bb00c6152435680912039016e01f80311e4a38bc09481231ede3e24027807b1b9d00fe02d80311e4a00bc81480211f4600fc0348f8900ba022c3fa877b09a20232045c06900b600c479280211f4619a401790290116411442a80b10966407410588f505622684800836f0275022e0188f2500423e8c01790290c564f7a034c05f00b600c4792802f205200847d1803f274240c425d8063011a1dd48b08d7d0115017e02d80311e4a00bc81480211f4638bc81d84cd00d2017c80e88f520020ac407e807b1b9e013c0a280be81fb40ec018806900be407479282b10042016c0a180bf84162682034d03b025e3c9202fc0311e4a49f47e6805f005e40a4266805b00423e8c01f808d0eea45846be809080b700c479280211f4607bc0f1901d24fa3f32018c02f205200847d1803f0cd238bc6e0900100623dbc02d8f8900d23e247b7903b005e40a416794fd0f021fbc2648d9880d313bc42a904500d240c46de812680d300bc81484b71b55016e334885f208e1b0481d84ef10aa1aec8224031805e40a47178dc1200218cc03a91b50cd24efc22e838300423e8c02280690062217c17b813304a64d5498980a5206212cc0db8fcd00da016a034c4ef29c500c67c48075207600c403492bb206101a67e68065005e40a47178dc1200218cc33493bf070600847d18497096a016e6aa87928063011401790291c5e37048008669277e01d40108fa324fa4074a039031096a0a949bc40218cd209440178e2f1c62) (ReplayFast.packedGroup 6 0x21441facd8512890fc623a847307df1f6410788d6870f0604838949b055e070c04b820286af11bc23a83f507e2083c1fb88cf1b0a1b8442888570f9a1f2c403854b02b2082c10183bd07c6067c1ab88d1119a0a441c9411f823e53140bf81730ac105be44f85970b2a26042ec85c708ea11cc1c3820f08a605bc06487d90f1a067c40e88610bd61d044b086f3086a45542c08971243e128c15785c2870f171c23a8473070e0fbc1fa844d0fb2214439b86db0816540c46a440ba99a02f44a84387870e166446b43878a6a17642e3847508e60e1c3f087e310ba1f64429874107e21cdc37986db0ab6063446b85350bca567c11f8dd902a10e1e6b985f3017a250c30c895e817b17946b985350bb2084c1c390fd21da156411386e907f6100c2478551048202f40a843878bca14d40bd818d047e37640a8802b09460e1a11fc5e50a6a1764109823f21fe25dc0a8840b259d17ce467861911a5047e0df94c3298a047c20283fb020a43b4ae482ae8b8714a444045a382a2567a2d0c373048116760df818117f916662f285048b1306dc0e082ae8aef49ac2b082530479141e11583fb0ac208f44bb81bb0a0e094a2b0c1050ac11596a6385210ac30404015454d830608a4ace92ad07fa0364935825300560fec991823c8a93118c111823c8a430414a60451189964cca283c5b10075132e08284ca8a0b10d422c82ce89d3001c4c444e3833e55aa1fcc3912495001e00383f8899b1cc426644dda6664fac6d644cd8a0a4ab2265c101025e22ea257c14b0056124c2ac4007895e001c26584cd024b14bcace8124899b1d3c4c688c1041a111c2e783c8899712bc44f85d3000e14bc92389710b222612260c0c9097715b46a244b580021702257c335110105be211847308ea083c3e488590e6e111c3c687a70fca18042fb8ac50c3205bc41d86e2893b49142be870d0701001e00385e1011912663ce9126800f001c46b429f89120a7c36d8e252c5a1a4c6e491cc89071b6c39c81658d263892064c20f08ea11cc2d187ad0465001e3a980070e9e0594460820f12c21264239847519c226044b084230906068c06489848907111468283d1079a120a24cc4450f4e1f8c11981ed2bcd032629580c88907382c4774165841e11d423985cf085e1f643c6879b0fc221443d3945902ca367c39b91cb02b21b6c24184990346079475c89672c4625a224cd521046611144b6448382b2079ca90894d111e256a208c5d50be1001e3a9800712c102362e9917c800f1114107874f011a001a0b7c4450c0217f443087a70fc6351411992a31d7102364c683c90b8614ac92340078e9e10444c284b30bd2003c00384830b96168440588110f1e1dec0b7808d113e26040c188c0811b12cc237800d000e11c47cb8f9509c23bf419a808c89071114107847508e61e3443087a7046615b4a44898c88231114211820f08ea11cc2e789850fb21e343cd87e110c21e9ca2c8eb9046605641de819f0ada0814a4488ae87f31d4c4b043c988ea11cc3e4947510ca1aec3a143878bca51521c2c4312411078e0f193a486ef088c1224351a1f221746a342b188e611d43c642ab885e239214fc5d7235244240ac885927c24c320d9c4231c864dd2031d60328a500ee157933d018500b63ea9382801700ec14f87270e5a0e1c33f86650cd2198c333802d06620c9c18d800b20fa3eac83d85470d821aec83a907900c614242ae406399a631ac23b8c3080170c6c1988063054a0ac40d98f3b00163bfa0d9c569055606cc7d2800b20a906ce6df940b009210dc055837b080a44f48968c5c80c7427483f8faf213e1b0435d831b05620a942a39095208a3cf40319056805b00ec393872d070e19fc33286690cc600b418d829b05320a447a58fb9217e430483185470d821aec85b904500c71ddc28483070aba31aa016c29f00de00ec393872d070e19fc33286690cc6199c302806305360a4418d92750ff245840168f471e923c0436086bb1afa3d0c7a285091e7d00b62b482ab005a42f483086c1216a1ddca718f8d1a923dda016d2750ff2458401680ab03c21d8c2a085470a8612547d8402d805a47c40d942ab80e201cc183858118d906ce024804b20b1018e14c83868017151c1a8800a80770e1c01d829900c60a7c01d87270e5a0e1c3348663036601bc14d82911e8e3d2449392750d821aec36583b10ff23d0c7a28347107a142437e8f3e8367018c01d829f0e5a0e1c33f86650cd2198c3338561076e16041c2837704ee3f8c2b486c103663f7a031c03b053e1cb41c3867f0cca19a43318667053242fc18d829b0d823d2c85b8561036615ac7f2403b853e1cb41c3867f0cca19a433186670076427483f86c106360ac484a8f3d036615842b58fda80770a7c393872d070e19fc33286690cc6199c302864b055600ec2b083b7070a0e3418d8fd90d8215a40d98fd48077018c1588f3b0ad20a9436086bb1e4e3ccc79b80530a120dbc1fc8f3f1dde18bc01d8f7b079237ba155d07d20f60c6c2b486c10d7641d483c81b31e5e4a4c3fc850922c2360479f41b38ac2011c2c081b3060e31b2031d07b213a426c1558f3900c607d43b185410a864f0484243f98a82150c24a8f3087af00ac0c9819901ae56d2155d07b1e720aac82943b180a655721d6c3c1074b0ce4a46429f8cd2199c80383a50cce)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xfac22b843328c61cec3a886570cb744d440f83168caf2b6c2e18b448ca303140ac86db2b25191e3d28d84857b0af4310463d8d265622316c6af1ca118060c0820489bb055c015403189ba1802003c007006100be003802e8c57001c4274171800e05c2311c0070ed1188600387da8c07001c301461f800e209a30dc0070ec91836222844316d9180666d8753026117f627886711cc114162e78d9e89bb0cd451b432584465452098c131062728dc19a8cda851b484414681da826333fc55f8313146e17f42948313064a10d451b85c708b21ceca23872907ce1e2c22c873b086a455c2ed8813018a036487681310a0a04bc90f85af021a15246b2962b0a16577a098c199029a4c5c07984dd026117f629485fd08662cdc89a881f0bed17f60488b010a5217dc2ca82ab103e30fc349879d10a6535447494592212305c06281590db60f9c4b143138ea20c4a2fdc0c52b110c4e18983248beb148c14f4313957e28dc18985f521de14a42e385fb168a329c48485f68bf717ac40f879d08f22c3ca6a8c4c8beb28dc2e380910a5217d2189c52907ce116439d83e708622cdc18985f7103e17e63ce88531a8223a49418ee88bef171c2f545f5988e11e46044325946e0cd419245a3878e39e2192c32519b5120e24187368b3b0a7c66a432599fe1d441928a370b3a168c56485c70a5202444868a868b4716741928a370b464bfc1f085c70bea333429482ca8beb171c2e1c5291219168e51b809118710c9651b859d0b8e0c94294843321de17ac56d9135103d167651b87510b39168619d8d408b3b16842d185f721de16722d1cb6d014e2e9a2d0c5c30bee17d42e393a9161e14a48e185eb0de6207440f90f90f3a54842d18d9f033e16822e1cadb174e173c2e144dd81122fc21ecc3d909b90d0e89282dd11320d0c16b45f7915232022fad3a9152917ce2e383168b8702bc5b645a39d02472c62b45a1804631322cec32501224ea4604432581222d82189c31318120c945e3431386260c645da4599a9420a1c03f93168aef118c6588241036a088a1d4c3a902a601fc0ed45518556152e35d95fe8a0f019407d84e98f3a13a20b2c6db02c913a6003842f0b9e516410f8149006e4e6a1c7c453041e43e442e838f0fad1376218833b1a8211d2266d53b0ab913060bd922c88eb1e9c4308d452a421bcc0cf802288e71234a6543f18bae0384249930c87ab19c41f842eb85d6168a003c00709d21724106847508e610bc3ec881d10a20f542f544b18a461b6c349937c891f067c69044718e22008a237c6ed2a050fde376888e87e345c4258807d10550f26386870302510e3621081af1a090b3e29a85e70afd0ac60df8d20836311642f285a11d05044e21d80e3045903ae0e080bc819317940a88244801b368c30c4007800e262400688c0817b0364075802a801f1224296962d0a310036089800d001e02f406485950ea2264a05ec00f0362226c87780bc836316540d88966801f003c3a8898c81931d44457400f8192003c457889b0bce119c167843b017b0cac44a400f8b2e163c15885e708ce0b3c21d80bd001e25a205ec5e7017a1c2429a835789ba15ea158c97d017a265a064cd730b8e11d423980c911c622bc4b6894d041e11143ec8da6819335cc06485c708ea11cc1c6820f0fb20ac43f087a706ae226c45390e91c5215b444b870b00410e36449858f11bd0d5e2c78969128e0f34af340c99a42067c2e3896111ae1114064416f8846171c4658d4a801b044c1e4816f001a43bc4968323120d00361e4816f001a06c6877832b124100361e4816f0b0e0034877800f924a0c8c47f400d879205bc2c385930b8e18042fe88bd0e12008437c88490f2e108c0f0846f08ea11c4239800d11aa4d344678d8510a21f6470a8e0f09c20d5a006c00f001a11d4239820f088a1f6406487e103620e34235416f82de0fc445e85c708ea11cc3a8896711a643bc9a6820f122a24fc3ec842d0dc2214439b43f182de25b44c985db2b3a455c2c9931901b225f40b9836d07d652b4015416f82de1d444cb858713250f268bd83650792245468b809110f10f26114841b0306171c23a84730792083c22280c90fb2067c3f095d904090f2611483fb0792530c26688e28793060c2e383c9066a345c244888b0b1a21fa1e4c46f08ea11cc707855d0fb237b2089c11307910fbe11492ad07fa0fec06e80d10aed0f264c2858d0b0e163c87783ef091e0f2428384c110d2024444a43c9930a163c2c3858d07de123c87783c907e2221c194892087e343bc2378e0f091221fc19489168793111c2e383c887df171c4c283f10b1e0fdc1f7889301ca0d94436833511a50fc623a8473041e50cc1f84507a2ae4c444b381831135130606c80eb0bb6094c260897502de4c641f5817306da0822260c3650452060c4af83fb284a48b2247c82f07f603941fa88a3113a132c296952d23990fd645d80e50bb60fd21fbc3ef255a224a1fad59d02e6141a1f8c45309810fbe46f858711b505be4b4858712cd044e0b785c708ea11cc0898229249a0fec20d86db29860fbc39b411382de26041f881bf2986531408f83fb087e118c2ce83f700fa044c05c822b0b4e4914379874110c2214c1fa440b877e06ca1fbc47508e211cc2c086f30e82218470a8ce087e34d341f843ef87de21421f8c5c707e2) (ReplayFast.packedGroup 6 0x1a0a027c2190b7616d4063857d0b8e067c37c95e5009e48e456641c3857e51bc05480492799022e3c98e6f07d6115c01382bf0ea253c40e182072b820a3c2da808a8ff700e417a8457004e0afc21985e9015a1f642369447077a1c8c39687fb0a6604b43fe806905fe54923fec0010a52171c8c58e1b1e3a40cc20c84db066e2f645399567169d1fee15f82150bca14ec3b8857a8fb3488c737866f25fe0f8439187a5a36e4c7217ac03905ea1f643d2419d833a1e9a3d2c5e90a6602b417a8039025a03b406d828b02291b5e2e386d706262f0a17ac7a51ae24e6401c83eb0ea217a417a87210fee008429985291f0640548049037071659aa17ac5e90a6600e43a890ef0f4a0fac6b89399022e14a481b8f83202a402481982f505422b8c35b82aa8f4b17a405687a48fef48a441447f58fda436c35f90de8fdb1aec36290dc8fb3357408a47b9842e466a3d2c5332bbd1dfe54880f914c5195e778829d1ddd0a3e22b8433244639bc32b913b22724a14147465788ae0afca789223003e195a3bacf33053a3d7236bcb5508f22d222dcc2e30c820b722a9c28303a6211a29dc5b90dae10621b1c6a517390d7672a86691f164ac2139d16b0e4219a4139858086af17ac40e90f923c611e45d1428189b6133c7a74265885e0a0201cc3d306ae099401c4281833a218202dc1150a763e0a01cc05b0072289202dc5e906ae1d543dc836300b60d74294828086bb22f48389315022a0d72140c5e906c6016c3aa88bd0e7a1ee4140436386ae154c3bf405b8a5217a41ab87750eaa171c2f187310f723b3c01c805b022a0d8c0cf853b2bca2e1c2ca8a5e8a7714ec5c2405b8bd20d5c3aa85e30e621ee402d477580722ab23aec4f1009613da01cc03907a51d6e19d871108ba0f743ad93a506f6549c8e7403980720d5c132cecf1d92093c13282bf0fd9128e0e981cb0ee500e61e983570e1200e483883e9117a04541ae81c30eb90d761f484370ee6098c076818512020b7201cc3570e12178c398843706ba14d42a986ed1a420204961881502fa00e21aec7090bc61cc41ab8ecf21de0cd43ba835d022a0d8c0cf96170f490d8e3c594b90b0215fc3dd84a309421dcc34d80ed091a3b121aec3570e12178c398805b886e0854a66933308ce49cc728805b2342103421b82dd05c60d741b189350e5d1dd619a8a2e8ddf1bbc3ba40818a6a15ec04092648eff0d5c3768535086e17a43af950325862054000817d0f721d542f18d210af6020401cc2d5005645fc10c80391dc1154e2f282150dda14d4a8192c30bae58ac40a80010aa61dfc3ec47ed8d3a43ca3f5c69b1cf91e3e220844318a50d5e877878f137e0d5c36890ef0f1e28444df957914691e3e3c7833506ae43bc3688b2a8f1f43bc19a878f19b255e4595478f866a322a368d5031bc254321abc357144a0d5c68690ef06ae1e3cb0b85eb103a43e487488250fce207c3ce87eb0da226fa3f5c19f137610848758eb902b20ef40f2820513491e3e8778357142226fcb0b89d32af228d429a94dd143609fc5b287e486af14a41ab85e90a6a14cc3aa85e30e1234842bd93af010240cc88a87678d7e40da1abd0ef06ae149c5988c952af233a229dc0f918bd0d5e2f490ef06ae14cc3aa87090bc61cf43c7828123821aa43ed87670b4e16dc29d853d03861a6c28e921b01da1dca140c5e90a66045414081b903861dcc07691d08ecf160488a95c10ecd1f6e2bf857b038644523c7c33515590a062f4853305021e3c2c047d989fe05443dfd59f0eef1c343bb47bd82da1f1a24ec1bf0bca12721abc5e90bca0d5c19a85e90eaa22f455644d3903e20943f386d0898f131c51f43578a6a1d543848356898f270cabc8a168973131c26984b91165134e81684d31e35131e80f9023098e3c623ddc2171d591ee638487548f630fec16e450d8a1a1702140cfc70ac600842c0916b201201ac32e83910df621243e2828106324b6a3b9c77301b600aa3d6c731057e364a3d2c8ed2bdd1e5e1a2861124f51e4ea40878fa30a34a215ec2f3016e0af23c6c9b50b2a28fa3c5c5a727151e264d687878b2a28d234dc69d0d3604a23b9c77300551e1622386188a3314cc28c88750a390d8604283608c9319241e447818cfe1a04094437788c60dda3bfd4db0d211dde29a825b07921dd6248962a8ee70b549834771a30a4fac89e476981ae1be23adc1c510e509fe20e827e8df3070c3ad46f581ae1be2301c6f50c051d9e03b82028ecb101ca1c82d48ec7214c6c28cd883670efc37081b28ebf14d42eb89308ebb082403b85808eb706e40154757894613ca3a5c1b902e608123a2c2d508311d06015836d29591c4e1e18d508333007c00981988e1f165461f46ff8a56122427946fd850644aa37cc0e90055130629c84c08dc70f749c643138ee2478a018c0310ea60c4a32bd13b068900c651b803106660cb45da4031946e00c41998bf680630c4c0188a370cae28dc1908333178d1b4621194431d711b3e23182bf08761a2401a85490446094c9ff90fe806b06d40b9803487330e6443146cd884e087a35ec609260912d62e985ed0a5612d235ac04b0415133615f843322a20b74320944909991ace3498ec48d6303140ac95928d5b123428d468988761d12343c5230a3919f61f592fe8ccb10d4a31465f9b7644c46c246578b8e)) (q (ReplayFast.packedGroup 6 0x245e22f8521047a245c0a04921a47e4d7409d413d8a4604f248ec3e3252d09de63a827717e5246e29a87b2922f071c07049158a5a3892486c2c7227d24266b094930a3d1f6ea8187da920f03ec63a43bba5520eea24ec49d29890cfe206833f1a11241615f8de490ff0afc43f48ff82fe089a2c4c3e30b12082247cc3b1041521fe435887e91eb1184ac548f3812e00aa3a6c33b1bed061623091b1274a448c3a6417582ea06140154827833e4f8a382c70b08ca0afc38283b5049e0ff41a0882691df0cac61d424d86620c7c5e4424b849609343eb48eb885e10b452348e381720462131c2630055237e352895291b70c7c18a8a7e91af29141e58a4891ab17442ad48d3ab06579a468c42f13f922cea328a4c895322cc25448cf855e08aa44ace290d4a2252466c32b066a268a465c6c1207d232686484d11eb923068c88381180122ce47b88ae914f229c54848af8cda461418348ab89f2199c27948a78d4a2b0a451c31f063629c2450c6a5152105260a48170913f0ef4af3489d842610ec3d647d38e163944770866f0676085423087310fa5226e21b85a091331e6c3ce87a310ba207c42d949d2aa217aa44bc2c5005516861ee85a0912b1eac43295a087af0cac1eb489386562d5a446c31f18e5023e160808f1ce1222e7148c1c910f280418d89e091030b140c6487f88c61b8a43cc46907a521d620683ff06f521ce40f879d11d121c62c787f090db163c51b48698b1e00c242ac07f2369213e1f092fe9093163c6804847886a511a41fcd9118a520f642e8dbb161520ee22c82bf0dc70424a7b8c968aa7364459044178b1e336a1b0c3ff29ed0ade1088417056d062e388845d042610e41ee82db06763b3c3718553250a04a40e5825129ce062c0158379058a0d8241cc4450b451876222841f0b450bde1c282f70c39103e541832b15550f5e1988b46831b117490440e3857e103a029c45d042610ec15f80e30422103c1a18225010a014c08387b907ad05ee0c6817b106b040c083802a90670cac1988bac86871174109843b057e038c1a191c8905b517489242b787ba0ada400c421105a200475c879b03da2eea418c3fb226920b68758421100207cc75c482781be16e2411c19f250d208621a80e3081e56ec7f9481b88a2565240bc433288d0bd625082f4902729642cb8b668daf165c36b480994d6165c5ca48078b2e33ba1aec42f08522b4a139c35d04e50e36225838c801f175c007402d83fa00b2400c5c91bcd1c7e2ee871e8ffb0cd40e844a389464e623f6c6c70fd90dc62948d0c86c30dc41b0460187ca18021c2c45507091fee2448a788fe300e4018456f80e215ba16dc45d05b51f662178d2c8f2f10bc5e547918842350a3c4c4451a091d1625b8dee8e2f10bc9d643c588820f121a6c2ad069900f601e8790856f10dc15b4677899e1fc2266c3c7099919362ca8b968bb3067c45b457f862230da266c4212a7d08fe2ec85e5047e03744bb42cf8b2a336212dca050d4a28ea0e8c32d1849013e391857e807300e412d867d0072096c013804e81db074438b82ce809f013c01c853504b6115c15f843325fe43bc39484cd2586540c076819300021ee2027c04f0f11186e326888284b7013c01c825b1aba19dc08a861b09eb35c49cc44a39caa4b8c1d1858085ab40cc14e900884b7013c01c87510e8a14d43cb825b1caa4e6438894cd06ba4ac42bd811509461694244847709e9096e02780390ea21d143cb811704b6128433f82d48f2f045c2f480ad1a1a14cc81b8f1d06d6131426d84d1205640cc49b90208e8b00e43a8804f08665824a2393990e8a4b9408a806927951d16027861a8e1b41dc8df93f08e0709946dd46d58daa1d1233bc7510071186e08b82ed14090b56386867681ef0b5416e40f581ee03d430d434f869e3ed236bd1cb19751936ad891e48c931cc46ef46458c6a554a2ddc5a524dd14ee83b8e5509ed1436762962a88ef012c023855886af01cc03b945480bf072c02f42f58b4e1694b2a425baa061a4412d428ba75e15ea0f4c1e91df9013e01c87510866013c15f802708ae0a2c3ec95b305de549490d913900fa01e413885810c9a0b7a177c2bf086651848a8428b8072013c324810b25fe179410a8457004e0afc3a8843307c21c8c29d857b04820a2c01f80ed08ee45442dc913b05dd013e0278115009e00e46ae9485269e013c01c8459086611b4a4295910ea2045c22c85e5042a10cc1f083e70e5a0a2c8d08765018204b4322853b0a1a0b8a0eec2650e8506660ee8efd03e63c5a027c0390ea2013c6ae833305e9013e01c8751022e1a4436b804f0866511ca9a93990c9250442dd95b100ee160438d872307921ddc703848b0b8e06646a685291f1e0d5c54946d780721d4408b8691009e10cca2393991d060bd4776888300d24fc4aaf8ecf0f01192674180388b7700e43a88e8305ea045c02785bb0b021c6c390870d0e0614a474e84eb0d221a6c32445bb89ce13942948e9c85eb14a436b428f8a46573a027c7fb0f26013a045c5bb0a75013e01c90ef00020bd43fd843308ae070c04583eb1aba009c15f8751009e47e4147807b0f2e451c20c428f88ee509c83b404f807243bc00082f50ff610cc22b81c3011603cc1f58d5d004e0afc29485c70bd6207c8fc8771009e106436a93d3068a031e39786090c22) (q (ReplayFast.packedGroup 6 0x180a3e9c8910146056441182088d47114c21785c70d32445c44c8dc710a2516406290f902b2231a301cc0d14e6445c63788591252224207ac9b904ca260ca4e8d450caa114c217821b0b8e242c4f6852911321a8c2f595cf11ca23a4a2c8acd0d2e00dc0af87d301ea180a4dcc37f140926369a68b0a92db0fa45ab809114e6356c4e48b6710b24d34448876f11622b42476c5870b2631b245bc751030921e6294898c8fa72ffc6ff89fe8fa315443b9c6c10d8e254a0c2c3d3011e2da462f87d314f604c4047896d16d2317c3e8818510f211142e383e91bd643a411a8e29033e03cc63c932703121bb440a8773040d21e6098808f12da2da462f87d10b8e37ac874819f1a420cc45e247d18fa61f4453d47d38b8e22dc0cf88ec8fa3061468d87d10b0e21e23e8c1850e12164c7678d1b088a171c6f590e9046a067c07987d10e2e0f143e98bc08fa32c2429680e7132906163f88587137224cc0c287d10b8e2a566f58e2893730cd45034995a9721e2c2c0851d09421a6a4c9c6c1293921e643c8b0e92db317c1958c0482932c449fb8b048017002c397406580ca052410e4773812e1dca493c1750415231e1f28431046608d40cf80f30402249c04b809d081a4c1c12a47d3814614b4073813e8263312c04788c715221d445b48aad0b1e165409887d318f2264c58747d38b2a165c1f38aad08621f4c4ca8a950bf21e9c23a91cb12d926562ca859707ce10c4571896d067611d44298d4113291f4e5888c7d0da231ba098c5950b2e163c55684310bd21fc4098898315c625b423a85a10fa626e2571c5950b2e472c3d38c710dda175c3cb950316112b3640f881d07ce10c422a833b0b424be45884aad8bd252442c7859502621fc40c78a070122301a549c09117fd231e548808f118e2da42c785970b2a2a4c4008b0f152b2c242378b0c9527318c62e846f18c1231e4f488c712e529ee1988bbc93d343bc187498d835e261a316c5230c59260e5058091181925e61958a7a899b207440f885d10a6364488b8bfe811f13340478c4b13d2317a45ec7a310b6356a3e9c09115e51d963cb881e811f023c18d8bce8dab0854344843b006a441ca1c94e90eca1b5411284191ca24af49fc44178592082218cc75119150b269fe93168453182c9ae907683b7116439d408f8632023c4c683190ea2076c2668319011e289421b82c9045214a459585c90bd6207c1f487ce859322f4522803083b70c643a884cd14e107460e88a24811f0c64266808f0ea22aac164875124e6119c2f39439082e1f4c0ed8979059d105e3a88983059d0b263a88aab0ea2105c3a880ff1306257c1648aac951f149466849838bce1cc410a80ff0e12260a24cc5c70a520aac2f58693103e126476246b391d23ba406286b294f337fc542408f811e1d4418c4a75a0ee182c73495b094e71494b1d408f8632179c2338731099a085499992731cea0304539808f14e129ce10a914b14dd29c65128091184929be1678aaa86330c64a4383d2949f2fbc1938c3694930c5460f4a458b0e33624fec587146921a62e480ae863313344fe831913d202c4595431993fa13344348a2506322f82434c45907ce21a439d8a4c9403161c5274869886228040d888689403280405389be945f11bc5984a01967643bc61e8091147506c62ed9319036208aa2dec5bd1d4127f626689fd13d22aaa4fec4cd13fa27a416785c91b7611e4292842f10c2148c3168cd093fb337c4f4c45913c710c469849999a1611e24cbc58f0b0e2b1a4c8c58f0b1a0a7c55d44cd899a0c7c62542eb8926124417543f1820a0404935814b07e21582357c5e70e62085429a914b09fa1c2407f86af0cda15ea43cc717078a2f1a266c977099a21e44c6c4670bce2632266c977063e13344c849959ab62bca4c8c0b11615133618f8977099a26444c9c9930a5a265c4ca8a94932f163c2cb8c6c932326442c7859518f1264e4c98a95053e26562c68a8e9327163c2cb829f18d9264654985871529133618f94cd099a43ac0ac8a9112e225ca266c79d0fc62a442668c52931b4ccc9399439020205d4129809d2bd5262e1958afc93130cac61c49858a5a0a7a356c32b15050bd61958c36859303fc384852d191e1ab441581cf01c2146c246815109fe4c1c164851d05ea1aba356c52d020a158407086ac9307452c2378081222a4aaa4c0c1c7264d25fe59b85871669154e2a98b3692fb0b0498347eb8fd604a24bcc6ed114b14e40be92c28e034c7c3a181f328d518b642984828c2f49cc0da9333117a179c39882150bb6153445280c10b8214fc30886170e0218b24bbc335063e0cc44ed4975853e28ca4b9c59518e106161ee818492e31bb4a7a41858e1606124b6cc5508de31424b5d23d009a011c09d49698bc63b2438486a9010201823edc5e31d921c2412487da92cf48d497c4963882a0c12257c5d7095d258617e892501c1195e32b829b056a3dca26ec09d03fe1372484d23f1211257e94686052285256e0db956e92a312248e684fd0a36542c007494d927a1d52265c5db1aed08fe265823e91930ff40ab4281929a0a04464494d8992135426b8f50928f3c840f88f9c901b01e440681a6928b3d742618f589287027c04c802a927f0934632831b17c9064e0098192925b01fc1044927a7ba0802492c34102ee519a309d4e50c25) (ReplayFast.packedGroup 6 0x16bc2d882c70dde1a7cac4417d839a0d1c0b885e9047205f44c0828c82fb073411c85d70dda0d1c0b882e707fe073c111853902fa1dda173c34702e207342f482392bfa0a36173875484871bb423182150bca11bc452800104461a448a542398dda20520f4c34702e20f9c87a41cf88c653dc11e40c98212118ca6881cf039203240708386839b0d1c0b885e903d20cec1ee81cd0472090c3aa85e726663b8417f88f484870f7419d8463042a10c49428251111e549c1bc91cf010a0bdc11e41e9868e05c444a87310bce24f4999927304860a340f4872d0e06186c27a41e9868e05c444a85a1068e05c4398893d24e6179c121828d2666118c38184f514ea3adca0186a70dce07a405246e7a7e21c349bf87811d9e1f52146c463042a00e414645a18dd61b9c38d878c89eb168427a48958bd254741a381710bd23aa43aa41e9ab624eaa0f2c1e503d1208e2c68ab68b4316841968bb29013225ca7847eb855240ca3e9c42b0b920872324c1430a1e04ea175c535042a175c32484fd05d51e361278e508e070bfc9958e908d2313fc06445a18b2a279a27ac9a1065a29b21fbc2bf086e54421c3c2c5260d080630486050e3105c604780fd01ba13d4348875107ce0fdc100845506760e1c2e387030a821f4c22781710bd6148c218878d08ea1684526478d93222952381c7030862265c23a85a114011c0e5358a430e0629921c3c84704031e3410087d3070e16344c28abb27ee2a7a3e9c5c714d6290c23c85230a4a0a7c530478d9ae608062c3820087ef1d441f388090f1a115419d87d30f36161c3f583f71a9e05642e394591b0626723c6c8090f1a43e42e3881d1a1617aa404c99f014e29aa0b8c81d103e43e497c879d046608d44568a55035a06a40b847eb935e4ea456347d3a1f24be48f189b48eff1dfc4d64201840229923c6ce2923c6269a3bbd5e106f91d7e345869e8d23163c06e45f99ab62d7a27ac0dd01fa163c451447186562a121c3ca55112a292a100caa327ee2b1a06ec0fd1046002c06e843103ba1d4459b83e71a0236ec2fc886081bb03f400580dc83bb524401840dd862a30e2014c1430282025c070400b9046002c0ee80fd00521d443af80dc822b2c0c5398b3281bb045c1f280dd0b8e113c08a80e713fe4d9c27a8693175e08d4ae787a70a4a214c7748b30822b0f9406e85c7089e045410086a5293e4c24430819f0f3a22c45fe420199fa164c3e98cee822b2cec4638afc81bb41c40c0949b01a2037415786f9012e0802014c0fd10460774005934d0ea21d7c2e38029022a360c46f8a3a822b360c51a40299b0626fa005c82303ba045407e94910ea2045c2e3802901ce1a441c385350bae11c42cb83e71d9e1bb43bb800b0fd50e1e3c6843107ce0e1a3c6c5950f1a29321c3cb3519fa17e4430949e8053171c01485350bae0e1c238ca4d062623444304387889e165c1c38233239611bc0cf8471196900a60148a4d157a1e3613283128053171c227859500522cd467e8233085e079c3c3c89904390e1e2cb87a70b8e00a429a85d711a228ba014c7ab10ca1e9c3ce949f00510c4e6dd8ac2805333f459d80291879045641180fd011e1d442f48115022e1e1c1c3846f06e214cc81b83131f0603e4b0b43138626096a3c3c18f070f171c6c1878d0f0e26620eec82301fa023c404838703b91a7604e88f2870f0e1c3af8751022e0d8c4ca83e5203210c49a380e726ce1a4434e83c909ea0084806829907162d2a4cac363173a11443a1886110a62b5c1328ee90d322d7a0eed34d0ebe00e43a88363172e2d744ca89d7136e11440ee49ff912214b405180f50286260e1b982089013208c07e808f13fe1d44a4885c707ce20246dd847910c2214c6ad898308de09724c1c431130617e4521859515b1202653588090b2a11bc5d149ff807227fc2378b5d06e258ea4ffc3212bdd26e653585951745265629494bf15ad0676217819c931b164c516498394ae16545af496d8282512c0a24823904603f4494c31f19b516762f48aaf1112165c2ce482381fa0c7c411490b865627da45bc17506f9208e04780fd170a22dc41183d291bf0994a4f4823889e3b3c38488df20e20e1c1f4875f19b22cac2c98cd10a5a028c98a80e1104e445c8848c250a8e208c4ca482790a2216487c876f0466209ca2c48df94de10262f187091a4211bc29a8971010215ec8bf919f0811231e34c842d11bd22de01c8a708c07039c17044cd86362f8212ec5251719061618f831516b1052629489d2826314a451a40fd81a6312a07ac0a301f9034e098808f030a22dc07a843107d2171c2668b6908a6052468d8b0b0bf21e9c40f95212a3e17ac0cf80f30a46081410481410fa6025c069825c82932da426680f508621fc40a485870c06168423a4603a7ee31543768eb10b1a31420a4c7f127ee10c42c3860302922c34351c33b0c85180e1b288dd18a913362e380f508620fa45b8934d1622133440b80e718b617e422587a7103e08d42f580f30a460502266c5c70fe2282c29485eb103a2b3487c8e2918b503d61f4896d131a03d426686031b4a1a8c60344cd81ea26342e38983118e27b46038529031217ac1fb875f099a00c2463d63b0a4602445398a07053e280a07ac3e9131a03d4301842f0b8e231c44c945902b222442c98c02918f0fa44c680f50d46)))) (q (q (ReplayFast.packedGroup 6 0x42c06983e90ea21d3418a837885ef171c1a3810b05ee0f6618a80d285ef0d1c08580d3016203742b182f70ea20c7c1ec42f7885a0bdc1e943d99b4a087a17bc33b068e02c408580dd0ac610c4321858705ee0f6457f442d86f20d1c08580dd01621d446d285870ac6087c54a8c2086f30d1c08580dd016236942b1837905ed0cfe2928b3080cb43e4107823504960192173c4750bee00c440e90f91c520cfc0188e2905ce10b223ace0306e1042e0588da5021511ce1958335138d0fde9a680b0821702c49a6810a87bb20741c3d0f91c5232b2116c0bd04590de62c393f718410bde6218587188d087e61385871851042e1fb821f02162d7210fc3f70162087ca4c82f6843f0e1c1fb83dd0b8e02c4217821f06f211cc3e88c4288e711142e382650e2e164c23a95e7103e0ef42f586c70d823ba43a18827014630d21bcc9f906f227ea10fc42f070e0fdc1ee85c705d202c4a4c8c2d1226309c44c82db033a087c0b5815f060910b64458c28870f0fdc57e83f707ba171c0588473070e30dc05883e9088a06742c3859321d2067c23a881f0bd610b461986c70146209c7744475885e1e7442993a704390e1e4fc85870b260fa451b838713e911ce1fb80b129323092237c52d08e510e61e289c487ef02c41fb85e929321d521fbc75106560fda216c3e90e123b241c385810d5212b410443f781620fa466c85870b2633441c38cda87bb0f742e3809115fa0cd41fb875118490fde1a380b103c210bc29485eb103a207c87c879d10a651648848547123e310ca9080652a3d0f76085809116b90e1e76787091d92483c1274305aa4200bca8f42c7a2625832128c1af0f1108e695c927b0cd213da0f4c33b289a05d40c7c2191101063649e818c821b325c0dd81b510d60424231809d1011042e23180b1031a0fa48ce85a12666042c086817506fa21d40c7940b0e5e1c1c3a393bf0609063e0c6933301620fa4085810d124d06361e98463225a02c6058834702e203c4098889481e302c41a38171056e0d1c0b880b1004e1fc40bc80f10b8e06340c78a9d10f226a20c7c5c7066a2a544d3418d94be062e19a899e82f302c41a38171112a21c4098c73108ca484421b80e7026249b43d64131886e0afc073828d07ee0b8c2dc823900550456533858d14c102c608a81310162063a098c2c7026217a408a8d732696062c128817923fa10e4109834702e206342c781e884a317a41c38888831b117419d83dd250a09440c682c500560a0c770875483170d1c0b88115058e04c46b9818b016210b41738c1d066a27c2216c5c70342472c4c38deb0a5257ca098c131022a52440c7440f88a6112c553418f8b8e342c2f5881f10a6356c5414131822a102408a9491058e0d1c0b8818f0316171c0988c1f05cf024450d41318342261c2ca8130858f03c453180f1022a0b9c6b982c701e20d1c0b8818b16ba356c42d87e7170a21dc5be42e781e2298c08a82e70813163c0ee42e7a92203c40c78b5d012257b208ac2e7022a103a1bcc55104ca264a173c11505ce13d42e3840906f22be45808deb2c15102640084090b1e30a2204d63b0a46163c2ce42e7822a11bc2e382e708120de457c8b03084611142d18deb21d2176457b440981e220042ca842d185a1024613442d8b2a356c42c876f28b205644b88cd885cf11bc08a82e706f20bde17b8af886f30cac59542e7868e05c440082db0b2a05644b882e7184e117419d83dd1dea356a08ac751022a2a0c0788a6315860d1c0b8845711d6356c428885308ea53fc550411589ea045421683790abe163c623455f8dda163c58082db02b2380c2cb8c32885b0454424811509ea157c30e834702e2115c0488d5b14e610b42c78a3710a253fc5928985196d157e1a3817108ae18742c78d5b085a2144a7f81e98b2a331208ac4f5022a07a42ca8c430dda540c51841e9868e05c41f3843103d20cec2af84751256214c36d86ed0b2a171c57f842f0e6d07a60f486ed2a0625c40ac82db0b2e2bea16dc5c7085e1e1a0f4c5c703d2165457f41e98b2a30840d091cb130e4c243d386b92c5d045676784f5068e05c422b84310c36045419d82db0e22157c0948735250a07a40488699023a27aa08ac6370dda540c4b8811502b21f4c3cd90f90dad18de6ad885121f2472c2ca8cc88c37186c30ec95908e9186e30d86ed2a0625c40ac85c714e610b444c821d1661186e6ad885121f216548e58cbc8abf1c4419d83e708621bac31b91b30eb513d6078846f09ea163c5b044f5ac7629cc29185950b1e2e7c56d829f172111be07885c708de2b3c2ca8b5f0dda175ca81853511a22d6c40f85250bd511be078864d0dda540c20fc25d2c750e1e22285a3083e0de62c7870e867f0cac60f42f786622b82173c59519b22004591861d15fd0b1e2ca858f173d0a36162810309fe035406142858a5a250c0a18145020e0382121c52d239908e6083833e84234ae49df86730b0107a619d8457086211f401182850506072c32780e10011073687386aa83233c1c15a8fe0831b0cec0c6808506f103c61a3817101e2073423186ed042a08440c882bf039e229411141918bae124c0c891670abe1f54a12417d888e1c02078c0f1068e05c449e889481e307346b981cd0dda0d1c0b884630bd207a40be83dd114a20542a48223048639c487f81cf01e2) (ReplayFast.packedGroup 6 0x1cc401d85e924e6175c10a81bb036a0eac0df9285083216dc162814b04a6124c2ae871d2a16562428b8045244102ee08681810076042c2f4823b1ca210f42338731042a257c95e80bb04da20acac8919d068909b60de953c817710642de80bb2b1108ee0c08e51007609240b682a6837f175c2e084ff095d060601d8181021a00c42eb82150bca06fc29a857d24ca1efc39a84fd0ae1088619c83bf072d073e2f5858d0a4625d20c0c03b0a9a0f4c0c091070b6216bc1ef8221298d06060e785c9030200ec2eb810d0bd2286c18b881f10e6214c46880c51dd216dc31e4221837a00ec2eb810d0bd20c941048395245e01c4ac494df0d3e183c11d41cf87a60fac01d8181021a042c2f48325039e2c840de9107298e0e542d8922f2b121a4c59d85c7044108ee8dd92a484432bf42128739107a21420e7c08f162606f41ca414f8a6e053c8b94181830217241c1810d0076042c2f483d307d60c941cc81cf0db60c2c2cc87270c1647d48b79108839f06041cc808f021a0f4c22c803b07d617240e78241040a16bc0ac962b09120dc411041cf8732023c08683d308b244cc2f4803b07d60c940c085c90ac606ec12994630806073c2448e0302b207e4a65852304430fbcb0a41cf884e17242eb8215021617a4299837104da3fec1f781cf047602e428c834f2071073e87f85af258658ac0ac8491044203140e743ef8b9252f21ccc5e9007604341e983eb064a11641c18395037606d4111880886f33fac2b590d2830306041bc41cfab121d7c9834181807604341c185630bd20f4c1f58325072a06040e743958a9205dc102418188c606ec0da85ff044643fc2d78180839f17a401d810d07a60fac1928383041206d41298223058a073a192c0150026061c249827d04be14cc022930e830348b4054416d830e124c2ae410d821a49cc999810104a6027449e803b07de042c93981b508ce179ca1c919d26661cc410a875104be10f41cc9456823f21ac1f18430821b05b401d810d0302047c680845112461d0c4308959187105b601d811f03020434639411f823e14b40b6418187e20c9401d810b03022922192c03b07ea042c0868181011e10a419283f1089208342e383391b222184429881b22121ce436d8693122a16341b58bb107820e52224c5630b8e154c43088530e721cdc34986db122a356c2c68afa87e300ec1fa810b021a06040478429064a2c2c41f85c710c2214c88487390db61a4c48a86990b1a300a192c10b00760604661803b064a043404783f1187a112419c820d085234ea1f8c3f516750c9601d810d18ed06062eb9107298e14840de85b10202258449289090056052c04e958e82db530ca62840507e1047e29a849c821b16b464b828d0b5e06ec0da84ae8077043401d83f5006a185a01dc10d0076199417a8cd8806b567401a81b5064a094a01ac4630a9209040b980350b5e232201dc03b021a176c22694c5037e530c731959107f608ac05e95a700fa523a01dc10d023e00ec61b8cf9021a00ec0b68cfd1ab613d4428403b821a00ec047811f0b0e060432f8d00830300ec08f8c7282db00ec883852108be0f8c2d2892f07fa0d04467403b8b5a325c08485a50b6206ec0da82af007623fc015410d82da06042af8181021a0c8e19a83228acb024457f4323865627e20c0c18102da4ccc0858d5d08ce1c2407f843d248a0bec8ce808a83030434226416d830205b4191837f186d0c8e0b6810d1469060659a816d821a17140c0816d0646550c3ce881f0b0e17ac0188d5d08df14a451243238646042c6ae8c8a8647042c2c38c9c82db06042e2810d064611bcaa1816d0f3a1f1c40f83cb23ea17aa237c10b08de10b61948c12864730f41918bf4830306040868b2b1aba11320c0c18108d20434af889be83030434731844c821b04340c0842d08d2157a216c181021a336449e831f18e10606086893d011e55e42b2410d821a060421683df0863117c218442d821a10b466c857f18e10606216810d0aca06042dc8cd9011e33f42ce83bf19791676a618405037e53142e487c702b2528c2ce82028b73023c66c85b9187e0c4463c45b999fa32f42d1cd9121e209fa2b2c42d16690436216810b1cc6043464b810910d6067c2b285c91936050c09d8523018a17ac8ae86cc8acb2c645a08b23167a0ce41cb83c115d510b6216808f2af215922cec09d0ac1159621683788abf1d4466c44f590ba364465e447582163272237c10b142111362c38030830306045274431837a0824497809d068215920c0c181085a023c6ae865f0b0e34020c0c42d1aba11640c085e7266649cca1c810104a60274638846f11d906062168c71085a023c6ae8c7703020f7c0de8df111d906062c38c57124606046c2442d821a325c08481bb036a0f66070813a87334af4347437996160c5457e42f78b2e163455742e78732364210fc28d05090606226936e80530a34014810701c2522c015410b83020d1c08583d8830306041a3810b01ba023c0588da50b0e2d7a0c0c0b105ee443405882f7030222ec10f8379068e02c417b8181021603742b182e7068e0374069832b0b0e360c513421f86f20bdc1a380b107d2042c06e858d0b0e087c65f9601014630c210fc347021603742c380b105ee06042b180d3043e0b9e3768d4f05cd087e10f831d13f10de61a380b105ee)) (q (ReplayFast.packedGroup 6 0x55e45ba8437056e44d45be810116a10416017814f10fe17244c2825d020a207c2f541058bae039c3ce8853226a48e446882d911f61aca080c7e3078901661e98059170a0c7c5b44059805e08540b5933324e6119c8ce8347020204140da825301be02741a9805919b255e40a74353813a0514291802f02d60d1c10a814f0b9201641a98443062e17aa1aed57919f10d4e2e485eb103e0c5c3ce84412a8631521a2ca4519b50c5e213881f2aea2092173c6a518bd0ac62e4847a829f053c01782b11a360fac39d840710410ac6017814f05ce0d1c1f5843328c61d4415883170b8e10a459d86a512a61a4c0739366862f171c56f835d01ce36ec9b392f310c10ac61588b0a85cf2c5c017814f08660ac41f5846d080a002c321897e856300bc33e814f805e43bc595814f0562171c142802f088a039c1738523067e028c6f58d3e85cf00bc20e95d10bd603cc19888250fce3ae413f83bd00222b9a16bc52309050ac6142802f10fe2b5a0a7c14f162d061e21185c707e2152c472414f829e0c7c07e414f805e04c41e94059830e124c0b680590376053c16b4285863e2c2a136c6f705cd07a61ed81e884cb172c1d24053920a014a005c563001506c621a81b082f310cc9a3417781fa313a01dc2cd007505c60f0817881bb0d1c0b840db868e0372069c0db12f9033e1a380d280b7046c02d40cd8b921542001c0cf000603320b5c87f011d04f6291816b0bd500be09e8177005e00ec6178185891217240c285f50bd506162eb816b903e1e74429816a827b00bc09e81770b92175c01d858d00621d942f5852713ed04f60c283eb005e05dc01d89850b92042c18b813d103e0e542f5413d8bae1e7442988d1027a1f620bbc03b030a00bc1b28afc82d71acc468403b82ee00bc0b5803a843b14646ad403b82ee0dfc01d413d9ac21aca01dc03b1a1a58ea01dc285023600ec08581770b9210ac1938a73179a04f45f64177830a00bc1b2832715d103be09b93c8807700bc01d80ef02d717d4b1d40ef830a00bc1b2826c807703bc0c2802f06ca00ec539821d13a103be0c2802f0076042c1f581df083e028c13e8891041205dc07784bb27e2215492040ef906a03bc0a1404d86da440c015402f805e013461b402f805e01342e2810b13ee14a4158402f805e52440c2402f809a0d14017957915f9057e1ff9430805f042c57a85c5005e27bc2948dcc805f042c4878185023600bc3a88c1a805f09940ce842f0b8a0b6c6dd88992a3e54840af816b005e23a21a2c345009b0244026423186fe2cd2026c231009a28d2118c35304620134048818507d6161c51b874b2b3a455c06c874086a70244085804d142255e44df42858ea20612118c04d0122263210ec37f15a9077ea0f935d041505764c1820a809b0614a48804d03be14dc0c2811b07d61d442e38b3502ba22440ac88bd0fa505762128a7319e604f634c8d5b05b6231c0ae8dc6809b077c09e8537030a042c1f587510a2e08744488df102b2067c0dc819b009a55e405185c50462356c42890f9046e03cc09d423196520eb4578421d8b2655e459841df80762e5c01d8185027a14dc2c9844d01460fac448810b095e06e40cd8015050a13d209ec3530a6e10940c2803b021625fcabc85c7027a077c5398cf083bf1634674413d81460fac0ef8891041205640cf81b70336013410e879b0f3a43e440f82310bd603cc09e4353830a1d4401d85371ab621643b7885110ba1a640c283eb021615345cf8ba30b1a36ec6c8844d16d62dfc051889108ae484c10495c10032100c0db835301e915362a68593285a113406280f48a9b2b6c2c38ad88a6f06140858b1707d6356c53988590ede1f4c0ac8891192914661a788508a2f247469494810146461227ac32709770c545a444af87d6082224ec43508bf0fac909444d95aa55e45c741df87d6224405195c1041205340ef44498ada5102158c5eb0562207a218d55910a10fd62c389d4830b0fd40c28a7087eb0cd40c2890a87e3171c3b942b190a60ac21f7c5291afe30da158cc131b0a30da0c2c2b11a2e06140728cd90b2603d46684185856220bc1ff88bb02e656740728d170bb600ec0c284450b8e0fbc07988352b9e148c07a8145012e51f408c43efa60e0fba0c2c03b056222ec0b9959d01ca0614146883507df00ac04b813a86c70d8c5b443d799ca55e464943d58a460a7c547430b836e2492158c2b107aa0f5c1858c2487af2cac1eac2b1066a242a185c37f14490ac61588c2505620c2c1ea898514e633420aec03702ba214487c820f060b114c125830487ab0ac4595439988420e621d5c70b04750e663c4856d0c250ac6158830b13160cac1cc83170b92149426985ea8733261461743958a4a30ba1c1c5350fb50dde5b9858d16f10d1601d8b5c86170c2c1a28cd8869f43e442e84bb2a410d161858b2b02160c96abc8c8a862f042c6094251877e0942185c98b06160cacabc8c368617042c41942b180760f5a0c2c185112509b601d8ad684770f8c665845d12b600aa086c71b0492394205dcb15141e5324608403b83021d4401d810d0302179c233823b056202ea11dd2ad006a46820ddcec522e502ee0dd81810176042c21e810d24e6119c39882150756463a0ddc18101760f540dd41bf8bae156c2ae853909260dda0ddc10b087a04340c084670bce) (q (ReplayFast.packedGroup 6 0xd1c26988d71d71016e2e3841d001a016c09f81490bd6207c41288530fce1cdc39c827f0db61a4c19a802f0b0e17a44ea89cd02da038c1d5413f866a171c09f800d137d016e0dd833500b506ee19a85c7137e04fe26985eb06e217d44fe405b863e2722007c751001e048c3f8802f14fe02444d4400f8ea2048c3a88b85001e10a42e3875106b6289429485eb11ca207440f869321f238a455584290b8e214c39b86db0f3a175c00687510bd200bc0b680e30756016c58f40e381a602e4aa24061903e1a4c3ce805b91a21b342db85fa801f1d4400682eb170a171c2f48429144a14a402d88a90bd62394299881f0d2612cc3ce81ba801b0ca4167813f0b2a003428890ef05e90036167813f065203941a3800d00c2095c00780e3051e165c675400f8b8e039420e860d0c321f8c2cb88530e6e1b6c0078cea84af163c09f400d827e16542c78b97027e165416783290bb6039467c8709079a171c20e84451d721e2400687e5033e1a4c3ef94b90d0e17aa09fc32900761d4409f85e70b5a43bc46d8266827f0ca401d8343027e018455f413f8686171c19485db01ca00ec1678731016e0a346bb8257157e11142f187091d9211c43548d8510a2216487c87df046638ec2f5819f01e6148ca5c8581027e1eec4a184ac86870ca407282cf068e0d0c1a980e3051e0cac194803b0b1a2a02071c0e50876354c41680e286a70b3c877831f04cd0d0e2c383290bb600ec1678a651aee0d0a194c2cf066a43bc19483530bce0b3c1098731135a0f341d283c5006214d48a584ff02dd0f1619483530b1e26b2194c329059e43bc1e2847287e30cac4e343c5805e0b3c466841d079a24643c4848f00610ca61948039059e0eb619a83a586560e5601789a30b2a27e2194c031059e161c877834313aa0ca45af4343805e246423842cf86860e5416780618e12178c10987310a6a452c2bd84fd09fe0204030812f0cda576c46142cf8ea20d0c1678122872b1d4466d87510686163c09143878ea228921adc75114890d4e23385e7068e1cc401786cf0da90d168bd802e86871d448778a7085d71d4417582e2864b43bc01742eb8b8e161c5c38d8318c10b8e2c38a2685b303cc71d41bb960e31742e496150d9a12240ac80c503750b1e5908b370bc65612121c335136d05ee12184ff02f50ac60178a5681db03b4638417baa1a122426089430eae04ba089c11302f60d0a0b7c2150bc61cc48a582eb2c5a45cc0ac86db02dd0a9e528829f15710a3e296895084cf00bc5484257805e298a129d207054d03c607889a4847b0c841968333175508ee03981d683f711649fa41b5884a09641e7835a8357163c526419d8956505403e823c831b49e4255807d027505ae0db910a80b300ec02c808f031a2a62098c03b1579016609880590076053e3a88aaa8263016449e803b016f0c7c548405980b252441e94059816e0d1c01d8587029e04242d68c970b5e1694091806512d604c402c8a8302d62a8202cc5c700762b1c2c6805882d750bc6ad40598f6648b436d8a81058e0162098c03b026205ac296882282d701942d685b10b4a325c1468521288e071c12b83ff01c2124c2c291450a3d053e05b814f041a10a42e3803b15562b0c548831310c2214c6ad873915061a4c219881701ce0b8c55082b9258d053e01d8a4c816f00ec5268ac3016e1b0406641318212245a091c03b1555041601d8a90816f37cc56140b38076298a032c8171075016654f8d91157500ee017814f000e10cc1f5846d080a101c21f80e705ba0b8c01d80592ac60194291814101e608d46a087a680cb00bc00384330ea2117c1f5846d080e039c16e82e300b2558c06781791cba053c01d843f0b92573c08b8bae80b3053c01d802f000e10cc1f5846d080e039c171843f0b9219240a280f3051d00ee017800708660fac236840701ce0b8c349843f0ea2117ca31814f1dd2214442e83630e862e72005c2050412025c0a5400780ca00bc0058007029e0164073803b014614b409f80f3016604c41928cd88167337ca8f819d19b100ee017800b051a01940038059029e172401d811b151e17ac40f879d10a602cc0989239226a44249e083fd05b21b6c3598e37020a34f42e485eb103e214c884879d28b210bc40e820d12ca3234657834b0896261c0d587d72b9e02dc274410587c61c2c11d86d904ce07ea059c5c90bd6207c05992d707ad02ce15f85c90bd60ac4418881e80170194003814f19b20d14abc800b0649019601780e7020a01642eb8007029e17240918cdf01662074032816b070d02ce003814f0b9202ca0b5c70b07c6175c40f879d10a6234488485af0d661b6c47a849110521cba091c5e925e902ce1ea85ea80cb207c3cb8cda800f01640a785c9005e0f4c073800700ca148c0918deb08ca0afc22290e9046a067c07981b52905001e0a78007063e05ac07e400780b200ec0a78007063e00de291829f29e5001e22284210b920834ae885eb103a207c87c879d21d257e48758037016653f43be896f000d06d609f80970e0a4f220b5d57918e101960a785c903c217ac40f879d21d6207487c90e910a6111421085c9062e44242a38064824711140a784210b920ef4ae594b527090416051852d0912003c121851b11561b9409141018d4a337a02cc02f00b221fc5c2802f00b221fc0a78105172e) (ReplayFast.packedGroup 6 0x10bc227820f29aa058c3cd928721f221740d085972a3e52744c28cb505e6016c66840038076037401d8a992af22af42eb842f0b8e046c003831310c211e4001889910a6148c6db821b0b8e00ec23c8525054d0626069800f0312163c01d80dd0b2a062c0c78b17193a0524091418f801e034c0c485950316171c214818f1b7611e419f862d10c1063e2e3858f292224a40a48187151e11e20c5cb352922061c66c418980762934a4888a281a7171c007803b01ba001c069842f01da16540c494d50f3a1e8c40f885b0b2e17ac67782d719f9034e00380d3167506260038ca082f700ec06e817b0312165464d4189a9aa0d443cd417b9b762a6455e94972a8505be2ca8b348247165c64a410ba922048a069c00f00760374069810b01da003c003810d100e0526072852d02f504360038d008217003c07680ff800e165467e40ed8076036e0038ac281a7001c0698ca10076001c48c8ac281a7524405bc00719bd02be1fa87f08127161c532405b87c202da007c05b001e024c3f880d3014e02445ab4093801e024c2c78a628127034c049805b0a52003c2f483450b8e02bc2f580fd15a2207c155879d10a61a4cb0a86cd0ca24422069c00f019d024e02d800f01261fc401780d3014e2dac2ca8a5881a7024c3f8802f001e001c4dc40cf800e2e72049c05b001e024c2e380af0b0e2daa049c0070b0e2e8a02dc00f00b6272c05880db0b0e27542c688e10912274202dc007001e27244eb8dbb10c2214c02d87f11ab6271a02dc007001e27244eb8dbb10c2214c2c389d50b8e10a423c85230a4a120c4e8400f801e033c45480cf089e0d1c06d810b086e05c4058805b0a82062404993f71b761a9443293090f56067c0d681a92a3e4c9c0798e1f01a6585c23c852501da03ec1f2820706da21f431540fb800e0f4a076c6a31379024e058805b0312036c003858d1c8a28ca02dc10b059a036c06780b100b636ec352886110ca4c243d5819f035a547c2c380fb110a061c2748a270c02270202dc0db000e161c51f400f80b6003c04987f101223012049c00f0a52024c2e385eb069e207205bc45512cd024e02d8061800e31da02dc8a9001d010e0038b3a801f2814508800f0fe20c544fb400f801a000e2e3858f0b0e10a4227820f1b761a94463847910c2218c432885d2612254c292856d0ad6159c429896f035a06a422486970d2a1b0c3e4873701f613ec3b686dd09d21dec3c186230fde1884001848110060bc413c876101260d2c1a48042801b28ec003c00f001a042c05880b7001a042c3a880b1000e1fc4076805b0b0e17ccb0b85eb0a460dc44df829f1469016e076800f001a02c4030873102161194908805b0ea2001c3f88335104a1f9c40e90f901fe38a421c89b681ff0cc44ef40ed87ee0032030c00f001a042c0588061016f0fa42d0825280c31cc4007800d0216119490880b100b61d4400385c7016e01845c240b788de17aa030c00707ba1fc202dc43707b6063c0f4833b26865134131400d80b6003441980b7001e016c0308465021220ac15f830300fe53c408483a306620042030c0b700760034030805b15322dd44008b16816f003402d808b86620cd44ee4061801a022c26580608117016c00690ef085a2842030c83300b7003418c403380762a62007c00d01fa0c7c0068751001e00ec06e8c8a801f1d44006808f0b8e2e1400680fd1b060e1a006c061001a016c045800f0b920f3469283f306aa53543d1885b1dd20b440b1879f0f960d6436e8631048e1e743f1827f1002163c08d873d06621aec36286950b2e2d44084882b033e07dc0198d6d23be1ebc3db88410c3e1de437d96350cc1022e006800f0b2a016c2e48d250886163c045878f01da31ca045c05b001a003c2e48d25088620045b4405b80b6003c00694d50f3a207c2c785c90ea2336c2f586d1151d016e00785950abd003603080b7051a022c02d800d01fe043459b800f079a14d40b740ff801e16540068b34816f0034007808b0b2a2cd4357810d166d022e045800d15ad022e006805b083a003c1e68595166a246441c8789033e0b1a030c00f03c200341a3875100c20f3405b846724e64ccc0a485c90b1e058ca6a8d2500621fc43cf83f30b2a03fca66843d05f61f2c1ac832301161b6c0a74149801a1d4400781e1016e4ccc9398467042a01841a38731021a00c43f880ff299a072421e82fb011610649e98149029f175c3d941498b2a0cac57f410d8b1e003a05bc061001e02dc400858f0fe211ca05bc00f021a01840f0800d068e02dc0188ec90292175c29a8d2104921eca0a4c0b70fe20eb2086c0610ea2003c08688010b1e1fc44f9410d801e01840068751016e1fc418740b79232090a030c751001e163c3f881d0801f0524030893d001d01860868061016d0526086833500c226b2086c14f00c3003c030818b029217240178751000e10743f885e9066a27f4086816d11ca17ac349881f0f3a585435886cc83171d44003897682db17d41b841498ea2001c0068335137d01863a8805b0852171c07180070bd2175c1ea88e500c217aa071c007005e29143f8405b8ea20034595400f80b600ec53185c700b6003c071957909a604fe2f5852500762af44c28ab481c700ec0068a4c80b7003c02d87f1005e233202dc00f001a016c685818b0b8e17ac41287e7083a))))) (q (q (q (ReplayFast.packedGroup 6 0x16e01d8043001e55e4a6a805b01662ee43d1885b1dd21a4c0b1800319b20cbc03082db0bf1016e2c7835c8077010cabc85c9001e016c2eb8985007614d4468881f027d00ee01d800300be024c2c6852514e60aac0668a870d26018417b40938076017c0018ab900b204540c3821d1552555c540405f800e584202dc0432af204c40074043801e017c2cb85950b1e003405b8043166210a42e3800d000614b4244848310a2216c3f387850126540c02d8b2b0dd21b9422b832f082a55f456b405f80be003a02dc4a12c31003e007805b014e036c01887f10b92033c2eb8797103e05b42f540cfaaf2003453c94d50f3a207c06740dbaaf2163c2c68abd030a2ad2069c58d0b1e172400180d3030a0cd429480af1551034e2b185c9000617a419a8529111202be4a585ea814f016c0079579014e1fc401895790b9202bca6a879d0f46207c42d85eb1dd205b434c8394815f26bc4d186d114e626aa053c5c90ac6163c4d889af053e175c244813c80b7003c21480a700b61fc40578030816f003459a40af801a02bc2ca80b701a6165c0488afa81a7171ca8186db0a5245bc39b40b7801a1592057c00d0122291a02dc00d0355003e017800f07d6016a007c00f016e02bc19a84270b9203f42c6800301c6175c0c285290bd6207440f885d069e214c4688d9117061cdc2d784990a9e32ac0de86db037d02be07e858d005e000c069843328c6555c4e88185015d034e2e480d3088e37cc18b86c10bd5034e0698185144502de00780fd0b1a001c05b818519dd02de07e85870165003e01780030cfa029c19a800e814f00344df40598b1e0162049c00d166d023e87c830480c3039c8a8405f80760034526405ba5fe000a021c00d0085003e595800d801e05c400690ef1066016ca48800f02e20034645405b801a003c0b8805b0b1e1fc40488c1280b70034007817114210036006846901f500de19589fa801b03eca48800f006e171c2ca84290b1e165c0ee87f10362003402d85290bd6207c42987370db6540c0488b5a80b702445af400d81f65244007858f0fe200dc00685c70a5202441658c1e801b03eca48800f0b1e1fc40ee84290b8e00dc21a800d0006016c02f881d10a217ac39b87390a4605941b8405b8122016a02fc85d21f2176ca8f9521293a3514079819f0d421bcca8a86fd025e017c116405b8b2a30da01bc0fb2922003c2c781dd0fe2165451a89f72c76356c1b888572a1a540c3e581590db606d44f2400d816e003400390ef01b50036a48800c801f003c19290ef01222a0a007c003001e00ec01b805b14c60cbc55f4037806e003c2ed803b01625244001805900b6296c52f85a30126297419581130561016e01b81870216003a01bc0ed001f0c944d6400380c2003c001808f00b61724a6a879d103e16542f5803718e1016e06e80fb2922000c0d88031011e018402d8ddb21de003c0538a93108e03ea053c0fb2922029a030c00f00c22a4407ec02f00761fc2030c0fd000603ec22c8059011e17a403080a70a5244cc06e85c90bd6207c3ce88530d9a0314a2d958880c3003c03040fd81f6003c5488665000503760078b0a814f003c50240618b0e31c202dc061001f003c053805a819f08c41f7405b80b6003c001808f01ba03f40678dbb10c2219442987df0b8e17ac291833f0852120a07ec007022e016c0f0800f0006023c1a3819702de058c3528f9e81bb000c07d805b03625244436405b801e029c001808f0852171c007805b01ba03f46dd8a4d10c221943ce88530fbe1b34b0a87370e7217ac0628159096103f606e800f0006023c6dd886110a6361455e40dd80b6003c22880070076585c06e89bf02da096c8e240dd80b600ec06e8003011e0d1c07e81bd07be531cac894850336081207ec02f0fe2000c06e8599011e0fac2c38a1d23ba279a06ec05b01ba003c18f88691655037618f8aab00762892069c03b005e0b8c3f8405b8642034ca48805a81a7016c01d90ef11b5016e001805b0b0e28d41a289ac80b71fc400381811359003e003800f0b2a034c08d805b0b1e00c405980430da2201a02dc003001e016c0d8840881b7024461e405b80b6034e06d80d30006023c0078595000e07841a38cfd0bae0374021816323521b6c086891b03f503762c7800e81b7034c001808f001e171c05b84431a4a0a12069c0d3000e003c001858f001a08fc68040d381fe003a059c00719f9016e19a80b6801f036c001800f12aa00ba007c003011e003c05b8443066a00ec01787f10b8e0d1c00384c713860c5c0e7400f801e0d1406d400f8006001c1928ac70b0e2b240d88ab3062243bc5454003801e00ec001805b14b2034c568859516d62614409405b8006003c01d80dd16ea034c059805b08a2000c00383630e8621846ac8ad681a7000c007803b01ba2dd4059805b0006003c00380d329222e12069c41d079a0d8c98f40cfa9aa1dac3cd40b3801e000c059405b819e000e0078003020a163c069805b18e6165c3688c6881a725cc082405b80b6000c585405b801e000c069805b12e603f4a48812302f605240c4841d079a4c7c003859706d50626a488c5e82f7524407e800718c610741e68923263d048e07e891918bd016e0018105001d000e007803b01ba034c0c480030b1e05ec02d8c9d0da2048a02dc00f01a60624001817b1002) (ReplayFast.packedGroup 6 0x4f60018b528263000c5ef412f80062f92096c003165d04ae0018b1a8247000c59f411580062fea089c00315dd043600189b28217000c632410580062b0207fc003148103f60018c8281f7000c62440f1800633da058c5d11a5e052c05840ed8e2a4cea075c5dd0119038e20a830881b71ccc39a812881a70fec3ee40cb801e004600180db005200440658b1b194a2dec64395390719032e008802901b6032c001842316862b741288b26815f06bc87c87cd015d032e00180db00520044a9c8003023656b474a80c50006046cad682cd016a2e6a062c0031d2a03141df832b18450316001832b16c602d62e7842323da4e143c888190fc21f8c34a879d28b205a41a587d7016a032c3be831f0eb100460018029193e000c014801106622bba008c0030052036c1f180d30e16038c06e8461018a0f2ca218b5300221e9c16c40c587c6108c062805881c7000c06d802901ba2ce4166831f000645b408d8b6f18fe24ec07183cb1791038e00184230f1247b40d687e10fc613a487c89070469037600188ee81b7034c014893d01b3000c12640d380521d52063c003175236ec5b740c58f12138c46940b780062ce2059c00317e500a63a7832b01a602cc6808c39016e03141178c9d00520efc0638cf8816f02dc062c88d28562e6205bc52f084208bc2e885f10b62039c014851d1a72516a059c0b306622fd2059c0d31abe03649fb802918262ecc1e5839880530c7c2e9852f0be216c407380cd1a5e54ec34980db018a0afc01482dd01ea063400b801f07f651dc87b80b324f619a405b40c5888e03141e5881881b7039c697852f0ba617c42d880cd189600a407a801728ee02cc64240d986622d42062c31f178502ce1f1845d061643dc0598283002a0312069c33115d1031604e825e81670afc41a80b301be031401540cf80fa4ce2066c5d312ad032622e91c8818f17343de40bd923a1394a4040bba1de1ff2053c0031cc9022e0018cec808751849b340378d1210ec87682250ed21e2a01ac6f900561d042c08209094e12b2003d34d014e1d4c01a8007011500d66458007814e1d4c02180a70e9e17540038563006a00dc0c192ad01621c9c3948205041601cc05e84c10a7250542ac850b016f2fa443d40b1a58615742d7850b0be100de05390ef00861d3c01b80b1066a001c01a8a1b06720efcad489d28163029c3a7804321de00dc6568d910ec62182026c5e10aed010e0538043014e0f8ca2285d5000e158c109959d009a02c48fc9291041608240e0837322b251ec00080ba81630f8c3a780b3018e02dc1ff9416809b029c87780b107c6001c22e94450a56013416280d9260e46f4a0b80f307fa032419a83f1019a28d4323941c819b21844298d850662279a064ca25025a07e41da86f328822e12063c3e308ba02cc1818309227644e4a1386f10e5e0ebc102820902fe02a2062c45d01860c0c184868d131d02ee2f684b5108a1b4c063853e8163029c058874f006f00dc19a8cde816f567405e80a902e6082a059c45d05064aa4a26404dab3a023402685af02e605aa01bc037145502c61f1800708ba10ec09587a10d12035c00f81c1009a070c10440a7800e127405340afab7e55341c940a7801e024e19a8032800f001c04994ab1896024c3a980a70126001c18e94ab1915029e04994ab000e2842049c003000e00e413480328123000c13440398006327a003c007007243bc15d830e800f000c0038c74811f000c67d4061800630ea003c31f000600e402f875506ca001c030802f1b22218442995a480c3000c667865f198d001e1f581bd000d017e001875119b9016e0018cc080b3000c5cd4043830646f41f18042807300e419a8a05063e00e2021c30b01d6081201cc0390ea627a201cc00300722e2c5b783650ea22e8432f8ba88073000c01c8c6506ca1d4463d8c831b0a214442e8d9111ba316201cc00300720d9466e40398006010c07c90ef001e1d4401c8d8510a243e442e95bf11ba36ec6674043800610a45148a0906ca1d4451e8a410dc2172ca1a8dba8077000c63a403980060cb46204033800628e2017c0031a05003e0018cdc801b01fc7374007a20e169420b91548007001c0588003293203ea003c003000e00bc0068065065e003c23a800700b200ba006c00d0076010c217803300b500be0078b75001a00ec01780430006555c0218595085e172410680070236003c00182e905b622640ac816102b623a404780c5103a21442f58d5b0b2e148c60a954f182100ce06686c102f900be007800d16ea010c0078801191500360078033000f00bc0498061000e171c02f800f001a14a46ff85eb055629f440f86930f3a214ca2c88e92212056406286db27ca12242cb80ba805f024c030800701a61fc2003c0fb00be003c001802f007210cc00394630122555c0c283768123003c07d802f0866000c00394630b8e00344dd85c315a5001e07d8003005e10cc2e3800f001a001c50b865b163901860078a1080bf003c00185c701260184509805f012214a40578c148127003c00689bb06662b92030c00f0b2a161c07e87f101e20dfc53e405f94260cd4646405b801e322a021c00d001e2c5a01dc0071942003e02185c9001e000c01d858f0b2e53540b1879d2352207c36d805b0bae261467585350ab6155c02a80c90bd6097416d800719dd)) (q (ReplayFast.packedGroup 6 0xba016d27d074612cc01682de82f30ccc05940438166010c19980328087010ca4c822a80870c5c02183eb0866484c0bc8289016623e483b431787d644bc203843301ce0b72021c3eb225e101c219809d01ce010a178c5cf118e0bc2189c1e11efe3e047c281ff02123de2188c74f0613009c182c00f066202ca095c305030210840954305883a109c09642f387f60c2215cc44b041e1f5c15c956681db03b438487a4851f22bc2564173891203320b8c097051d058e181890d060d00363a9800c8227036c327400d908e213c17981630de605c4089813f022a10bc2e7800d0d321ce4289813c82e30f840b194210e4208a41d78c97284205cc1f081630e420c4417986f3060a05c2188c1df17a23fd2182d42102c605cc1f0872104520ebc5e88ff5283e3e3a0b8c171048d0bce385816284b31a640c4417382e621ac22b83bd25fe1cec0b186f328421c2c12c82f705e604f4193816c85ef045419380fa85e73514430944315fa0c9c08942598256066c0c482f702f905ce1de92ff08ae1cec0b186f328421c2c17a800d05e605c41e7812b031205f434c825882e305c4121817305ef144c88b42f3833604f41e78246843f36e414d8d1c802f087c073801705dd09ae3638ca282c70f840b1423784d648fc024814482c7117439d81630ea602da0b1c16324260ffca1880f308ba0ff41da819f0b0a4bfc17b82f3046e1e9c42991170ea60182179c75305e50bde3a9805884b310c4774416388ba1ceca10921307fa10cc1d983b505fe2484146875305ee25ac17a82fb02c60c9c0c44163879e3fd47c9825902c62bf217dc32704850bde17e895b0d3a04ea154c2a9054a0acc83542a9a1720aa482f42f5827e0594089953702b509de22e83ba83f707cc80941c7838e3f740f58f40838f07b40fa8f0a83870f1c1e681fa837f06040e4871303d1022610e8089038504262a2827680cb06040969579039100be017800d04c500ee0c283cb02c900be4a6800d801a08ac0328060801b003405b802f0212016a017c02f062a00ea017c32f127a06fcad5802e82130bd401d893d192e04240e3821e85eb445c428885d1b760bce3a8802e85e31a94a4f9309287e141c43042eb9fbe07ac7a142d985b22f0a173c68d0a390b8e7fd96052b463cca16fc2df09ae135425e8f5a85bf251426d84c5219d0b6e1e880b285b31a945fa40cd8a5e033216bcfcb03da4062167c5a726f50b2ea3b8d2e85930b2486c856d1fd10b262b4856b1fe10b1e1638fff0c5e3fda163c6330c62409a080c2e70202319a15dc01117c1099e2d4930a847f1e2c92342138ba64adca3f41cd8e5215720cec0df0c89047e109816b063e08c2084c755023e08ac1978c97047e1f541dc822b0eaa04240a1813b0a16047c1978c97047e11640ce81cd04ce0d8423642678e5a12e211fcc97021214840e383d90a4216b42d885a502121164a2383ff015650c41818045009644e489d86150a3d08ae01d831b0165037606e800e84270c54195810a823f357c08f8751127a098a0bfc17f0195047e6af8213023e518c1ff843308b21b8c112c22304620c9c0a4422386360c5409f42139abe1d520edc7272c0507366af808a83631b2487041a58bc214c20c3c69900c105de099815c82a74efc496927a81230244019410f84d2254a086c6051a0d03fe07f81f503e63bea07fcf0703e23e42074d1870399006600484d90826100400c869305be49da06bcd271a660a7468f400d83620032044c20b0e2605da006c2bb292200c40038105001a524401882130576035c02d400da92200c40038213011239c40068459057639d42f3802e811352440188007057603a4044810481d3084c15d805a81af376c2c5808f1ae600e2044d49100620694087931708b2003412085a522aa489403d82c9057602cc13380891e0900361098459086a03fc97f82bf021a03a406b81530a921bd4111800c821f524415d8032821b08ac08785a5287103fe0ed83e704265244018800705761d4407f8105021a0ccc08a410d821a0624193815a821b376c196816e81ff043411f81871bb603fa109c3e103b5043e112822b235a043a0a9c459086a084c16394bb0482054c00d84190b564c62163c459086a16942d987b926310ac600883ec855704bc195813e854f1fb43fa86c10d92438a14fd04f05363caa147c1fd09b90a1604b91ba84f313b40258494807b151c01e4277899e453c3f44003800645b2134c0032ae5099e001827684c7000c49f425f80062e9212ec0032a71096e00195ac84af000cacb425380064dda128c0031cd909360018e94848f000c534424380062a2211fc003144108c60018c0a845b000c5b7421d80062a5a10dc0030b350856001859e8417000c62c420780062c9a0fdc003190d07de0018cb883d3000c65941dd8006333a0e8c0031741073e0018cc68393000c67141c3800631ea0e0c003188906fe0018cfe837b000c67a41bb8006339a0d6c003172506ae0018adc8353000c5c0419b80062dea0c7c003171506360018ab08317000c66b4189800630620c3c003142906160018a9a8307000c6524181800632420bec003195105ee0018aa482e7000c56541718006294a0b7c003184505b60018b6282d7000c61541698006240a0b2c00314ed05860018bf682b7000c5ea414980062f2209fc003176d) (q (ReplayFast.packedGroup 6 0xb8202ac1b100aa1ad2100c7c5102107fe95a81b483a317748a541cd824e0e443f941c983a2408a0e1d27911ee050a0a3c4530386051c45987531556219ca4e88a1231a1e6c3f0885128b2552caf341c3a8ca29340e18a9908a6039c29781c9296608d20e4c7a721f21f3c3f0889e83871d4c55541478e7a103c5508429041e0b3445985cf0ea62aac13f8d39077e102c3f08ee9263e184c36e86df21f2092c1c786850caa0af411a40f99e2e07ac7e140a79ac64cbc1b79162809f39744968286809b05ac0b781c102da0e3457e403d880e5594069400787d6029c0fe81ff009a001c42681c303924a42003c04d007a001c05381fd07c60fa4027804b01f2125430486050e9e12b4a478719028d03e61f483e3007a001c05381fd03fe1c7c93c820101f1013e0ff81cd007a07fc3948d4d172d013605181fd014e013c01887231aaa13946b480a703fe1ca40fe80a3009e00c43918d5509c215741f180210e9e00f4050804d07d235342b68b7f16ee08845d1404d809a273c1998b4c809b01340e541479aaa03e601882b1171100f601e814701f249e40fe803104031c8c6aa41b1836240b4091902283a7066c078902083a3014c81940f987c607f4053948f257201dc0ff871f0ac6051c11783bd222a12b49a986050b0600f488f95d306260a3c17691e501f2276a0d8c14f0336407a0a3c0070146051c01881b103a22cec9fb83e3164107460e980a3028e06c419a81d083a7028c0a3803103a64fdc1f18cac83a706c40518147006207f40ff87231aaa13841f487290aba0f5a0e8c031077a073c51583e307d228646c58a0c839f0cc44f241b1814e177c0464171866a0ccc5f04147814e07f4027c5dd291e013c27282ce827341a40919066807b029c297947f0bba177c2d78097013a028c2e9800703fa07fc0f083e307d21cb439482b10ab600f4068c2cb018500f607380e1026608dc0a381570242101420693c9022e040481f81b1035200f41404007814e07f40ff91bd008a0344003803101d6546ca4740d183fe175487683fd237a04e406882cf02e1072e443833306422efa0e4c1ff03fa029c0e185e10482118ca42884c838717841208405109a027409b8561059e055a053c3eb014d06fe74e80f100a606fa053c0dd014e00cc172800f07d2004401b8754837f420c1489066814f0fac05341b5896608520d9c4b3090906b6259849e835712cc24d408b89a2022a0d4c67b0115066e267808a8327135c045417b8b22022a0b3c4c50115053e261808a825b12f40454123896e022a08dc4db011503c626a808a818b08040d640c38a5e084a008c469002102d631c8278811f357c017405f803e064a01bc74f006d014e264808a806f017c01b80928073023c0cd403785d6178c3a88709062e3b240298039006e019412492650a6a053a01bc517006d00e60178059088a0bac08d831700a600dc01c870901861d440958ec9016a11ac1988619077a059415581c50e0902d622287e3016e0cac07840378ea20bac029812b062e11940178037001e0554040c039049a11ac047808102f6287c103408186720202047c247143e06aa040c7e10572041201bc751001e020402983170706074401b81230366081a01bc081062e0e0c01b9579077e073a040c2eb007100de017824d00a6096c08d832b016a031401b81a880bb06040f481c91a5604b2029c317005e0bac3a8805300ba020448280dc8103020426581670072023c195816e811f1c4c04741678656090a0aac1c302a902060df818c80bb3b2435385e30e12345c9328081231225a2029c31705d61d4428b8053031a0604097805b02ce072476486a712d20b1408187090186178c93281cb00b9059e3708d8502ce55ec42b83370f9622740da816a80a70c5c3a88053020f0cc415540c383a6041c141827680bb0abc09d81411b7a4aac2bd80c30b4e250c02e822683a3172c2e78122806f00bc175819b077e0ce438481d104ca55040ac803703550c66198813c85d71d3c3a8818483430684175428ba4ca14d414543178ea2098a16fc5d305c2590428e414d829a0754388922a81f32d4407c8bc283ef236c4bc41e58ba6491a041c675010617748b840ff9172079407f41ada1761b0485840f783ee06b206fc0df01ed0a067dd86c91f7d06860fa81a082bb05740a2426d850213e404542018d921afc85941f78d921d9a0dec1bd206a1b2481e41bd8d8a1b1c81941ad919640ca0d0c1ed1e19062e04293c10a02452a0c2c7550622098a0adc8fb05c100ee02d803b031905560bd83bf030905461008eb481db13dc16f808b81161d4c0768cd081e30834a2180b481db0cc45f3405b80b60f441e7818080b704bc1e6815a805b068402d4017805a005c93e83a300fe457c11c82df01161774167803e802f03b4016927d074601fc0fe899b29da46dc078803f0bba1794a779251270654741f68017021a0a9a078c3a300fe00b44cd81fd02aa075407881fd074601fc0aa81d5005a266c8af927d0eba0544146935881e30cbc05640ed805a178c1d180ed094500b6918927d074609d40cf83bd005a0c5c27b818b01e235a40c5927d062e13dc01683a310f5062e93e831709ee00b41d1807f033e0ef4a7691830e9e1d4472881ad0316108c3c440f1837a07dc13680f0862f0e8c0fe8d6513360764a9a8289a856) (ReplayFast.packedGroup 6 0x341f0821d118e44bc121401b8036041405b8023009a009c3a8804308ae526490983ff026e00f4098832702dd00f617b802f1b22218443288530f56445c0b6806503120834adf4027804600f4011875508ca02dc01781790066004412e8026809b008c05b802f02f200cc1de83eb07d21d540088465004f06040f4812f0376017419c8027064e0132013c02f031e112c0bc8033057e02bc4288ee922121a4c36d80e70c0623ec286402382f200cc01183eb07d2032a011c0230086098a011c263004e003c3a8804f0c16016c83b401b801e05e401980370eaa04141f580430036008c9cc80270c1641dc05195e30352425c14c90b8804f04fc18a81488047006c01b875500860fac007949903be02cc11482a9021a054a00dc0370eaa0fac021800f005e1a640b6816f04ae006c22b9499242609641ff8339027e077c1e0860b04ea4ae40a986730396160200dc0370eaa010c11880430445003e00d800f0cd205e40198069004e115400683e123763e2c39d802300be19a47c5962900f60922011c7210045009e034800f0f32115c4a089e3001e19a493d802700fe25ec00d805f05ea0bec03dc72d01fd009e007866924f6004c3cc806902f200cc01380e705dd01a600d872104c6003c0178755006e48c406e80691aaa0ea40ec889d02d101a60dd833102c100f61888754803700f41f1800f02f200cc12d808100f604f4006810300d2028c448820902ea05fc00d406980d204f604093d5001d0206007803d07c602040bc80330cd20a143348f8b0411020601e83e302f200cc0408df100d3003c01e83e3050611740bc8033001a19a4341872112b601a2040c03d010205e4019800d014604ec2c481688103003c01e81b7050605e4019800d0cd21a0c034c19d01b900f60078669007a0fac0a94065805e05b40b781af038100f606e872d02f200cc3aa800f12f619a401e82bf120a1194188954724f653dc009955d006e09740178179006602cc008818f03d206ec0d788bf1e0d00f6007897b0cd224b48c0400f807a1d4401e8065001e36fc4f1845700d2010c02483e701020ee43fb813d04910206032800f1b7e00f41f381790066278c2028069086e1c9c1bd872108ae50840219353005e13bc04c917f0b02092412f811705ae1b047e3403d80ca003c0c28dbe801f01a4877800f02d201a440b800f8e5a0204034800f086601940bc8033225e039c01e4081801e278c1f381da801f01a4877806502f200cc3aa800f0146098c15f8465060604cc103400f8eaa02dc0178253085e098c23283110102003a09ec26905ad04de0b08327038101a6111816501ba0194a05872d027a01a482f80b30c6a348c34f83270d16529c1184069844605e401986930d8e01a47fd8327026e24e4118413d84460194a058179006604f434982d10d8e01a4118829120ea04dc49c413d844602cc1938291046241e422b86350279059610580dd0ea2059415280b282cb0194a05817900660594051822d2a1e0634059422d80ca502c34986bb00d20a64a13905282cb0194a0581650d264b440344165844602dc032940b005e059431a810d1a461a7c341868b09de529c7fd822d01fa1b044624165816e06340b281f31945082e06e81d382f25244019416980061d5209ec10d1a461af44b14115885e0f0c19c81d30a0902260178179027a05a40a482f10229019603280b280d305e401986990c0604fa032c17900660a8c034833106360c9c03280890eaa098c06e8037120a0992044c2a302f200cc034833106360c9ca4880658e4e1c8401780b700ca022423e8ea9041608b411887cf00861e9c8e5821c811354eca0c83b125fe010c40b855d0111019631d875504c603740c2873d006e000c1cd955d00ca09dc13e882884ef00bc12081d904a603e2132d5c31111018e1be8d7900c5096e0bc80330f2607146f842518cce2302126c02f00b1092e180814080a351c40258050805f05e4017420d81e6109c1068339072e1bdc6c8839d10c209d439f88530606445c11841f5810e07d407c40c1818202e48b44221832604b40298f4c83f704b4809405180a205120e9c2b90f35073615f87710605072e0cf94f7072603cc3d4402f805e00ca0e4c3310395063614c82a520a1060e1c5802082d7010424341678cba0732095c12b1e9e059c861412b8116048c7ac411f8ae250f2085c75319b617546bb8988820f1c8414540d983f63e5a049cfd31e1e0a547eb409181223d4c0cd8f608123022c08d90ca80b74d74a058151281100ee1108f1e807317bc0e981c88007003c06c8003006e024c00882b7020d000e0078093001e000c0828037030a04ac05b828900b60c648f687e30f3a236428281828007000c08280b7077a00dc01c8091005e0b6c085818f0376113c56287a710a61f3c88b816a807300ec001c003005e09440194003823e02dc01b818d031e000c01c418d8b9e03640c6810b030223f40dd411f816e024401b802f023e063408581bb031e56f43d38853222e226c0b5411f885e000c23587e31136047a016c02f005a0162124c7530209087e4a7821e83ef236c0fb8a8c84832b0c11bc74f020908d61fd92a682ab05540f483c30301056e0ad851a845f0de42b685691fcd089e7aa819b1ec508860cd8f18842b1cb4076421387122f6a107d6232bf62352103d13d116a)))) (q (q (ReplayFast.packedGroup 6 0x404a01fc0dd010200fc054406380c6431431790d680c7189c31290c6800b158c8038063218a3fa486b806b0712150c0da81ff101600148b081b280c7194c150802e80a7037404080a909ca160427780070ac607840318097214e3fa4029803f2111014e149806b0712014c9c7827b0cb20ba494490d4812f13942c0802d000e078401f8097214241cc02082970ca619dc38d90ac812f18a42c08563055a1c6c01781b50ca6202c840908f234658c2031c4e509de001c2b181e120d2416c7e88063209a00fe05e8210805b0374040802d01e60d5c9b2402d805a03fc097402d81ba020425f8ff9005a037404084bf000e404a016c0b501ba020425f902d016a037404084bf0096001c2b181e10c520ab404e9259074e081427581b5024a203c01f8837005a025a04ec2ad01ba020425f81f902c2049427593650f2601d47e28213200d025e8448fad209a47548d281b4805f00bc0da406386d2014e10081b4803b1c842c04015802a0074054402981120864890401181ea02e40a1400b8146041404080cb00520044005800d0201002e00880b7000e002c0bb80b100521a8402980630d4203145f0406382be484a029c0290d42001c0058177060e014c04e827126ba18148e4845d02a5014e05b80a3000e002c04b808101ba12ac05880290d42018c02980d101820dbc15340d18102032c014801117c2526416c40638a2a0a9a008c0b100521a84003800b02ee025c051808101ba12ac2d7809d002206c469a806301ce0354070825502ea57549ee890105fa0bcca4a40638146002c00380970102037425580b1036234d400880c7019602744998495220a018c0a840b18016028c04e809701a21454a3880d50e4e02c2068c0a3000e00340058177016e025c04080dd095603445f0810302420a94029c119025a014a08cd0a302464292081c081000e002c0bb802901a2003435080cb0b6a3704183810081a3020406e800b016e025c2d8800700221c9c07380d5014e22da014c00b016e020406e85b1005200343938007012e039c06a80a701a222dc00840d197c20c9c6124029800e002c0bb80b7012e028c04080dd0956032c2d8809d005200343a4913901a253b411a810322865024305813d01c21254afe82ba8207039c00540d18016039c04080cb227202dc0058097014616c404e914312c2125409e4029805203c40a790d08053435409690dc801700a405b81410016040c04080dd0b4a16bc00689310022133462f402981460274068400b8102025c06380b70282046434e80a301ba001c04e80c301a20034185800b02960524014872711ce2f8430582ff018b031448882a520d904e60068be081830a94159813880070304001410b8216000a01cc0390005029e053800282c33a2c001415583a2000a0a4c20f0005020e041800281d703ac001414785be000a09fd163000504f6997800281a30344001413b82e6000a09bc23f000504c620880028187030c001412f83ca000a092c2cf000504561338002821f069400140b18162000a066c0cd00050436a348002811b023400141078ff6000a082c125000503feb20800281fb491c00140fba602000a079d249000503be90e800281d348ec00140dfa2d2000a06ec5dd0005033e2e880028197177c00140c78bc2000a05bc52f000502ce2958002815f17c400140898ba6000a029c05321410206a3f800280f701ec8158123204101ee0968053203d01a600185ed095607ec80a40298006028c04e812528fe0344499802880cb019481580f120590196096814f2065018633c809102361adc113403d846e000c01e8289158600345318aab028e1ab202fc0cf02850176001866f0ba61854173812880b749c4001405980061774083404d809a0c1a027c0030ba6198c074404d8e4225ec396845d1b423af2021c0030a5e051427680c2807b000c453852f1586003401e8141114603cc047943f14b100f607381f680673a64001402fa32a4eea016c6532775009e7e1856b202500963a78002804701dc99c401b8d9208ba007c6ff000500363a9800382f200cc1829491016e00bc02c830502f200cc115800d08ae000c01280230036555c0be811503b9000e0bc80330046003c3a884cb0005003e3a8802f0036078401b81d904be0094011800f02f200cc0aa8263057e11941f68fe10d923f7c0778191016500961848263005e00941848027034e05e4019802301ce006c0f0802d24a225b409d852d077100b640b8022804f05e401994910046009c206840705860f9c94e875103c600b2013c1790066524401180e724da10dc16e8085070a009c016c309022e09a418483e7016e006c0078179006600b40448fef05663f8a012c309004610dc00d81e1001e00bc0bc8033002a007401282190582037c0428185070a524414381d5016e00f408b8269005a02247ec829d1fdd00f60bc8033030a00740128023086e005406f82190582009e22d8367225d008e1128179006603740068751049a082c0bc8033003600b405b818704ae08ccb1787a68037006c87780dd03a6006e00d802302d202dc0bc8033001a1d44021802701fa0c5407d4027808605e40198751001a00bc01380c724b605b2013c5cf02f200cc9a3841b00861d44006802704621a640874027918e0182011c01b016e00bc0bc8033048e09042e7816908aa) (ReplayFast.packedGroup 6 0x400980030166001430284a1094a512400c869306de047406f85b709fe09b40038049014a50244a19563011e0cf40ab8db50742076200cc0b30135001600080b3000a02240948641012100160448004802702cc044866709be18ec094800589fa439c1b7813e8007000405980030026039c002853b09c2030a009c115014d0016001800b000202cc073815b0d3619d483b81150025000e00680010166125c044801900ee1384ad8800501de48c401181c9060e000c0884019800202cc136809520ed004e05980a700ee138406695b08003011c00080190026574c01640018032004c8c28047000249e4a1e9415006201c4049856d0336046c7ab4001808e000401b866d0c1e007c00c8013001a00ba000c0ad00d20002017d185037e011c0e4803512ba00bc15f850f0f6100d634f8061006900de00c8013095a00b200fc025230a18141c09139008e007a00cd18526a6199c341863b1ad5004e49b8047002a461410f80130d261424281863f023a006402b826f27821a6c0aa8671007250540188065013900668c280150031004e00982a7006e00548c290770a16014c07f805704de4f0c09a88fb01a64b0ca7a85af11ee505401885bf048a05ec101877e80a700dc2858501002a11fc0299185043e022442182e10cae0b4c03584a9060e03748a585c1092a15cc43795b280d708f418d89ec806f46143028381003f0c1c00681c88027004c30393030cda00dc3554013a22a004c00f930301ba461400a821f092a01ac06b914a813b424c14d8774807303c415a8774802b01dc00a401985c62524364829e8013085c00480e10031005625f84e10096002c055401189e60052005c00d016e002c02380f5013a050c008803901da370c03e802b01ca0fa41f1872301420ac40dc8136814302dc005803904da02741f4953b008e050c076807d07c608e407a851502720b8c36380be8127024c2b68f6521320a54837409d93fe011a013c0f9013a0224075808d016616bc2d880a10912041ca6f80a300623f0c013856d26a617f401040a38166041c09d90150d82450c80c40a1813a023406380b301d602847c78fc3202a028c2c581a3172d028e0ac810b001a09ac57683311659028606380310b162e5c0d18fc2813b078402380ad01f1026e08a813c80ab0154019403980721cb44ff409786be065a038c0710236024a032c19300ca03c42b68f0e812316ec057408b821600c203dc663230d01c6784819b1e1d01ae27e84ff0252129c01540698a6a033c06e847706ae02a202ccf9903de4052029c05300d201648c2902500e2425c14d9185212e022471180470326436c280806b208a01eca0a80310ada3fb203dc65d1c46158c06e85c10ae63fb41c881270f821e54402929f06ea3ef42aa90e480e3409402980691c46586c8cf801328e2055428080f280d33b5c751863904c101660298f531ec218e4b0d919f0026016424a40539c4619e408d8f531a6e011c0788f5f00a63d9c2aa8f03011214040359185208a3cdc034856301ba062c2e080bf0ae60fe4788405381e23d7c69b8e2300a64114035c0890a02047a029c0f11ebe011c69b86791c46022428091851e6e01a42b180dd0316170405f857300a63c42034c031282a15b47884067808e02b2032c0f103263d92023c04700a249e401c80b700c900ee22e81628073016c01c8047011e01440358d790112212c005804b25d202dc086803d007601a4183800d0e421cb41db8d5518ae3204631806716d901a6023800b007a00e4028884b016a02dc03880e90e5a01a40f68fc7025a3f1201dc047001600f405b8089021a023c028806b1af2212c17487210e5a00ea035c039008e02d404085af0e4e4b0a031cc6306622f1a02ac5350329014606e8080808f02dc0a18039016e0514044804701da0144092872d0e4e0574961803d06e6071c09681a0807302dc03d80b704a206c401c804680a71b2c0b34047816e02bc06e81c280770b5c6aa8922806b024435d90cd01163d8a017d185039900b601d811b0116408a014c56920590056110812a800300540028497000200ba00ac00101ba020400a81f9000a125c0d887271a9a1c84010879312f607f40dc81e1006a01241638cbd0e8a01548084001800e003404480dd01fa140400087bb0a16012c882849528ee02d4040802d00520814023802b2b4e01d401b913900a6570487780bb0452278419589d880a74f04b018ef7061a051c187404781ba020400a402981ba1be42ba8028805b012c88280b50e5d00160168005025d00fe0068170805b00b40398077013600be00e81b0800b00b400381e1000a0284023802f007e3ecc7d8935303363eda01fc563007e0424808403fa02e4d4c809402f800e0014023820501421e4c024802d0ac6078401792b90af24d4c01f805300c6182c47887b52326151410d406380a6408c1a6805583064012029cf9b03363e5201fc03f1f4e066c7d4403f9fee04247fe402f80923fe40238f97005a02843c9802f12f6407c31990070526151447887b7234e05aa017c00701420152002c0dd010202a427284ef000a40b4016901f03c2158c003802d03f200fc0e280dd010202a43138109036a203c41b8d9d1f5a4efc32582b3005d00fe85090a702123eca002c02d01ba020405484ef09ca001c0f0820500a64f3c031803f000a)) (q (ReplayFast.packedGroup 5 0x1c00486c71e41003e00380b7000a05140a18373128e1b1c004c0b7000e05140a18f1d000a07ac0f88fc706e63e62003c047016e001c00184e70379001e05b8025008e06f400384ed009d001e36086c72085000e0028003008e02dc0928009033e058400384f103da15ac01381e71f3204d47fd87eb17e1001e001800900da067c0028007008e02dc0f6856b004e079c78e8f99035613b49da87f920423fec8b08633008206cc2a1872b20710026004800f016e3f1a007c003016e1c8c0108569001e005c5f8872d05a9003e05b81250e4600ca004c0b71f8e405405b8005000e07cc78e8f99008e027c00580b70012043c07d91ce8013011c04f8099001602dc91580dd0262053402a4007816e001c0438214800f002c01e8007016e3f1c04380b7028605141b98058800f07ac002c00b0079000e05b902a80030ccc0048007000202cc008848d01da000c3c0873509fa004c007872d0009003e04480dd003a1eec139807f051a00aa002c013000e000400480b3002203b431c80030cfe00146b18015007a023c007819901da1c84afa8d550e4e022c0cb95292c064e9411c4013800e000400480b3002203b431c80030cfe00146b18d6a800b039c0024003801a000a004c0470025001e00c8015005e001c0048089015e1d2407b4007802a019c00a801f005e001c0048015003e00bc00d8001011215bc05785bb0e420dbc090802d013246d439682a51a2900b6a9a80310476355200dc0dd002a00b200cc015005e022407740098036011c00a8019005e03dc00a802f00360264004828d128600d4245803d00020224127803b008a11741a08039006e19ac0949187022613f428e856f046a04848c192ed054a009a01bc03500360a344a1845d00720224000848b002a00bc04c80090076122400c91e50cde217c02e80db0242039401b83a317a1011601a801b051a250c00a802f013253b400c91e51ac600e4073824a8077037429e94db079200ca01cc0852a7648446b14037805e53b417c8341076a049404b839e803700d40258001002a006401780ad26b202949a7848b060e01cc127812f060e00c400d803b2691006e00d82c8806b000400a8019005e13c400a8066803300bc00f8018805f02dc05980ac803f13b40334019803e0064017830712f619a422e80e2805f15bc09f85b1005b0234033401f8c6a16ec28d856f003e01d4183868100b5007e022808101490066127804e802b002c009c00d02e2000a003c115027d000e1988a24800300040038003011a020c8f240078002000c00380830119001e9a98d6a800b0224094869b2c71000e00180010026005404a88828007) (q (ReplayFast.packedGroup 3 0x2e0288007016e003c3648f1d0e4a002a007c0b70046017a005c00900a248c4183813301850026023800900261c84010800b007a02648da84e70022003c028808f002a35e440681d903ae03641768341076611542b48062802b002c0238009002600f427380030022003c36082d6802702dc07b8011808e1d240464009800e001405b81431e3a002403e86c11e4624d4076400f816e0094396811701ed002604780b70286238c0a240018c220002003c007016e021c0a280050a2a09b2003c007001600f439681f4800f021c002804701d602dc0a1814500f2011c28a94ca800b003c002800703d600243638fc8800f) (ReplayFast.packedGroup 2 0x3f000600040e74003800200345124001816e000407b8047000600040048005000e04cc0214007860e0134064897a8007000400380b71e3a1b047914001804a011c028800f00060024174800500f644e489d9187205a1854325866b0002402c0108d8900de1f0c3ff80290359000e00586c90005)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34476 : (runProg 6 (evenMask 217) (s34476,get4 s34476 0) p34476).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H4_R1_H2_R1.H2 := by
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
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
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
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
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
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
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4291 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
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
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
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
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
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
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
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
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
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
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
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
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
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
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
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
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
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
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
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
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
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
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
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
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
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
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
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
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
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
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h16 h24 h39 h44 h47 h56 h62 h80 h84 h102 h103 h108 h124 h126 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u88 := (R u24 Z1201 24)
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
  have u64 := (R u128 Z3264 128)
  have good : Claims4 f s34476 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3651,(R (R Z7409 u16 16) u80 80),(R u1 Z3 1)⟩,⟨(R Z612 u80 80),Z4815,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1487 93),Z5420,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u49 Z2502 49),Z6288,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨(R u65 Z129 65),(R (R Z4019 u39 39) u103 103),Z7588,(R u65 Z129 65)⟩,⟨Z962,Z4956,Z962,Z962⟩,⟨(R Z1733 u38 38),Z5576,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u124 Z2668 124),Z6502,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z328,(R Z4292 u84 84),Z328,Z328⟩,⟨Z1194,Z5096,Z1194,Z1194⟩,⟨(R u102 Z1951 102),(R (R Z5827 u39 39) u103 103),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u124 Z3026 124),Z6753,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z497,(R (R Z4623 u39 39) u103 103),Z497,Z497⟩,⟨Z1359,Z5253,Z1359,Z1359⟩,⟨(R Z2239 u108 108),Z6114,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3375,(R (R Z7072 u16 16) u80 80),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3762,(R (R Z7445 u16 16) u80 80),(R u65 Z26 65)⟩,⟨Z696,Z4844,Z696,Z696⟩,⟨(R u29 Z1503 29),Z5447,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2522,(R (R Z6328 u16 16) u80 80),Z2522,Z2522⟩⟩,⟨⟨Z182,(R (R Z4092 u39 39) u103 103),Z7688,Z182⟩,⟨Z998,(R (R Z4994 u39 39) u103 103),Z998,Z998⟩,⟨Z1799,(R (R Z5631 u39 39) u103 103),Z1799,Z1799⟩,⟨Z2787,Z6550,Z2787,Z2787⟩⟩,⟨⟨Z357,Z4343,Z357,Z357⟩,⟨(R u56 (R u24 Z1211 24) 56),(R (R Z5130 u39 39) u103 103),(R u56 (R u24 Z1211 24) 56),(R u56 (R u24 Z1211 24) 56)⟩,⟨(R u102 Z1976 102),Z5980,(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨(R u128 (R u124 Z3083 124) 128),(R (R Z6788 u16 16) u80 80),(R u128 (R u124 Z3083 124) 128),(R u128 (R u124 Z3083 124) 128)⟩⟩,⟨⟨Z518,(R Z4735 u84 84),Z518,Z518⟩,⟨Z1392,Z5293,Z1392,Z1392⟩,⟨(R (R u44 Z2268 44) u60 60),Z6156,(R (R u44 Z2268 44) u60 60),(R (R u44 Z2268 44) u60 60)⟩,⟨Z3456,(R (R Z7199 u16 16) u80 80),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3850,(R (R Z7477 u16 16) u80 80),(R u1 Z45 1)⟩,⟨(R Z773 u80 80),Z4897,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u29 Z1554 29),Z5489,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2555 113),Z6368,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4159 u39 39) u103 103),Z7730,(R u65 Z233 65)⟩,⟨(R u93 Z1076 93),(R (R Z5031 u39 39) u103 103),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1825,(R (R Z5682 u39 39) u103 103),Z1825,Z1825⟩,⟨(R u56 (R u24 Z2850 24) 56),Z6590,(R u56 (R u24 Z2850 24) 56),(R u56 (R u24 Z2850 24) 56)⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z4428,(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨(R u93 Z1292 93),Z5177,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2136,Z6022,Z2136,Z2136⟩,⟨(R (R (R Z3234 u47 47) u61 61) u64 64),Z6830,(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R (R Z3234 u47 47) u61 61) u64 64)⟩⟩,⟨⟨Z546,Z4761,Z546,Z546⟩,⟨Z1415,(R Z5330 u84 84),Z1415,Z1415⟩,⟨(R u109 Z2328 109),Z6200,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3503,(R (R Z7293 u16 16) u80 80),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3882,Z7519,(R u1 Z91 1)⟩,⟨Z907,Z4927,Z907,Z907⟩,⟨(R u93 Z1592 93),Z5535,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2600,Z6418,Z2600,Z2600⟩⟩,⟨⟨(R u102 Z286 102),Z4236,Z7812,(R u102 Z286 102)⟩,⟨(R Z1144 u88 88),(R Z5073 u84 84),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1848,Z5732,Z1848,Z1848⟩,⟨(R u62 Z2965 62),Z6668,(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z470,(R (R Z4523 u39 39) u103 103),Z470,Z470⟩,⟨Z1341,Z5216,Z1341,Z1341⟩,⟨(R Z2188 u108 108),Z6070,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3323,Z6869,Z3323,Z3323⟩⟩,⟨⟨Z565,(R Z4788 u84 84),Z565,Z565⟩,⟨(R u124 Z1446 124),(R (R (R Z5365 u39 39) u84 84) u103 103),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u109 Z2412 109),Z6250,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3614,Z7347,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3725,(R (R Z7415 u16 16) u80 80),(R u1 Z8 1)⟩,⟨(R (R Z616 u80 80) u108 108),Z4821,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u93 Z1491 93),Z5425,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2508 113),(R (R Z6300 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z158,Z4024,Z7599,Z158⟩,⟨(R Z984 u84 84),Z4961,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u102 Z1749 102),Z5598,(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨(R u113 Z2713 113),Z6516,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z334,(R Z4312 u84 84),Z334,Z334⟩,⟨(R Z1198 u88 88),Z5105,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u102 Z1962 102),Z5956,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u124 Z3031 124),Z6769,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z501,(R (R Z4631 u39 39) u103 103),Z501,Z501⟩,⟨Z1368,Z5262,Z1368,Z1368⟩,⟨(R u44 Z2244 44),Z6126,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z3385,(R (R Z7080 u16 16) u80 80),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3769,(R (R Z7451 u16 16) u80 80),(R u65 Z32 65)⟩,⟨(R Z720 u80 80),Z4854,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5458,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u49 Z2526 49),(R (R Z6338 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R Z190 u84 84),Z4100,Z7700,(R Z190 u84 84)⟩,⟨(R u24 Z1002 24),Z5002,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R Z1812 u103 103),Z5646,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2831,Z6558,Z2831,Z2831⟩⟩,⟨⟨(R u24 Z365 24),Z4350,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u24 Z1215 24),Z5137,(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨(R u56 Z2050 56),Z5992,(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R u128 (R u124 Z3091 124) 128),Z6795,(R u128 (R u124 Z3091 124) 128),(R u128 (R u124 Z3091 124) 128)⟩⟩,⟨⟨Z525,Z4740,Z525,Z525⟩,⟨Z1400,Z5306,Z1400,Z1400⟩,⟨(R u109 Z2315 109),Z6172,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3463,Z7209,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3857,(R (R Z7486 u16 16) u80 80),(R u65 Z64 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4908,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1564 29),Z5502,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2574,Z6386,Z2574,Z2574⟩⟩,⟨⟨(R Z269 u38 38),Z4172,Z7742,(R Z269 u38 38)⟩,⟨(R u93 Z1088 93),Z5046,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u44 Z1829 44),Z5692,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u56 (R u24 Z2859 24) 56),Z6606,(R u56 (R u24 Z2859 24) 56),(R u56 (R u24 Z2859 24) 56)⟩⟩,⟨⟨(R u1 Z408 1),Z4448,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1316,(R Z5194 u84 84),Z1316,Z1316⟩,⟨Z2156,Z6038,Z2156,Z2156⟩,⟨(R u128 Z3245 128),Z6836,(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩,⟨⟨Z551,Z4770,Z551,Z551⟩,⟨Z1421,(R Z5335 u84 84),Z1421,Z1421⟩,⟨(R u45 Z2333 45),Z6216,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3521,(R (R Z7302 u16 16) u80 80),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3975,Z7533,(R u1 Z101 1)⟩,⟨Z929,Z4932,Z929,Z929⟩,⟨Z1606,(R (R Z5543 u39 39) u103 103),Z1606,Z1606⟩,⟨(R u113 Z2605 113),Z6430,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z290,(R Z4258 u84 84),Z290,Z290⟩,⟨Z1148,(R (R (R Z5080 u39 39) u84 84) u103 103),Z1148,Z1148⟩,⟨Z1856,(R (R Z5761 u39 39) u103 103),Z1856,Z1856⟩,⟨(R u124 Z2986 124),Z6694,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z476,Z4531,Z476,Z476⟩,⟨Z1345,(R (R Z5227 u39 39) u103 103),Z1345,Z1345⟩,⟨(R u44 Z2197 44),Z6084,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z3327,(R (R Z6886 u16 16) u80 80),Z3327,Z3327⟩⟩,⟨⟨Z573,(R Z4793 u84 84),Z573,Z573⟩,⟨(R u124 Z1455 124),(R Z5375 u84 84),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨Z2435,Z6258,Z2435,Z2435⟩,⟨Z3620,Z7364,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3732,(R (R Z7434 u16 16) u80 80),(R u1 Z18 1)⟩,⟨(R u45 (R u29 Z637 29) 45),(R (R Z4830 u39 39) u103 103),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1495 93),Z5433,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2512 113),(R (R Z6310 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z165,Z4048,Z7603,Z165⟩,⟨(R u24 Z990 24),(R (R Z4971 u39 39) u103 103),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R u102 Z1755 102),Z5603,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨Z2731,Z6526,Z2731,Z2731⟩⟩,⟨⟨(R Z348 u103 103),Z4320,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨(R u24 Z1203 24),Z5114,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u102 Z1967 102),Z5964,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u124 Z3035 124),Z6774,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z505,Z4656,Z505,Z505⟩,⟨Z1380,Z5271,Z1380,Z1380⟩,⟨(R u44 Z2251 44),Z6134,(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨Z3417,Z7177,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3793,(R (R Z7459 u16 16) u80 80),(R u1 Z37 1)⟩,⟨(R (R Z746 u16 16) u47 47),Z4862,(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,⟨(R u93 Z1527 93),Z5466,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2531 49),(R (R Z6344 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z194,Z4120,Z7706,Z194⟩,⟨(R u24 Z1006 24),Z5007,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R Z1817 u103 103),Z5657,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R (R Z2837 u103 103) u120 120),Z6570,(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨(R Z375 u16 16),Z4382,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u56 (R u24 Z1219 24) 56),(R (R Z5149 u39 39) u103 103),(R u56 (R u24 Z1219 24) 56),(R u56 (R u24 Z1219 24) 56)⟩,⟨Z2074,Z6000,Z2074,Z2074⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6808,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z536,Z4745,Z536,Z536⟩,⟨Z1407,(R Z5317 u84 84),Z1407,Z1407⟩,⟨(R u109 Z2319 109),Z6180,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3489,Z7238,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3873,Z7496,(R u65 Z68 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4915,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1568 29),Z5522,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2578 49),Z6394,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z275,Z4207,Z7772,Z275⟩,⟨(R u24 Z1108 24),Z5059,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u44 Z1833 44),(R (R Z5709 u39 39) u103 103),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u113 Z2928 113),Z6616,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u65 Z441 65),Z4475,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1323,(R (R (R Z5200 u39 39) u84 84) u103 103),Z1323,Z1323⟩,⟨Z2179,Z6048,Z2179,Z2179⟩,⟨(R u128 (R u124 Z3297 124) 128),Z6842,(R u128 (R u124 Z3297 124) 128),(R u128 (R u124 Z3297 124) 128)⟩⟩,⟨⟨Z557,Z4774,Z557,Z557⟩,⟨Z1430,(R Z5345 u84 84),Z1430,Z1430⟩,⟨(R u109 Z2356 109),Z6226,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3581,Z7311,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z3988 u84 84),Z7578,(R u65 Z115 65)⟩,⟨(R Z933 u84 84),(R Z4941 u84 84),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5559 u39 39) u103 103),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2615 113),Z6438,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z294,(R Z4265 u84 84),Z294,Z294⟩,⟨Z1160,(R Z5087 u84 84),Z1160,Z1160⟩,⟨(R Z1865 u108 108),Z5768,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R Z2997 u126 126),Z6725,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z483,(R (R Z4559 u39 39) u103 103),Z483,Z483⟩,⟨Z1350,Z5234,Z1350,Z1350⟩,⟨Z2229,Z6092,Z2229,Z2229⟩,⟨Z3339,Z6962,Z3339,Z3339⟩⟩,⟨⟨(R u44 Z580 44),Z4801,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u29 Z1471 29),(R (R (R Z5391 u39 39) u84 84) u103 103),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R (R Z2483 u80 80) u108 108),Z6270,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,⟨Z3637,Z7386,Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3741,(R (R Z7440 u16 16) u80 80),(R u65 Z22 65)⟩,⟨(R u109 (R u93 Z664 93) 109),Z4838,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1499 93),Z5438,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2516 113),(R (R Z6316 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z174,Z4076,Z7621,Z174⟩,⟨(R u24 Z994 24),(R (R Z4983 u39 39) u103 103),(R u24 Z994 24),(R u24 Z994 24)⟩,⟨(R Z1786 u39 39),Z5611,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u62 (R u56 Z2749 56) 62),Z6538,(R u62 (R u56 Z2749 56) 62),(R u62 (R u56 Z2749 56) 62)⟩⟩,⟨⟨(R Z352 u103 103),Z4332,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u24 Z1207 24),Z5120,(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨(R u102 Z1972 102),(R (R Z5972 u16 16) u80 80),(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨Z3051,(R (R Z6783 u16 16) u80 80),Z3051,Z3051⟩⟩,⟨⟨Z509,Z4692,Z509,Z509⟩,⟨Z1384,(R (R Z5286 u39 39) u103 103),Z1384,Z1384⟩,⟨(R (R u44 Z2263 44) u60 60),Z6146,(R (R u44 Z2263 44) u60 60),(R (R u44 Z2263 44) u60 60)⟩,⟨Z3433,(R (R Z7194 u16 16) u80 80),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3823,(R (R Z7465 u16 16) u80 80),(R u1 Z41 1)⟩,⟨Z767,(R (R Z4878 u39 39) u103 103),Z767,Z767⟩,⟨(R u93 Z1532 93),(R (R Z5482 u39 39) u103 103),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2551 113),Z6360,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u65 Z221 65),Z4132,Z7718,(R u65 Z221 65)⟩,⟨Z1042,Z5015,Z1042,Z1042⟩,⟨Z1821,Z5667,Z1821,Z1821⟩,⟨(R u56 Z2843 56),Z6582,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z392,Z4396,Z392,Z392⟩,⟨(R u29 Z1255 29),(R (R Z5167 u39 39) u103 103),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2116 109),Z6014,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R (R u62 (R Z3182 u61 61) 62) u64 64),Z6814,(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩⟩,⟨⟨Z542,Z4754,Z542,Z542⟩,⟨Z1411,(R Z5326 u84 84),Z1411,Z1411⟩,⟨(R u109 Z2323 109),Z6192,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3496,Z7246,Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z87,Z3878,Z7512,Z87⟩,⟨Z894,Z4923,Z894,Z894⟩,⟨(R u93 Z1582 93),Z5527,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2588 49),Z6410,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u102 Z282 102),(R (R Z4224 u39 39) u103 103),Z7785,(R u102 Z282 102)⟩,⟨Z1139,Z5066,Z1139,Z1139⟩,⟨Z1837,(R (R Z5725 u39 39) u103 103),Z1837,Z1837⟩,⟨Z2942,Z6658,Z2942,Z2942⟩⟩,⟨⟨Z459,Z4496,Z459,Z459⟩,⟨Z1330,Z5211,Z1330,Z1330⟩,⟨(R Z2184 u108 108),Z6062,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3318,Z6848,Z3318,Z3318⟩⟩,⟨⟨Z561,(R Z4784 u84 84),Z561,Z561⟩,⟨Z1440,(R Z5353 u84 84),Z1440,Z1440⟩,⟨(R u109 Z2362 109),Z6238,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3591,Z7328,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4007,Z7583,(R u65 Z125 65)⟩,⟨Z943,(R Z4951 u84 84),Z943,Z943⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5566,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2628,Z6494,Z2628,Z2628⟩⟩,⟨⟨Z308,(R (R (R Z4282 u39 39) u84 84) u103 103),Z308,Z308⟩,⟨Z1187,Z5091,Z1187,Z1187⟩,⟨(R Z1870 u108 108),(R (R Z5817 u39 39) u103 103),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R Z3020 u60 60),Z6742,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z491,Z4568,Z491,Z491⟩,⟨Z1355,Z5241,Z1355,Z1355⟩,⟨Z2235,Z6106,Z2235,Z2235⟩,⟨Z3357,(R (R Z7038 u16 16) u80 80),Z3357,Z3357⟩⟩,⟨⟨Z593,Z4806,Z593,Z593⟩,⟨(R (R u29 Z1483 29) u61 61),(R Z5407 u84 84),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u49 Z2494 49),Z6280,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3644,(R (R Z7402 u16 16) u80 80),Z3644,Z3644⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3665,(R (R Z7412 u16 16) u80 80),(R u1 Z4 1)⟩,⟨(R (R Z613 u80 80) u108 108),Z4816,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u93 Z1488 93),Z5421,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u49 Z2505 49),(R (R Z6294 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z4020 u39 39) u103 103),Z7591,(R u65 Z130 65)⟩,⟨Z979,(R (R Z4958 u39 39) u103 103),Z979,Z979⟩,⟨(R Z1735 u38 38),Z5580,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R (R Z2677 u84 84) u120 120),Z6504,(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨Z329,(R Z4293 u84 84),Z329,Z329⟩,⟨(R Z1195 u88 88),Z5101,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u102 Z1956 102),(R (R Z5831 u39 39) u103 103),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u124 Z3028 124),Z6759,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z498,(R (R Z4624 u39 39) u103 103),Z498,Z498⟩,⟨Z1360,Z5258,Z1360,Z1360⟩,⟨(R Z2240 u108 108),Z6116,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3380,(R (R Z7074 u16 16) u80 80),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3763,(R (R Z7447 u16 16) u80 80),(R u65 Z27 65)⟩,⟨Z714,Z4849,Z714,Z714⟩,⟨(R u62 (R u29 Z1504 29) 62),Z5449,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u49 Z2523 49),(R (R Z6330 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z185,Z4095,Z7689,Z185⟩,⟨Z999,Z4995,Z999,Z999⟩,⟨Z1800,Z5632,Z1800,Z1800⟩,⟨(R u56 Z2789 56),Z6552,(R u56 Z2789 56),(R u56 Z2789 56)⟩⟩,⟨⟨(R u24 Z359 24),Z4344,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R u24 Z1212 24),Z5131,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z2030,Z5986,Z2030,Z2030⟩,⟨(R u128 (R u124 Z3085 124) 128),(R (R Z6789 u16 16) u80 80),(R u128 (R u124 Z3085 124) 128),(R u128 (R u124 Z3085 124) 128)⟩⟩,⟨⟨Z519,Z4736,Z519,Z519⟩,⟨Z1394,Z5297,Z1394,Z1394⟩,⟨(R (R (R u45 Z2312 45) u47 47) u61 61),Z6162,(R (R (R u45 Z2312 45) u47 47) u61 61),(R (R (R u45 Z2312 45) u47 47) u61 61)⟩,⟨Z3458,(R (R Z7200 u16 16) u80 80),Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z61,Z3854,(R (R Z7479 u16 16) u80 80),Z61⟩,⟨(R Z774 u80 80),Z4904,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u29 Z1555 29),Z5493,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2556 113),Z6378,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z244,(R (R Z4160 u39 39) u103 103),Z7733,Z244⟩,⟨(R u93 Z1077 93),(R (R Z5035 u39 39) u103 103),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u44 Z1826 44),(R (R Z5686 u39 39) u103 103),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u56 Z2852 56),Z6592,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z4431,(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨(R u93 Z1293 93),Z5178,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u44 Z2150 44),Z6024,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R (R (R Z3235 u47 47) u61 61) u64 64),Z6831,(R (R (R Z3235 u47 47) u61 61) u64 64),(R (R (R Z3235 u47 47) u61 61) u64 64)⟩⟩,⟨⟨Z547,Z4767,Z547,Z547⟩,⟨Z1416,(R (R (R Z5332 u39 39) u84 84) u103 103),Z1416,Z1416⟩,⟨Z2329,Z6202,Z2329,Z2329⟩,⟨Z3505,(R (R Z7296 u16 16) u80 80),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3883,Z7520,(R u1 Z92 1)⟩,⟨Z926,(R (R Z4929 u39 39) u103 103),Z926,Z926⟩,⟨(R u93 Z1593 93),Z5536,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2602 113),Z6420,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z287,Z4251,Z7833,Z287⟩,⟨(R Z1145 u88 88),(R Z5074 u84 84),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1850,Z5733,Z1850,Z1850⟩,⟨(R Z2970 u60 60),Z6676,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z471,(R (R Z4524 u39 39) u103 103),Z471,Z471⟩,⟨Z1342,Z5217,Z1342,Z1342⟩,⟨Z2189,Z6078,Z2189,Z2189⟩,⟨Z3324,Z6870,Z3324,Z3324⟩⟩,⟨⟨Z567,(R Z4789 u84 84),Z567,Z567⟩,⟨(R u124 Z1449 124),(R Z5367 u84 84),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u109 Z2420 109),Z6252,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3615,Z7349,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3726,(R (R Z7417 u16 16) u80 80),(R u1 Z9 1)⟩,⟨(R (R Z617 u80 80) u108 108),Z4825,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u93 Z1492 93),Z5426,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2509 113),(R (R Z6306 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z162,Z4027,Z7600,Z162⟩,⟨(R Z985 u84 84),Z4965,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u102 Z1750 102),(R (R Z5600 u39 39) u103 103),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u113 Z2714 113),Z6518,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z340,Z4313,Z340,Z340⟩,⟨(R Z1199 u88 88),(R (R Z5107 u39 39) u103 103),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u102 Z1963 102),Z5958,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u124 Z3032 124),Z6770,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z502,(R (R Z4632 u39 39) u103 103),Z502,Z502⟩,⟨Z1369,Z5263,Z1369,Z1369⟩,⟨(R u44 Z2246 44),Z6128,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3399,Z7101,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3773,(R (R Z7453 u16 16) u80 80),(R u65 Z34 65)⟩,⟨(R Z721 u80 80),Z4858,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1508 29),Z5459,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2528 49),(R (R Z6340 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z191 u84 84),Z4104,Z7701,(R Z191 u84 84)⟩,⟨Z1003,(R (R Z5004 u39 39) u103 103),Z1003,Z1003⟩,⟨(R Z1813 u103 103),Z5653,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R (R Z2834 u103 103) u120 120),Z6560,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨Z366,Z4352,Z366,Z366⟩,⟨(R u56 (R u24 Z1216 24) 56),(R (R Z5140 u39 39) u103 103),(R u56 (R u24 Z1216 24) 56),(R u56 (R u24 Z1216 24) 56)⟩,⟨(R u102 Z2067 102),Z5994,(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨(R u124 Z3093 124),Z6800,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z529,Z4741,Z529,Z529⟩,⟨Z1402,(R Z5313 u84 84),Z1402,Z1402⟩,⟨(R u109 Z2316 109),(R (R Z6174 u16 16) u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3465,Z7216,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3861,Z7490,(R u65 Z65 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4909,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1565 29),(R (R Z5513 u39 39) u103 103),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2575,Z6388,Z2575,Z2575⟩⟩,⟨⟨(R Z270 u38 38),Z4188,Z7754,(R Z270 u38 38)⟩,⟨Z1091,Z5050,Z1091,Z1091⟩,⟨Z1830,Z5693,Z1830,Z1830⟩,⟨(R u49 Z2895 49),Z6608,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z429,Z4452,Z429,Z429⟩,⟨Z1317,(R Z5196 u84 84),Z1317,Z1317⟩,⟨Z2161,(R (R Z6042 u16 16) u80 80),Z2161,Z2161⟩,⟨Z3257,Z6837,Z3257,Z3257⟩⟩,⟨⟨Z554,Z4771,Z554,Z554⟩,⟨Z1424,(R Z5340 u84 84),Z1424,Z1424⟩,⟨(R u62 (R u45 Z2335 45) 62),Z6218,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3566,(R (R Z7303 u16 16) u80 80),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3980,Z7552,(R u1 Z102 1)⟩,⟨(R Z930 u84 84),Z4936,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5544,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2612 113),Z6432,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u102 Z291 102),(R Z4260 u84 84),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u24 Z1154 24),(R Z5081 u84 84),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1857,(R (R Z5762 u39 39) u103 103),Z1857,Z1857⟩,⟨(R u124 Z2987 124),Z6696,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z477,Z4532,Z477,Z477⟩,⟨Z1347,Z5228,Z1347,Z1347⟩,⟨(R u44 Z2198 44),Z6086,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3328,(R (R Z6932 u16 16) u80 80),Z3328,Z3328⟩⟩,⟨⟨(R u44 Z574 44),(R Z4798 u84 84),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u124 Z1458 124),(R Z5376 u84 84),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R (R (R Z2459 u16 16) u47 47) u64 64),Z6260,(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R (R Z2459 u16 16) u47 47) u64 64)⟩,⟨Z3632,Z7375,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3733,(R (R Z7435 u16 16) u80 80),(R u65 Z19 65)⟩,⟨(R u109 (R u93 Z654 93) 109),Z4831,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1496 93),(R (R Z5435 u39 39) u103 103),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2513 113),(R (R Z6312 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z166,Z4055,Z7606,Z166⟩,⟨Z991,Z4972,Z991,Z991⟩,⟨(R u102 Z1756 102),Z5607,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨Z2734,Z6528,Z2734,Z2734⟩⟩,⟨⟨(R Z349 u103 103),Z4325,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R u24 Z1204 24),Z5115,(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨(R u102 Z1968 102),Z5966,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z3037,(R (R Z6779 u16 16) u80 80),Z3037,Z3037⟩⟩,⟨⟨Z506,Z4671,Z506,Z506⟩,⟨Z1381,Z5272,Z1381,Z1381⟩,⟨(R u44 Z2253 44),Z6136,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3422,(R (R Z7191 u16 16) u80 80),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3794,(R (R Z7462 u16 16) u80 80),(R u1 Z38 1)⟩,⟨(R (R Z747 u16 16) u47 47),Z4867,(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,⟨(R u93 Z1528 93),Z5467,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2532 49),Z6350,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u1 Z195 1),Z4124,Z7708,(R u1 Z195 1)⟩,⟨(R u24 Z1007 24),Z5011,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1818,Z5658,Z1818,Z1818⟩,⟨(R (R Z2838 u103 103) u120 120),Z6572,(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨Z380,Z4383,Z380,Z380⟩,⟨(R u56 (R u24 Z1220 24) 56),Z5156,(R u56 (R u24 Z1220 24) 56),(R u56 (R u24 Z1220 24) 56)⟩,⟨(R (R Z2081 u103 103) u120 120),Z6006,(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6810,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z538,Z4746,Z538,Z538⟩,⟨Z1408,(R (R (R Z5319 u39 39) u84 84) u103 103),Z1408,Z1408⟩,⟨(R u109 Z2320 109),Z6182,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3491,Z7239,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3874,Z7497,(R u65 Z69 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4916,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1569 29),(R (R Z5524 u39 39) u103 103),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2579 49),Z6396,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z276,Z4211,Z7774,Z276⟩,⟨(R u24 Z1111 24),Z5060,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1834,Z5710,Z1834,Z1834⟩,⟨(R u113 Z2933 113),Z6620,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4484 u39 39) u103 103),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1327,(R Z5203 u84 84),Z1327,Z1327⟩,⟨Z2180,Z6050,Z2180,Z2180⟩,⟨(R u128 (R u124 Z3309 124) 128),Z6843,(R u128 (R u124 Z3309 124) 128),(R u128 (R u124 Z3309 124) 128)⟩⟩,⟨⟨Z558,(R (R Z4776 u39 39) u103 103),Z558,Z558⟩,⟨(R Z1436 u60 60),(R Z5346 u84 84),(R Z1436 u60 60),(R Z1436 u60 60)⟩,⟨(R u109 (R u102 Z2357 102) 109),Z6228,(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,⟨Z3582,Z7314,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3992,Z7579,(R u65 Z116 65)⟩,⟨Z934,(R Z4942 u84 84),Z934,Z934⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5560 u39 39) u103 103),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2616 113),Z6440,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z300,(R Z4272 u84 84),Z300,Z300⟩,⟨Z1164,Z5088,Z1164,Z1164⟩,⟨(R Z1866 u108 108),Z5773,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2999,Z6729,Z2999,Z2999⟩⟩,⟨⟨Z486,(R (R Z4560 u39 39) u103 103),Z486,Z486⟩,⟨Z1352,Z5237,Z1352,Z1352⟩,⟨Z2230,Z6094,Z2230,Z2230⟩,⟨Z3351,Z6965,Z3351,Z3351⟩⟩,⟨⟨(R u44 Z581 44),Z4802,(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u29 Z1473 29),(R (R (R Z5392 u39 39) u84 84) u103 103),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u49 Z2490 49),Z6272,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3639,(R (R Z7398 u16 16) u80 80),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3756,(R (R Z7441 u16 16) u80 80),(R u65 Z23 65)⟩,⟨Z671,(R (R Z4841 u39 39) u103 103),Z671,Z671⟩,⟨Z1500,Z5442,Z1500,Z1500⟩,⟨(R u113 Z2517 113),(R (R Z6318 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z176,Z4079,Z7627,Z176⟩,⟨(R u24 Z995 24),Z4986,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R Z1787 u39 39),(R (R Z5625 u39 39) u103 103),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u102 Z2770 102),Z6540,(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨Z353,(R (R Z4338 u39 39) u103 103),Z353,Z353⟩,⟨(R u56 (R u24 Z1208 24) 56),Z5122,(R u56 (R u24 Z1208 24) 56),(R u56 (R u24 Z1208 24) 56)⟩,⟨(R u102 Z1973 102),Z5974,(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨(R u128 (R u124 Z3079 124) 128),(R (R Z6784 u16 16) u80 80),(R u128 (R u124 Z3079 124) 128),(R u128 (R u124 Z3079 124) 128)⟩⟩,⟨⟨Z510,Z4708,Z510,Z510⟩,⟨Z1385,(R (R Z5287 u39 39) u103 103),Z1385,Z1385⟩,⟨(R (R u44 Z2265 44) u60 60),Z6148,(R (R u44 Z2265 44) u60 60),(R (R u44 Z2265 44) u60 60)⟩,⟨Z3451,(R (R Z7196 u16 16) u80 80),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3842,(R (R Z7466 u16 16) u80 80),(R u1 Z42 1)⟩,⟨Z768,(R (R Z4882 u39 39) u103 103),Z768,Z768⟩,⟨(R u93 Z1534 93),(R (R Z5483 u39 39) u103 103),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2552 113),Z6362,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u65 Z226 65),Z4140,Z7719,(R u65 Z226 65)⟩,⟨(R u29 Z1044 29),Z5020,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1822,Z5671,Z1822,Z1822⟩,⟨(R u56 (R u24 Z2844 24) 56),Z6584,(R u56 (R u24 Z2844 24) 56),(R u56 (R u24 Z2844 24) 56)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4401,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R u93 Z1281 93),(R (R Z5171 u39 39) u103 103),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2121 109),Z6016,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u62 (R Z3183 u61 61) 62),Z6815,(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩,⟨⟨Z543,Z4755,Z543,Z543⟩,⟨Z1412,(R Z5327 u84 84),Z1412,Z1412⟩,⟨(R u109 Z2324 109),Z6194,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3498,Z7268,Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z88,Z3879,Z7513,Z88⟩,⟨Z904,Z4924,Z904,Z904⟩,⟨(R u93 Z1583 93),Z5531,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2589 49),Z6412,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u102 Z283 102),Z4227,Z7803,(R u102 Z283 102)⟩,⟨Z1140,Z5067,Z1140,Z1140⟩,⟨(R u44 Z1838 44),(R (R Z5726 u39 39) u103 103),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2946,Z6660,Z2946,Z2946⟩⟩,⟨⟨Z460,Z4511,Z460,Z460⟩,⟨Z1333,Z5212,Z1333,Z1333⟩,⟨(R Z2185 u108 108),Z6064,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3319,Z6850,Z3319,Z3319⟩⟩,⟨⟨Z562,(R Z4785 u84 84),Z562,Z562⟩,⟨Z1442,(R (R (R Z5355 u39 39) u84 84) u103 103),Z1442,Z1442⟩,⟨(R u109 (R u102 Z2364 102) 109),Z6240,(R u109 (R u102 Z2364 102) 109),(R u109 (R u102 Z2364 102) 109)⟩,⟨Z3595,Z7330,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4008,Z7584,(R u65 Z126 65)⟩,⟨Z957,Z4952,Z957,Z957⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5567,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u56 Z2647 56),Z6496,(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z314,(R (R (R Z4284 u39 39) u84 84) u103 103),Z314,Z314⟩,⟨Z1190,Z5092,Z1190,Z1190⟩,⟨(R (R Z1894 u38 38) u39 39),(R (R Z5818 u39 39) u103 103),(R (R Z1894 u38 38) u39 39),(R (R Z1894 u38 38) u39 39)⟩,⟨(R Z3022 u60 60),Z6748,(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨Z492,Z4572,Z492,Z492⟩,⟨Z1356,Z5242,Z1356,Z1356⟩,⟨(R Z2236 u108 108),Z6108,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3359,(R (R Z7068 u16 16) u80 80),Z3359,Z3359⟩⟩,⟨⟨Z594,Z4812,Z594,Z594⟩,⟨(R u93 Z1484 93),(R Z5411 u84 84),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u49 Z2496 49),Z6282,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3645,(R (R Z7403 u16 16) u80 80),Z3645,Z3645⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3670,(R (R Z7413 u16 16) u80 80),(R u1 Z5 1)⟩,⟨(R (R Z614 u80 80) u108 108),(R (R Z4818 u39 39) u103 103),(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u93 Z1489 93),(R (R Z5423 u39 39) u103 103),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2506 113),(R (R Z6296 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z139,Z4021,Z7593,Z139⟩,⟨Z980,Z4959,Z980,Z980⟩,⟨Z1736,(R (R Z5590 u39 39) u103 103),Z1736,Z1736⟩,⟨(R u49 Z2682 49),Z6510,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z331,(R Z4296 u84 84),Z331,Z331⟩,⟨(R Z1196 u88 88),Z5103,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u102 Z1957 102),Z5842,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u124 Z3029 124),Z6766,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z499,(R (R Z4627 u39 39) u103 103),Z499,Z499⟩,⟨Z1362,(R (R Z5260 u39 39) u103 103),Z1362,Z1362⟩,⟨Z2241,Z6118,Z2241,Z2241⟩,⟨Z3382,(R (R Z7076 u16 16) u80 80),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3764,(R (R Z7448 u16 16) u80 80),(R u65 Z28 65)⟩,⟨(R Z718 u80 80),(R (R Z4851 u39 39) u103 103),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1505 29),(R (R Z5456 u39 39) u103 103),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2524 49),(R (R Z6334 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R Z188 u84 84),Z4096,Z7697,(R Z188 u84 84)⟩,⟨(R u24 Z1000 24),Z4997,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1801,Z5638,Z1801,Z1801⟩,⟨(R u56 Z2796 56),Z6554,(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨Z360,Z4347,Z360,Z360⟩,⟨(R u24 Z1213 24),Z5132,(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨(R u56 Z2047 56),Z5988,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u124 Z3087 124),(R (R Z6791 u16 16) u80 80),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z522,Z4738,Z522,Z522⟩,⟨Z1395,Z5298,Z1395,Z1395⟩,⟨(R u109 Z2313 109),Z6164,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3460,Z7202,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3855,(R (R Z7481 u16 16) u80 80),(R u65 Z62 65)⟩,⟨Z776,(R Z4905 u84 84),Z776,Z776⟩,⟨(R u29 Z1556 29),Z5494,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2557 113),Z6382,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z247,Z4164,Z7735,Z247⟩,⟨(R u93 Z1082 93),Z5036,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u44 Z1827 44),Z5687,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u56 (R u24 Z2853 24) 56),Z6594,(R u56 (R u24 Z2853 24) 56),(R u56 (R u24 Z2853 24) 56)⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),(R (R Z4439 u39 39) u103 103),(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨Z1304,Z5182,Z1304,Z1304⟩,⟨(R u44 Z2151 44),Z6030,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R (R Z3237 u47 47) u61 61),Z6834,(R (R Z3237 u47 47) u61 61),(R (R Z3237 u47 47) u61 61)⟩⟩,⟨⟨Z548,(R Z4768 u84 84),Z548,Z548⟩,⟨Z1418,(R Z5333 u84 84),Z1418,Z1418⟩,⟨(R u45 Z2330 45),Z6210,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3506,(R (R Z7298 u16 16) u80 80),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3885,Z7522,(R u1 Z99 1)⟩,⟨Z927,Z4930,Z927,Z927⟩,⟨(R u93 Z1594 93),Z5537,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2603 113),Z6426,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u102 Z288 102),(R Z4254 u84 84),Z7834,(R u102 Z288 102)⟩,⟨Z1146,(R Z5075 u84 84),Z1146,Z1146⟩,⟨Z1851,Z5737,Z1851,Z1851⟩,⟨(R u124 Z2975 124),Z6680,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z472,Z4525,Z472,Z472⟩,⟨Z1343,Z5224,Z1343,Z1343⟩,⟨(R u44 Z2191 44),Z6080,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z3325,Z6872,Z3325,Z3325⟩⟩,⟨⟨Z568,(R (R (R Z4791 u39 39) u84 84) u103 103),Z568,Z568⟩,⟨Z1451,(R Z5368 u84 84),Z1451,Z1451⟩,⟨(R u109 Z2421 109),Z6254,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3618,Z7351,Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3729,(R (R Z7419 u16 16) u80 80),(R u1 Z11 1)⟩,⟨(R u45 (R u29 Z628 29) 45),Z4827,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1493 93),Z5430,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2510 113),(R (R Z6308 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z163,Z4028,Z7601,Z163⟩,⟨(R Z986 u84 84),Z4968,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u102 Z1751 102),Z5601,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u113 Z2719 113),Z6520,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z343,Z4314,Z343,Z343⟩,⟨Z1200,Z5108,Z1200,Z1200⟩,⟨(R u102 Z1964 102),Z5960,(R u102 Z1964 102),(R u102 Z1964 102)⟩,⟨(R u124 Z3033 124),Z6771,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z503,(R (R Z4647 u39 39) u103 103),Z503,Z503⟩,⟨Z1370,(R (R Z5269 u39 39) u103 103),Z1370,Z1370⟩,⟨(R u44 Z2247 44),Z6130,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3408,Z7125,Z3408,Z3408⟩⟩⟩,⟨⟨⟨Z35,Z3786,(R (R Z7455 u16 16) u80 80),Z35⟩,⟨Z722,(R (R Z4860 u39 39) u103 103),Z722,Z722⟩,⟨(R u62 (R u29 Z1509 29) 62),Z5463,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u49 Z2529 49),(R (R Z6341 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z192 u84 84),Z4117,Z7702,(R Z192 u84 84)⟩,⟨Z1004,Z5005,Z1004,Z1004⟩,⟨(R Z1814 u103 103),(R (R Z5655 u39 39) u103 103),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R Z2835 u120 120),Z6562,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R u24 Z369 24),Z4367,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R u56 (R u24 Z1217 24) 56),Z5142,(R u56 (R u24 Z1217 24) 56),(R u56 (R u24 Z1217 24) 56)⟩,⟨(R u102 Z2069 102),Z5996,(R u102 Z2069 102),(R u102 Z2069 102)⟩,⟨(R u128 (R u124 Z3096 124) 128),Z6801,(R u128 (R u124 Z3096 124) 128),(R u128 (R u124 Z3096 124) 128)⟩⟩,⟨⟨Z530,(R (R Z4743 u39 39) u103 103),Z530,Z530⟩,⟨Z1403,(R Z5314 u84 84),Z1403,Z1403⟩,⟨(R u109 Z2317 109),(R (R Z6176 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3467,Z7218,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3866,Z7492,(R u65 Z66 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z4913 u39 39) u103 103),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1566 29),Z5515,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2576 49),Z6390,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z271 u38 38),(R Z4191 u84 84),Z7755,(R Z271 u38 38)⟩,⟨Z1095,(R Z5057 u84 84),Z1095,Z1095⟩,⟨Z1831,Z5697,Z1831,Z1831⟩,⟨(R u113 Z2921 113),Z6612,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4467,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1321,(R Z5197 u84 84),Z1321,Z1321⟩,⟨Z2170,(R (R Z6044 u16 16) u80 80),Z2170,Z2170⟩,⟨Z3263,Z6839,Z3263,Z3263⟩⟩,⟨⟨Z555,Z4772,Z555,Z555⟩,⟨Z1425,(R Z5342 u84 84),Z1425,Z1425⟩,⟨(R u45 Z2336 45),Z6220,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3572,(R (R Z7305 u16 16) u80 80),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3983,Z7553,(R u1 Z103 1)⟩,⟨(R Z931 u84 84),(R Z4937 u84 84),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R (R Z1653 u80 80) u88 88),Z5545,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2613 113),Z6434,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u102 Z292 102),(R Z4261 u84 84),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u24 Z1155 24),(R Z5082 u84 84),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z1860,(R (R Z5763 u39 39) u103 103),Z1860,Z1860⟩,⟨(R u124 Z2988 124),(R (R Z6716 u16 16) u80 80),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z478,Z4551,Z478,Z478⟩,⟨Z1348,Z5229,Z1348,Z1348⟩,⟨(R u44 Z2199 44),Z6088,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨Z3329,(R (R Z6938 u16 16) u80 80),Z3329,Z3329⟩⟩,⟨⟨(R u44 Z575 44),Z4799,(R u44 Z575 44),(R u44 Z575 44)⟩,⟨(R Z1460 u84 84),(R Z5381 u84 84),(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u128 Z2469 128),Z6262,(R u128 Z2469 128),(R u128 Z2469 128)⟩,⟨Z3633,Z7383,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3735,(R (R Z7436 u16 16) u80 80),(R u65 Z20 65)⟩,⟨(R u109 (R u93 Z660 93) 109),Z4833,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1497 93),Z5436,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2514 113),(R (R Z6313 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z167,Z4063,Z7610,Z167⟩,⟨Z992,Z4973,Z992,Z992⟩,⟨Z1762,(R (R Z5609 u39 39) u103 103),Z1762,Z1762⟩,⟨(R u62 (R u56 Z2736 56) 62),Z6534,(R u62 (R u56 Z2736 56) 62),(R u62 (R u56 Z2736 56) 62)⟩⟩,⟨⟨(R Z350 u103 103),Z4327,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨(R u56 (R u24 Z1205 24) 56),Z5117,(R u56 (R u24 Z1205 24) 56),(R u56 (R u24 Z1205 24) 56)⟩,⟨(R u102 Z1969 102),Z5968,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z3042,(R (R Z6780 u16 16) u80 80),Z3042,Z3042⟩⟩,⟨⟨Z507,Z4672,Z507,Z507⟩,⟨Z1382,Z5276,Z1382,Z1382⟩,⟨(R u44 Z2255 44),Z6138,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3427,(R (R Z7192 u16 16) u80 80),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3797,(R (R Z7463 u16 16) u80 80),(R u1 Z39 1)⟩,⟨(R (R Z748 u16 16) u47 47),(R (R Z4876 u39 39) u103 103),(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,⟨(R u93 Z1529 93),Z5472,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2549 113),Z6352,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4126 u84 84),Z7709,(R u1 Z200 1)⟩,⟨(R u24 Z1008 24),(R (R Z5013 u39 39) u103 103),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1819,(R (R Z5664 u39 39) u103 103),Z1819,Z1819⟩,⟨(R Z2839 u103 103),Z6578,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z383,(R (R Z4390 u39 39) u103 103),Z383,Z383⟩,⟨(R u56 (R u24 Z1221 24) 56),(R (R Z5165 u39 39) u103 103),(R u56 (R u24 Z1221 24) 56),(R u56 (R u24 Z1221 24) 56)⟩,⟨(R u109 Z2110 109),Z6008,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6812,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z539,Z4750,Z539,Z539⟩,⟨Z1409,(R Z5321 u84 84),Z1409,Z1409⟩,⟨(R u109 Z2321 109),Z6184,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3493,Z7240,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3875,Z7498,(R u65 Z70 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4920,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1580 93),Z5525,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2586 49),Z6406,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u102 Z277 102),Z4215,Z7783,(R u102 Z277 102)⟩,⟨Z1114,Z5063,Z1114,Z1114⟩,⟨(R u44 Z1835 44),Z5711,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u113 Z2934 113),Z6624,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u65 Z447 65),Z4488,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1328,(R Z5207 u84 84),Z1328,Z1328⟩,⟨Z2182,Z6052,Z2182,Z2182⟩,⟨(R u128 (R (R Z3314 u120 120) u126 126) 128),Z6844,(R u128 (R (R Z3314 u120 120) u126 126) 128),(R u128 (R (R Z3314 u120 120) u126 126) 128)⟩⟩,⟨⟨Z559,Z4777,Z559,Z559⟩,⟨(R Z1437 u60 60),(R Z5347 u84 84),(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u109 Z2359 109),(R (R Z6234 u16 16) u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3585,Z7324,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3994,Z7580,(R u65 Z117 65)⟩,⟨Z936,(R Z4946 u84 84),Z936,Z936⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5561 u39 39) u103 103),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2617 113),Z6442,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z302,(R Z4274 u84 84),Z302,Z302⟩,⟨Z1167,Z5089,Z1167,Z1167⟩,⟨(R Z1868 u108 108),Z5774,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z3012,(R (R Z6733 u16 16) u80 80),Z3012,Z3012⟩⟩,⟨⟨Z488,Z4563,Z488,Z488⟩,⟨Z1353,(R (R Z5239 u39 39) u103 103),Z1353,Z1353⟩,⟨Z2231,Z6096,Z2231,Z2231⟩,⟨Z3352,Z6983,Z3352,Z3352⟩⟩,⟨⟨(R u44 Z585 44),Z4803,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u29 Z1475 29),(R (R (R Z5396 u39 39) u84 84) u103 103),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u49 Z2492 49),Z6276,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3641,(R (R Z7400 u16 16) u80 80),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3758,(R (R Z7442 u16 16) u80 80),(R u65 Z24 65)⟩,⟨(R Z694 u16 16),Z4842,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1501 29),Z5443,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2518 113),(R (R Z6320 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z178,Z4083,Z7628,Z178⟩,⟨(R u24 Z996 24),Z4991,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R Z1788 u39 39),(R (R Z5626 u39 39) u103 103),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u102 Z2779 102),Z6546,(R u102 Z2779 102),(R u102 Z2779 102)⟩⟩,⟨⟨Z354,(R (R Z4340 u39 39) u103 103),Z354,Z354⟩,⟨(R u24 Z1209 24),Z5126,(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨(R u102 Z1974 102),Z5976,(R u102 Z1974 102),(R u102 Z1974 102)⟩,⟨(R u124 Z3080 124),(R (R Z6785 u16 16) u80 80),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z511,Z4733,Z511,Z511⟩,⟨Z1386,(R (R Z5291 u39 39) u103 103),Z1386,Z1386⟩,⟨(R (R u44 Z2266 44) u60 60),Z6150,(R (R u44 Z2266 44) u60 60),(R (R u44 Z2266 44) u60 60)⟩,⟨Z3452,(R (R Z7197 u16 16) u80 80),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3843,(R (R Z7474 u16 16) u80 80),(R u1 Z43 1)⟩,⟨(R Z771 u80 80),Z4884,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R Z1552 u126 126),(R (R Z5487 u39 39) u103 103),(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u113 Z2553 113),Z6364,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z227 65),Z4144,Z7727,(R u65 Z227 65)⟩,⟨Z1065,(R (R Z5029 u39 39) u103 103),Z1065,Z1065⟩,⟨(R u44 Z1823 44),(R (R Z5680 u39 39) u103 103),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u56 Z2846 56),Z6586,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R Z401 u80 80),Z4420,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R u93 Z1286 93),Z5172,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2122 109),Z6018,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3211,Z6816,Z3211,Z3211⟩⟩,⟨⟨Z544,Z4756,Z544,Z544⟩,⟨Z1413,(R Z5328 u84 84),Z1413,Z1413⟩,⟨(R u109 Z2325 109),Z6196,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3500,Z7278,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3880,Z7516,(R u1 Z89 1)⟩,⟨Z905,Z4925,Z905,Z905⟩,⟨(R u93 Z1590 93),Z5532,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2590 49),Z6414,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z284,Z4228,Z7804,Z284⟩,⟨(R Z1142 u88 88),Z5068,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1845,(R (R Z5727 u39 39) u103 103),Z1845,Z1845⟩,⟨(R u62 Z2953 62),Z6664,(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨Z465,Z4512,Z465,Z465⟩,⟨Z1335,(R (R Z5214 u39 39) u103 103),Z1335,Z1335⟩,⟨(R Z2186 u108 108),Z6066,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3320,Z6857,Z3320,Z3320⟩⟩,⟨⟨Z563,(R Z4786 u84 84),Z563,Z563⟩,⟨(R u124 Z1443 124),(R Z5357 u84 84),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u109 Z2409 109),Z6242,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3596,Z7344,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4009,Z7585,(R u65 Z127 65)⟩,⟨Z959,Z4953,Z959,Z959⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5571,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2652 u60 60),Z6498,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z321,(R Z4288 u84 84),Z321,Z321⟩,⟨Z1192,(R (R Z5094 u39 39) u103 103),Z1192,Z1192⟩,⟨(R u109 (R u102 Z1905 102) 109),(R (R Z5822 u39 39) u103 103),(R u109 (R u102 Z1905 102) 109),(R u109 (R u102 Z1905 102) 109)⟩,⟨(R Z3023 u60 60),(R (R Z6749 u16 16) u80 80),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z495,Z4587,Z495,Z495⟩,⟨Z1357,(R (R Z5250 u39 39) u103 103),Z1357,Z1357⟩,⟨(R Z2237 u108 108),(R (R Z6110 u16 16) u80 80),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3372,(R (R Z7069 u16 16) u80 80),Z3372,Z3372⟩⟩,⟨⟨Z599,Z4813,Z599,Z599⟩,⟨(R u93 Z1485 93),Z5418,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u49 Z2497 49),Z6284,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3647,(R (R Z7405 u16 16) u80 80),Z3647,Z3647⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3710,(R (R Z7414 u16 16) u80 80),(R u1 Z7 1)⟩,⟨(R Z615 u108 108),Z4819,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u93 Z1490 93),Z5424,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2507 113),(R (R Z6298 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z141,Z4023,Z7597,Z141⟩,⟨(R Z983 u84 84),Z4960,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R Z1737 u38 38),Z5593,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2708 113),Z6512,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z332,(R Z4311 u84 84),Z332,Z332⟩,⟨(R Z1197 u88 88),Z5104,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u102 Z1961 102),Z5954,(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R u124 Z3030 124),Z6768,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z500,(R (R Z4628 u39 39) u103 103),Z500,Z500⟩,⟨Z1365,Z5261,Z1365,Z1365⟩,⟨(R u44 Z2243 44),Z6120,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3384,(R (R Z7078 u16 16) u80 80),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3765,(R (R Z7450 u16 16) u80 80),(R u65 Z30 65)⟩,⟨(R Z719 u80 80),Z4852,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1506 29),Z5457,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2525 49),(R (R Z6336 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z189,Z4099,Z7699,Z189⟩,⟨(R u24 Z1001 24),Z5001,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1811,Z5642,Z1811,Z1811⟩,⟨Z2828,Z6556,Z2828,Z2828⟩⟩,⟨⟨(R u24 Z363 24),Z4348,(R u24 Z363 24),(R u24 Z363 24)⟩,⟨(R u56 (R u24 Z1214 24) 56),Z5133,(R u56 (R u24 Z1214 24) 56),(R u56 (R u24 Z1214 24) 56)⟩,⟨Z2048,Z5990,Z2048,Z2048⟩,⟨(R u128 (R u124 Z3089 124) 128),Z6793,(R u128 (R u124 Z3089 124) 128),(R u128 (R u124 Z3089 124) 128)⟩⟩,⟨⟨Z524,Z4739,Z524,Z524⟩,⟨Z1396,Z5302,Z1396,Z1396⟩,⟨(R u109 Z2314 109),Z6170,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3462,Z7205,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3856,(R (R Z7484 u16 16) u80 80),(R u65 Z63 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4906,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1557 29),Z5498,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2558 113),Z6384,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z261,Z4168,Z7738,Z261⟩,⟨(R u93 Z1083 93),Z5041,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1828,Z5688,Z1828,Z1828⟩,⟨(R u56 (R u24 Z2856 24) 56),Z6596,(R u56 (R u24 Z2856 24) 56),(R u56 (R u24 Z2856 24) 56)⟩⟩,⟨⟨Z406,Z4447,Z406,Z406⟩,⟨Z1307,(R Z5193 u84 84),Z1307,Z1307⟩,⟨(R u44 Z2152 44),Z6034,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u128 Z3242 128),Z6835,(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩,⟨⟨Z550,Z4769,Z550,Z550⟩,⟨Z1419,(R Z5334 u84 84),Z1419,Z1419⟩,⟨(R u62 (R u45 Z2332 45) 62),Z6212,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3517,(R (R Z7299 u16 16) u80 80),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3886,Z7525,(R u1 Z100 1)⟩,⟨Z928,Z4931,Z928,Z928⟩,⟨(R u93 Z1595 93),Z5541,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2604 113),Z6428,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u102 Z289 102),(R Z4256 u84 84),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R Z1147 u88 88),(R Z5076 u84 84),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1854,Z5738,Z1854,Z1854⟩,⟨(R u124 Z2976 124),Z6692,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z475,Z4527,Z475,Z475⟩,⟨Z1344,Z5225,Z1344,Z1344⟩,⟨(R u44 Z2193 44),Z6082,(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨Z3326,Z6875,Z3326,Z3326⟩⟩,⟨⟨(R u44 Z569 44),(R Z4792 u84 84),(R u44 Z569 44),(R u44 Z569 44)⟩,⟨(R u124 Z1452 124),(R (R (R Z5374 u39 39) u84 84) u103 103),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u109 Z2424 109),Z6256,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3619,Z7362,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3730,(R (R Z7421 u16 16) u80 80),(R u1 Z16 1)⟩,⟨(R u45 (R u29 Z634 29) 45),Z4828,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1494 93),Z5432,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2511 113),(R (R Z6309 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z164,Z4032,Z7602,Z164⟩,⟨Z988,Z4969,Z988,Z988⟩,⟨Z1753,Z5602,Z1753,Z1753⟩,⟨(R u113 Z2720 113),Z6524,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z347,Z4317,Z347,Z347⟩,⟨(R u24 Z1202 24),Z5109,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u102 Z1966 102),Z5962,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R u124 Z3034 124),Z6773,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z504,Z4652,Z504,Z504⟩,⟨Z1376,Z5270,Z1376,Z1376⟩,⟨(R u44 Z2249 44),Z6132,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3413,(R (R Z7173 u16 16) u80 80),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3787,(R (R Z7457 u16 16) u80 80),(R u1 Z36 1)⟩,⟨Z724,Z4861,Z724,Z724⟩,⟨(R u62 (R u29 Z1510 29) 62),(R (R Z5465 u39 39) u103 103),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u49 Z2530 49),(R (R Z6342 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z193 u84 84),Z4119,Z7703,(R Z193 u84 84)⟩,⟨Z1005,Z5006,Z1005,Z1005⟩,⟨Z1815,Z5656,Z1815,Z1815⟩,⟨(R (R Z2836 u103 103) u120 120),Z6564,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R u24 Z372 24),Z4381,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R u24 Z1218 24),Z5143,(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨(R u102 Z2071 102),Z5998,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u124 (R Z3102 u108 108) 124),Z6807,(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩,⟨⟨Z531,Z4744,Z531,Z531⟩,⟨Z1406,(R Z5316 u84 84),Z1406,Z1406⟩,⟨(R u109 Z2318 109),Z6178,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3488,Z7225,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3868,Z7495,(R u65 Z67 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4914,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1567 29),Z5516,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2577 49),Z6392,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R Z273 u38 38),Z4203,Z7770,(R Z273 u38 38)⟩,⟨(R u24 Z1107 24),Z5058,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u44 Z1832 44),Z5701,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u113 Z2927 113),Z6614,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4472,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1322,(R Z5198 u84 84),Z1322,Z1322⟩,⟨Z2171,Z6046,Z2171,Z2171⟩,⟨(R u128 (R u124 Z3296 124) 128),Z6840,(R u128 (R u124 Z3296 124) 128),(R u128 (R u124 Z3296 124) 128)⟩⟩,⟨⟨Z556,Z4773,Z556,Z556⟩,⟨Z1427,(R (R (R Z5344 u39 39) u84 84) u103 103),Z1427,Z1427⟩,⟨(R u62 (R u45 Z2339 45) 62),Z6224,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,⟨Z3575,Z7309,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z3986 u84 84),Z7555,(R u1 Z104 1)⟩,⟨(R Z932 u84 84),(R Z4939 u84 84),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5550,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2614 113),Z6436,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u102 Z293 102),(R Z4263 u84 84),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u24 Z1158 24),(R Z5083 u84 84),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z1863,(R (R Z5767 u39 39) u103 103),Z1863,Z1863⟩,⟨Z2992,Z6718,Z2992,Z2992⟩⟩,⟨⟨Z481,Z4552,Z481,Z481⟩,⟨Z1349,Z5230,Z1349,Z1349⟩,⟨Z2209,Z6090,Z2209,Z2209⟩,⟨Z3337,(R (R Z6944 u16 16) u80 80),Z3337,Z3337⟩⟩,⟨⟨Z579,Z4800,Z579,Z579⟩,⟨(R u29 Z1468 29),(R (R (R Z5390 u39 39) u84 84) u103 103),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u128 Z2475 128),Z6264,(R u128 Z2475 128),(R u128 Z2475 128)⟩,⟨Z3635,Z7384,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3739,(R (R Z7438 u16 16) u80 80),(R u65 Z21 65)⟩,⟨(R u109 (R u93 Z663 93) 109),Z4837,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1498 93),Z5437,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2515 113),(R (R Z6314 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z172,Z4075,Z7618,Z172⟩,⟨Z993,Z4974,Z993,Z993⟩,⟨Z1765,Z5610,Z1765,Z1765⟩,⟨(R u62 (R u56 Z2745 56) 62),Z6536,(R u62 (R u56 Z2745 56) 62),(R u62 (R u56 Z2745 56) 62)⟩⟩,⟨⟨(R Z351 u103 103),Z4331,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨(R u24 Z1206 24),(R (R Z5119 u39 39) u103 103),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R u102 Z1971 102),(R (R Z5970 u16 16) u80 80),(R u102 Z1971 102),(R u102 Z1971 102)⟩,⟨Z3044,(R (R Z6782 u16 16) u80 80),Z3044,Z3044⟩⟩,⟨⟨Z508,Z4691,Z508,Z508⟩,⟨Z1383,(R (R Z5285 u39 39) u103 103),Z1383,Z1383⟩,⟨(R u44 Z2260 44),Z6140,(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨Z3430,(R (R Z7193 u16 16) u80 80),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3799,(R (R Z7464 u16 16) u80 80),(R u1 Z40 1)⟩,⟨(R Z750 u47 47),(R (R Z4877 u39 39) u103 103),(R Z750 u47 47),(R Z750 u47 47)⟩,⟨(R u93 Z1531 93),(R (R Z5481 u39 39) u103 103),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2550 113),Z6358,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u1 Z206 1),(R Z4128 u84 84),Z7710,(R u1 Z206 1)⟩,⟨Z1009,Z5014,Z1009,Z1009⟩,⟨(R u44 Z1820 44),Z5666,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u56 Z2841 56),Z6580,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z386,(R (R Z4392 u39 39) u103 103),Z386,Z386⟩,⟨Z1254,(R (R Z5166 u39 39) u103 103),Z1254,Z1254⟩,⟨(R u109 Z2115 109),Z6012,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R (R u62 (R Z3181 u61 61) 62) u64 64),Z6813,(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩⟩,⟨⟨Z541,Z4751,Z541,Z541⟩,⟨Z1410,(R Z5322 u84 84),Z1410,Z1410⟩,⟨(R u109 Z2322 109),Z6190,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3495,Z7242,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3876,Z7499,(R u65 Z71 65)⟩,⟨Z883,Z4922,Z883,Z883⟩,⟨(R u93 Z1581 93),Z5526,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2587 49),Z6408,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z281,(R (R Z4223 u39 39) u103 103),Z7784,Z281⟩,⟨Z1128,(R (R Z5065 u39 39) u103 103),Z1128,Z1128⟩,⟨(R u44 Z1836 44),Z5712,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u113 Z2939 113),Z6656,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z455,Z4492,Z455,Z455⟩,⟨Z1329,Z5208,Z1329,Z1329⟩,⟨(R Z2183 u108 108),Z6058,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3317,Z6846,Z3317,Z3317⟩⟩,⟨⟨Z560,Z4783,Z560,Z560⟩,⟨(R Z1439 u60 60),(R Z5351 u84 84),(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨(R u109 (R u102 Z2360 102) 109),(R (R Z6236 u16 16) u80 80),(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩,⟨Z3589,Z7326,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3996,Z7582,(R u65 Z118 65)⟩,⟨Z941,(R Z4947 u84 84),Z941,Z941⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5565 u39 39) u103 103),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2626,Z6444,Z2626,Z2626⟩⟩,⟨⟨Z305,(R Z4276 u84 84),Z305,Z305⟩,⟨Z1186,Z5090,Z1186,Z1186⟩,⟨(R Z1869 u108 108),Z5782,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z3018,Z6735,Z3018,Z3018⟩⟩,⟨⟨Z489,Z4564,Z489,Z489⟩,⟨Z1354,Z5240,Z1354,Z1354⟩,⟨Z2232,Z6102,Z2232,Z2232⟩,⟨Z3355,Z6989,Z3355,Z3355⟩⟩,⟨⟨(R Z586 u16 16),(R (R Z4805 u39 39) u103 103),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u29 Z1478 29),(R Z5403 u84 84),(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u49 Z2493 49),Z6278,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3642,(R (R Z7401 u16 16) u80 80),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3759,(R (R Z7444 u16 16) u80 80),(R u65 Z25 65)⟩,⟨(R Z695 u16 16),Z4843,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1502 29),(R (R Z5446 u39 39) u103 103),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2521 113),(R (R Z6326 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z180,(R (R Z4091 u39 39) u103 103),Z7630,Z180⟩,⟨Z997,Z4992,Z997,Z997⟩,⟨Z1789,(R (R Z5627 u39 39) u103 103),Z1789,Z1789⟩,⟨(R (R Z2782 u120 120) u126 126),Z6548,(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨(R u24 Z356 24),Z4341,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R u56 (R u24 Z1210 24) 56),Z5127,(R u56 (R u24 Z1210 24) 56),(R u56 (R u24 Z1210 24) 56)⟩,⟨(R u102 Z1975 102),Z5978,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u124 Z3082 124),(R (R Z6787 u16 16) u80 80),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨Z512,Z4734,Z512,Z512⟩,⟨Z1388,Z5292,Z1388,Z1388⟩,⟨(R (R u44 Z2267 44) u60 60),Z6154,(R (R u44 Z2267 44) u60 60),(R (R u44 Z2267 44) u60 60)⟩,⟨Z3454,(R (R Z7198 u16 16) u80 80),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3848,(R (R Z7475 u16 16) u80 80),(R u1 Z44 1)⟩,⟨(R Z772 u80 80),Z4888,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1553,Z5488,Z1553,Z1553⟩,⟨(R u113 Z2554 113),Z6366,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u65 Z232 65),Z4152,Z7728,(R u65 Z232 65)⟩,⟨(R u93 Z1070 93),(R (R Z5030 u39 39) u103 103),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1824,(R (R Z5681 u39 39) u103 103),Z1824,Z1824⟩,⟨(R u56 (R u24 Z2847 24) 56),Z6588,(R u56 (R u24 Z2847 24) 56),(R u56 (R u24 Z2847 24) 56)⟩⟩,⟨⟨(R Z402 u88 88),Z4427,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u93 Z1287 93),Z5173,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2133,Z6020,Z2133,Z2133⟩,⟨(R (R Z3233 u61 61) u64 64),Z6829,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z545,(R (R Z4760 u39 39) u103 103),Z545,Z545⟩,⟨Z1414,(R Z5329 u84 84),Z1414,Z1414⟩,⟨(R u109 Z2326 109),Z6198,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3501,Z7279,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3881,Z7517,(R u1 Z90 1)⟩,⟨Z906,Z4926,Z906,Z906⟩,⟨(R u93 Z1591 93),(R (R Z5534 u39 39) u103 103),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2591 49),Z6416,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z285,Z4231,Z7808,Z285⟩,⟨(R Z1143 u88 88),Z5072,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1847,(R (R Z5731 u39 39) u103 103),Z1847,Z1847⟩,⟨(R u62 Z2964 62),Z6666,(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨Z466,Z4515,Z466,Z466⟩,⟨Z1336,Z5215,Z1336,Z1336⟩,⟨Z2187,Z6068,Z2187,Z2187⟩,⟨Z3321,Z6858,Z3321,Z3321⟩⟩,⟨⟨Z564,(R Z4787 u84 84),Z564,Z564⟩,⟨Z1445,(R Z5358 u84 84),Z1445,Z1445⟩,⟨(R u109 Z2411 109),Z6244,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3613,Z7345,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4011,Z7586,(R u65 Z128 65)⟩,⟨Z960,Z4955,Z960,Z960⟩,⟨Z1712,Z5572,Z1712,Z1712⟩,⟨(R u124 Z2662 124),Z6500,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R Z323 u39 39),(R Z4291 u84 84),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1193,Z5095,Z1193,Z1193⟩,⟨(R u109 (R u102 Z1906 102) 109),(R (R Z5823 u39 39) u103 103),(R u109 (R u102 Z1906 102) 109),(R u109 (R u102 Z1906 102) 109)⟩,⟨(R Z3024 u60 60),Z6751,(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨Z496,Z4588,Z496,Z496⟩,⟨Z1358,Z5251,Z1358,Z1358⟩,⟨(R Z2238 u108 108),(R (R Z6112 u16 16) u80 80),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3373,(R (R Z7071 u16 16) u80 80),Z3373,Z3373⟩⟩,⟨⟨Z605,Z4814,Z605,Z605⟩,⟨(R u93 Z1486 93),Z5419,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2498 49),Z6286,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3649,(R (R Z7408 u16 16) u80 80),Z3649,Z3649⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34476 ok34476)
