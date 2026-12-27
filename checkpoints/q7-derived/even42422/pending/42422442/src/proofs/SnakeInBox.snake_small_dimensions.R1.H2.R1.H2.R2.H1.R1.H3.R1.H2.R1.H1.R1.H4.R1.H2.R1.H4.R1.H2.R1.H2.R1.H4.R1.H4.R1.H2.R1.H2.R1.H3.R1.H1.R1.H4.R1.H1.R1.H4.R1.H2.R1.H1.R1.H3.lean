import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1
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
private def s34296 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490145) (lf 57349) (lf 57349)) (node (lf 828755251310133384) (lf 1117010363385823299) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 8486466154191170060422) (lf 7527136373262611120182) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1067481769849749676) (lf 828744804203675660) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 4899282953) (lf 85767142006812) (lf 4899282953) (lf 4899282953)) (node (lf 35737416605737) (lf 7896107269240841109532) (lf 35737416605737) (lf 35737416605737)) (node (lf 53331750395977) (lf 1117004865827618892) (lf 53331750395977) (lf 53331750395977)) (node (lf 140204444672183) (lf 140747420860436) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 3556941843) (lf 918841538044854318) (lf 3556941843) (lf 3556941843)) (node (lf 7010591510958326464662) (lf 7084333445201925619756) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16711885015) (lf 90170355744804) (lf 16711885015) (lf 16711885015)) (node (lf 17249018049) (lf 12349374500) (lf 17249018049) (lf 17249018049))) (node (node (lf 303139) (lf 107215269249088) (lf 303139) (lf 303139)) (node (lf 8523358271) (lf 9371765740242601426990) (lf 8523358271) (lf 8523358271)) (node (lf 1892581) (lf 138004547862608) (lf 1892581) (lf 1892581)) (node (lf 3277107) (lf 972886383511928902) (lf 3277107) (lf 3277107)))) (node (node (node (lf 1597579) (lf 3178869) (lf 1597579) (lf 1597579)) (node (lf 59926403964941) (lf 7895963154052764991516) (lf 59926403964941) (lf 59926403964941)) (node (lf 110514274869385) (lf 963870381587415094) (lf 110514274869385) (lf 110514274869385)) (node (lf 17248936173) (lf 140746883989516) (lf 17248936173) (lf 17248936173))) (node (node (lf 1155085) (lf 783718705078321192) (lf 1155085) (lf 1155085)) (node (lf 64324987412517) (lf 9150593952646429409308) (lf 64324987412517) (lf 64324987412517)) (node (lf 14161584277) (lf 9372062999808240975958) (lf 14161584277) (lf 14161584277)) (node (lf 9372058511608756486326) (lf 8707601875600417259542) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 5838659603) (lf 864790095440904244) (lf 5838659603) (lf 5838659603)) (node (lf 864792845495992488) (lf 7084369473998944649260) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 1827019) (lf 16845684774) (lf 1827019) (lf 1827019)) (node (lf 3514795) (lf 101166210220070) (lf 3514795) (lf 3514795))) (node (node (lf 125905692598437) (lf 918844288233209928) (lf 125905692598437) (lf 125905692598437)) (node (lf 175926223028284) (lf 9150503890549486485550) (lf 175926223028284) (lf 175926223028284)) (node (lf 7852630117) (lf 140754334613612) (lf 7852630117) (lf 7852630117)) (node (lf 3375425) (lf 1153040265016705092) (lf 3375425) (lf 3375425)))) (node (node (node (lf 9463472261) (lf 3359103) (lf 9463472261) (lf 9463472261)) (node (lf 1062952877763674252) (lf 7379481341585722294300) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 59928551710733) (lf 918839882334961728) (lf 59928551710733) (lf 59928551710733)) (node (lf 7852679221) (lf 90169483231246) (lf 7852679221) (lf 7852679221))) (node (node (lf 13758734477) (lf 783720904101576748) (lf 13758734477) (lf 13758734477)) (node (lf 103915996881045) (lf 7379508369780556333096) (lf 103915996881045) (lf 103915996881045)) (node (lf 65426915254295) (lf 101165472776204) (lf 65426915254295) (lf 65426915254295)) (node (lf 1153058410315284664) (lf 972878684648833046) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 963870385950048390) (lf 1116991674574110772) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1564843) (lf 8265042159511796252716) (lf 1564843) (lf 1564843)) (node (lf 6510338135) (lf 2056376) (lf 6510338135) (lf 6510338135)) (node (lf 3424537) (lf 9076897053841562697766) (lf 3424537) (lf 3424537))) (node (node (lf 56627600613383) (lf 112161125417036) (lf 56627600613383) (lf 56627600613383)) (node (lf 680003) (lf 8264961099116549947444) (lf 680003) (lf 680003)) (node (lf 7449927719) (lf 9002749773083725561864) (lf 7449927719) (lf 7449927719)) (node (lf 3408201) (lf 1153056757825585222) (lf 3408201) (lf 3408201)))) (node (node (node (lf 2617368583) (lf 810733698323603484) (lf 2617368583) (lf 2617368583)) (node (lf 91277957943850287122169870) (lf 7379517370382741323804) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1062970472097464460) (lf 7896125307828606435400) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 69827109511255) (lf 140747018469390) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 1171597) (lf 1008900880973979692) (lf 1171597) (lf 1171597)) (node (lf 11437512784544503578646) (lf 7896125290236420390952) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 9076770979996205891734) (lf 16845488142) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1720444884026638398) (lf 17181098006) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 156134677913620) (lf 1008906378532118582) (lf 156134677913620) (lf 156134677913620)) (node (lf 4094074909) (lf 9371954890327439704108) (lf 4094074909) (lf 4094074909)) (node (lf 1585320401457315920) (lf 140750642962500) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3260709) (lf 118753162035248) (lf 3260709) (lf 3260709))) (node (node (lf 8486322021408760414342) (lf 117653516173347) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 13758931077) (lf 918833285265195060) (lf 13758931077) (lf 13758931077)) (node (lf 16040943819) (lf 882780299124572168) (lf 16040943819) (lf 16040943819)) (lf 3342675)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195235) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3154485291) (lf 1144031966183538774) (lf 3154485291) (lf 3154485291)) (node (lf 48933166964805) (lf 9150449851752004452406) (lf 48933166964805) (lf 48933166964805)) (node (lf 69826438291535) (lf 7305649320498383061004) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 11342520453) (lf 963856087936163868) (lf 11342520453) (lf 11342520453)) (node (lf 1466419) (lf 918820091125661724) (lf 1466419) (lf 1466419)) (node (lf 1728595) (lf 9371909871923351961676) (lf 1728595) (lf 1728595)) (node (lf 140204310421719) (lf 1062950677062189076) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 3556941829) (lf 963865988708352046) (lf 3556941829) (lf 3556941829)) (node (lf 9076653869361651826838) (lf 7895990184446622285868) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101272265) (lf 891802896575283236) (lf 15101272265) (lf 15101272265)) (node (lf 3187075) (lf 107763145932836) (lf 3187075) (lf 3187075))) (node (node (lf 1351843) (lf 963877535526600768) (lf 1351843) (lf 1351843)) (node (lf 516143) (lf 7896071250339426730030) (lf 516143) (lf 516143)) (node (lf 1876131) (lf 14496784472) (lf 1876131) (lf 1876131)) (node (lf 3391797) (lf 14497022040) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1089541) (lf 3252619) (lf 1089541) (lf 1089541)) (node (lf 59926672416781) (lf 6715389547731715719196) (lf 59926672416781) (lf 59926672416781)) (node (lf 972888033719779464) (lf 8265105215404137693238) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 2097390) (lf 108861046964236) (lf 2097390) (lf 2097390))) (node (node (lf 42334217805837) (lf 864783498371137576) (lf 42334217805837) (lf 42334217805837)) (node (lf 11363716799950764785700) (lf 7084324435803647606824) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 14832672917) (lf 747682759421771784) (lf 14832672917) (lf 14832672917)) (node (lf 1693419988264583256) (lf 9076545764274534137878) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 5838659591) (lf 900827139937992756) (lf 5838659591) (lf 5838659591)) (node (lf 1116998273120764072) (lf 8264961094718503436332) (lf 1116998273120764072) (lf 1116998273120764072)) (node (lf 2056403) (lf 140754334040102) (lf 2056403) (lf 2056403)) (node (lf 3227913) (lf 140748628820006) (lf 3227913) (lf 3227913))) (node (node (lf 99517413499013) (lf 963880277192015939) (lf 99517413499013) (lf 99517413499013)) (node (lf 12953575609) (lf 1116988373153202222) (lf 12953575609) (lf 12953575609)) (node (lf 7852564517) (lf 630578717843881992) (lf 7852564517) (lf 7852564517)) (node (lf 3506497) (lf 972886377069412422) (lf 3506497) (lf 3506497)))) (node (node (node (lf 10000375941) (lf 3473791) (lf 10000375941) (lf 10000375941)) (node (lf 26941189349415) (lf 8264925057125391384604) (lf 26941189349415) (lf 26941189349415)) (node (lf 59928551661581) (lf 9371864829330008408128) (lf 59928551661581) (lf 59928551661581)) (node (lf 13724918087124272316468) (lf 101164599607310) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 7527046286980775231620) (lf 864785697394393132) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 9002857885867424759972) (lf 7896026211044618059816) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 103367511432038939215151174) (lf 85221547048972) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1153058410180837560) (lf 140749837615126) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 5972860937) (lf 864791194952532022) (lf 5972860937) (lf 5972860937)) (node (lf 1466523) (lf 7896125292435443646508) (lf 1466523) (lf 1466523)) (node (lf 6376054863) (lf 891820488761327684) (lf 6376054863) (lf 6376054863)) (node (lf 3473693) (lf 118759604551728) (lf 3473693) (lf 3473693))) (node (node (lf 88859811120685952352403462) (lf 963882483530252364) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1728707) (lf 7527136372163099492404) (lf 1728707) (lf 1728707)) (node (lf 16577847527) (lf 101164196954120) (lf 16577847527) (lf 16577847527)) (node (lf 3359055) (lf 16375513168) (lf 3359055) (lf 3359055)))) (node (node (node (lf 9597689991) (lf 819744752848519196) (lf 9597689991) (lf 9597689991)) (node (lf 105015105872015) (lf 8264961085922410414108) (lf 105015105872015) (lf 105015105872015)) (node (lf 61028331806791) (lf 963880277192065096) (lf 61028331806791) (lf 61028331806791)) (node (lf 69826975260759) (lf 17181032462) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 1204243) (lf 1144008871808360492) (lf 1204243) (lf 1204243)) (node (lf 101717107957911) (lf 963862685006020648) (lf 101717107957911) (lf 101717107957911)) (node (lf 53332287348809) (lf 101165472841748) (lf 53332287348809) (lf 53332287348809)) (node (lf 140204310388959) (lf 7305658340891777351716) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 14832607389) (lf 1144014371850010678) (lf 14832607389) (lf 14832607389)) (node (lf 499741) (lf 7379508373079091216430) (lf 499741) (lf 499741)) (node (lf 193520556769360) (lf 972886381565771846) (lf 193520556769360) (lf 193520556769360)) (node (lf 3227943) (lf 14496235568) (lf 3227943) (lf 3227943))) (node (node (lf 22542605918217) (lf 123156241842254) (lf 22542605918217) (lf 22542605918217)) (node (lf 47834057990151) (lf 9371864822732938641460) (lf 47834057990151) (lf 47834057990151)) (node (lf 7315742765) (lf 108860778528776) (lf 7315742765) (lf 7315742765)) (lf 3490135)))) (node (node (node (node (lf 1335429) (lf 3342691) (lf 1335429) (lf 1335429)) (node (lf 11745468587) (lf 1144037461594194016) (lf 11745468587) (lf 11745468587)) (node (lf 48933166964745) (lf 8265042165009354391606) (lf 48933166964745) (lf 48933166964745)) (node (lf 17114718443) (lf 1153011673955860492) (lf 17114718443) (lf 17114718443))) (node (node (lf 1006739467) (lf 1008913529384468508) (lf 1006739467) (lf 1006739467)) (node (lf 12282405043) (lf 9371864809538799108124) (lf 12282405043) (lf 12282405043)) (node (lf 1761491) (lf 1008923970718318670) (lf 1761491) (lf 1761491)) (node (lf 140204310323383) (lf 9932767252) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 12147925139) (lf 1008901984982138926) (lf 12147925139) (lf 12147925139)) (node (lf 136901614297269) (lf 7084360466799689891884) (lf 136901614297269) (lf 136901614297269)) (node (lf 1117015867454570696) (lf 1130533259848810532) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 3260675) (lf 118758262374436) (lf 3260675) (lf 3260675))) (node (node (lf 1351717) (lf 1008913531800387648) (lf 1351717) (lf 1351717)) (node (lf 12953575599) (lf 7527172397661583638574) (lf 12953575599) (lf 12953575599)) (node (lf 1892515) (lf 16846258284) (lf 1892515) (lf 1892515)) (node (lf 3424567) (lf 1108019661100728436) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4630585349) (lf 3187075) (lf 4630585349) (lf 4630585349)) (node (lf 130303739125925) (lf 774704903049543708) (lf 130303739125925) (lf 130303739125925)) (node (lf 1663051) (lf 9371954895824997842998) (lf 1663051) (lf 1663051)) (node (lf 7986896979) (lf 140746884251660) (lf 7986896979) (lf 7986896979))) (node (node (lf 11610988683) (lf 918841537642201128) (lf 11610988683) (lf 11610988683)) (node (lf 99517816152213) (lf 7895981175048344272936) (lf 99517816152213) (lf 99517816152213)) (node (lf 1098999269854691476) (lf 16845438984) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 141303956299993) (lf 82468741185558) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 5838921751) (lf 107214463942708) (lf 5838921751) (lf 5838921751)) (node (lf 417835) (lf 864785691690139692) (lf 417835) (lf 417835)) (node (lf 9224371956932425629850) (lf 2056240) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3195149) (lf 107763280150566) (lf 3195149) (lf 3195149))) (node (node (lf 8412526040113757855906) (lf 1008916280780783688) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 141300197728441) (lf 9371909855430677545006) (lf 141300197728441) (lf 141300197728441)) (node (lf 15906676901) (lf 81372987424776) (lf 15906676901) (lf 15906676901)) (node (lf 3195205) (lf 8781623065464292442182) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13221666949) (lf 112163272884259) (lf 13221666949) (lf 13221666949)) (node (lf 61026184060967) (lf 7084360458003596869660) (lf 61026184060967) (lf 61026184060967)) (node (lf 112713566560397) (lf 1144019866924728384) (lf 112713566560397) (lf 112713566560397)) (node (lf 16712114405) (lf 12349194254) (lf 16712114405) (lf 16712114405))) (node (node (lf 3154239495) (lf 900827139401121836) (lf 3154239495) (lf 3154239495)) (node (lf 9002857885867424645268) (lf 8265006128515753967656) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 119311441649815) (lf 1130533258238197772) (lf 119311441649815) (lf 119311441649815)) (node (lf 25502318700) (lf 108861718052886) (lf 25502318700) (lf 25502318700))) (node (node (lf 1261056275651919880) (lf 918834384642424867) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 2056347) (lf 963864884029276204) (lf 2056347) (lf 2056347)) (node (lf 778319) (lf 972885282054144068) (lf 778319) (lf 778319)) (node (lf 3408159) (lf 135252279214128) (lf 3408159) (lf 3408159))) (node (node (lf 100616656707719) (lf 1008918479804039244) (lf 100616656707719) (lf 100616656707719)) (node (lf 11953940559313576148996) (lf 9150449850652492824628) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16577781927) (lf 1098953083654111240) (lf 16577781927) (lf 16577781927)) (node (lf 3211601) (lf 129756868477016) (lf 3211601) (lf 3211601)))) (node (node (node (lf 10134610055) (lf 878307490923020316) (lf 10134610055) (lf 10134610055)) (node (lf 1071961176664260774) (lf 7527136358968959959068) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 61028197523471) (lf 8265105225299742343240) (lf 61028197523471) (lf 61028197523471)) (node (lf 69826975031351) (lf 738671705970737172) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 5570224147) (lf 878300895061114926) (lf 5570224147) (lf 5570224147)) (node (lf 101717107859607) (lf 8265105207707556298792) (lf 101717107859607) (lf 101717107859607)) (node (lf 5973401673) (lf 10403086356) (lf 5973401673) (lf 5973401673)) (node (lf 9445881521099197104318) (lf 101166076002340) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 157236471513110) (lf 900825483422752832) (lf 157236471513110) (lf 157236471513110)) (node (lf 12685058221) (lf 8264952088618760306734) (lf 12685058221) (lf 12685058221)) (node (lf 17248821469) (lf 1130533262130511942) (lf 17248821469) (lf 17248821469)) (node (lf 3244331) (lf 2097200) (lf 3244331) (lf 3244331))) (node (node (lf 1333091880732491784) (lf 136350381572174) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 98531217821735768159698950) (lf 1144013269854961716) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13429720636300764741676) (lf 118756383326216) (lf 13429720636300764741676) (lf 13429720636300764741676)) (lf 3440987)))) (node (node (node (node (lf 1335431) (lf 3260783) (lf 1335431) (lf 1335431)) (node (lf 15772016811) (lf 1144050653250650179) (lf 15772016811) (lf 15772016811)) (node (lf 48933703852041) (lf 7896125297933001785398) (lf 48933703852041) (lf 48933703852041)) (node (lf 17114718383) (lf 76971183046668) (lf 17114718383) (lf 17114718383))) (node (node (lf 11476770955) (lf 1144003926019784732) (lf 11476770955) (lf 11476770955)) (node (lf 16308953267) (lf 1144000075715428380) (lf 16308953267) (lf 16308953267)) (node (lf 14430134419) (lf 1144037459110920270) (lf 14430134419) (lf 14430134419)) (node (lf 9372063017957968363702) (lf 738672805482364950) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 12147925125) (lf 1144009973803499566) (lf 12147925125) (lf 12147925125)) (node (lf 106115288703145) (lf 7896017206044386557996) (lf 106115288703145) (lf 106115288703145)) (node (lf 1810635) (lf 882796796832153638) (lf 1810635) (lf 1810635)) (node (lf 3416479) (lf 17181212708) (lf 3416479) (lf 3416479))) (node (node (lf 88255274414891845003001860) (lf 1116999922857476160) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 17114325167) (lf 9150485876150976970798) (lf 17114325167) (lf 17114325167)) (node (lf 1990851) (lf 16846323828) (lf 1990851) (lf 1990851)) (node (lf 3440955) (lf 1153030369411907652) (lf 3440955) (lf 3440955)))) (node (node (node (lf 2483200005) (lf 3416479) (lf 2483200005) (lf 2483200005)) (node (lf 130304812884109) (lf 9371720694350722990108) (lf 130304812884109) (lf 130304812884109)) (node (lf 13758980235) (lf 7896107289032050409536) (lf 13758980235) (lf 13758980235)) (node (lf 16577880243) (lf 17181016076) (lf 16577880243) (lf 16577880243))) (node (node (lf 11610988677) (lf 1008913530189774888) (lf 11610988677) (lf 11610988677)) (node (lf 134702859493557) (lf 7379481348182792060968) (lf 134702859493557) (lf 134702859493557)) (node (lf 1761367) (lf 738675560435449868) (lf 1761367) (lf 1761367)) (node (lf 141303956283577) (lf 140747555078166) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 117657878806662) (lf 1008905279020367907) (lf 117657878806662) (lf 117657878806662)) (node (lf 1548459) (lf 9371810775139363586092) (lf 1548459) (lf 1548459)) (node (lf 1810637) (lf 17181925424) (lf 1810637) (lf 1810637)) (node (lf 3211535) (lf 118758396592166) (lf 3211535) (lf 3211535))) (node (node (lf 1368103) (lf 1144024267454660680) (lf 1368103) (lf 1368103)) (node (lf 1597507) (lf 7084369478396991160372) (lf 1597507) (lf 1597507)) (node (lf 1099008066820014244) (lf 738665108900970504) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3162439) (lf 134153707094086) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1543577607) (lf 878296495806578716) (lf 1543577607) (lf 1543577607)) (node (lf 61026049810447) (lf 8264952078723155656732) (lf 61026049810447) (lf 61026049810447)) (node (lf 130305886822541) (lf 9150593972437638709312) (lf 130305886822541) (lf 130305886822541)) (node (lf 1117027414004498612) (lf 108861181181966) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 11745222795) (lf 963864884028997667) (lf 11745222795) (lf 11745222795)) (node (lf 65424633258007) (lf 7896107275837910876200) (lf 65424633258007) (lf 65424633258007)) (node (lf 135804116066455) (lf 882790748645785614) (lf 135804116066455) (lf 135804116066455)) (node (lf 208914994790460) (lf 140747555340310) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 1269907) (lf 107214598160438) (lf 1269907) (lf 1269907)) (node (lf 4362575917) (lf 8265105209906579554348) (lf 4362575917) (lf 4362575917)) (node (lf 17114587351) (lf 1062957274601717828) (lf 17114587351) (lf 17114587351)) (node (lf 3522847) (lf 108857020432432) (lf 3522847) (lf 3522847))) (node (node (lf 127005338427527) (lf 1117004870861127756) (lf 127005338427527) (lf 127005338427527)) (node (lf 112713432342661) (lf 7896107282434980642868) (lf 112713432342661) (lf 112713432342661)) (node (lf 7449960523) (lf 972878683709308936) (lf 7449960523) (lf 7449960523)) (node (lf 3195219) (lf 17181638744) (lf 3195219) (lf 3195219)))) (node (node (node (lf 13355901063) (lf 918823944650850332) (lf 13355901063) (lf 13355901063)) (node (lf 8781505959233624260750) (lf 9150449837458353291292) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 100949364644899552838074382) (lf 9371954905720602493000) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 136905775538391) (lf 101165002260500) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 14161207443) (lf 864786796906020910) (lf 14161207443) (lf 14161207443)) (node (lf 135801968418983) (lf 9371954888128416448552) (lf 135801968418983) (lf 135801968418983)) (node (lf 8120967257) (lf 1130522263792844822) (lf 8120967257) (lf 8120967257)) (node (lf 141304358969537) (lf 1098968476816900132) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 1843357) (lf 918841539252813888) (lf 1843357) (lf 1843357)) (node (lf 1564735) (lf 7527091332868290822190) (lf 1564735) (lf 1564735)) (node (lf 876647) (lf 138003205521488) (lf 876647) (lf 876647)) (node (lf 3506479) (lf 140753998102576) (lf 3506479) (lf 3506479))) (node (node (lf 101716168319113) (lf 1008923970718318659) (lf 101716168319113) (lf 101716168319113)) (node (lf 127008023044231) (lf 9150593965840568942644) (lf 127008023044231) (lf 127008023044231)) (node (lf 15906676941) (lf 666609713886167052) (lf 15906676941) (lf 15906676941)) (lf 3318163))))) (node (node (node (node (node (lf 90117) (lf 3514795) (lf 90117) (lf 90117)) (node (lf 101166412513416) (lf 1117010368419266646) (lf 101166412513416) (lf 101166412513416)) (node (lf 1035945575395639430) (lf 864791189248278582) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1957999) (lf 7969669056758351577100) (lf 1957999) (lf 1957999))) (node (node (lf 9740205152082650513412) (lf 107212853329948) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1369121227842879528) (lf 8265042150715703230492) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 12396644407632502292552) (lf 1144026463994495052) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 136905775440087) (lf 891813891221798932) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 29139004465171) (lf 95668451000366) (lf 29139004465171) (lf 29139004465171)) (node (lf 9076653869361651925158) (lf 7379481350381815316524) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123709622509769) (lf 137999715532836) (lf 123709622509769) (lf 123709622509769)) (node (lf 17248821441) (lf 1062950678135930916) (lf 17248821441) (lf 17248821441))) (node (node (lf 319523) (lf 963875879145439267) (lf 319523) (lf 319523)) (node (lf 4228309039) (lf 7379562416274619760686) (lf 4228309039) (lf 4228309039)) (node (lf 1925349) (lf 138005219033168) (lf 1925349) (lf 1925349)) (node (lf 3309875) (lf 13289062470) (lf 3309875) (lf 3309875)))) (node (node (node (lf 1335443) (lf 3277173) (lf 1335443) (lf 1335443)) (node (lf 33538393350181) (lf 8264898035527627112476) (lf 33538393350181) (lf 33538393350181)) (node (lf 119310502125705) (lf 1008906378532208694) (lf 119310502125705) (lf 119310502125705)) (node (lf 17181819116) (lf 12349177868) (lf 17181819116) (lf 17181819116))) (node (node (lf 24740957888523) (lf 878297596123529256) (lf 24740957888523) (lf 24740957888523)) (node (lf 64324987412501) (lf 9371954881531346681884) (lf 64324987412501) (lf 64324987412501)) (node (lf 16443449541) (lf 9372063005305799114848) (lf 16443449541) (lf 16443449541)) (node (lf 2039929) (lf 9076536757075279380502) (lf 2039929) (lf 2039929))) (node (node (lf 188423) (lf 864790088998453300) (lf 188423) (lf 188423)) (node (lf 1116998273120780468) (lf 7527091331768779194412) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 2056415) (lf 1071947981182058534) (lf 2056415) (lf 2056415)) (node (lf 3547567) (lf 972868784883105830) (lf 3547567) (lf 3547567))) (node (node (lf 99517145063557) (lf 109962102161480) (lf 99517145063557) (lf 99517145063557)) (node (lf 1441187619047702576) (lf 9371864819434403758126) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 7315693637) (lf 1108016360619688046) (lf 7315693637) (lf 7315693637)) (node (lf 3408193) (lf 134153572876356) (lf 3408193) (lf 3408193)))) (node (node (node (lf 10000343173) (lf 3383707) (lf 10000343173) (lf 10000343173)) (node (lf 8707709974640019669132) (lf 7527055294175667142684) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 59928820162629) (lf 7896125303430559924288) (lf 59928820162629) (lf 59928820162629)) (node (lf 8121131109) (lf 1153011674090078222) (lf 8121131109) (lf 8121131109))) (node (node (lf 95118293049477) (lf 810742494416699427) (lf 95118293049477) (lf 95118293049477)) (node (lf 134702859460757) (lf 7896017203845363302440) (lf 134702859460757) (lf 134702859460757)) (node (lf 47834326425623) (lf 138001058463756) (lf 47834326425623) (lf 47834326425623)) (node (lf 9445854497302812229816) (lf 12349259798) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1543675913) (lf 1144013272338382900) (lf 1543675913) (lf 1543675913)) (node (lf 1564827) (lf 9150485875051465343020) (lf 1564827) (lf 1564827)) (node (lf 6510338127) (lf 129754721378412) (lf 6510338127) (lf 6510338127)) (node (lf 3375389) (lf 1153055656166457382) (lf 3375389) (lf 3375389))) (node (node (lf 88858040197222780681601030) (lf 112163272900684) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1614019) (lf 9150404814656219037748) (lf 1614019) (lf 1614019)) (node (lf 7986798663) (lf 7231871349203642138632) (lf 7986798663) (lf 7986798663)) (node (lf 3457353) (lf 14496235600) (lf 3457353) (lf 3457353)))) (node (node (node (lf 4764852231) (lf 810737553593761820) (lf 4764852231) (lf 4764852231)) (node (lf 91277957943849737030778894) (lf 7527091322972686172188) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 8707854107422429315212) (lf 8265060189303468556360) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 69827109511223) (lf 118756785979406) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 1171593) (lf 1008913530458210348) (lf 1171593) (lf 1171593)) (node (lf 11437512780695877238806) (lf 8265060171711282511912) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 9076798002144061472918) (lf 140754333843470) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 14093884494345342271550) (lf 1153052356557783062) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 156134677913612) (lf 1008913531129298998) (lf 156134677913612) (lf 156134677913612)) (node (lf 499765) (lf 9372062976718496792620) (lf 499765) (lf 499765)) (node (lf 1585320401457315920) (lf 140754334285892) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3309861) (lf 655408) (lf 3309861) (lf 3309861))) (node (node (lf 8486322024707295297670) (lf 117658683621454) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8412634141899923931268) (lf 7896125296833490157620) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16040943787) (lf 107761266884616) (lf 16040943787) (lf 16040943787)) (lf 3359063)))) (node (node (node (node (lf 1106053) (lf 3228003) (lf 1106053) (lf 1106053)) (node (lf 3020251147) (lf 1117015863829921888) (lf 3020251147) (lf 3020251147)) (node (lf 40136939708425) (lf 9371810780636921724982) (lf 40136939708425) (lf 40136939708425)) (node (lf 69826438291503) (lf 7969732107153134878732) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 13490004101) (lf 1008892084880695324) (lf 13490004101) (lf 13490004101)) (node (lf 3691421747) (lf 7896125283639350624284) (lf 3691421747) (lf 3691421747)) (node (lf 7718232147) (lf 9150593979034708475980) (lf 7718232147) (lf 7718232147)) (node (lf 140204310421687) (lf 140749837598740) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 29139004465157) (lf 963865983540813870) (lf 29139004465157) (lf 29139004465157)) (node (lf 9076653868811560468630) (lf 8264925065921484406828) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16711950553) (lf 11007123492) (lf 16711950553) (lf 16711950553)) (node (lf 3195139) (lf 108862657576996) (lf 3195139) (lf 3195139))) (node (node (lf 1368227) (lf 1008911876090232867) (lf 1368227) (lf 1368227)) (node (lf 8523341871) (lf 8265006131814288850990) (lf 8523341871) (lf 8523341871)) (node (lf 1925351) (lf 16846094424) (lf 1925351) (lf 1925351)) (node (lf 3424565) (lf 1108004267937939544) (lf 3424565) (lf 3424565)))) (node (node (node (lf 872488965) (lf 3277175) (lf 872488965) (lf 872488965)) (node (lf 59926403915789) (lf 7084324429206577840156) (lf 59926403915789) (lf 59926403915789)) (node (lf 110514207752328) (lf 9150548930943806783542) (lf 110514207752328) (lf 110514207752328)) (node (lf 2097388) (lf 8707754992490189996044) (lf 2097388) (lf 2097388))) (node (node (lf 9887797112474035109892) (lf 864783491928686632) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 11363716799950764785684) (lf 7379472340983537303592) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 16443285653) (lf 85221278351368) (lf 16443285653) (lf 16443285653)) (node (lf 206716307161176) (lf 1153012774138593302) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 5838921751) (lf 918833290969448500) (lf 5838921751) (lf 5838921751)) (node (lf 516157) (lf 9371765739143089799212) (lf 516157) (lf 516157)) (node (lf 1728667) (lf 138001863180336) (lf 1728667) (lf 1728667)) (node (lf 3293449) (lf 891813892429758502) (lf 3293449) (lf 3293449))) (node (node (lf 125906229502117) (lf 963880284506996808) (lf 125906229502117) (lf 125906229502117)) (node (lf 141300197744825) (lf 1144009971320078382) (lf 141300197744825) (lf 141300197744825)) (node (lf 6778560549) (lf 6124985639985762959368) (lf 6778560549) (lf 6778560549)) (node (lf 3522881) (lf 13288210502) (lf 3522881) (lf 3522881)))) (node (node (node (lf 11074117765) (lf 3506559) (lf 11074117765) (lf 11074117765)) (node (lf 26941189349391) (lf 9150368772665060474908) (lf 26941189349391) (lf 26941189349391)) (node (lf 12249124497688531386436) (lf 963875879145553984) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 16712114419) (lf 972855590743572494) (lf 16712114419) (lf 16712114419))) (node (node (lf 1171471) (lf 864785690951942188) (lf 1171471) (lf 1171471)) (node (lf 9002857885867424759956) (lf 8264961092519480180776) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 103366625961301253300994070) (lf 10403020812) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 2089211) (lf 107762206408726) (lf 2089211) (lf 2089211))) (node (node (lf 153933104447496) (lf 864791188510081078) (lf 153933104447496) (lf 153933104447496)) (node (lf 2056371) (lf 8265060173910305767468) (lf 2056371) (lf 2056371)) (node (lf 8523604055) (lf 1130512371275055172) (lf 8523604055) (lf 8523604055)) (node (lf 3490077) (lf 1507376) (lf 3490077) (lf 3490077))) (node (node (lf 100617059377319) (lf 1008918473160097827) (lf 100617059377319) (lf 100617059377319)) (node (lf 1613893) (lf 864790089736650804) (lf 1613893) (lf 1613893)) (node (lf 16040911047) (lf 74772159791112) (lf 16040911047) (lf 16040911047)) (node (lf 3408207) (lf 2097232) (lf 3408207) (lf 3408207)))) (node (node (node (lf 10134560903) (lf 878301993364799516) (lf 10134560903) (lf 10134560903)) (node (lf 131404458746023) (lf 9150404801462079504412) (lf 131404458746023) (lf 131404458746023)) (node (lf 44535523106831) (lf 1008916274136858696) (lf 44535523106831) (lf 44535523106831)) (node (lf 69826975260727) (lf 6051207677487115059220) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 1543675923) (lf 1144021519279570988) (lf 1543675923) (lf 1543675923)) (node (lf 135802102669491) (lf 1008898681950814248) (lf 135802102669491) (lf 135802102669491)) (node (lf 66526963769431) (lf 138001058529300) (lf 66526963769431) (lf 66526963769431)) (node (lf 9445881521099734106334) (lf 91270471270436) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 8117414155484147122316) (lf 1144014369366499382) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12953559221) (lf 7527082325669036064814) (lf 12953559221) (lf 12953559221)) (node (lf 15101321433) (lf 1130522267014070342) (lf 15101321433) (lf 15101321433)) (node (lf 3309863) (lf 1062968266563715120) (lf 3309863) (lf 3309863))) (node (node (lf 26940786663433) (lf 123151745400899) (lf 26940786663433) (lf 26940786663433)) (node (lf 98530627489893313900199942) (lf 963869282075787316) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7315693645) (lf 1153030365385375752) (lf 7315693645) (lf 7315693645)) (lf 3539287)))) (node (node (node (node (lf 1597573) (lf 3195245) (lf 1597573) (lf 1597573)) (node (lf 11611234443) (lf 1144037459110920259) (lf 11611234443) (lf 11611234443)) (node (lf 48933703852101) (lf 9150485880549023481910) (lf 48933703852101) (lf 48933703852101)) (node (lf 16040943791) (lf 747674507178983436) (lf 16040943791) (lf 16040943791))) (node (node (lf 5033271307) (lf 1116982328255512604) (lf 5033271307) (lf 5033271307)) (node (lf 12148170899) (lf 963856087936253980) (lf 12148170899) (lf 12148170899)) (node (lf 1990867) (lf 1117010363385823310) (lf 1990867) (lf 1990867)) (node (lf 140204310192311) (lf 1107966880113098772) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 99516339626117) (lf 1008901980485607470) (lf 99516339626117) (lf 99516339626117)) (node (lf 106115288719529) (lf 7379508371979579588652) (lf 106115288719529) (lf 106115288719529)) (node (lf 190221820510282) (lf 1130537657895387172) (lf 190221820510282) (lf 190221820510282)) (node (lf 3293443) (lf 8707836070477622345764) (lf 3293443) (lf 3293443))) (node (node (lf 29140078370853) (lf 1116998268757737507) (lf 29140078370853) (lf 29140078370853)) (node (lf 17114341567) (lf 900815588220796974) (lf 17114341567) (lf 17114341567)) (node (lf 1990891) (lf 15973179502) (lf 1990891) (lf 1990891)) (node (lf 3506487) (lf 140753864425588) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1409392645) (lf 3219847) (lf 1409392645) (lf 1409392645)) (node (lf 130303739125901) (lf 7895981168451274506268) (lf 130303739125901) (lf 130303739125901)) (node (lf 5302231115) (lf 9372062982216054931510) (lf 5302231115) (lf 5302231115)) (node (lf 16577896691) (lf 118756651761676) (lf 16577896691) (lf 16577896691))) (node (node (lf 13758472331) (lf 92369916117032) (lf 13758472331) (lf 13758472331)) (node (lf 134702322573461) (lf 8264916056523206393896) (lf 134702322573461) (lf 134702322573461)) (node (lf 1098997070428668052) (lf 698136016963354636) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 141303956299961) (lf 972859988790083606) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 118209782145171) (lf 963869282075574307) (lf 118209782145171) (lf 118209782145171)) (node (lf 1414164371881738282) (lf 7896071249239915102252) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 1843421) (lf 138004547862576) (lf 1843421) (lf 1843421)) (node (lf 3244301) (lf 108862791794726) (lf 3244301) (lf 3244301))) (node (node (lf 8412490009117514285188) (lf 1117002669690388552) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 17248559293) (lf 9150593962542034059310) (lf 17248559293) (lf 17248559293)) (node (lf 16443547845) (lf 675614714117668872) (lf 16443547845) (lf 16443547845)) (node (lf 3227973) (lf 1153040265150922822) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13221798021) (lf 136350381572163) (lf 13221798021) (lf 13221798021)) (node (lf 61026184060943) (lf 7379508363183486566428) (lf 61026184060943) (lf 61026184060943)) (node (lf 130305886871693) (lf 8265105220901695832128) (lf 130305886871693) (lf 130305886871693)) (node (lf 136905641205941) (lf 107761669537806) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 5301723143) (lf 918828892922937388) (lf 5301723143) (lf 5301723143)) (node (lf 1499191) (lf 9371810772940340330536) (lf 1499191) (lf 1499191)) (node (lf 135804250415255) (lf 1071941932861472780) (lf 135804250415255) (lf 135804250415255)) (node (lf 208914994790460) (lf 972859988790345750) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 153937533648904) (lf 918834384642531382) (lf 153937533648904) (lf 153937533648904)) (node (lf 9224227824150015983770) (lf 1008900880974069804) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1040479) (lf 1130522266879852612) (lf 1040479) (lf 1040479)) (node (lf 3440927) (lf 17181376560) (lf 3440927) (lf 3440927))) (node (node (lf 127005875314855) (lf 1117004865827602467) (lf 127005875314855) (lf 127005875314855)) (node (lf 11953940561512599404548) (lf 9371810779537410097204) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 15503777959) (lf 140746615554056) (lf 15503777959) (lf 15503777959)) (node (lf 3244369) (lf 130856380121176) (lf 3244369) (lf 3244369)))) (node (node (node (lf 11208351879) (lf 900809546141335580) (lf 11208351879) (lf 11208351879)) (node (lf 1071952929991475342) (lf 864776895597117468) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 100949364644900102929465414) (lf 9150548940839411433544) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 113038991888536552793096246) (lf 828752501322055700) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 10134659219) (lf 819750793317302307) (lf 10134659219) (lf 10134659219)) (node (lf 135802102669479) (lf 9150548923247225389096) (lf 135802102669479) (lf 135802102669479)) (node (lf 8120901719) (lf 16845537300) (lf 8120901719) (lf 8120901719)) (node (lf 9408965512754617893054) (lf 891802890870849572) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 157236471513102) (lf 900827140743299136) (lf 157236471513102) (lf 157236471513102)) (node (lf 12685058205) (lf 9150395804158429397038) (lf 12685058205) (lf 12685058205)) (node (lf 17248821465) (lf 140750777180230) (lf 17248821465) (lf 17248821465)) (node (lf 3457325) (lf 140753461166128) (lf 3457325) (lf 3457325))) (node (node (lf 101716168335525) (lf 136352529055822) (lf 101716168335525) (lf 101716168335525)) (node (lf 127008023060679) (lf 8265105214304626065460) (lf 127008023060679) (lf 127008023060679)) (node (lf 15906726093) (lf 134149546344456) (lf 15906726093) (lf 15906726093)) (lf 3473755)))) (node (node (node (node (lf 1597575) (lf 3285391) (lf 1597575) (lf 1597575)) (node (lf 8633859947400709554314) (lf 6420223628153316507676) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12101460473106039095364) (lf 8265060179407863906358) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 140203773485231) (lf 972854491231944716) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 13624254603) (lf 1144000075715338268) (lf 13624254603) (lf 13624254603)) (node (lf 16308920467) (lf 8265105201110486532124) (lf 16308920467) (lf 16308920467)) (node (lf 16309182611) (lf 1144050653250650190) (lf 16309182611) (lf 16309182611)) (node (lf 9372063017957968232630) (lf 828752501456273430) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 810733704834072708) (lf 1144009971319988270) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 136902151184565) (lf 8264952087519248678956) (lf 136902151184565) (lf 136902151184565)) (node (lf 2056413) (lf 1130511269750145062) (lf 2056413) (lf 2056413)) (node (lf 3449251) (lf 1153052357497307172) (lf 3449251) (lf 3449251))) (node (node (lf 88255274414894044026257412) (lf 1144019869408149568) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1581121) (lf 9371846805035894243374) (lf 1581121) (lf 1581121)) (node (lf 1990819) (lf 16510050422) (lf 1990819) (lf 1990819)) (node (lf 3506491) (lf 13153992772) (lf 3506491) (lf 3506491)))) (node (node (node (lf 4630683653) (lf 3441021) (lf 4630683653) (lf 4630683653)) (node (lf 846771849111306380) (lf 6641611578635998052380) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 15772246155) (lf 8265042170506912530496) (lf 15772246155) (lf 15772246155)) (node (lf 9224480056519836713138) (lf 7305586271203111387150) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 13758472325) (lf 1116985077504344104) (lf 13758472325) (lf 13758472325)) (node (lf 101716973625493) (lf 7527055300772736909352) (lf 101716973625493) (lf 101716973625493)) (node (lf 65426915254355) (lf 1130493675819008012) (lf 65426915254355) (lf 65426915254355)) (node (lf 136905641107641) (lf 882806692101259286) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 117659959222418) (lf 1008905283517022260) (lf 117659959222418) (lf 117659959222418)) (node (lf 1548443) (lf 7527172396562072010796) (lf 1548443) (lf 1548443)) (node (lf 1810589) (lf 12349300816) (lf 1810589) (lf 1810589)) (node (lf 3244303) (lf 8781623047872106397734) (lf 3244303) (lf 3244303))) (node (node (lf 30239724216359) (lf 1144024264971190339) (lf 30239724216359) (lf 30239724216359)) (node (lf 565315) (lf 7379517383576880857140) (lf 565315) (lf 565315)) (node (lf 1892455) (lf 828752500516749320) (lf 1892455) (lf 1892455)) (node (lf 3227975) (lf 135253218738246) (lf 3227975) (lf 3227975)))) (node (node (node (lf 2617319431) (lf 783712100156727324) (lf 2617319431) (lf 2617319431)) (node (lf 61026049777679) (lf 9150395794262824747036) (lf 61026049777679) (lf 61026049777679)) (node (lf 1062970472097464516) (lf 9371954901322555981888) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 2023543) (lf 972855590743834638) (lf 2023543) (lf 2023543))) (node (node (lf 11745222791) (lf 963864889196724268) (lf 11745222791) (lf 11745222791)) (node (lf 65424633159703) (lf 8265042157312772997160) (lf 65424633159703) (lf 65424633159703)) (node (lf 9076798002144061571270) (lf 891797947900542990) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2089087) (lf 118757322850326) (lf 2089087) (lf 2089087))) (node (node (lf 1269899) (lf 963870386754863158) (lf 1269899) (lf 1269899)) (node (lf 4362575901) (lf 9150548925446248644652) (lf 4362575901) (lf 4362575901)) (node (lf 139653010940118) (lf 1130533261996294212) (lf 139653010940118) (lf 139653010940118)) (node (lf 3178789) (lf 13288128560) (lf 3178789) (lf 3178789))) (node (node (lf 6715398561535624495238) (lf 1144026466477916236) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 15369576645) (lf 8265042163909842763828) (lf 15369576645) (lf 15369576645)) (node (lf 16040960235) (lf 12349145096) (lf 16040960235) (lf 16040960235)) (node (lf 3227987) (lf 1153056759033544792) (lf 3227987) (lf 3227987)))) (node (node (node (lf 13356032135) (lf 918820090991370268) (lf 13356032135) (lf 13356032135)) (node (lf 26941189365801) (lf 9371810766343270563868) (lf 26941189365801) (lf 26941189365801)) (node (lf 44535523156041) (lf 9372062992111659581512) (lf 44535523156041) (lf 44535523156041)) (node (lf 136905775538359) (lf 972858889278455828) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 7748434236364146507923) (lf 864786790463569966) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135801968418967) (lf 9372062974519473537064) (lf 135801968418967) (lf 135801968418967)) (node (lf 8120901705) (lf 10403102742) (lf 8120901705) (lf 8120901705)) (node (lf 17249067233) (lf 140748494602276) (lf 17249067233) (lf 17249067233))) (node (node (lf 1843393) (lf 105558351282211) (lf 1843393) (lf 1843393)) (node (lf 4362592311) (lf 7896026214343152943150) (lf 4362592311) (lf 4362592311)) (node (lf 843843) (lf 1269840) (lf 843843) (lf 843843)) (node (lf 3178801) (lf 972885284000301124) (lf 3178801) (lf 3178801))) (node (node (lf 828755251310133384) (lf 1008923977362178134) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1035945575462789314) (lf 9371954894725486215220) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 15906676909) (lf 828743704692031500) (lf 15906676909) (lf 15906676909)) (lf 3375457))))) (node (node (node (node (node (lf 548869) (lf 3539297) (lf 548869) (lf 548869)) (node (lf 101166412497032) (lf 1144031964036055126) (lf 101166412497032) (lf 101166412497032)) (node (lf 1646665) (lf 7896071254737473241142) (lf 1646665) (lf 1646665)) (node (lf 69826438324303) (lf 738667307924226060) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 11342520455) (lf 963856087935901724) (lf 11342520455) (lf 11342520455)) (node (lf 1369129474381430828) (lf 9150485866255372320796) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 1513254010252525640) (lf 8265105227498765598796) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 136905775440055) (lf 101165002522644) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 1946329093) (lf 107214061289518) (lf 1946329093) (lf 1946329093)) (node (lf 9076653869361651925142) (lf 7527055302971760164908) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 136904298930391) (lf 138001058660388) (lf 136904298930391) (lf 136904298930391)) (node (lf 1157564758855778496) (lf 1107986674409717796) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 352291) (lf 963875884313002048) (lf 352291) (lf 352291)) (node (lf 516151) (lf 7527136368864564609070) (lf 516151) (lf 516151)) (node (lf 1990885) (lf 17181139024) (lf 1990885) (lf 1990885)) (node (lf 3326259) (lf 1107994372333289542) (lf 3326259) (lf 3326259)))) (node (node (node (lf 1597587) (lf 3162487) (lf 1597587) (lf 1597587)) (node (lf 26941055082509) (lf 9371702679952213475356) (lf 26941055082509) (lf 26941055082509)) (node (lf 119310502109321) (lf 1116992771199713334) (lf 119310502109321) (lf 119310502109321)) (node (lf 1949932) (lf 1062950676525318156) (lf 1949932) (lf 1949932))) (node (node (lf 42333143932939) (lf 810740302842593320) (lf 42333143932939) (lf 42333143932939)) (node (lf 64324987297813) (lf 9372062967922403770396) (lf 64324987297813) (lf 64324987297813)) (node (lf 14564237461) (lf 738675560167014408) (lf 14564237461) (lf 14564237461)) (node (lf 66528440393817) (lf 747680004737122326) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 450583) (lf 878307492533633076) (lf 450583) (lf 450583)) (node (lf 1116994424628740264) (lf 819749695416352812) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 1826971) (lf 1130537658029604902) (lf 1826971) (lf 1826971)) (node (lf 3178761) (lf 11140464678) (lf 3178761) (lf 3178761))) (node (node (lf 125906229469349) (lf 109964249645128) (lf 125906229469349) (lf 125906229469349)) (node (lf 175926223028272) (lf 963865983540903982) (lf 175926223028272) (lf 175926223028272)) (node (lf 7315693605) (lf 140754334679156) (lf 7315693605) (lf 7315693605)) (node (lf 3440961) (lf 17181474884) (lf 3440961) (lf 3440961)))) (node (node (node (lf 11074084997) (lf 3408255) (lf 11074084997) (lf 11074084997)) (node (lf 1062952877763625100) (lf 783712102304301084) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 44535388872717) (lf 8265060184905422045248) (lf 44535388872717) (lf 44535388872717)) (node (lf 8121131061) (lf 7969741115451901263886) (lf 8121131061) (lf 8121131061))) (node (node (lf 112710479093893) (lf 810742501865848876) (lf 112710479093893) (lf 112710479093893)) (node (lf 134702322458773) (lf 8264952085320225423400) (lf 134702322458773) (lf 134702322458773)) (node (lf 65426781003799) (lf 882790748511567884) (lf 65426781003799) (lf 65426781003799)) (node (lf 1121531563521802424) (lf 1062950677196406806) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 5972877333) (lf 1144013269854871604) (lf 5972877333) (lf 5972877333)) (node (lf 2056383) (lf 9371846803936382615596) (lf 2056383) (lf 2056383)) (node (lf 8523620447) (lf 138004548485228) (lf 8523620447) (lf 8523620447)) (node (lf 3391773) (lf 108863999754288) (lf 3391773) (lf 3391773))) (node (node (lf 88859811084653856798556166) (lf 963882476215304227) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1630403) (lf 9371765743541136310324) (lf 1630403) (lf 1630403)) (node (lf 7986798631) (lf 91268592222216) (lf 7986798631) (lf 7986798631)) (node (lf 3293515) (lf 140751984590928) (lf 3293515) (lf 3293515)))) (node (node (node (lf 4764917767) (lf 810733699330375708) (lf 4764917767) (lf 4764917767)) (node (lf 96218744414351) (lf 819740899323330588) (lf 96218744414351) (lf 96218744414351)) (node (lf 1062970472097415308) (lf 9150503904843137646664) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 66528440279127) (lf 8781623034677966864398) (lf 66528440279127) (lf 66528440279127))) (node (node (lf 1155209) (lf 1116987276527599660) (lf 1155209) (lf 1155209)) (node (lf 11437512784544503480342) (lf 9150503887250951602216) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 9076798001593970114710) (lf 738675560972320788) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141304358953199) (lf 747687701318516772) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 10537312397) (lf 1116992774085738550) (lf 10537312397) (lf 10537312397)) (node (lf 4094009373) (lf 6715425586424339398702) (lf 4094009373) (lf 4094009373)) (node (lf 193520556818520) (lf 108862053679174) (lf 193520556818520) (lf 193520556818520)) (node (lf 3326245) (lf 129749620490288) (lf 3326245) (lf 3326245))) (node (node (lf 1384489) (lf 117653516173379) (lf 1384489) (lf 1384489)) (node (lf 1630279) (lf 8265060178308352278580) (lf 1630279) (lf 1630279)) (node (lf 1941613) (lf 1153029265873731592) (lf 1941613) (lf 1941613)) (lf 3408215)))) (node (node (node (node (lf 1138821) (lf 3260771) (lf 1138821) (lf 1138821)) (node (lf 7181017131) (lf 1117015860944044099) (lf 7181017131) (lf 7181017131)) (node (lf 48933703852103) (lf 900819986267308086) (lf 48933703852103) (lf 48933703852103)) (node (lf 69826438094895) (lf 90169349013516) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 13490266249) (lf 1008895937198424092) (lf 13490266249) (lf 13490266249)) (node (lf 7717953587) (lf 8265060165114212745244) (lf 7717953587) (lf 7717953587)) (node (lf 5839151123) (lf 9371954907919625748556) (lf 5839151123) (lf 5839151123)) (node (lf 135805995245751) (lf 107762072190996) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 99516339626131) (lf 963877534318641198) (lf 99516339626131) (lf 99516339626131)) (node (lf 106115288719541) (lf 9371729710346070769708) (lf 106115288719541) (lf 106115288719541)) (node (lf 16711885001) (lf 16845668388) (lf 16711885001) (lf 16711885001)) (node (lf 3219847) (lf 8707755005684329529380) (lf 3219847) (lf 3219847))) (node (node (lf 1400995) (lf 1008911880586788928) (lf 1400995) (lf 1400995)) (node (lf 1040447) (lf 9150449847353957941294) (lf 1040447) (lf 1040447)) (node (lf 1990887) (lf 1130533263338471512) (lf 1990887) (lf 1990887)) (node (lf 3359031) (lf 15839199340) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1409359877) (lf 3424633) (lf 1409359877) (lf 1409359877)) (node (lf 90673421238059478307651620) (lf 7379472334386467536924) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 118760746303624) (lf 9371909859828724056118) (lf 118760746303624) (lf 118760746303624)) (node (lf 7986913395) (lf 9395896332) (lf 7986913395) (lf 7986913395))) (node (node (lf 9887797121270128132100) (lf 900827139132686376) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 11363716799950764670996) (lf 7527046293573482151976) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 1098999269854691524) (lf 85221278613512) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 141303956300021) (lf 101165136478230) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 3691175955) (lf 918833285130903604) (lf 3691175955) (lf 3691175955)) (node (lf 499763) (lf 7379562415175108132908) (lf 499763) (lf 499763)) (node (lf 2056395) (lf 16844980272) (lf 2056395) (lf 2056395)) (node (lf 3326217) (lf 12349390886) (lf 3326217) (lf 3326217))) (node (node (lf 125906229436549) (lf 1008916274136809507) (lf 125906229436549) (lf 125906229436549)) (node (lf 17248559295) (lf 8265105211006091182126) (lf 17248559295) (lf 17248559295)) (node (lf 16443613413) (lf 666607514862911496) (lf 16443613413) (lf 16443613413)) (node (lf 3547567) (lf 140750776565830) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221601413) (lf 3539327) (lf 13221601413) (lf 13221601413)) (node (lf 61026184060971) (lf 9371729701549977747484) (lf 61026184060971) (lf 61026184060971)) (node (lf 12248998395249496195084) (lf 1008911876090347584) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 136905641320629) (lf 140747018207246) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 3154239499) (lf 878307491996762156) (lf 3154239499) (lf 3154239499)) (node (lf 9002839869819446395028) (lf 864783492666884136) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 103367511432038939215052822) (lf 16845471756) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2056435) (lf 1153029266813255702) (lf 2056435) (lf 2056435))) (node (node (lf 1261056275651919880) (lf 878307492667850806) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 1400987) (lf 9150503889449974857772) (lf 1400987) (lf 1400987)) (node (lf 778327) (lf 107762542051396) (lf 778327) (lf 778327)) (node (lf 3522845) (lf 129754720993328) (lf 3522845) (lf 3522845))) (node (node (lf 96218610196615) (lf 1008918477656555596) (lf 96218610196615) (lf 96218610196615)) (node (lf 11953832472922519257092) (lf 7896071253637961613364) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 16040911015) (lf 972852292208689160) (lf 16040911015) (lf 16040911015)) (node (lf 3457359) (lf 1108016358136594512) (lf 3457359) (lf 3457359)))) (node (node (node (lf 11208302727) (lf 864780749122306076) (lf 11208302727) (lf 11208302727)) (node (lf 131403384938639) (lf 9371765730346996776988) (lf 131403384938639) (lf 131403384938639)) (node (lf 61028331806735) (lf 1117002666804363336) (lf 61028331806735) (lf 61028331806735)) (node (lf 69826975162455) (lf 675621311187435540) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 5570207763) (lf 810743593928343587) (lf 5570207763) (lf 5570207763)) (node (lf 105015777091735) (lf 1116985074618318888) (lf 105015777091735) (lf 105015777091735)) (node (lf 6510288983) (lf 891797948303196180) (lf 6510288983) (lf 6510288983)) (node (lf 9445881521099734106302) (lf 8707610890496253411364) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 157234323701774) (lf 900825483422728227) (lf 157234323701774) (lf 157234323701774)) (node (lf 12953559213) (lf 810743595673223214) (lf 12953559213) (lf 12953559213)) (node (lf 17248821471) (lf 13288824902) (lf 17248821471) (lf 17248821471)) (node (lf 3326247) (lf 1071975465952673840) (lf 3326247) (lf 3326247))) (node (node (lf 26940786647049) (lf 123158389325902) (lf 26940786647049) (lf 26940786647049)) (node (lf 98531217785703672605851654) (lf 1008905279020580916) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7315693613) (lf 9127460872) (lf 7315693613) (lf 7315693613)) (lf 3359067)))) (node (node (node (node (lf 1138823) (lf 3244397) (lf 1138823) (lf 1138823)) (node (lf 15772000427) (lf 1144037463741677664) (lf 15772000427) (lf 15772000427)) (node (lf 44535120437257) (lf 9371846809433940754486) (lf 44535120437257) (lf 44535120437257)) (node (lf 17114718439) (lf 101164465389580) (lf 17114718439) (lf 17114718439))) (node (node (lf 5033287691) (lf 1116978477548462108) (lf 5033287691) (lf 5033287691)) (node (lf 16308936883) (lf 1008892084881047580) (lf 16308936883) (lf 16308936883)) (node (lf 1728659) (lf 1144031961552699470) (lf 1728659) (lf 1728659)) (node (lf 135805189939383) (lf 140747421122580) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 10537312389) (lf 1008913530592428078) (lf 10537312389) (lf 10537312389)) (node (lf 136902151184567) (lf 7527082324569524437036) (lf 136902151184567) (lf 136902151184567)) (node (lf 1827037) (lf 140754334023716) (lf 1827037) (lf 1827037)) (node (lf 3326211) (lf 130852890460196) (lf 3326211) (lf 3326211))) (node (node (lf 55528894275589) (lf 1116998271643877440) (lf 55528894275589) (lf 55528894275589)) (node (lf 12819292335) (lf 7896107279136445759534) (lf 12819292335) (lf 12819292335)) (node (lf 1925315) (lf 16846274670) (lf 1925315) (lf 1925315)) (node (lf 3359035) (lf 891820483728162884) (lf 3359035) (lf 3359035)))) (node (node (node (lf 2483134469) (lf 3375485) (lf 2483134469) (lf 2483134469)) (node (lf 130304812884133) (lf 8264916049926136627228) (lf 130304812884133) (lf 130304812884133)) (node (lf 99740291179273090748661770) (lf 7527172407557188288576) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16443662515) (lf 8707836057283482812428) (lf 16443662515) (lf 16443662515))) (node (node (lf 112710479093899) (lf 107213658636328) (lf 112710479093899) (lf 112710479093899)) (node (lf 103916265447589) (lf 6715398561528040243240) (lf 103916265447589) (lf 103916265447589)) (node (lf 1098999269451923604) (lf 698139315498287116) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 136905775325369) (lf 1098960780235505686) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 118209782145159) (lf 963869287243235380) (lf 118209782145159) (lf 118209782145159)) (node (lf 1564861) (lf 8265006130714777223212) (lf 1564861) (lf 1564861)) (node (lf 15101305037) (lf 138005084799024) (lf 15101305037) (lf 15101305037)) (node (lf 3293453) (lf 11140726822) (lf 3293453) (lf 3293453))) (node (node (lf 8412526037914533249156) (lf 1117002666804314179) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 17248559289) (lf 9371954891426951331886) (lf 17248559289) (lf 17248559289)) (node (lf 16443547813) (lf 828744803935240200) (lf 16443547813) (lf 16443547813)) (node (lf 3293509) (lf 129755660517446) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1105927) (lf 756694358065217564) (lf 1105927) (lf 1105927)) (node (lf 25841409253391) (lf 810733700068573212) (lf 25841409253391) (lf 25841409253391)) (node (lf 130306960629957) (lf 9150548936441364922432) (lf 130306960629957) (lf 130306960629957)) (node (lf 16712114357) (lf 891790796914212878) (lf 16712114357) (lf 16712114357))) (node (node (lf 5301985295) (lf 918841537910636588) (lf 5301985295) (lf 5301985295)) (node (lf 30239992635415) (lf 7527172394363048755240) (lf 30239992635415) (lf 30239992635415)) (node (lf 118211661586583) (lf 140754333827084) (lf 118211661586583) (lf 118211661586583)) (node (lf 25502318652) (lf 10066984982) (lf 25502318652) (lf 25502318652))) (node (node (lf 153937533632520) (lf 918841538581725238) (lf 153937533632520) (lf 153937533632520)) (node (lf 1548349) (lf 1116987273641574444) (lf 1548349) (lf 1548349)) (node (lf 15101321431) (lf 13154607172) (lf 15101321431) (lf 15101321431)) (node (lf 3473695) (lf 13153894448) (lf 3473695) (lf 3473695))) (node (node (lf 100617059360903) (lf 1117004868713644108) (lf 100617059360903) (lf 100617059360903)) (node (lf 13758963909) (lf 7527172400960118521908) (lf 13758963909) (lf 13758963909)) (node (lf 1108016365720617126) (lf 891813890416492552) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3342673) (lf 134154915053656) (lf 3342673) (lf 3342673)))) (node (node (node (lf 13355835527) (lf 900805692213452828) (lf 13355835527) (lf 13355835527)) (node (lf 1071961176664260750) (lf 7896071240443822080028) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 100948774286038799349235726) (lf 9371909869724328706120) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 113039213249465437307715638) (lf 7305649324896429572116) (lf 113039213249465437307715638) (lf 113039213249465437307715638))) (node (node (lf 12013707411) (lf 819750800632234030) (lf 12013707411) (lf 12013707411)) (node (lf 135802102669463) (lf 9371909852132142661672) (lf 135802102669463) (lf 135802102669463)) (node (lf 66526963769417) (lf 101165472858134) (lf 66526963769417) (lf 66526963769417)) (node (lf 17249067257) (lf 972867685371478052) (lf 17249067257) (lf 17249067257))) (node (node (lf 1288081174635397134) (lf 918839888039215168) (lf 1288081174635397134) (lf 1288081174635397134)) (node (lf 12684992669) (lf 9371756733043346669614) (lf 12684992669) (lf 12684992669)) (node (lf 1153045214564942040) (lf 140754334302278) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3359023) (lf 1108019656671526960) (lf 3359023) (lf 3359023))) (node (node (lf 92919941079177) (lf 139646433083459) (lf 92919941079177) (lf 92919941079177)) (node (lf 118210990497927) (lf 9150548929844295155764) (lf 118210990497927) (lf 118210990497927)) (node (lf 15906726061) (lf 135249057988616) (lf 15906726061) (lf 15906726061)) (lf 3490139)))) (node (node (node (node (lf 1204363) (lf 3309935) (lf 1204363) (lf 1204363)) (node (lf 1417261) (lf 6641584557038233780252) (lf 1417261) (lf 1417261)) (node (lf 99135164195684672269221896) (lf 9150503894947532996662) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 140203773452463) (lf 1062926485121531916) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 13624270987) (lf 1144021518205829148) (lf 13624270987) (lf 13624270987)) (node (lf 8929043885775664726162) (lf 9150548916650155622428) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 14564352197) (lf 9150593984532266614870) (lf 14564352197) (lf 14564352197)) (node (lf 9150697582724241866934) (lf 7969732112650693017622) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1237015) (lf 1144021519413788718) (lf 1237015) (lf 1237015)) (node (lf 136901614280873) (lf 9150395803058917769260) (lf 136901614280873) (lf 136901614280873)) (node (lf 1810587) (lf 891803996086911014) (lf 1810587) (lf 1810587)) (node (lf 3457285) (lf 9076897052742051069988) (lf 3457285) (lf 3457285))) (node (node (lf 99517413531813) (lf 1144019866924638272) (lf 99517413531813) (lf 99517413531813)) (node (lf 1441187619047702576) (lf 918829986730311726) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 8929278100447367282850) (lf 16846340214) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3522875) (lf 140750642348100) (lf 3522875) (lf 3522875)))) (node (node (node (lf 4630814725) (lf 3506557) (lf 4630814725) (lf 4630814725)) (node (lf 1062952877763674276) (lf 6715398554930970476572) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1053954476615417994) (lf 9150485886046581620800) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 2007157) (lf 6125057700878335901710) (lf 2007157) (lf 2007157))) (node (node (lf 11611119757) (lf 1144006675268616232) (lf 11611119757) (lf 11611119757)) (node (lf 134702591025317) (lf 783718699374067752) (lf 134702591025317) (lf 134702591025317)) (node (lf 65426915254343) (lf 747682759690207244) (lf 65426915254343) (lf 65426915254343)) (node (lf 141303956054201) (lf 891813891356016662) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 963870385950048390) (lf 1008905279020490804) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 2056381) (lf 900814488709169196) (lf 2056381) (lf 2056381)) (node (lf 14832738461) (lf 16845832272) (lf 14832738461) (lf 14832738461)) (node (lf 3375385) (lf 1153040263003439142) (lf 3375385) (lf 3375385))) (node (node (lf 56628003282983) (lf 1144024269602144328) (lf 56628003282983) (lf 56628003282983)) (node (lf 581699) (lf 7527091336166825705524) (lf 581699) (lf 581699)) (node (lf 7986864231) (lf 90169080578056) (lf 7986864231) (lf 7986864231)) (node (lf 3293511) (lf 17181491270) (lf 3293511) (lf 3293511)))) (node (node (node (lf 4764803079) (lf 783715955829489692) (lf 4764803079) (lf 4764803079)) (node (lf 91276186993368266130636814) (lf 9371756723147742019612) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 990904631520952460) (lf 9372062987713613070400) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 69827109511283) (lf 9530114062) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 95667109314694) (lf 963864884029186092) (lf 95667109314694) (lf 95667109314694)) (node (lf 11437260579116744491030) (lf 9150485872852442087464) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 8191327264458147414166) (lf 1130512367651176462) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1720444884563640414) (lf 1153040261929697302) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 1286173) (lf 963870381587324982) (lf 1286173) (lf 1286173)) (node (lf 532541) (lf 9371909854331165917228) (lf 532541) (lf 532541)) (node (lf 1843297) (lf 1071964473856475204) (lf 1843297) (lf 1843297)) (node (lf 3195173) (lf 1062958370958917680) (lf 3195173) (lf 3195173))) (node (node (lf 8486322024707362447522) (lf 1144026463994478659) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 13490495621) (lf 9150485879449511854132) (lf 13490495621) (lf 13490495621)) (node (lf 15906726091) (lf 1062950676256882696) (lf 15906726091) (lf 15906726091)) (node (lf 3277139) (lf 135255768875116) (lf 3277139) (lf 3277139)))) (node (node (node (lf 1122313) (lf 918841536836894748) (lf 1122313) (lf 1122313)) (node (lf 35737416622125) (lf 7527172387765978988572) (lf 35737416622125) (lf 35737416622125)) (node (lf 53331750412365) (lf 963882476215320652) (lf 53331750412365) (lf 53331750412365)) (node (lf 140204444672231) (lf 1062930883168043028) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 1220629) (lf 878307492130979886) (lf 1220629) (lf 1220629)) (node (lf 135802505322663) (lf 6641611587432091074604) (lf 135802505322663) (lf 135802505322663)) (node (lf 15101272279) (lf 16845553686) (lf 15101272279) (lf 15101272279)) (node (lf 17249067201) (lf 882806693040783396) (lf 17249067201) (lf 17249067201))) (node (node (lf 15033958556) (lf 105564055650368) (lf 15033958556) (lf 15033958556)) (node (lf 4362592303) (lf 8264961095818015064110) (lf 4362592303) (lf 4362592303)) (node (lf 843811) (lf 2056272) (lf 843811) (lf 843811)) (node (lf 3211569) (lf 13154844740) (lf 3211569) (lf 3211569))) (node (node (lf 101166412513444) (lf 1117010363385823267) (lf 101166412513444) (lf 101166412513444)) (node (lf 963880284776317062) (lf 9372062981116543303732) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 15906480301) (lf 6051207673089068548108) (lf 15906480301) (lf 15906480301)) (lf 3408225))))) (node (node (node (node (node (lf 90119) (lf 3162467) (lf 90119) (lf 90119)) (node (lf 1400875) (lf 1144031961552699459) (lf 1400875) (lf 1400875)) (node (lf 44535120453701) (lf 8265006136212335362102) (lf 44535120453701) (lf 44535120453701)) (node (lf 69826438324271) (lf 828752500785184780) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 13490004103) (lf 963859940924637212) (lf 13490004103) (lf 13490004103)) (node (lf 1369129474381414440) (lf 9371846795140289593372) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 1513262256791060552) (lf 9150548943038434689100) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 136905775308983) (lf 972878684514615316) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 3557007381) (lf 963865983540641827) (lf 3557007381) (lf 3557007381)) (node (lf 9076626847213796245654) (lf 783720898397323308) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 136903762043081) (lf 882795697320525860) (lf 136903762043081) (lf 136903762043081)) (node (lf 3162371) (lf 140749837729828) (lf 3162371) (lf 3162371))) (node (node (lf 417827) (lf 963875879145463872) (lf 417827) (lf 417827)) (node (lf 8523341879) (lf 864786791201767470) (lf 8523341879) (lf 8523341879)) (node (lf 1876163) (lf 17181925456) (lf 1876163) (lf 1876163)) (node (lf 3375413) (lf 1507408) (lf 3375413) (lf 3375413)))) (node (node (node (lf 7158066364012550996100) (lf 3211639) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 59926672416805) (lf 6641602571436743295004) (lf 59926672416805) (lf 59926672416805)) (node (lf 118760746303684) (lf 1144014369366589494) (lf 118760746303684) (lf 118760746303684)) (node (lf 17181819116) (lf 107761535320076) (lf 17181819116) (lf 17181819116))) (node (node (lf 42333143932933) (lf 819747502097350696) (lf 42333143932933) (lf 42333143932933)) (node (lf 11363464594523139899412) (lf 6420241649148895789096) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 16443482309) (lf 1130493675550572552) (lf 16443482309) (lf 16443482309)) (node (lf 206716307161204) (lf 828753600967917590) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 712727) (lf 900818892459933748) (lf 712727) (lf 712727)) (node (lf 1116998273120780456) (lf 7896026213243641315372) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 1728715) (lf 1107976778201088038) (lf 1728715) (lf 1728715)) (node (lf 3211529) (lf 1098969576328527910) (lf 3211529) (lf 3211529))) (node (node (lf 125905424130181) (lf 963880277192015907) (lf 125905424130181) (lf 125905424130181)) (node (lf 175926223011888) (lf 1008901980485697582) (lf 175926223011888) (lf 175926223011888)) (node (lf 7852564549) (lf 6051162634893771505672) (lf 7852564549) (lf 7852564549)) (node (lf 3473729) (lf 1153055658179723332) (lf 3473729) (lf 3473729)))) (node (node (node (lf 13221568645) (lf 3441023) (lf 13221568645) (lf 13221568645)) (node (lf 1433647) (lf 7895990175650529263644) (lf 1433647) (lf 1433647)) (node (lf 59928820162573) (lf 9150503900445091135552) (lf 59928820162573) (lf 59928820162573)) (node (lf 7852564533) (lf 1153012773601722382) (lf 7852564533) (lf 7852564533))) (node (node (lf 112711552966797) (lf 819749701120606252) (lf 112711552966797) (lf 112711552966797)) (node (lf 6936804533563976614036) (lf 9371756729744811786280) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 65426780905495) (lf 891797947766325260) (lf 65426780905495) (lf 65426780905495)) (node (lf 1153058410315055288) (lf 1107986673470193686) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 5972877321) (lf 1144021519816441908) (lf 5972877321) (lf 5972877321)) (node (lf 1466539) (lf 918828887218683948) (lf 1466539) (lf 1466539)) (node (lf 794719) (lf 138005085356148) (lf 794719) (lf 794719)) (node (lf 3440925) (lf 12348686384) (lf 3440925) (lf 3440925))) (node (node (lf 88859811120682653817520134) (lf 963882476215304259) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1663171) (lf 7379562419573154644020) (lf 1663171) (lf 1663171)) (node (lf 6912794663) (lf 9002758780282980319240) (lf 6912794663) (lf 6912794663)) (node (lf 3457357) (lf 15972810832) (lf 3457357) (lf 3457357)))) (node (node (node (lf 4765048839) (lf 878300893853155356) (lf 4765048839) (lf 4765048839)) (node (lf 131403384971431) (lf 7896026204447548293148) (lf 131403384971431) (lf 131403384971431)) (node (lf 52232238784583) (lf 9371864833728054919240) (lf 52232238784583) (lf 52232238784583)) (node (lf 66528440148023) (lf 1153040261392826382) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 9530605704) (lf 1144008874291871788) (lf 9530605704) (lf 9530605704)) (node (lf 101717107957927) (lf 9371864816135868874792) (lf 101717107957927) (lf 101717107957927)) (node (lf 1777753) (lf 747682760227078164) (lf 1777753) (lf 1777753)) (node (lf 141304358953183) (lf 828753601907441700) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 14832345229) (lf 1144014369366392867) (lf 14832345229) (lf 14832345229)) (node (lf 499757) (lf 7084360467899201519662) (lf 499757) (lf 499757)) (node (lf 193520556818512) (lf 138001997496390) (lf 193520556818512) (lf 193520556818512)) (node (lf 3162407) (lf 17180524592) (lf 3162407) (lf 3162407))) (node (node (lf 26940786663461) (lf 117660831105102) (lf 26940786663461) (lf 26940786663461)) (node (lf 47834058006599) (lf 9150503893848021368884) (lf 47834058006599) (lf 47834058006599)) (node (lf 7315742797) (lf 891787498379329544) (lf 7315742797) (lf 7315742797)) (lf 3424599)))) (node (node (node (node (lf 1204357) (lf 3309923) (lf 1204357) (lf 1204357)) (node (lf 90068884478223274941366282) (lf 1117015865977405536) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 44535120453641) (lf 7896107283534492270646) (lf 44535120453641) (lf 44535120453641)) (node (lf 13503516619794991923246) (lf 9002749775282748817420) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 900812293645844612) (lf 1008892084880957468) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 92487031301390908245950482) (lf 9150503880653881835548) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 12470512451469747699730) (lf 9372062994310682837068) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 140204310323415) (lf 108861583835156) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 10537312403) (lf 1008901980485435427) (lf 10537312403) (lf 10537312403)) (node (lf 101717107974313) (lf 6715425585324827770924) (lf 101717107974313) (lf 101717107974313)) (node (lf 136904298930377) (lf 1062939682415673380) (lf 136904298930377) (lf 136904298930377)) (node (lf 3227907) (lf 11006509092) (lf 3227907) (lf 3227907))) (node (node (lf 1466531) (lf 1008911876090257472) (lf 1466531) (lf 1466531)) (node (lf 12953575607) (lf 9371810776238875213870) (lf 12953575607) (lf 12953575607)) (node (lf 1892547) (lf 15838961772) (lf 1892547) (lf 1892547)) (node (lf 3408183) (lf 2097336) (lf 3408183) (lf 3408183)))) (node (node (node (lf 2483101701) (lf 3449251) (lf 2483101701) (lf 2483101701)) (node (lf 95119232770189) (lf 7527046286976412385308) (lf 95119232770189) (lf 95119232770189)) (node (lf 118760746287240) (lf 9150593966940080570422) (lf 118760746287240) (lf 118760746287240)) (node (lf 7852679251) (lf 1062926485121794060) (lf 7852679251) (lf 7852679251))) (node (node (lf 10537246859) (lf 918826693899681832) (lf 10537246859) (lf 10537246859)) (node (lf 101716973740197) (lf 774711500119310376) (lf 101716973740197) (lf 101716973740197)) (node (lf 990910679371776148) (lf 10402988040) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 136905775554745) (lf 891795194289455126) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 47832446984211) (lf 918841538447507508) (lf 47832446984211) (lf 47832446984211)) (node (lf 516147) (lf 7527136367765052981292) (lf 516147) (lf 516147)) (node (lf 1663131) (lf 1269808) (lf 1663131) (lf 1663131)) (node (lf 3178765) (lf 1107986674543935526) (lf 3178765) (lf 3178765))) (node (node (lf 6641602578041397330052) (lf 1008916274136809539) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12953559225) (lf 9150548926545760272430) (lf 12953559225) (lf 12953559225)) (node (lf 15906676933) (lf 828743704423596040) (lf 15906676933) (lf 15906676933)) (node (lf 3178821) (lf 118760544075846) (lf 3178821) (lf 3178821)))) (node (node (node (lf 11074183301) (lf 109964249595939) (lf 11074183301) (lf 11074183301)) (node (lf 26941189316623) (lf 6715425576528734748700) (lf 26941189316623) (lf 26941189316623)) (node (lf 130305886871749) (lf 1116998268757852224) (lf 130305886871749) (lf 130305886871749)) (node (lf 16443662517) (lf 891813890819145742) (lf 16443662517) (lf 16443662517))) (node (node (lf 5301723147) (lf 900814494413422636) (lf 5301723147) (lf 5301723147)) (node (lf 9002857884217955877012) (lf 7896071247040891846696) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 103367511432038389123694614) (lf 1062934733606715404) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2056427) (lf 891795194960723990) (lf 2056427) (lf 2056427))) (node (node (lf 153937533648916) (lf 900827140072210486) (lf 153937533648916) (lf 153937533648916)) (node (lf 2056363) (lf 9371864818334892130348) (lf 2056363) (lf 2056363)) (node (lf 8523604047) (lf 138001863278660) (lf 8523604047) (lf 8523604047)) (node (lf 3359007) (lf 130854232637488) (lf 3359007) (lf 3359007))) (node (node (lf 127005338443943) (lf 1008918473160097859) (lf 127005338443943) (lf 127005338443943)) (node (lf 97926681079912863791333380) (lf 8265006135112823734324) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16577781959) (lf 9127198728) (lf 16577781959) (lf 16577781959)) (node (lf 3178833) (lf 140753998102608) (lf 3178833) (lf 3178833)))) (node (node (node (lf 13355786375) (lf 864776894858919964) (lf 13355786375) (lf 13355786375)) (node (lf 855780147877691534) (lf 7379562406379015110684) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 61028197556239) (lf 1144024264971239496) (lf 61028197556239) (lf 61028197556239)) (node (lf 69826975162423) (lf 828744804740546580) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 3422740499) (lf 810743601377476654) (lf 3422740499) (lf 3422740499)) (node (lf 135802505339063) (lf 1144006672785195048) (lf 135802505339063) (lf 135802505339063)) (node (lf 66526426882121) (lf 85222083919892) (lf 66526426882121) (lf 66526426882121)) (node (lf 9445881521099733975230) (lf 9002758795676143108132) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 157236471185422) (lf 900825489529700416) (lf 157236471185422) (lf 157236471185422)) (node (lf 12953559197) (lf 7896017207143898185774) (lf 12953559197) (lf 12953559197)) (node (lf 15101305049) (lf 16845946950) (lf 15101305049) (lf 15101305049)) (node (lf 3457321) (lf 140751984590896) (lf 3457321) (lf 3457321))) (node (node (lf 1333091880732508196) (lf 136347495546915) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 98531217821732469624815622) (lf 1116991671688085556) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7315497005) (lf 140746615816200) (lf 7315497005) (lf 7315497005)) (lf 3391835)))) (node (node (node (node (lf 1204359) (lf 3211631) (lf 1204359) (lf 1204359)) (node (lf 11745452171) (lf 1144050655733727352) (lf 11745452171) (lf 11745452171)) (node (lf 48933166948361) (lf 918834384776822838) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040911023) (lf 891789696731316236) (lf 16040911023) (lf 16040911023))) (node (node (lf 9597722763) (lf 1116999920441557020) (lf 9597722763) (lf 9597722763)) (node (lf 12282388627) (lf 1116978477548552220) (lf 12282388627) (lf 12282388627)) (node (lf 16309215443) (lf 1117015860944044110) (lf 16309215443) (lf 16309215443)) (node (lf 9372063017957968363734) (lf 17181081620) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 12147990677) (lf 1116988376039227438) (lf 12147990677) (lf 12147990677)) (node (lf 136901614297257) (lf 810742496161595436) (lf 136901614297257) (lf 136901614297257)) (node (lf 1810643) (lf 91269867372582) (lf 1810643) (lf 1810643)) (node (lf 3350935) (lf 135250937036836) (lf 3350935) (lf 3350935))) (node (node (lf 88255274378863047984037892) (lf 1116998268757762112) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 17114325175) (lf 8265042160611307880494) (lf 17114325175) (lf 17114325175)) (node (lf 1925283) (lf 16375832692) (lf 1925283) (lf 1925283)) (node (lf 3391803) (lf 108864805060676) (lf 3391803) (lf 3391803)))) (node (node (node (lf 4630618117) (lf 3391869) (lf 4630618117) (lf 4630618117)) (node (lf 130303739076749) (lf 9150359765465805717532) (lf 130303739076749) (lf 130303739076749)) (node (lf 15772262603) (lf 900825483825446976) (lf 15772262603) (lf 15772262603)) (node (lf 16577880275) (lf 1153040261258608652) (lf 16577880275) (lf 16577880275))) (node (node (lf 10537246853) (lf 1008898686447255592) (lf 10537246853) (lf 10537246853)) (node (lf 103916265447573) (lf 7084333443002902364200) (lf 103916265447573) (lf 103916265447573)) (node (lf 1098999269854576788) (lf 1130484879725854732) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 141303956283609) (lf 1107967979624464406) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 100065692762246) (lf 963869282075697204) (lf 100065692762246) (lf 100065692762246)) (node (lf 1548467) (lf 9150449846254446313516) (lf 1548467) (lf 1548467)) (node (lf 15101304989) (lf 17181138992) (lf 15101304989) (lf 15101304989)) (node (lf 3162383) (lf 140748629082150) (lf 3162383) (lf 3162383))) (node (node (lf 8412526040113556504708) (lf 1117002671837872200) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1153027620231151800) (lf 9372062977818008420398) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15369543845) (lf 82472499068936) (lf 15369543845) (lf 15369543845)) (node (lf 3342661) (lf 130855172161606) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1006706695) (lf 774708756574732316) (lf 1006706695) (lf 1006706695)) (node (lf 61026049810471) (lf 7896017197248293535772) (lf 61026049810471) (lf 61026049810471)) (node (lf 121509793800333) (lf 9371909865326282195008) (lf 121509793800333) (lf 121509793800333)) (node (lf 16443547829) (lf 7969885230639977381902) (lf 16443547829) (lf 16443547829))) (node (node (lf 9961593105863866925062) (lf 107213927071788) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 65424633258023) (lf 900812289685913640) (lf 65424633258023) (lf 65424633258023)) (node (lf 122609976533143) (lf 738675560569667598) (lf 122609976533143) (lf 122609976533143)) (node (lf 25502253116) (lf 1107967979624726550) (lf 25502253116) (lf 25502253116))) (node (node (lf 1286299) (lf 100060793061411) (lf 1286299) (lf 1286299)) (node (lf 4362575925) (lf 1144008871808450604) (lf 4362575925) (lf 4362575925)) (node (lf 17114603743) (lf 16845930564) (lf 17114603743) (lf 17114603743)) (node (lf 3490079) (lf 140750642249776) (lf 3490079) (lf 3490079))) (node (node (lf 127005875364007) (lf 1117004865827602499) (lf 127005875364007) (lf 127005875364007)) (node (lf 125907840344261) (lf 900818886755680308) (lf 125907840344261) (lf 125907840344261)) (node (lf 7449976939) (lf 101164197216264) (lf 7449976939) (lf 7449976939)) (node (lf 3162451) (lf 135254426697816) (lf 3162451) (lf 3162451)))) (node (node (node (lf 11208417415) (lf 900827138327379996) (lf 11208417415) (lf 11208417415)) (node (lf 1071961176664227982) (lf 8265006121918684200988) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 100949364644900102929465358) (lf 9150593976835685220424) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 140204444672243) (lf 90169885884436) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 12013723795) (lf 864786790262095907) (lf 12013723795) (lf 12013723795)) (node (lf 100617327796375) (lf 9150593959243499175976) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510288969) (lf 138001058545686) (lf 6510288969) (lf 6510288969)) (node (lf 141304358969569) (lf 11006246948) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 1581213) (lf 918839882200670272) (lf 1581213) (lf 1581213)) (node (lf 864795044384964764) (lf 7084369475098456277038) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 843877) (lf 118757658394704) (lf 843877) (lf 843877)) (node (lf 3457327) (lf 140753863868464) (lf 3457327) (lf 3457327))) (node (node (lf 101716168335497) (lf 139651063988302) (lf 101716168335497) (lf 101716168335497)) (node (lf 127007083520135) (lf 9371909858729212428340) (lf 127007083520135) (lf 127007083520135)) (node (lf 130307900154029) (lf 17180983304) (lf 130307900154029) (lf 130307900154029)) (lf 3539291)))) (node (node (node (node (lf 1335435) (lf 3482023) (lf 1335435) (lf 1335435)) (node (lf 26941055131685) (lf 7379454319987958022172) (lf 26941055131685) (lf 26941055131685)) (node (lf 119310502125765) (lf 9371864823832450269238) (lf 119310502125765) (lf 119310502125765)) (node (lf 1144045712696983726) (lf 1098955282677366796) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 7453250302387237781643) (lf 774711505823563816) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1482805) (lf 9371909845535072895004) (lf 1482805) (lf 1482805)) (node (lf 16443400389) (lf 9371954913417183887446) (lf 16443400389) (lf 16443400389)) (node (lf 9372063017957162926262) (lf 90170020102166) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 188435) (lf 819754099167117364) (lf 188435) (lf 188435)) (node (lf 136902151184553) (lf 9371756731943835041836) (lf 136902151184553) (lf 136902151184553)) (node (lf 1827027) (lf 11141341222) (lf 1827027) (lf 1827027)) (node (lf 3482023) (lf 1153055656032239652) (lf 3482023) (lf 3482023))) (node (node (lf 95119098552453) (lf 1144021520621748288) (lf 95119098552453) (lf 95119098552453)) (node (lf 1441187619047702576) (lf 8265060175009817395246) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1876069) (lf 2097403) (lf 1876069) (lf 1876069)) (node (lf 3350935) (lf 118760409858116) (lf 3350935) (lf 3350935)))) (node (node (node (lf 78582687194285503361908741) (lf 3539325) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 1062944631225090188) (lf 7084333436405832597532) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1679437) (lf 9371846814931498893376) (lf 1679437) (lf 1679437)) (node (lf 8121131123) (lf 7305649321597894688782) (lf 8121131123) (lf 8121131123))) (node (node (lf 13758603405) (lf 1144021519011135528) (lf 13758603405) (lf 13758603405)) (node (lf 134702591025301) (lf 8264925063722461151272) (lf 134702591025301) (lf 134702591025301)) (node (lf 48934106488855) (lf 137998104920076) (lf 48934106488855) (lf 48934106488855)) (node (lf 1153058410315284696) (lf 101165136740374) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 117659959222406) (lf 1008913530995081268) (lf 117659959222406) (lf 117659959222406)) (node (lf 1564851) (lf 7896107278036934131756) (lf 1564851) (lf 1564851)) (node (lf 1826911) (lf 1507483) (lf 1826911) (lf 1826911)) (node (lf 3408153) (lf 17181229094) (lf 3408153) (lf 3408153))) (node (node (lf 30239321546759) (lf 112155421147171) (lf 30239321546759) (lf 30239321546759)) (node (lf 614467) (lf 819754093462863924) (lf 614467) (lf 614467)) (node (lf 7449927751) (lf 8707601867903835865096) (lf 7449927751) (lf 7449927751)) (node (lf 3342663) (lf 1153055658313941062) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1543626759) (lf 878297595318222876) (lf 1543626759) (lf 1543626759)) (node (lf 91277957943850287122169894) (lf 7084369465202851627036) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1062962225558880396) (lf 918844280381472840) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 69827109511271) (lf 1107963581578215438) (lf 69827109511271) (lf 69827109511271))) (node (node (lf 9597722761) (lf 1008900885470511148) (lf 9597722761) (lf 9597722761)) (node (lf 11437512784544503578662) (lf 9371846801737359360040) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 9076798002144061571222) (lf 10403037198) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1720444884563509310) (lf 135249997512726) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 1279055281468375052) (lf 1008906383028650038) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 4094074925) (lf 9150593961442522431532) (lf 4094074925) (lf 4094074925)) (node (lf 53332690018385) (lf 1130534361507938372) (lf 53332690018385) (lf 53332690018385)) (node (lf 3227941) (lf 140750776483888) (lf 3227941) (lf 3227941))) (node (node (lf 8486285992611741450374) (lf 1144026468625399884) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15369609413) (lf 9371846808334429126708) (lf 15369609413) (lf 15369609413)) (node (lf 15906726059) (lf 1107986672530669576) (lf 15906726059) (lf 15906726059)) (node (lf 3293523) (lf 1153056760912593012) (lf 3293523) (lf 3293523)))) (node (node (node (lf 2751537159) (lf 89620667285532) (lf 2751537159) (lf 2751537159)) (node (lf 35737416622121) (lf 900805692616146972) (lf 35737416622121) (lf 35737416622121)) (node (lf 53331750412361) (lf 1008918473160114252) (lf 53331750412361) (lf 53331750412361)) (node (lf 140204444672215) (lf 1098959680723877908) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 1946329107) (lf 918829992434565166) (lf 1946329107) (lf 1946329107)) (node (lf 135801968320663) (lf 6715398563727063498796) (lf 135801968320663) (lf 135801968320663)) (node (lf 14564384969) (lf 747687708499165220) (lf 14564384969) (lf 14564384969)) (node (lf 17249018081) (lf 891813892295540772) (lf 17249018081) (lf 17249018081))) (node (node (lf 1335331) (lf 105558351306816) (lf 1335331) (lf 1335331)) (node (lf 532543) (lf 9150404811357684154414) (lf 532543) (lf 532543)) (node (lf 106994141370981130044981282) (lf 129752774836304) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3244337) (lf 108863999836230) (lf 3244337) (lf 3244337))) (node (node (lf 92919873962120) (lf 1117010366271782998) (lf 92919873962120) (lf 92919873962120)) (node (lf 1035937878814244998) (lf 7379562420672666271798) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 130307497500845) (lf 675616913140924428) (lf 130307497500845) (lf 130307497500845)) (lf 3440993))))))
set_option maxRecDepth 524288 in
private def p34296 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x44427ffc3951ffd1d2e3a5833310061e6a0f0c1f700da062c85585cd04ce09ac0f0511b8762446a87ec06d03ee43f23b6c79f0ed945362b9862aa29710e423041e183c20b9c1a951458b9245128a4c4b90275451e2ac906ea09b062c17f904ca213062c17985d103b943f60c5910889531af487e44a1895212821e8c3bb07a1071e0c181c6a28b1b9434b41e380ee062c17f81e2a287059408d5033831640ca87ac5330ae91fc60c190f48fcf144c3f3882f0fe140ce1789032a28301d420151098ba2442289fc2f1027544f603d903c9013183c2bf88171066202289dc539096141d62a29074902720cc4095139808e023a39bc8310e6d44de3b38282a26b03741238282a267007406e51318086023a3cac8430f2a0cca880c18303d64402395c0830b8e0ef4396872b0f3e1fe43df876b07de04ac881512f8c661a5a896c5bf08e20fb2895c18b206544a687480d6896f1a1c18344b38966145c25b512786da08ea892c68709c1448e1f6912181ae1cec3dd511f8a4e148426d50a3868e09ba3b3d0a30ecd44762c28696a2230f0c0269110a2370adc19442f589a60bd409d5119857e0ca288bc2f5064d44562eb85f0a227163c2c88026a1f70ef416d90ef22061ef687d87bca22311641f1445788ae1144298510f8cee167217ec05d21fd0be617c82fd06a5443641988090afd442e0c581e0904b20c4412510985e60782883c3bb00620f42882c7450ea142a610c83528f6342a43d851038306171c0e35101849e071287fc3bd0b8612f41f750fd8ae6144287dc7f90ed543e62e486a121ef164c30f50f584a20712271c3bb0b4e0f42270c4e10a3e138a827c07b209d43ce24884dea1e318cc2d9859ca1df170c26383eea1db1fe4395430980d6023a183c307067e0c22875c61f0dea1bba874c7690e7720a439d50e7801e002c09b50e5801604e21fdc3c507f50b460d18119059b0b4419b82cca1c715141c690e18dbe437e7f58170a06701ec81950dd86ba0d9c588413f8a3614541cb86ee827704fc00b813aa1b71a0425350d98312012c0d7508186fe151c84050d781e6046a3b9c81f0ee543562db81b68943128429850d38c661962868c61f0c49433e17782eb85d60d4a866c3950601432e0798138832f060401a822b032d432608b82caa18f176c30050c581e6025c013469f8d961c1234dc69b0b1a1a7a0f1c5d103c5430e1c89040a18321343cec3330f5a1e7285fc2e1217b211c3c8c82f0f2142ee249863aa17306341098026a14b017485250b78032167285ac5c707db0ef41f650b3877a019c1f747618ec2208e40d8822a1630a441a950af831617342ce50ad8f561c9284fc40f213d42ae0fb85cd00da077a3aec0830eba42a641987268eff20a43bf50a390621dea84fd09f2146020a853d09b0f9d42961de83ed0f73020c3dc90a390621c92850c21104dd427e1de81830ece1ee40e3866707dd20de1be839e8e3320dc38c87fd0ac920b61ad83a08e371c6c416509d86ba1b4a1e7c3bb079d426e41887b8a1331474297845ca12f06040cb509586c61b4a849c7330ebd4246219844ca10342042b2508f8a720f5422e508d8d96156434986eea1171bb41798276a1130e140928170a10f0e2406a8172a0cb0df4832508586ce17bc36b50838ace42061d1907f9002200c3d4507d87261bc283dd02d0ea51c360c480450b6a0af40fc81b48e170024386870aa0f3178421e50778d9619dc377851f0c7541d62b390738dc241c642087fa8e8320bc3a0506f87321bca253c3970dd9127e24f84a70a6141b614c8352a0d714e423050698caa1b12833c291060541961ae83a2a0c7007409c506181e604f2379c6cb0de5417e1e1818900a6009a82ec4910a61416e108823aa0b316dc02983e2a05f20cc3ae476581ea0d4a38bc7170ec9027e0ad809e8e9f40bc3a743fd878a0ff21ffc3c507fd413e1e2904ea0af151c2a88b52a08b41143a750558c0609d223ac47520a71c7c3aa50518d96078c2e685d10de5413e2e983fea09b17440f0504b8316078a824c0f7026d411e0798136a08b210c3fd5043822a043c0135041842209d281fc539095d100e1e28402a07b0f142e98402a077062c2e981e2a07314d422e5037892212d2399c8290e651f2642187c8902b20a440a503590661ec2819c5d303c11f8e42187e28f9b1d143fe471f8e3e1f32818cff10ff940be42188348fd3200c3f4502d8e361f9a3dac7b50ff21d8a815c36d203140a63c5882f0e8d1bb636586eca04f19141b186d4a04b1e2c417883aa04708441385021874e20f280fc0a10bca406280ec8411069404e1b0901284f30c2c1a38278a03706340c78352a03308441205017887214c280ac33904e1404e32286d4a0230dec403500f9fee0e82806c7a30e8b20e43a2500b9fee0e7a804c19d200f0dc411d478990721e22802c3c7079214c2801c0fd0c7a12c2800c3c50b9601e41ff4fff85223ff6108837106a53fee322839f1ff31b4c7fbcff10f45201e14582e08f5720c43b347238e461eaa384c709100e15fa3bbc81f0eed1dd642187749feb03cc0134ff3892212c27f8c839106d3fbe3d08fed90861d3a7f5c84b0eaf200c3ab4841908621027f4c0a104813f9e19b83029fcb0dc411e47219082210c3d043a78e421d2a1d2c3a706560e927f1c35b02c13f862a3837f02e1) (ReplayFast.packedGroup 6 0x16ac8c051af808a06ca7fac0711fe946b63ae9180a267091c16984b9226508ce0398232a26701c48998140a35701d48a7413d80e604f28d4c04b0365469e02580e6a34b01dc178910aa347013c2da82c5036946863f284c8a33f026c83c519d8f460e828cdc77f050540ce0f99032a333134420f880aa32f10fc1e751958576046a8c9c5a923011fc62e087f0a3230aec0da51858b560f3a828c5ab20a116fe2df802b2309463e1488304a31b0f44396c7b70e5a020a8c5c083231342b40e251878b7e461623490a4a307174c0ef512980c244a28c0c035044a425a8bfc5b5036945f61488395060945ee28a84dea2f30114047517786e240628bac0c108bd45ce036808ea2cb011411f515f8b6e06d2720c341048138362db81b288cb01140d7445f88be1464232481f8b8e019c1288469103d1db62fe8624846709b42e6904a827b09b440d412f825e390204cc2330bbe0262097cf0f025e10143b6813d084a3c24031846b1fce039470650ff871e0eda7f3c037088a3a7a78bc5651e2b1f143fe4e9f890a1f443e7903521363f9a09ec76d00c63c3c235813d00da04bc2028f111dee02340728e0d0122457c78a85cd03be442c12380d70e761eec1f590ff097e3c5c17f8e9ea2bf018c8968253224140f614882c68edb1db47854eeb853242ea407c2190b391efe26086728edb04f4036903c87630ae41d883288437178c04cc099043504f67208eeb025e101409e8f0f22be1efc3b685c700c63bdc12781c9101e049474f413d9dd63c3c0978f0b080a1084072806f1dee093c030813d1e123834048844522c945c62ae817c901f203c0e4516f872e0d4a8b6c125184145ae03590caa2d3172c2014e778fb21d0a73ac533095d20ae030882a8d5b18cc35691448953176c3fa413d88da100c2e58f14825f04bc036813d1d3e39d404780431e0239dc2548f189cef3c440a28e769ceb39d40975167822203ea8b2c0d70e6e458e3e78484825f3904097813d1e1e42d474f8f0b1dd6017c8b2915f0f7e04943b681c9049e3bda894c09122c520ce12781c4825f3904097806d10163c3c41980471cea023a408c5c7049e2042406c33506151c3e89480d6825f42d4406813d1e1e20cc74f805f1dd6060c8b280e51c1a3bdc7858091049e0ef423580d70e761eec3b483f1039204bc3878033094a39da8b2c5c71e15458e1278828901b3c3c85a880ca2c315dc1e751298e761c3a880c53921f712bc878c52708b943be3e987b2a1d30f8c2d984b0a16b01bc1fe509f8872027a13cc39504f142461a3830aa11740d41e65051888a0f3a7f3c3cf0aee0fb209ec13d001e3ba60358138906720cc785413d80d604f40474e7583ee3c0239cc7a10741114604d845120f104f60f2806b07fa3c3c7208f0103ee039409e846b1e1504f67208ef7027a38f477587391c1938fe2e584008f7b1ef488148439fce0eda39cc24f0122171c414413d9c7e38240488ee91de6093c030873901ae03cc39d813d0ed20b4c0e148398d9218cc3634833880e3c2240fc81f216920c62d783e28e733bcc71f8ee91cea38240c1824f00c200cc04880d70e721cec3b481c3038a0b4c2bd813d01d21c2a417c0af004d20ae8af85c7049e207a414c0d721d20712406c80d1e21207e3df876d0389206e2e681de902344a40e4480f85a604ea406c40d1e15202e2e984009007171484f4801872e422a3fcc18b20a11fde02d91008feb0f0c87847f380ce43ea3f7c3bd21dd1eb623e9090833706040cd4199830206621e6c3bb07990f4e1dd83d28393060c0e441c38306070a1f7c3bd07dd07160c181c487d70ef41f543f1877a0fc23acc7ad0eb11d363d6874c8faf200c3eb479f9006200238ec79f0e391c563cf87148e5b1e7c39647858ff21e1221ac7f908691c4e3fc87128e6b1fe439a403f903e00fa3e3c81f0f8d1f0e40f87c28edf207c3b7478b905e1e2a3e2c8390f891dc641c87708fb3210c3ec478d90861e323c1c81b0f051c4640d87108fdb206c415420f9052083a3e9c8290fa51e6641987988e6320cc398479790621e5a383c8310e0d15fe408857e8fc3203c2bf47df901a15fa3eec80b0afd144e3fb85128fb71fcc28947d98fda144a3ebc7f50a251f163f78512891f1f84247479b8fb6123a3ccc7d9091d1e5e3eb848e8f0b1f7c24747838fba123a21ac7c508690cce3cd83328f031e6419947718f2e0cca147c783051d1c763c2828e8e231e04147420f8ee2083a01fc71d007d002638880088e1f1c3c00447078e0e0022389c71300111c5638a8008a2bf171c033846b07d945762e583faa25b018c896510380ce440a17ec41105f943560c490d4a157062c85550bb8d9a42ea0cbc5a5032d42d603390b4a0f30f1c83c50878aa2421a83ec6cb20f903ee0ac80fa8c771b3431d421b831a086a375c6cb0dd51bbe36586ee8de31b2c37841df8316077a0eec18b03b910f61e3843c82d7055c0b541b7831206da0dac189036906c60c481b0836706240d941db8316076a200c3c508010a760c7829c835f06240d7515b86d21b521f1c3c307c5413603b904ca11b0e5c846503b80f640ea82cc3c320b138f603180671c7945661a383410605455e013858f03bd455624884da856707dc819424585660d4a11fc23f067209128a9c42107fd454603783fea29f172c1ff51118b5e)) (q (ReplayFast.packedGroup 6 0x29f66658caf1af635b4394840f0a5e05640ab851d02b64144685818920be11742158a7d16762684013804f035233c40838bd4a0a31ca402e840f0056056c0f685bf010646b46c987270aee1cc45568cdf231603741368d1e8e530174207802b02b2056c2228d5520be342c0f68225010646b439485770efe4294235913519bd40ce9518caf2066056c0ac83c50316009c0288cf1028633ec8cc92aca06734bc6bd8caf1996056c0ac83c52546062c01380291aaa4144685804f19e246c40ad8159078a062c0138029199635ec8288d0b206634fa8d8c14319f5414620a9051236142b604190ad0fe141463da9050a5470f94697815902b6332c6578d7b1a3e00ac0f5805b255e364c9528d5520be342c07392a3235a15dc8c552a580b607ac0158445082a020c3938725206a1eac1e785770fee07149528cdea55f016c0f5802b02b2056c12887f10ed21dac3bf90ed0506020c11284151a16417c6aa52ad829236226bfcd7f19f5424e84980aca5570c4416552a9805e00ac65c51b183da46c2953c7ab0fee337a3dcc05d0f720bf2952c24719894a868d580e69b47164c3004d2780a2435a691cd230b9a17246934d239b461744691529d8bb642ba889c1a9047533be2b983b502f933b60ac815b2225339e2c58600834f34bc0d38d8e99cb011c02184ae955b024405641a786760d3412081a70c4a4a746578ccb155a011c6aa4aad8a3a14bc02384630086011411485a308924a7c6728cef0112022c5568b3b03ce101c6738ced0b9a4a3c0ef529f808a055c5178029020e0f4c3db87170336342a94ecccb253a4a7c297851d08c201f431281a706760d3412080e7019608a403e815b0c564a8c59d92a1085e139c2b98b4b20ae03749358619071a2d3a951c405235635b2950c3dd16754a7e297851d08c208a403e81a706760d3412083e5253a35ec2078b3b07ba10aa94ec4471af533a60838ce88a57147429584b4a53701f4073529981c609d28cdd19b0ebd35fe17890e69993151c935476784a2170402d82830ece0712662c15b01b9069e0d38d2e995305640ad8d7e834f363c19d834d048214bc0ac851d02b6069c11382291972062482f802708c633141e28587198e06cc6548cc9080e268494bc08d0855462e0ad80dd048e462a6bfc1b30312161c01341a786760d341208d8f034e147429784631952234a667c37f0741234e0ac815b11a623540134ca99952111c2218cc4995333242248d4c834f0cec1a68241199e05640ad83c320be009c6bf9295113e023444f85970b22166c0ac815b034d329665281e703da32a2652ccff03d6329294acd0b03ce347a6bfc15b02b20f0c01385890a5e147423083e29ab30ffc6a1c42103fd343e04681fe999f14bc0ac851d02b6062c01383c30b0e118c94a8ccf1ab2343c0d981f31a8535661e18d59044a23542228d7ea52b147429783c308c64a5428e852f0786118c11388d5252e33142218cc8a52f0f0c94b52958b0e0f0c94a822911aa4a5e22484471a994a5665c81b303e63302949c12702dd4a460548162834f07fc0c48027034e1672947c61707fd4a362f985f90b394a2e1e483c509b94a262d785ad09594a1e80786d6a50b073c2ea52838f221e92940c18d031609ba93fc5450f8949f624884e4a4f7085c13a527987860f1c22d52778a8a47248388564a4eb15042a28c56a3930e1c8e452738f9a1592938c7cd0acd49be1f98426818b03140b5526d8a4e148426f526b82e649a68228564a4cf3e6c6f6840b1f5549960e58272a4c716042c592618c02189292fc67f04ef1564377427384ee0d0413951efa3de421292ec1cb060d496e37d92598c32494292bc1cb24ab456413852538e46144a928c3990de1493e2e881dca49b126407d524b8a2e137a924c38d0aa61b82923c55920f949161af8193055947d607e91f4a183198c14590c10dbd490e10f82a6a4831b8c91fcfeb02e941560659054a47b1de4130523b80ee076a0d8c5b1036148e634086eea46f1dc43c782dc8ef31d5c3bc425d83760972812d025055148d60e58270a4670a2c15451c98a8a4722918c5ef0db148be198821f055148b637a922b8c32436a914c32f0555489e0ea90cca44b17ec2fa859ca403152c900522387021b7a906c6452419487e05c921ea44308441cc8274a43f02c4013521d833a07ea90dc291059548662908460a017402c36a52178cb6485608e8306a427154c8e55211873e3fdc36b520f8a4e1182906c28b23b90b7e0dc82dea3bb0d8c8ee86d4a4171e443a952098b9a0772903c619073209c40398274a40b125407d4f2583d23c92901c1d501b609ba900c6610dbd47fe2a880d502e947f611d91fb8b6206d28fcc3690bca1b5a8fbc49109b947d631e82caa3e710cc23b51f180e6009a8f7c83d0f3e15828f6c1f922f147ae2fe80c10481414e8298476a3d30e3436f91e79fd605ca8f2c5cf07f5478e2f28240a3c3183437051df820e05828eed0250555476e7f89026a3b30b3c8ebc34704794756050815ea3a7153c8e551d1a0b212b28e7c3e70999473633886dea3970e1c8e4c6630dbd471e1458794a37f46fc0a547e98fd2212a8e2c5cf22a1470e2da81b0a38310f429851bf8e8a1cfa8dec051106146ee02781aea373047432d8304a36f072c13751b5836206bc2c0800b03bd46ce03c83fca363) (ReplayFast.packedGroup 6 0x1c406e452b8a5635a46b284131a9114ae2958d51081a3532295c409080e35da02cc8a300b201bc66d40599ada01646578d2f0a560d341a18d7b19b601b40348cdf04de422c23580851579228e02c8cae8fdf03940fd472b82b2056c45088a3004d14be69d8cc71b0912a600d90b687a303840d3405980b214bc6c784052222355420a8d7a80b314bc2958d2f0952355401880591a3e0f446b687ef0b8e016c041872b254e1c923f7c0591a3e016c2978d2f09523554018807d0a56363c3f780831a161c9c2d88cab046e06dc81a8203057a138c6cb43d180b2347c02d852f1a5e12a46aa80310a56363c0ab815b07a2002c03a87ef19be020c68587270e4a08dc81a87ab019220cc21f916087a30f14297815902b60f4468587f78312012c01343d18a5e016468f8d2f0a56016c2548d550062020c39390350b560f4202cc52f1a5e23fc1e28cd70fee34fc02c8d7e8fef14bc69784a91aaa23fc1e28cd70096342c2d587f691ff12a46aa80310a56363c0ab815b1ada017447f8d0b046e012c064843f010635ec3939035079e03842bb8cdf08d6429247fc4a91aaa16ac02e87f7806214ac8c647ef895235542d580310a56055c0ad808310521c9c10e9035232e0322254c52b1b1e05640ab815b0786013422c91110192087411b8d0b005e1fdc68f818b19ae009c6b6805500e601dc0418cdf19f61c9c392902f2136425c89687ef0b52364c6cd8d2309511fde017807d00b6020c3938725205e1eac84b85770b521fdc0e28d9719be091c2518cbd08591cae02d800b0052462a297c52b034e4a6c039852f11fe33bc0d380551a5e332c68f8d93005642b2297c1a700161cac015852f19811cae29581a700aa23fc94d807300e2363c3108d7319b2347c3958cfa895312a46cb4cef9ada33662078d7a91ff069c03e807501cd14ae6c781e50a5633642d88cab034e002c69f81b5057623fc03b91b119e1336669781ed1a1514ae2958cae9957012c66c4ca5994a345c68081e9195533b622c80c899b316c411b81b28a5734fc295800b0082069a1a4c15902b60d22295c52b19b2336e07281a699b301b494a8d2e8a5707942d881b5036608dc29581a7010e17f4418452b85761c342954cd782b2056c0c5807b004d331e0ab8cee905316ac01e875d8eba425a2e0c25b0b8211b4414412d83061eac0e281c30af604b43834cc58aa605ca65ec075198932e687783ce9953013c6544cb58a1215d2659c3690dad2f561ad8a7da10e27067f783a0934701ec8c149058f460e723b9c7730f4d240e846861e91ff347c0f58d2e9167154c9098feb211116fe20785be8f6b094489b87f08e5319fc26d452f82b2055c01692a9232a32d21a4c5870b12009a0d3c34911fe40cc0d343498e520d240c588d31a5e05640ad8ccb0a5e07940fa87b5078a22ca3dacd551a1635b42228037044a16ac84b84070f6a0f3a297c3490a5e1474394818b11a6117447f813d1a5e332c1a681590676056c6aa844512060f140138045008608ec6858cf1044a16ac94f490399be234c6aa815902b635b4203846b1386240c62f48ff8a5e1ca41a4851d0316234c22e88ff06760d340fa823b034e02244d148ff9af61ca41a4834d068624140228ced11fd2416697872906922414297851d0316234c22e81a7069a0cec11d89a31382174c04583fe938314bc28e845d13822d1c6aa84451995270653e89c1088a022c59d84071ad927066a484691ab9268e0ac815b004e161c2ca8600920b08744828045195124164828cca9207022c01348ffa532077a467c44517a90d2668e8d2f211634bc4678343069a09bc1a4833b20a208ec394815712061644460885d044a02a468488ff22a64262481cd7b1a5e233c1a1834d04de0d2419d905104761ca429781590a3a056c469845d19b6009c94a8903120b0894685490381122a9a469c15902b60f0c0238026919f0d0c1a6826f069241446bd87291a5e331c65e8cb31972079c12783c502b2056c4678ced004e0ffc04688a0919f14bc28e804708ba022c0448abd157211ec55d4349a0a235ec3948d2f069a05641a1815b120a34741378349197a32cc65c81e708d6093c55e890311670224013434986860d3468e826f0a5e241419d9051047635ec3948d2f0a3a0d24459845d19b2111446788d3044a022c59d48d399fe38f466b85c708d602441279122919f05640ad802711a6341c4e048b386860d34137834902b2056c0238027252a22cc04688cf1a0e268a459c89f1166341e112846b19ad0d260ac815b080e33640238349004d33666838cd91a320894235824f160d0d2619d8349081a342c6c484a3094a08946cb8cf1059e0a9446249059a3a0d34297851d078611746bd8d2f06862412828cd7b0e5234bc297834d02b20d0c28e815b0312417c022845d004e336c68e890584de4144482908b9a3e093c66f490592022414222846b19b1414665e8cb308d6093c4824d1d81c61ca266dc3c50e5234bc6638d49088a038c1e28d1d069a0d0c1378cdb049e2402819c6211b09334e071826e8e5334bc819872894fb29f46634bd5880e00dc2428fe70fa2001c398c731015929f62348cd28e5314bc0ac851d02b6332c6578d7b1ada00ac207805d0e5229f41128d0b0312417c22e842b1aaa2684013804f19e2422c393808303d6050c68f8d7f1a7d))) (q (q (ReplayFast.packedGroup 6 0xb1c9af81b2a6f719c4371464d8522194c3269136a1531b3c85450cd84ca43329bcc49109fe4dde29c83d509594dd6420933f070a3fb44208cc505b2032c3ca820704e94dce2f292dca6e314e49a642d9870e154c6c782d902e14aae36692aaa6df09d4137905d8b9a442a3f4c53920b9031629e8373018913263f484c8a6db1264298536b84563bc29b4c35907454d9e3a993658e82053a9b1c9cd13a2009a864c65521914d6e32a853b26b546a69af91a9058d4d8641a86d6a373154c1c68fed108246e291cc39724714d7e16385b505954d7632d84e4a6b7045c9a652dda5ba1d429acc7570665052e3a9874102954d5e301935590961b8a9a9c1fd040a01b4825535190961d5c68b534f9082363a9a6c5011fe54d2e3408304a6933fdc8ad53478a72116a0a6c7470e8205329a2c3930dfa0eda998c74d26614d0e294851b095d3c9680683a09b9f3bdc7928dcea63b0dc40d4931ca1c3196c08e90e0a68307ac796533f8c064922959d2b30ea54cf61b48160a67718f41645339892e19e432692c0a1bf0e342a990df24914c661c69318a66f0a4418042778cb609da990c0a126414cd674081431d714cce7f69314a5eb0da497a5331907e1b62997c06b026d4c3e1a3823aa17b42f4987532d8ba201cc0ef532b8eae212c6c753298a9a0e346b6813121bd4c9e1c59200a37f0da48df8160a64b0ac41a953238f1a1d0a990c3a721154c7e148868106054c76020823aa633084413790230196180c98c8cc4a637482492786eca6333fac9245317824a0b828f8c53b23e14c562a99088a627111c36b41dba49e40ec0ed807709c14c1e14892ef1ffe1b34983531186f60e82987c12b0ce20b8a8eac0fd23a91d863b08648a61b0d1c167530b86ba1b52984c6930de54c1e1488fff072a1b3c89b53058b921a82981c19d047d187630e906ea603194c0d282cca5ff17f411f51e18a9e478297ec1cb06054bee8d8884ca373363c8dc8170a5f3063c95b52f784220e6430c8ccb255e17448115055a492415466252f58dae408484552f38bca45da90cc51524314bc6367821506a54bbe1b881ab25db194c16452eb8c061892974c6f521b54b9e3a786d899e3179431e8cf0a5cb06740fe52e3840e08f2970c0a120d54b7e1448794a5bb3fc436b52db82b20a4c7fe52d986d24b640b040c58226031296cd02122b54b5e31e86d4a5ab35fc3a852bb80ee077a95ac10d0226009a254c39705221bd495d90db0d024ad484686110c2a0c0c18284a9215e009409c52d38aa24222968c53924614b3e1bf89c11a2d4b361ea845ea59718f4864c37321914b261b88347056208ea963c12b029d4b161a38339069a203a961c12718514b0614a863aa57f0b24165804f03654af646f88e30b394aee14a864d20ed4ae62a889eca28f19fc8a352b78526009a95ac6530d81461629c83d5230a12b291ed087071248f2959c74102a5475e34891d6a55f09c49578274a5630134217480fa036203c1a952af80e6442a956c327033a07fa955c29506a54aa61e183c5084d16e61ed86570b714a9e2c285810d3944d689a82cea54b0d4c80d82150b394a8e03b87f8a53f06ac11f529b9382422294ccfef07394a562d79293885e109c0378402a52301b40ed523187aa116a917c1a9047d0abe1578352a3eb192441187dea3e3045c0b551e98c3a16728efc2af0485475e345859ca39b14348b051b786f6403a8d8c723074146b68ad80fd0c7a12ca8ccc6190c49465e1bf8172a32b0dd40638240a31b1864311518b826215340b84cff86e2067467f82cea30b149c22d518384223f928b0c3d5096544de2ce912d03ae0c0a89ac347048544b633d86850b39448e30986170b393f9e2038fe69023019c4084e3d8a7638f2685c3911a15170603085c0a21f0d7494347b988221ee2877c35f245d365e32a8d96957b16a455e50d58a9a4a4a85bc55323d142961b091de87631ae41d8483380c220ca3c2c3c10f091e6e1e0879a8f2f0f043cb478387821e0a3ccc3c10f31123e1e0848e851f061c147471d830e1c72388c1870e21083e0c2820e886b0efc21a509986ca4a426c7c5531b1d35b61c38d6ca1170da40b15065807a4612271c03b09c5417e1b392309ff70d747fd4cd7878a335a706c0531c19202e03d880aa0a3014c86a5033871a3fb442085531b1e05c432d811d09bd40be1cc861d039e408a80ac36109f215943e691de9ec34164888823a9c7b32ac2d881b51b3704540b54d978522045c9554d938aa620d441f8fed10821c8c0b9924904a641926c7c38d0dbd35fe1b487451fe205848fa915a9aef072c8664d6d8a9647326b4c45b08be359629380a1096a03f40af4d5d8cf61a149464d558aae0e5c3774d518a6a15d26a6cf61028e3ac26a4c5450ac934ee32a84b09a5f1bf483e4d2386e2055c05e8fff0a3605aa68fc1251fc134762a085649a330d0419a823c9a2f153409381709a1740541db4d098aca341e83886de9a030e548db4cff868e0cdc0ce823c99f709c413a809723e133c61b891d7059133be1a0833519bf17f41204cd98bca189a665c3990c321bb2663c67d221d330605e8375033a0c748048205068e021404482c7021a42e222ac44f08aa14c2172c5ad25390b8e172832f05c532f627d84f909e631c23fbc15902b61fda55ec2a5033123fe1ea842e9147) (ReplayFast.packedGroup 6 0x49ce2a39272905b0dfc41654c18ffa159aa5fd4710acd52f62e9859ca97746e441a54b9809a0f8aa5bc38d20e952d627c84f718f552ce82684daa963527c6f854af8a4e146425854ad86ca0582a55d4691095341e6838566a953151491154a7867e0cd4164549d83125272a52c50d085951fe1c09074a55f0d1c14892aea3e30dcc8f84293892a0a4a0a0c49502810a5614a947ea94735fc3fe5341a6823d2aa50c35b02c5527e7cf840b1f5d52760c6823ca93716c43005499823a1382a4bc5e500b152562e9928ca9270e346644e2f844e08947175491863a0c64382548f8cc619c462a4fef9fde4da2a46c38f072240eaa45c66314cd34262a28d08a6834d046ed4da38b0a368aa44c37325f20b2c16481892569521e1c482b483f706240fd5391a7224a9c3005485a31626128b3c0bb004d0a4e1499166a35f16c48d74ce78b02339a934c54724d205baa41c04707c50b1682c82c4a903195c164547f8c9e42eaa3ec4f909da13dc63942c5895e0b1425652a586e24a92a3dc3350de551e66238b37213229e20fdc18b03f551de3a29098a8eb0e245c251d986e24762a39c35d074151c68228170856b151c9348170855f0ad4157516f8d960a448b7546f9e023cb40f48ddaa8db01c40399336a8d70dcc0ab92b7a0364adc1a954698f3e159a7b6c5470acd3cee129824f1e75096e12d8f6ca0170d748054ef59fe2421270dce1b04563bd2a33c54706fe49ae2b3904502e539ee4e081729b9b151c1bf926a9b973acc6e681431cf535366a68dcaa8cb13e435554638bde443aa30c4ed09f23152a2fc5990b1e1a7282ac8411fda08441ca9054a75b192c9d6545d8712345a12fc27b0412097aa2dc07709b951561458107277251540f49440a7730a2c1b08107262a4ee41535455871a0494a2a541f86d21d147f8908b0dae0284a0f545989e6515e09393671a2d51569bf9314a8a712448195451a03a1b5aa13c63d284d4b0e09292c2a89f0e14a18544d8b6a1962a25c3170396456468054498b6206da980c31d26010bee29d84ae81ef0bec07b501186f64042a23c18f0046006409c830a81ef03dc31c829ca7770e149dd544583262b429f3cff7106d366e09293e6818714ec1ba80c31b35510e03b9048a6f70e1c9bd53d3872a4f4a8e1d1c30362436482891bb08c551061c38553024a052e0a58170a87f1a1c09c5401871e5002a1ec25b1e5150ee31e84e7286d50e61ae86d6a86f196c35f54338cf250caa1ac6790d064892a19c6832519092612482dca8631d4c3c89316a85f0e141c68c30a85b08241af8770a32b17f48ca531785164c5aa15c07d02a550a62c085b126a543de2c690f6a84f03f41555351871a4d4490054258ab614c213cc0cb04f143861ca81cb071a154c6bb90e10605508e0da823e8343068411f409d813a10f29fec67f27f950860c8941f8bca08fa8e3c383238d5076103823aa83703f425a541989e64b1a31ac6350cb1505e81490a48e970a2c3a553bd86c2041c9de90a48bff06842ff823ea7e70e4c37c93f2a7a30e441b693d0a72f0e349cb541585320c0aa09c1cb072a4c62a08c1cb072a408a9c3c381270d126e24d863a9d2b37bc74a81431db1503e7f6884120a950362a5854f1921502e28688fea8130d5c9fd537b8a964deaa03c5e50c7a1b629f4c16122b603f49f454059e4a4292a01c189031607f2a00c315076d4f8e198828927c54ffe38093f2a7c304ac9f053fd8a0243ca9fdc38107414fe63d0884124010b7e33182dea7ef049c0a753f58e8a057a85bc54d193d09e608e865b0c0609e216fc3870516154c6c790b72182211c06582070f220b7c13753f3863e0eda984c39726114fc61c78313076d4fbe19b8304a7db0e540e5831327da1d5c4258d8f2492196c3019254a7db0c4c1c68553198a05c4065811d27cb4f9468053eb8df21bba9f4c63d2699210e1c786f90d02210a9f3c3850f1a3fb416e816d0372032c13753e5868e35da9b2d3650e8d4f8e18181b904bd4a0e94190a4a7c30e1c33890bf1ad94f7e11d93d58b624f529eec1d504dd4f6e17b826ea7b30a649ebc64b21754f5602281b4a7a73fb442091b9068e41529e8c211203e21143a89054a79f179431551bf820e46fa9e6c5e508bd4a0e3a6883f202540469419010a797194432591e8a5074a0c1ce53c98f464c4280fc3690e8a3fc480f5055871a41528c5c38523154f1e2c08658a78b20d4813501fa116407c36b4f938c8a3e4a9e1c8410cb6488a9e0c74502c14efe029915ea77b1d1c3c582a6a77704c42a682e1241605c29dcc78b0ea54ede0c98f06a76b0e441db53b3a0520aaa9d8d15b275f20f41d390a4a75b19442ce53ab86d24cc484553a983da376a9d3c3c9078612b29d2c04b00920b1a9a7d34f0f4108b61ac822ca3d3186c8f453a3824a3ae29d0c2cb009e0b229cfcfeb26294e762a9838d02e133161c68cc488c714e4231852709694e6e023845ea7334df402282c6a72f0e847f79314a13f0fcc21640b5842e02d484f539588d63d7a9c9c603019609ca9c8c5930b161a729c7c7410ea54e3627f849127170f5481f41ada6ea20d2089c113035a0b329c4c5d10d394e1e97d86e0a70b06340c58270a7070754913807104e538567a68ef1045638529c0c37323e246a608b91a8a6ff482c16e51e7a4920e342a991e6a6fb)) (q (ReplayFast.packedGroup 6 0x71e35184e3012e1b2c0e38ae11a962b642848af108fa2ba26a5c6cb0cc22b7c2848af908fa2bba570cae70cc22b820e3c4e31b3a1b3436581c70d2e34c469085c9103f207c6ca4d458fe2138c04b851b0d9614a46a591a3095a35f46a28037088a2b5457383cd0a1a13fc3d78ae515c21eac33086cb1b3a071c34d95111a4135166be80971a96468c294851b095a1fc427186cd0d9635142f2844315aa2b9c28684ff15ca2b843308d9f1b3a45143124d45812e351465c85b11b2135166a280971acf32ac6664d5381ca09026a7c0372a4d352e28d8529096a4d0c0e28cea87df1af41f74cfd8a3614a4a0d4cdf83d634c265cc04f232120ce35e8d408fe3025c3f88cab0a5a146c22d47f1812e14b428d87f11c1a11723f8c34f067a337a271c4e31ade1fc420287f3812e383482c834f067a47aa3f8cd57080e35f23f3c40d1add1ee63dc87e71ad6101c6bc47e7882610246b347b99a96353c2068d5289c710142718cb1012e1ee2271c4e31aae1ef60c485b70b3e348404b8e0d1a6207ac89944e3812e138c65884050f7301bc8bc459f8d9e1b341e294bc85fb1294a634097812e07cc6a041c78d9a1b2c2e88696838b1b3415e86bb2899025e0e295292a4a32c4690805b1a62079404b8d950fe21dac3da90ed043a020c018802d1aae33cc15d9050812f54a4a928d7d038a025c69081e50d9e1b340c482fd038e0f1403a85cb23561674201951f085e16c4281862b07df0ed434f41c79a6254940f28d6f07de547c3de81c71b390fbe6b785c71a625494658805b03ca06242c785c91b3a1fcc67e81c700a6167ca8683ef0e49167e038802b005a33348628cf2838f35bc2e38cb11afa016c3658d57085600c4a8688030e4a31ec3d5909b038e19c485942fd9a4234c4367834f068a1b2c1378ce10c3e20ac2e58d6e838b549465881c509c6355a0e2c4052a4a32c40e2859f2a523484a928cb103ca146c294913320a20af415d91b309610716a948d212a4a32c40f28cfd05fa35bc89990510576071217ed525196210446c584a5038b050c6794097aa523484a928cb103ca0c7404b8cfd038a0bf46ab90512266167e6b7840f1af90bf617e8cb0838b0c74a928cb100b634c40f286cf0d9a06240e28d570062020c3938725206a1eac3f88d950f7235bc1e2859e8f731fcc0a38d9d0d6a362a0e2d051226635bc3f987b91b39025ea948317063a3484a928cb11a62079404b8d5700620714271950d078a5494658805b03ca1b3c36681890e4e1c9481a87ab0fe236542cfc5cb0b3a167c88344e3882a35f217ec4171b3e1af46c541c59962355c0188d211a6235bc65c85c70fce071467088330ed643b4a8641c58b8e00c402d86cb00e254343938725206a1eac84d81c52166091c25c90f920c2367467982fd09c6362c35d8d988fcf348402d8d31215a365204bd051012e1ee63598d9e812f34848998d6f00b634c46ce8097199a35f420787e70e4a426c8a490b2812f44cc6b780530786062411b8d311afa103c4158ce100e2025c01380f319e600b43dc8d8b2a571af43155133aa3e172c6ca821d00b61ed469847bd8d9a1b2c34b869909720b4c3de90b2996f00ac0168cb687df1eac84d9103038a44cc1f7441f80f2134420f83fcaa535494101552788920f3a8d9c4d1236554960fc8d40aa47172c30f55218b92187aa8fc6cf0d9a06241e185b70b3932e66b78d57081632c2243c4430b4632e42434e0b844e382a2d9c5b31fe55476380831b2769546e2e681fe8003101c22185a307da00041e750f18a7243c425a53558aa60e2c843860d0eae4d529edc34727b553a61c094e8aa3317f4313508386fe151c84153eb87264faaa8bc12526ce4222a8ac3290609544e03591308ed320cc55687330ed1544616991029f433e847d68f9908263eca7d0d5111f42101c7e2551187ca1034a85550f817e117a3f3c02b0fcd543602d87e783d6020a267c7e7099d42ce2e390b2aa173e742048facaa13089c7a95507aa0e1a1c3408c74aa0f303c33f8c14a5f74bec91154ab8a8a52ac91155058a6612b2a81c1931de114662938519095954062aa91f6a9ff14cc25694fd8a3e15d2a7dcddd1e9a07b47814d078a8a341aa7cc539095953de03681dea9eb0daca5383b6a9e704941c282b49fe714cc27e8ff2a26b0dc40ce9134a3bf0dc41a391dea9e31584818915aa79b1ff43a28ff1211632cc05093cca9df4cf48828170a9db42948828d16a7c30a2c9f054eb8a8a0d741c094e70acd53a61ae8d4929cf46c440254e589f215a2a71c3990dd9538683f93faa9bf143421354dd86ae0e82a6dc0d520a513ae2a084eb0ac953661b08160a9af0e340ba54d587163422a69c8270ce54c7e188931e89530c4425452e5863a4b92a06c545281947861c591e09b2f0dcc6cb4abd80722af224dc29b09354e161a680590bca0cec1204cfba70a33ea096c05f025943061c390c09d3f101c74f480380ce200aa68c38716ed3c961ad8f24a92b079c79a4d9386fa364a839c54520e6159279dc38106fa0dec5c04f23878a062ca4a4e4b89f213b45ad4e45859212ac163425b84b6391473282511c95096e79d825b1e45533e1b386d4a99b47c40be54cb86ca058aa64c3350609455e0c591569e4b3c940b154c789460b2aa62d0212109530e1bf8d169fd335fc84583471fd1) (q (ReplayFast.packedGroup 6 0x2bec4fb4b918a1a213a57dc5070e512bde1e283c3252d2b76a7289d895770fa41e18f9a8dcf163c2cc86e70d2d19962b98f9c87d307041f48abb2552199428687bd255219943e984ff0a122b72574c51d0a362ba256ec8cf0ea22b72574d3110742258c1be8fff12292b764fd802500360f0c09c94c326a2049c76689910dfa285256ac54913d91f4e2848a0e8ccb4aa42738665119e1ff45014665a55219943fe8ad48ccb4aa456a87fb1fda0f0c3a2908b01423fc465985e508be4aa427f89c9078a270c86a846b1f2d0fa60e092a909ce20cc55d87bd15aa1fec3fe8ff11966456c2d383c30e8a422c05085e508be0bf43d988150a1a276427f894f139218fc99e80ff10a21f4c39987af00761ffc3a087e307721214094911515b904a605185e90e0e1c2409483e90cca133256ec3c30e8a422c3e492a909ce0f140568091012611e43ec84c302a601f42154ad589ce280e27f8a029577142495447bd93a214e43de4a03929e15924d8c56d0ae240124a7c5430a82279a468c4f909da280a467c369115b1d147f8881fa626422a3aec9d908fa27ca0e0c81f136207041e283c90eba22b42b485670a7e15042a289ab137a136c33f84f9136d22b60e083c30ffa213e3a28ff1235a4cf23aec81f136207044d2847d0eba2682409c813095920ce222844325e920868108cb2903f07043f9c3c3079214cc3f98813895e200e31e80fd25b11fce1e183c92a0907060e087f30a661f3c3a8817b298625ca3f8c6cb0aae40123e7c3c307921d147f8933d22b603f4246c63d096907063f984b909ce1f3c4d087f1136215943fe87451fe24cf4845909922b632cc07e80330142110405288d10bca11242f585e70f8a1234245863d109e0ee4012801b00260f0c0108511214a1a8c4948649226a45dc41088ad22ae023c38481c10e0d1fce27387cf13421fc442783b9004a006c00983c3004226ac27e89b10aca1ff43a28ff1267a422c84c915b196603f401980a108820294468863d0bca11242f585e70f8a18bc07687830fbe00248528929226a45dc4569157011e070603f81c11b851fc63f989ab09fa1fc23f9c54913491f3e3e787bd0a6a1fc64d8854313491f3e1e187bd0a6a26c49e685648f7b0f1c1e1927908ba17943d8c0a125e91d761e383c3079214e4256934708ba18f42f280a127551cde27689aa8e4b42244a745f1878a0f0c20c84111f2916d602092b08b4701b4898459f80ba00bc3ae42fd8b46353a04bc5a9044a466c8c04003a1d212ba000c0031a7a0bf404b8001277e16dc28d85290b3d0bf604b8001277e0cf41a582fd0056000c6c344e386d2403c65943ef884242d206fc31120d1000e0018001012e16dc28d852907de10946a0870d01bd0fbe3f98000800700040018cb10f7a35ba001c3e5000216dc1e186cf0d9a000c85783ef085a138a2cfc2bd01bd138e04b80011c1a1db482c43ef9a82367c015c57307dd000e69884e30002547c658805d07ca000c04b8e0d0d96167c2e48d911a42367465581eb0056020c40187250f56426c88190b30bfa19c482c94a515f5167e69084e303d6207a015c0010b6e025c0158ad5196d000e0018cb1012e000470685e5069e0cf46a940038bca000c000951f0b3e172c312459f812e0004706834f067a090403e842d018241620e3ccb92275037e65c84b0800717948a680010bca025c9df833d0696128c25282cb07de18aa000c001000601ec2e980df00fa413c20184ff085d00c627c94e88007000c06f8d7d09c6355c6988d210062168c22181c7079d000e6c880031afa025c6558d57088a3332001c0010fe2025c1a783450312000c6ad85b50b62180c2cf8d2b0be209c468d82511575000e00083c501be1fc427186cd031200c46c885b1000648942cf8d310b76172c6908d9504a207122f8cd3100020f1406f87f10d9a06240f58d911a42000c2e9922481bf037c000c0011add16d61e286cf0d9a06246ad8d5f0b62172c2ce40df8b6a0f146be87f109c6025c367834f0d9a0d1428d8529031236446ab8cb1195616c4666859f0b3a34c42228d210b96365413882511722108c6a080df095916d665885e5078a025c36786cd0a3614a40c486250b9616742da84ad00de146c2948423226212d22bcc5e525d5037e04b91a301bd071e3d8950c838b07ac02d91892a19037e0e2934280071b3ca4d40019afa355c04b8001088611146b38d908003025c4198d671066233c6ab81c709c6025c6c88d31199a0004670813d1a4207ac06f8cb08003168c031846b090a3a7c3e887cf0006204c81a909b0e6e000406b857904f617c2419cd3115ba355c57088cf0fe2138c04b862b10661a8c050834f067a090436686cb1b2233842d18d4f045204f43d78b4f1a42426c85984b90cc245146ce483381420d3c19e824107ca36441148b4d167620cc2134add919e18843f885b1119e071c04b8add1a52337c65880971a821c3465c8cfd19e52b86031846b1fcd2b76366813d253a270c2358ce2919f233c6ca4ad98bca1892467c6251aae11a404b8cab0fe21b3c2d88601043a233c6664ad59972330a0e3cd571afa351407e93430fe2138c04b8ad9038e2b7456a850d15c92b7604b84e315b2071c56e847d15c12b765748add0a162b6a574c50d0a122bda570caed0a1a2b5a56cc4ff09fa2b5456d847d15ad) (ReplayFast.packedGroup 6 0x140418b89fb2196049c7614fe79b0a26441ae878923393ed66c289910d6e19141ae902713a3477441f832f2361238e3de89d111c53e8613e8f5d84123ce606a923c9de70f1c1e18ef293a336144c8835d078e0f0c66787a31fe242144e88ef38a7602fc22e4d8583863612777c0bf23e13b3680e92489d3f186413a4e35824a53ba35bc7bd0a761ada6c3cff7199d1ade07e83c307920bec25a8d870d761adc7c74d8781fa05dc4c8835d07920f0c25a863d0b0e166432c8d8723e238c405e89d111c6333c7fb905e9c6314f405f816a9c2f0d5c96742fb87860f2417d4de18732408a6e1c30d21fd37061ae92ce9b3302f48f84d8786e61ef26c2c1771121354e1b58d529af30a441cb934a9aeb4fe49fd4d678516199c9dd4d638cc606ec7974d619df23bbc0f58dc09abf40340b04d5b9f3a11247184d5385220c341654d4f86ba4c426a5c291061a35161c783009a7b17bc4714d2b88fa47ba68dc7cd0ad133f6a708d4882df032c0b74cf3871641ca671c1290a12276266fc1f72215330e08e865b09c132de1b7836b10cd32ae1cb931e972304747f04afb81ca10a2574d0710ac100ee01d853b10e12aee23e8980807728544c8819700751fc60e1889c8a6f055c29b87f0942b0f141e18427032e05e44ec49ed8aaa136a4ecc1c310ed26c60f38f389173155426e47cf9eba3bcc1158e168f73070c43841f5872242820cbc1f50f72065a0fac1970812104c0fa47bd838622423dcc3c507863e5c2068f9a8ed315542ba419787861da40cb47ab844a38d23b4cfc3080e3e7a2f8d49f0822105c7cb45c18ab214c22d3c409117115be1b593448a57161c009847727e60dac0db42fd8a8e0e14a5f41c381260574094c1c3078a0f1c1e482fd025215cc2b5856f080e35cc6ba853085fb0f141e185a70a560bf22d3c3c507861ee217ec3c5078626c47d041c3878a0f1c1e183c903863e842b8856d0f7214ac29841c3878615cc2b5856f1ac63584802415d81260f141e1815d038607d42098f9683eb0f147d541c381260f0c20684091f3505762f88093078a1f3c0ae84151066101c17e8de9080e07941e280e501c627642d381f51cb238a47de8f330122170401b8fb7038608a43108fb48387093c030858f078a16643b48aad0b8a1cbc7dd87ab0dca1ac40e182d30d31169e20387bd0b4e27661e28f5a8f7b0f1478545a781c6039420381e5078a00f42d58e591c520244112909323010bf63e7809302ba101c0cbc3c51f5d05763e785f1032e024c1e283c302ba0394933415d8f7a05743a6883f19661124716415d8f7a17c40ae85950b1e161c2cc933d213203f495e90a5127e06741b89009068e0b1c18c817c832f07941e185690ffa1d147f882fd267a422c8ad8cb3006602842d385e508be0f4c3db8717032e3c3c852892f033a23541148f628f9f0f0c7cd83c507863e5c049840f078e0f0c6f180e501c6394c23589ed090214bc4e145f18126101400d8013011e024c2f887ce917310346f047cf878a0f0c93383c50f9e1f4e2038de88f9f0f0c6f145f181260f141e187d30f9e1ff42f88569082a20862078f968be3105c2f847cf81260f0c3a28ff10f9e422c65980a10bca117c04088b08fe7139c2b247d38126020445c47cf81260f141e188cf24cd1ca61b8819d261a4022373c82126791476a62909888ef0db49f943e9830a061c3b841c186d65472094c5730ad615bc6c28d872009024e0e080930a121fca049c1c107d24aa455d8013004a008400d803b0a724d8c17e88450a3a146c0948a150126070428687d309fe472c4fd8963264e1ca448a43e9807604a450a81c108ee14343e984ff26a227ea094c03b03820da4012801b025214343e984ff13f64a0c49f83e90a2a1f3c09c875123164b3c68b896313220de4186836b076e1b9c8c743e980360fa441e83a7211602840d381c1007604a428687d307d220f41d3908b01422b5427f86cb13b2401256ac3c7078614be29c845c87d30f1c1e18cb30bca4d1c09486cb07d22b54297900495ab00ec0e081290a1a1f4c27f89d99576004c0128021003600ec9b182fd0f464a0c49f89fb07d20da42ca858f0b0e16644ec8ad50e9a20fc84292bd02722ba4093899115bb1bf476c4ad59576004c0128021003600ec9b182fd0f464a0c49f83690b2a163c2c3859921324af4574899107261bf437749d98a3a27ec365945f0e5224541b492cf13220e24a768d17127e1d44428c36b109f0a44409c30d1afd1ca62ca858f0b0e1664409883d074e42648528728902716542c785870b3242148138729a57a3ffc49f4129812600ec1e283c30792213c3a884770a2a04a44fd84db25161a4c08e8963070a05c223bc3c30792204a1dcc63d25b104a625c81c10b1e0f0c9494093825200ec0e084ff0a12024a094c03b0fe64ae2049cad513f500ee1f481c1012604a401d83c3279904a655d81290ffa0bf63a28ff121161124659412987d20704049c5690ace150c04984f913e5024e29f8afa80770fa401d8add0ace14fc394403b90a22aec1f481c107720f0c3fd87fd0f921f8c3a28ff1267a422c8ad8cb300760bf42d38b91109e1ebc3d989d909ce13fc40a87330c7e272407f8541138604a405680910126445423b4729878a0f242b4856709ce15042a289c90e52277a57dc3c5079215042a1854513ce))))) (q (q (q (ReplayFast.packedGroup 6 0x26f468d819709021adc273856901ca201439188bf047e07e47c348bf91d60d64667489d804205744ef8cb70c42280c1e283c3084e139c55d85690ffa1d1457b88bf04fe0a0448e88eb1a7a028444e4d3d8b0e004c8bb9422957700840ae8abb13bd280e0108d3d137a2bdc5014d3d89023d8a501c3c50786346c21384e7074a1ea43cf8a029a37006c00989bd090233fe04786b6996f00840ae89df1f962aee23e89f6913b02f4a50889c941f0dac6e149fb844e3842441cd1b2149057677980210fe215140ae8603078e0f0c83a856706561ff47f886d70bca4d1a0aec3c7078605749a348778196479a42cd451249105760ae85fd0bca00841e283c31de6227442c88830a8a0d9c23f86d710ee20f4213879f0fe527ce23f803a82bb15740ae49c9817a05aa4ccc001047926461b2822902c525e61ab931092b30c5c92e4931a4e24292458c36b116122461c98681062a0c1419b88718df25002392c37511211ade1e283c324cd130e1cd817c8043008439242eb934226ac4d2843309863c5a010c8710d6e055c36580210a764012010c02105d6279c498837f09da0ad2175c53f1de600844ac847d004221c437a82eb28ce159c06580d50ff61ff44868fed1fe218649108d1f210a436c59342eb89da0baca61495986fe27244aac4ed024e0ad24a7cff1261524c609389e690e31c94779872510e2008429d835d02ae1b2c8028559259e2722438c72502ae1b2c29d90050ab224c44388020926300844f989e706fe23c4275492591e2245627c856491e30d74a7348cd87323a7a44bc28126d121c623e835d0a86159c1bf94e68f7311f42b34725804215861cd91708a57070c44b403b8386220a010c03b0ac20084049c36b06364d12010c03b0ac21bf4012801b0726497c09c89150126166414e801b0dfa00941c9925f0272245429586cb078a004c1e180210c5218ac6bd861901ba3e1c1d783530132039ca6f808e8a571bf42c7852b063e18a430c93528ac300ec0bb8587004a004c2cc83c307921584392811b0cb212d2392c03b003600842b788710c32037401d86fd02ee024c0e1888310be0354730456180760e4c37e81770a8e024c1e280250036145492c86ef0ac20dac2b79345026e517c18c91f709fe139c2b187fb1fda004c00d808f0a8e0f141e192670e4915862a38587004a004c2cc83c30236196425984e70ac61fec3fe8fed0e8a15848448389210e256468b908d13cd158642f90a511e100ee1e183c9124a158401d84af022e1ee22b0c9251302024c36584e70a8615843fd8fed0f72055c779897923de2334a799087129a3ffc47e49259262260404989250a860f147d6894f0ac23f143fe8ff1204e2664280850d13120f9c4b9494f878a0f0c273950b084e25ca498c9251302150c04985870b320f0c1e486f51332196432283630daa20f43cf856109ce00ec256492fa3b61ff246ac339268921c637e83931a5e1bb42ac945e90cf158c3e6c7cd21490bae82285628127219c14f82eb0b0e009400d80130b323bcc04988710dfa423408d813911aa24561cb83150d024fbca0048d58cb20f0c1e4887d8a7212d2438c2eb1de621c23aec38929d9024e1758ef310ce21c477983c507861bf4049888308fe21dc57b94df053e161c2cc88970cb20c947c940938dfa0a7c2c383c50b320f0c3ae887d0cb2024c4f986451f7e101c7d3487d92b20e4c92f894f13ce13b4083951690cf0bac46a8ef310ce25643ae886a90cf0bac779886710e321f443848678ade24c43ae886691ab070c46a49018bfa45d246ac2eb1de621c443383930dfa32dc1db831b112e22d627c94f291630c6c1db487d93021d7623f809285d7157449f83930dfa22d44e1847f13422bdc0bb88b110fa0bac46a890112aa258c497836b076e0c6c48a875c92c7064c14593bc92031bf40bb887d211a27242b7892f11a342940c98743277a3fb41978d168adf0c342b742eb87261bf44e1817710fa150c365836d076e234449790a50e863fb4844908712aa240492c82111996149417548d18dfa0e4c1b683b70aba0c6c186875d122a255245ac93f0dfa0e4c2ae848108fa269457b8177110622d41b683b711a24294498831b061a1d744ac891589f22452468c393076e151c3a187471fda1d048448959211a500418689e711a224c409388d7820e053a45ac547110622d42c380250036004c01080c911ae06cc84c80a90e861d1c7f6874121122564846813913ce13b40938dff1bfa07b40a9493f957625e248ad4f30919238e28084ac912302f480c47bd823612d20aac08102a912363de8013004a008400d8ef326c614ec6c28991091a0dfc1ae858707860f241d087a31fe24c2c36b863d0bca34f425a80bd022e508a246c48d127e070c44881171b0a264424681c300260094010801b11223bcc9b1893f06ba333c3d18ff126161b5c31e85e519fe34f235bc3c5004a006c1e486f5211a156433f813709c912363de8d8513220dfc1ae83c307921adc0b3816507421e8c7f8848d26151ade7da8a0f1b0a264435b88e30bca245431e853b274e139c28089fb2986049c9b349159b0a26441ae86b7212a20ec41f878b0e4648a46c294731321238e47183751b0a264411f9019122a0df429d8d851322064447183751f6a283c1ae86b7003605ac7f382ad054e18f414593a712c6) (ReplayFast.packedGroup 6 0x4c2ce40278026009a398c3ff0b1610f238bc5590cfe1baa34fc69f1cca11ac7d8469f88d211b472b45bf80de454a2d2c5451575168e079914288870d748db930a850700046828d47054a33aa026c0010b46340c65f822b1a6500f60118136800f35040038d3080573bd43d140079b3e00ac0268047007a4444418843f0c42015c66680011b2a34342cf8035044a348412887b50506001c398877c850f411c18790d680af07dc8b9403d8056013402385a5007a07dc047403d80ae00ac221803d069e0d1436585bf04e209bc30180cb050e479c5a245bf80560134221859f0b4a015c01e80e319c235f402d8d21049e20ac58182271ae1169602b804d08860d3c1a286cb00da01a4137859f010a23f22cfc1e71a41015e6cf802b009a167c221806f00da34840f3834f068a01a4137852300d600f429480850b4a015c26e8aa711e2093c66e45a5810a0d3c036834500d209bc03580010d9e0cf4365834b0d7a128c312861f0b920c2c25282cf0649167e015804d227207dc02386cf069e14b41a2851b0d960394071846104de0f8c2c090d080af015c11387e71b19016e8a78624809b00ac6cf8001009a016c2df8d0d1afa36446588d6f0b4a07b4207859e8b7f444431084431afa32c46668d6f1b2a07b42df44438002343202dc00100b6444468682251999016e6c88001044e3432026c02b1b3e000402d804d1a1a0a1e1138d9080af280c6c0404d8886016c00086cf0d9634346be8d91196216940f6802f212e1d7c3b188150efe43b414382830736091c026843f222a548c6ca404d809a0f8c2c0805701c2338202bc2470002343401781ed00ae093c0418d21083201ec40589a32096362c27e83170d3d110e02d84428b4700042d1890d1a21168e113822519a1110e950862480b700f436786cd0b5e444430086211e4600046868cb1199a365469089c3044a1d9a01ec001069e0cf411d9111133100ae0008d0d1afa355c2d5802b043a00f4658841503da20a42cf805b1ade413c690403d869e0cf400080e5047500ae6ab8d7d1b3e24746cf803d0056000468681ed196207940f38d210b464d0a01ecd57000234342d5803d0886367c36786cd0a3614a401589290c0210fc83287b70e2e066414f84ad127f1ae432c49298a3614a494444439aae364428d852d08b6367c000834f067a08f46868d7d044e110c59d891d882600ac6c5490d845232ea47ecadf1572009456b48f1955e2aac1f38ab091d7079c69c482f892213f425647f780260e5410882911ffe4b6c0ad9385274a009ca3693dc8dd31ba434b4537868e0ce4163448d80a638348bb915e878b004c059916685f7004c05b882e832f004c2d8929c82bb004c3fb81a68077003c8724025a3c23fac843402186b64c4200dc7a1199d004e009801b0a6e008200dc03b134a05f2009c025032e13f4246803b09ce13fc0be83c50ad21fec7f682fb0a8e057400d801311d626044b990872112331447e894d0196499467f48eb804a065c27e848d09ce53a417d458f900a1c8c1e4c35d199d0f1677989a085f700940cb803b09fa123427f84e7133e27dc4de837f08fe23c42b441978076065c50a848d02fa151c17d8117078a267c4a389bd06ae333c83f891c878b00ec50a817d05f6045c2468547032e00941e483c5130225cc779893f296e247430687fb15ee23ac47e903306524f4c2c743c5871a0bec08b8a15091a065c1e287370f421fec48e94dd12511cde7f688411fc2330c91142eb86ba04a6a738564804b00ec0ae82eb13ce154401284e7025212340be855b02ae14ec80289d9068a0d3c06580d504ea2432094c509025226aa175c54d004a0bac246850b0a1204a44db935113790bae2a6802509ce15943fd8fed29862622012c025003604e401d8a1502fa156c0ab853b200a3bcc9548a15091a065c1e287371ad60bac67c49898076267c2cc89889a370e04a394afb88da41ca574cdcd2102094c8394ad58aae1baa48ec91d0ac928261ad93fa93bf0e5c378402180421232396c38f0e5921ae186906690bf13e444147f19c9a50f47b9452b8722408a1e1c0bd047500ee01d870102ba18a20e1cae9239100ee0bb817b091a008429587f10a8a13e42b287fb007605ec2468841239247840e183c310d6415442f472d861a463a2ccc38d1a2d163e2c785990d320f14012801b026e13842ad46b7876a3d2a2cacf011e96079c79645878e021b1a1e3c3930dd90f0e35b8595078e423c35b83c507862bec0bd848d004216540bb86b70fe200ec009858715ee06cc202843f09ce03844ef85691e1e1fec7f68841078a0394662924908e23d646f381ed0e59277e0bd848d004205dc3f8838d13be27ce2368cc893bf277c3f849d9a9262822396c3c507863e546f38e5520ca00f402b872c8d6f346c4ec817b091a27cc4ec86b701ca2b542ca4d1b9de616524ecc17713b1338e3808626996f08ac1128f648b2b05742ca858724c12aee38c86d69407000478782271a5926661a7899882bb0574246817902ba269424649c383da079c6e249a599c6285244ecee71de207ac6dd415d82ba227430194b682bb057450189a19342270c24089a4934311f423f89a094072274301891d13bf0e34839491d89ce4aa2475c507255122fe94c94c2913b008444e899f02ee1fc244ec02102ba277c65b8621113a)) (q (ReplayFast.packedGroup 6 0x1cac67c889d19d20c7c18a821f11d7062c0c48d2911d6345210fc6cb0312229445e88a706c60a2c1c38d151a72087c1138d0d8f2a4d8267cc3b519d31cac19e8701076d329631e80fd022e4b6442a489d93f61cac0c4889d0e020c6c32a94f493f70c64a01489d8b3e0cf40c78189113a0c340bb82c9058e200c42a489d91761b2c45e85910b361a6445386631b39167e698818b0312167c686472b913a1cac0c68019031e0ebc4fd489d913a062c0c48d6e913b1cac44e8ca499b719144ea4ca5831a00640c789fb99b60d4a44ec3b30e5636ac0728189113a27ec710889d831208ac1148efa8f7b1ef411582291df11ef670782271c3d1cae6d587bd0e560ebc0fd8ef306d60ebc0fd8ce919f2062c0c6889d194a03846c0826f11de09ec7a94cf98b12166c32c818b0312227c6c28d6099d30ebc0fd836b19d2227c6c088c499d30dac0fd818b031a00640118ef3113a32940708d8104de33e448f88ef026e04940dd8ea6913b062c0c4822b113932960c58189194a089c44e4ca5831606247098da903d238123a5cf77044e3c7a395c7bd031600440c68019031e06241a983b702ae069c65282b102f6028439581ff10aa22ec45b908b09f249ca395c1570022006418f83150636215444f872b114e22941b2908b04120e243a547bd831a063c1d98353076a00640d380a10312062c652815703f605ec42a908b19d222dc2a3874511761ff448a445b8022008c29c83d508b6149c3de4dab80b236ac80d4d619ac2371c79381e91ba138960c48f189b933c0c7a682251c4936ae0c581891e460ebc2ca4d81875e0dbc1b5818b0312360444e8dc903d23c826c0c18b0312227401180110236062c0c981e703da36046d54f239de60ebca014f01a75e1b6277ad3af19653bce1b7885506d622941d7817b116e42942a387430e9a3fb441f90892026229c67c88ba9dcf06340c7836d293a525c1a94e9f9416191449d4dc783da079c6e34e858032008c09c4721a3c21c8441b4cf983160064011818f071e33e46a24e65a83e4f226a2c18b031e35126fec38728624c526e2d2d910d12bde18b86c487730ee40bc817b0dfe37f408389210a1637fc1ad893529863fb43d08dc512422bdc988891e9bfb218c436850b1bfe0d5c72b43b982f205ec1dc886310da142c1ab8dfd1bfe395e96788869bfb0d5c28586f70ada333c96788990f42514c44343b982f205ec011801102360ee46fe933d0a661d0c7f68e570dee4b644cd863d071a4d34a7689849caf142c6ff8dc3130a2bdc68b8e11871a266a6ffc5330ed137f61bf8cc29bcf14cc285857487732484299933d0e863fb4a61893507724d326ebc7a3199d371650489429b8752144a44cf7804633a40c68019031e33dc1a98137024a0eb47644cf78032008c09b812519ed367e9998d958e864292100c18b031251bc10088549b2320fc39194dc9a7f15649fe4ce98032008c69f813719d2049467a4ce9804634fc00881571b1a046c4348ce9123d34fe1a1818b0032008c0c78d3e9b1b063c0c486550591362e4d98645124d3616472864511893606462810710ad35c62ab92589ad7151c2a98551193134fe1808cf9a87e0c0a253c94d094d267e30c86f2928f1a4c2ac90bb133e41ba296c1cb20cd0ac60ac815b004e0f4494040739a7e14b41c8836b203608441588fe503564aac03992db009620a44a3490d9d7e3a140a18dd6856301cc1c8821106d64aac1588237059a16b4070852b84ea243413740738a5a3ffc1c88ffd04220dac804823b035201cc4ec80d926dd01ce1b5821107224aac03980db19f101ce86180730a550ac6108852d06d60e4415892c9270a0d4a158c391042235ac7f2836b0a5a0ac469f83529ad708441c8836b0a5a012496d89470c420eda35bc6b727523c026aecabb084d14b61b5834b00020b1c1648391076e1b3c1a786cd1aba046425581111abe14b46b5804d0c4a000436786cd0ebe20a46b7c1fd0b2a227a6b5c0e1128e1d7c137452d8d9e0d3c296851b0c0218844a3845c9abf00041a78999047618844a34d5d86960004a404d578d0e512a6a3d365267935060988667070a201a69ec9c102e134ce14892269a5b14cc1ea90390a12149c2574d278c0641d2690c27d106d344634786890b3934162768d1c9a070e049008721141133fe1ae921099f7180c1e34cf9842209bc80c8197047533ae9e187a099c30d6c6af8a0899bb1d147f893e899a312c469384ac999b15643754cc78702330e1ab940499831d147f8933d20061b5265fcfed210d32eea6d908699630acc213423585e24a42118c231046a0d4a59dc58b06220a442c6858110552c0e70691af08bd2bde3408d5495af01d41fe4abb8bb6172c2ce4ab988be41447874ab18a1e1afa555c6ff0c5128562aa91549407151ca3885628137177404d843c8027004c7fa49f7802652224f3c0132549276600992f89387004c95b49bd802651aa4dbc013256926ae00993ac934b004ca1949a1802650d2326c0130c99267e00991e89313004c9e5480f8026203a4c0c013258925ce0099306929b004c8eb4947802633ea494c013198d24760098d5c921b004c94e42e580260b9247ec013198123c600992249057004c89b48298026448a3f3c01322591ed6009928c8eff004c821477d8026487a3b3c01321711d7e00990ae8b3b) (q (ReplayFast.packedGroup 6 0x3fb43a28741029e21a44ad873fa67a1cde07e8ff2829f0494844853f0aa2278c299818b03123fcc41784fd01fa47dc0a7933d1a8613ec43946998a520b6c0118011023600f40be8ff31cae3fcc39b81070d311cde96789348d334cf43a28dd68a53116ca01803d002200640118189132a2324294898d02f221b41b28699061e248408d81071fe6261409c812709e639b4735814f044a4fd439f46998032008c09b8949024a26542c8818b00320624299869901fa1a74417855509fa35648fb469d929226146e1938f28311a664a489950b22166c0c48ff30d3a26146e186670ea23adc7518745044a532a294c547132a13e4a79856512921ff41878ff1204e248228dc18f0312045c167445ba80600f418e83170772116c4908949131a006401183850a8e04dc0be90890ea61e4498b865b0a76146c4aa89848a3716440c580190312124428084ad1ab2138222dd403063a0b6c18b83b904a200f40be8023003204dc2c8818b0312116c9678547199e256c3d0853b0922140469f84ad12d2356439b445ba8060c7416d83170772094498887a11fda347a1d6c18b031a0e6430c827085b70d5c1ac88c484a324ec4af837f06ae049469e855113d10936852885c844721e4852892a843f0f5428c908e83f739c46fc822b1cf905d6959939c82a34d3c504403d843e0e3c0ba803d066a0c6c67b824c807b09340ba821f07220e3c1c98379066a164400c80230b361a6412888e71232285c01e813703160b6c18c8529117900f6104818b031e062413d88bd063207ec04682c700fa00f44dc80fd024a13ec7538e9b1d8e054416b82230e821e02128c59b043e0e4c1c785910d3209340ba839106f2062c00c8023075a0c6409b845b0aa6146c45088bb0cc60494754824f04a2490228dc18b0312146c33181251d46079c754451b91ca09ec48b445b8316146c22d8663122e14a60dd81251d49146e45d866308b7049475b43ad8b36087c1c9838f0b221a64126818b075a00f416dcf511d5a0b6c790403d803200f21d6c189043e0cd40ba818f058e0b242cd8393071e164434c824d0722062c1d6851b08b623946b1889e8a37062c0c489171142198c79781e71e09116e13d8ca4875b27ec0ba424d82ea087c1c78335031e0624463824d114e0c6416482c701fa18f408b8dc4849b0e3c1c888f504f60eb47b84175843e0e441c785890b36062422d8175049a196428d88c7123e23d4453827b03263be228dc175043e0e441c9851b12861e74473451b8b12166c1268659043e0e4c1c785910d3205d422d83910312146c46088ef122e22840c986631e39146e2c4859b0cb214a444f88bb114a154c1b3851a8a53062c0dd8f271e8209ec33188e4849b05d422d821f07220e4c1bc874b0a52239c46288c1113e0d8c145855303761b54426883510821e5412686e08a531d2c0ba821f07220e4c29489430f3b24643ce88bc8a530d9c3a5817508b6087c1c8852911de22841458193204a533a294c74b0a5206ec13d884d83161c0479445298e9605d429488a48e9705d410f8391071e062c0c488c7123e23d4453827b03263bec1d5859482eb227410f838f072205d447a839312d2231c22d85890b3619644888367031606247bb8f430e96094476686d282eb116c10f8391071e0e4c2c885890b36227434c865911d605d448b86631f220eac7ef417591d6154c2c4859b113a1964426845b043e0de44f8894111ca0a2ca1687510f1e049416e824f02e927c62cd8393071e164444e86990cc63f7c488c3ab280523ae22d821f07220e4c1bc894311ce24641b1828b04121e043c582ab020e05dc44c484d88b6087c1c78393113a16442c4859b0d3219644268f74913b0c7ca01484d83163c9c00c802305b604dc75a4529843e0de4294479d8316062413d81bb03263b92395c19304f63bea22dc45b043e0e441c7839306f2151c395894311ce25a448c836304120a2c3b8875121111cae3ce92490c061caa3f8c6030fe2094c1288e468e571cac314479d843e0e3c42587570f3a4c5448f479d908a1d1410f838f273e05dc85288688e570eb410f445b88b60ee410f8391071e0e4c1bc88df1422257c488893b0a530a2ca1684f58ea24c5222dc21f1b0a116c2f28393071e0e441b3884d09ea19144a1855328a2472a27ac84d06ce25043958a1688b70e4c1c783910a520de422d8d8b0f3a3a7c42684f51286191450b484d92ca191448f479d8b2e1644381861f0c4d13d61b3839109ea1914395c91704121caa27ac4f512811cae1bc864505161e7442691e113e113d627a92768a5314e429d859b0b221a6429485ef210a3f7441e872b074e4264449445b8c7a22741ea923108be149c25a816508b522762cd85910d320d9c29485ef1fba1cac4a08965122e0a2c1048d0c8e5719144a18663123d14a666d892a8a370824860421f8e56227410f817b02ee008c008811b11d633a42c4859b0cb2146c29480110312007c68a8d39044a089c66a8da119da12d2674c023002205dc08d85890b36196436583b50506250449d894309f20e3445982b5123e04746a248eb913a16242cd872b043e19646c28da50e06062444e85890b361cac10f86591b0a344c69a818b1a4a079c44f88e50d96239c46288df0a8a409ca018835062621048e588c6843f1cac674831f19f2087c475889e843f) (ReplayFast.packedGroup 6 0x1e7c126889302f61d2c446424d86da1c041dc9401111a237c43442238d320934a4e837509d2062411f80a1293a0dd4436908b0e9a20fc0c68fe50182088c813899522b618f43a487c7283e1ff44ba83b9131a0044011811b1a0a261428084b307961eb44be424d91ca1a6449385e5031a06241e18401126a4bd465980a1107a08ec1d38371049a088a49ac189031a0f0c1be84010bca138a493c5e50d32249c05092f5017a21b2493c5e50d3206340c4823b06ea0dc44368ef5124123964938699031606340c4893506da23940fa4935831206341e1886d03160624a0f88450ea21e041d6899a924f1a640c681890786249c200492ba83e1e8a493c35b0312507c6eb491f87320d4a472c0e1047523061c084e287870dd41e14699807a23240a7889f04fe1a6446048db9292333a463c18b031a236a34cc03d11920eb41bf88e70316063446388e50d320e5446dc27104de180c43b48c79b82236c2a9818b031e0d749cb8d3d118e0474343857e923333141299248922f1d3c9ce4909806a424c84b48f58316389444ecf7103ce3cfa44ccee70079221e15f83228aff0e54185422384462482296c6470c8215fa274c0210985116e3a287fd1a09088e0108401127614b427482230ff61ff47f687451fe23f8c98580fd0c7a221ca61893484472264111863d08b64c2a44cc0110046046a111c4e906b6088c44c8162844713a411188998e863fb44438d051269221e2488501269a1a1c28a8b9109bd088e1ad845b044632ca22dc45b107d088e682893527d214e4443822289d3247c1bd835b11de4c442718f250c7a1e8c3d485e501421d143cf8fe301fa2264495853908c60f5466e8927126a13a468e489986b6062428e8e651189221e2238f6c8a5b008449d840112820dfc1ad852d09f24202010c401004221e61ad885386fe1cfe1d088ef0f4618f43a2873e8e6f18f439b47bda49615d2334c2b91fe514b61ad8189074223bc2718f250f4608a4a0f8d8480431004010885706b64b3c66789090f423fb43de445b86b61c8c66743018dee155c6f342438a1245820f8c30f0a5905fe1648803058d008601083b90b22062c00c80230b36063c0bf86a10622363419a8139060105fe200835b259e00841dc817f08020d6c4ad9397140905fe0c5831108b50086200835b02fe00840f883810486214c4ff854b198e282427188ef0f42168442086e12446175c336866923e9116e7428306859b3fac9ce424383e20e042cd85910d2e0d6c0c5818f0312340c4778ce10c7a191407e8935059e0cd4a2341f1942e06340c481f111ce0b343a28ff1211632cc81380a10bca090c4a142cd86b6375a0f8c35b1bae06243a28ff1267a422c84c8cb322b6409c07e80a1045208ac4ed863d12860b341d28d2d061e1e9c4dc88bd0ede02040f840218802116c502896900421e847f6918a88b70e0450487a11082116c900895b23a6278a22dc9ff1ada2592200c35d0802224c43c88990702116c6ba888688b721e444c838108b60d742aa84fd09220e8481987a090ff155c44e48799b82221c22d855706ba13f42488917199e1e847f6837f1a7a422408e88690d26137a439c53309fa21762ab86fb0ae9215e2ab925a88b70d7472b84011126223427c94e911320d740c5818f08b621a41cb869306160dfc08e88f488b71004449888d09f2353c3d4879f08b51006261859103160064011801f07721bfc42b853510f2226465585571ae221a409b857510ba0494282850f110e21cc200887f01ba03541f38e3a90f3253c42e802510fd215e1dc835d031a062443c89191132253c42e8d93210a50e442b85e51fc9253e0c583c912931e847f688410f0124661bf818b195621a40928d3d122f154443f424386e2090a488c6ff1aa123d62a38d3c91d70d746c39026913b1bec6a842dba06213aa128c7452149053e0c581892806053c31e889d02f223d418e83170d7607fc04680e504a224441bf82db11d524460118019026e00f40c488c9129225bc09284f71c063a741128eb284a300f4128898c91eb053c2c4859b0cb222740bc814f280600f418782bf057238c447a8995129226344ba84f9024a0e14501847d12f923d60a7863d06ba0dfc475c3a1129e1e8a46fc547211122ee3a588e4913b053ca01889d0b12166c18783170cb1227601e9403029e18f445d88df06ba23ac18e8893113a2592477d349074123ae01e814f0b12166c32c83b902f9237e4ca88c910da0c7418b836512422524852810705164eca45dc14f0c7a500c01e85890b361a8c32c830f117621b48ad8949106a3fb4844855112f922ee31e835d06fe0e843d18ff1114a533c42b48a58c7a456a44ed3492621213627c92768f7b421c4f14781998a4e4c9244699918e22cc473452990d222cc44c445b8aca150c43f414f8a52116ca01803d029e239434c81790f02224a3cec4fd1bfd1e061ac837f031600640118189280a333c2718f2512821e84114822b04420c3c7728795026e259416a8e988d330d641bf8a0b02fa151c8878ccf0bca17bc3d489d50f3e02fc2b2845f09ee0f544d9414f829e1a640bc852905b6116c66787a30f523fc43cf81890e9624ec46f8e9f212a42143de80bf13991d2e2a389148d33053c28dc3730a35053ea01803d0032008c0be8699061e04dc294835d259e333c3d087a30f4a)))) (q (q (ReplayFast.packedGroup 6 0x15d2454c179111122861e083bd024e132a415c3bf1142154441548a18ea2421a44fc36b216116fe2e785be913326c478848878c9e00823b4c4f9189d08be8f8811706e64e0411782c68097084419b8297047a4064025801e8a0b14143b4486d9fda210448c467d8422233437a8ccb01c219f433b82430481218e1b693fe900f4294991880690ab0efc415c3c10f8920a629c92d922b603f441e932121f51fde71789648feb0e5418992568fdf17f481547e7898212f475e47bf842e027a1e3c6f9078d1ed675e8ec7097a3b020ccc2a503311d8631686a50f7d06663b0819880230044563477f802228423bec01113991a6600886988d3b00444a344a78022129a32cc011157519360088d108b3f00446ae459d80222cea2cdc0110fed0bee00882fa878b00441e240138022004a2cbc011136d164600889aa8b1300444d2451b802226821dcc0110c990ec60088988875b004443143ab802225321d4c01112510bb6008891c84870044478421f802220aa100c0111051063600887e683170044469418980221ed201ec0110efd009e008877c804700443fa40218022167200fc011004d006611881b28023080432c83ab007a008c0f2818b002200640c48dcf011e087c1d48329031a0ec41b9911b06e20084121801e831b087c01e86fb0cb2008c1d583a9031208040c58dcf0b3e146c0c68019075a00844cd89950ae603942b69351034e261480d90cf05da43ca1d6c179043d0ea628d865906220ee210fc659075600f410f83a90dea215428d8311031206341d683c302f90eb610086590756165c2c885890b36231495e88c911ce0d5c67f857913710ea601181890402062c6e786590756079419480e507520eb41d288c8875b196401181e507560ca40c482010316373c07283a90b2e16242cd8591257a1ea43cf88ba875306340c49006843f008c0f281890402062c6e786590756087c19480e52999087e01181890402062c6e780190cb20794072803d0dea1ae435e821d0752004404785970b12331c10f86248753008c0c482010316373c28d818d072a334a100c51b0cb20eac10083a9072a0eb4463899a8a37008c0f2865907560c9c01e86ff0d72146c190421f843e180228dc51b02f91966011818b031216521d4c20107510eae011859f007a0eac44c44018c1a3d72100c023050208021d4c02311f209ec10040a9897a3d7a00fc5970b12004400f8601019202a446489751c39063e0a28eac829f05140a48db2807b23d4011c03d03160624011814f076a07f20a7c023007a33a4450818b031234e444c83a90fdd008e011817d007a053c0c681890785008e0bd85890b36063c1dc865911422424490886d02f2004401184010236041c73f418f831e00f40a7837103121a74167863d031a3f944548319201202842f283c32756100234ec03d029e06240c68fe50bfa22a4187831903164b942c4801101fa221c484889f132a0f8c417869c915300f40c6814f2012062c0c487ee914300f40a7821d0401227e0c581891a1d21b64ca8645124121561bf8e10807b21540bc803d11520d741bf8ced113e22bc13e88a1075a22f4463939710d922be01e88a910aa22dc1bf8ced113e33dc2f788af0bca151c1ae83a30f423fb40b980cb0022006405f80e719f34b340474cf786fe33b444f818b287233fc41a827d1fda21044508781075a22f242ac03d115200840be403d831a062401e8ce906da028411e85e502ee4bd442a4ced86ba062410e820119fe0e8c2f287a3293a507c1ba885499d306340c49127007925d62f78974921305e401046f18686149437848a781222422436c395114d1006200886c8153232443680a912e932d62998cb499b708ac7874cd586fa19148054cc78b2e164430f4ca590823fb42a98ca502e132de1458770994f3fb4420939d194b485c6c74b91892213f426f4ac793562842558c7011a15285e1ae9396942b3fc436c4a118a761dfc9a64a0ba25652ca375d209249e1baa502c6290bb618aa3b4c6ff0ed127fe0d489d893f7080c02281fc93e303ac02f87068e1f017c048870e93d30a5c92649e38caa1b0a4edc5210a3e423c8ea938a93ab10cc28941f985e20b9c07d41c78e1a07e40e349cd82b21df49c249b98a8a4e1a4d9cac7144a2be457a845b88b642924cfc7a11411266610888cc931b08fc4c0d3bf08bd25f61ca86cd20821b3c108826f0ebe17ec49d4973999e0d6c3d087a31fda1d147f0814502c125be74381431bb125a61ca8347053214aa4b2ccb71c311936188864c92bf1bfc5584231800208c22d3c4110b4d256e19f93da929f13f450a494986da4ed24a1c399133d21ae1c7886a905f14cc41745a38092168a4a0c3111af11eb62a994d688a70d043d6409b88a6026a49dc33d133124d60008ca6924f14e46b448e5865e4f8a415c3951055224e1b991a88c9b0e54326488d867e4aba434c3572021218e1888972855f00041574843862a210a3d6c34f13011a662ac8d110ddd14a614c863a89d34f4c3d043cb87261be492f424d84224652111c0c125fd080634c822306da06340c4823b017a09341b6949d0bca0164274818d031208ec05092f5079614a418680e5040114a6294889289d306340c786cb07260d4a1e5c36d06363632126c18d03120db411d80a1293a179497a886306c61b5c41a883d1fda) (ReplayFast.packedGroup 6 0x7161e083bd077e133a009c41b0ab227ac0e28759002507161df83c10aa2144a009c41b0dfa49644f5908712250016225841b083a28343f5887b0896106c43a8a130ab2223c0ab853b0d96124429887eb09ce0014349926d13d604742a8886f131e0dfc1ae8d3c800b21bc225841b083a28344b087eb09f626bc447898f000a22ec31e8442800b106c225898f083a28344b081250fd613ec4d788751426156444781570a761b2c248853109ce0eec002857b077a045408b893d064610ec01e83f509b647dc32d806b00ee004c4348dd51e56393c12781c48877156400a843b208e43cc75d83db0c9921ee27989f890eb112c20d841d141a21bc4c787eb0aa62312437c41b089605dc447447986ea272220ec41b0896223c20e837f0836112c23c88bd0aa6284a432c2150426470223cc41b08f223a44fc47db9b2250e23e1c6c70b1218aa225c7c30fd613e427688951112112c44d83cb0fb621ba225c7c30fd613b444484f9112a13dc43a85451102219423e85450f861fac27c88950896179431586250e02180ca3f886e90cb12443f584e707820efc43d863d0caa21941b186d50fb220d228cc51908b91f6e1e083bf0a8e23d23e1c7c30fb61faa473c35d13a24c2a454c67f0e2e207c35f86110b211f6e1e083bf0a8e1f643d083c90a8e21543a8854702ee267427c84ed211222a44c3894b0f8f1bd4846444b87760f041df844b0f8e1f6a3e1c54507820efc3e18f150acd1f0e0bb88dd0a8a0f041df838d0f8a25fc42287510f861b8246ec54507020d74465d3870af2443a45dc53b092222ea450c5e50e491fae45087ea917713fc25848ab8a8634aa450c7c1114122a60bb89969143106c0bb87cb931e0dfc1ae83c1077e0e843d087d90aa227aa23cc55908360ef41df86f524b21c5c4f589130c06154406a88550f9611e2415d08504fa4f9a40fc6150e2d1fae20d888f0f83151c3e042db85b6409a3e0c3c1077e3c5a282c54913d511360dd82e2883b05dc4c7441b883a106c0bd89870a9a11344ce882b12e213c445087eb0eb2345c1c4850488eb0f041de8946889b05ec1c6841d0836261c2a588a8883b13f420d817b083a2674226897f08ea141642b88fa88eb0e2423a444d82f6106c20e899d089a21fc4bb444d82f6106c415897108f625fa20ec41b02f60f041df88bb12ee10740bc886f0aa61f643a1883506d2207a20ec17b083622ec4bb882b12e20eec1e083bd077e05e443785530f8a1f6c3ec87c10f8e1d0c225844d213242942f280a11196248c98188ab0102107427d89970a66141245dc41b105605ec4b8855507820efc488899712fe153c27d87c5108a1d447e1885da4921f0e2368cc48e7f10dc01047379cee4cf238fc1452679132e1e083bd0995106e45d882b083605e443a837f11f20d6c1d089a90f4613267f88745267a1cdc8ad441b88360dfc45d817911020d6c27d89210e7e279220dc8bb083613ec26484fd0f3a1bec4738936899305e44b2441b917613ec264835b08361f0c42b86fb10ba21cc38f485d91f222ea38fc55106fe0ef41df890b210e03543aa8fed0e3e1e8423c839d0c0609f4a8c88dc8f87248450388f10f39106e2a8837f07760ef44cf8fed108205cc924846d14121e9c3e1841a905315545c844c990522574299885d13ba22ec414895d06fe13244e388e78aaa239a4aec4e7105213f44ba48bb905222ec4eb896b143221fc45d882b136a15cc3ce8a0112ba248245dc50b0a6622bc45d88bc92eb24844e3494587f60ff42c0800b07c5246e1f1882e916f1bec1fd91e5128920a641485570df622dc87a48e98a9a22a2264c4ef099120a641583bb07820efc4b589bb13ea0dfc45d817908f611d44ea87db1136246c3a687c721324294845844b105223a24b5c553117924a61e083bf1251257627884fb140122de27e88b712ba281c273892091bb248446e495d89fa05e4273895d12cb2484444495d89fa155c2b9925909ce2484485837d129b4f3c271494790aa46824a2c61515a924de0bc889a9253154c3ec48b789fa0e6c45b49218a9a228483d94c288eb035423a482981424bcc4a247e58f462822264c3c1077a152c33084c924011ec61ea88290c7a461428c85e50f62423a265c8550fca132a463c63d0dae17948c24475877a0efc2a8847502e522de45b855307820efc4c381791112494c50448b78aa60e34454c127123920ae490882b118e142429985750aae281c093853f123a0dfc45b482b924224a4092812712ba154c46385090a6615d44f2882b121622a4292852307820efc1b487d90e8642944ed8937138e3ffc84c88dc9253154c1c6891c9243231c3ce491d87820efc289875902e124262a986e291f31534a6184f30ea640b445048c78df622ec46348f186d21c0c429899c9193045c7f948c782f61bec46388c902f223c444d48f58fb2234a478c35d0a1215b4967888911cf124481988d38f420f22464c8c702f221ba463c50907820efc1b487d90f8a1d0c3d088350ea24cf485286d5211203f431e88c71192049c6678ff3130d23269ce817106fe2672463c0fd118e4e744a28d5312d5231e0a28143076a0eec1de8f811ef610846ec487ba6ee21ea462c3c1077e1f643e28835108a4c2c3528d8e917b0d741e083bf00371f6400d48bb8aa2154c4fa48b782f62672457c5570dee)) (q (ReplayFast.packedGroup 6 0x6a44fa4da18f0a1f826ceca79204e2942690c3591a4120ae1ae882a9b23009c120425784ae0b720e1c4f90a8a070a6c6cc4f18a2300c3b492769b172e1c5808b850a8625da6c2c653294d15e62bc93868ca74ce432980209b030d8c86e404b8422012a6bcc4ff21e525c67f889709aeb01140218537263935c64d1910905e213826a1cd431e1d25c68fc89709adf0fcc34185d49ad341647b0823c8d33184434c4d638a720f7c2574d0d9a1a3d9a6b0cbfd11062a926aec4f709f22e626acc4f9154935162a191f29a8752547b143f18b8e0fc234cc3930d3134e68448b7e80970754025815d06a534d68448c14853b303463688b318dd067e007819f053934c6038904880970a640eb804a9a5b0abc11d45c18d96170255ac8df156934ae2ac93089a5353cc60f4d258482189410a952089bb1374525452980d601bc8fb44dda04e28ea24bc4970a51078e0f184dc93d304cc4f445298d1a14a268fc1ff2a36412a3fcc5590ff240eca2d489991323da268ec5910d7d3456108836d23fa40aa3b2c1590ec9344e3148a050c3d1fc63f8907487f30fe403685d49a2309042d8823a9a1b3cdc0f58dee99ef075409a84b685570a2c08382aa99db164450c4ce989f2317266cc0d51401334e21380470859331e2ac925897231d7c8ac45b9835616e259dc31d20d12b56088938a958f124426d807921e52aee27c8c8e9433140433f86f50d7d200e9bc8803271907162ac81c49427140424885590cfe34fc37a8ccd2002136a508cfed11a528360238830940f05649b6491f8d96084448f4a018a8e49aa04ec5e1013927e609a8133003d27d63b3824093e309fc1d2429d853a163488549eb86ea055c1a992f10422187a4f2c51722f52776148830a93b710e401e49d7894211724e8c0012649273e1c0838b29a127365e9902718b91cc639885309393125c31d49c7803a12648e049bb83760b724dbc06f09c126d630c914693630fd421449afa14a2fd24d5c09b284926a61d58cca934b0ea430a83c6934346e43fd499f8402189a2bfc1d70afd26760928c1893370a5c00f44cb892a132a4cbc65b05c52656817861907321bd48c686ed0cee090a4c7cc57291e30124c4c395246924f649e8a46930f0be431c93888fbb16843ee481986c2058a40bcfed0fdb421c62542d990821684a5486e10d4a18b42de85d70c1e205c40c89370fda061416c86728fbb1f7488a49858dfa49624bfc7130fc125de2b38975a06242124b8c7451fd125ae54e948b153d25965238a67037628824b0c54f270d25761c0837b1859208e2d086498c92208c3ef49538d9a41b24a5c62d128f19cc40ac7ed0fbd1f7640a87dc927b2a7c8f08a92800b00144f8470f800a1c3a296c0050a59002600280088e2b001438a4707800a1c1a3eec0050fb91f8600287e0926f001488647df800a1f7a384c0050e111c4e00287128e170014385492f839624b6680892981c6080a491cbaf210e324a490c50f0d9124761b6801a92274224610490b8bfa18aa47dc5fd018e48622e7c4270b9e4a4a47ccff10c7a1b4247ac50d230923c62fe92cc8dbb182436e85c308e523a606392fe91c32d6c28e8c86918f13e464948c58a2252ba45ec88f153922ee3fd87fd10823fc437086d7114b180c66c489b8e0222c244ac8c70da9202600283670ff61ff44208ff12492363ca6786d70c5a16f42d085e91011223e8138a5691130a446bf47c1861a1f02440c551192121ee497874a8e3313e438c404b8486012a124c7510ea61dc43c8824890eb151423e886f8866421c06a860d20a521a6a27908882ff0dc40ce829102fd21562d2857920e51c6638c90268fd70a4418694a28faf421481887b88f970dfc13e8fef210d0b661c68fed10820b643ca47c186d60a4439bcd7f078115ee38085870c5620e431485c90485144e148830f21c1141610883951ffe4c64955893b03ae090a267c743106a264465944cb821e4e2a20ec33523710f063a888451b1e4e741dfc65b023a1cb200dc7012801004e3a187fb106a422c9898566800b004c3e08005077e0f0400985470fae20f420e88a500351076009854701fa107200dc00506d200141df83c10026151c3eb883d23f200140098547077e0f04289874d02c6028427394af0fae20f48358cb3000a004c2a383bf0782144c3a6816310aa1ff42b38447003625dc265838512a6354c852892c899700140098547077e0f04289874d02c2051448e401b877e0f040098547003511d6370843b8c0618a220dc5910d810ef634186790041004e20d87cb0836004c509800507820efc4f5854f0876273c1de85130e861d648439315214a42644898961127a2384225c30d00e510ee20d8013142627ac2a7800507820efc21d80fd020e24f41b583bd0a261d0c3ac908b198a421c98a80a10196244c4b087ef27da0c34148939901cd10ee20d8013142627ac2a7841d800a0f041df8736877b106c009892914250eee24b92c0838b1a4c4a14013883627ac20d8013131e00141b483c1077e154400d401388360f041df8013141a0f2c37c89f90a9a1f143a889eb2316421c4b0922b1225004e002841b07820efc00989f909e60eec4b089eb0a921f640e284750e86047432d872d214a24f21ddc41b002627e427986670a0a11d20e2c005077e0f043ec883506d2071426586a50da9) (q (ReplayFast.packedGroup 6 0x34f41c691b9194a0d1c14b82910532074c0e884dd15fa090c6c84afd8ad21ff43a28afc9a7b3fc45db8a4d210a409c586897116e92bfea798afe9a4f173495d4cf18ad21fec7f69087071253cc2b18a6525062efa57fca3d21322bfa57ec88321322bf2501c86d1ecd1b762b487fb0f9221042a286dd071a49246c78a031e2e1814318811f1b41216e42d888311d9337653690991655310608c801e83c7078c26d4b3da10e2a6257bc38b1a4e18a2577cc9b09f2151ca798565184e1ff4507874502ee2fc48528a98943326e45268a0f11062dd2509ca9929e6220c6138a0f17e127462a187b8937353cc5c049a58af2323a1fcc68307f1067e005819e926f1c0448540198b62006235bc3b50d6d076e6b881da8d331bf434c492188fa35122dcc5fb0b710aae1b082aa85830b044e848ef8b162692465c6ff124108be1a3822e913f0e3c44f46e98b921ba217bc2f7288520ae1088d00846b07dc11a41f1872a07c22cec3950b3917061b48cdc868b0d146af459b86b623ba1a1c37f1a790ac61a182b0890b0dc42cd41a9881e461a0cac1a9090a06542e08b9d18be0df427b87d18a8e0baa2e0c8cb035306540d48481090a11f45c9837d0b820d744158b3d142631bc6c98ae928724c2c27388270bca18f453f8491017a14ec8e8823e8af30d742a38672890b15e42028195035228645ce89bf06fa151c1ae86731902141c2428ced0fa2320c6c9939728724c2c60b85a10d0e037c5f086411372182c3038936943315e4465c1950a8628641bf8aef19da0d744658ba295df06541bf9087004a1d447f68ff10f42537469089f119da2fa45a78cf115cd28662a1837f13d624945d049eb9422421a38bc4f90e2d25ee5d18abb01aa33222bcc5c10a0e06540d4847d19da207c413857926b623741ae837f0a8e2eac5f8882b0fb62d5c69e85e5017a0dd408e8d250c4a24ec12084e1068e0d041f989ea8af30d742a38a451532364c2bc9438915315e43ed45c18352065423e855d11521704382835d06fe151c23e86731752326c6c98973a79e50e22e0c35d02ae0dfc2a38673175220ac5aa80bd06ea124429d91f10b822fbc23991e30fb522a623e881f09f22a5c413c35d12e5207e2a3871786fe0baa339c4f90251194e1ad9386851b0d6c09441958352065412bc257188211fc61a4257890211f461b41958352194c38b8195170a31040128ced18910656329854708fa2e1c1c4897b0a0e1a8c25c881f18a212449ad8bcb06c622a412b8c030d0e286441a883b1fda21043c58171198a49246c78123023e051406682590c0e182c3ca828d0ce6209c49b870b0c8e06541564a1997960d8c29d90850dae1b5459885e50c7a02f411f8af7277e12b212bc389262a049414587510ea6437c3b8879104ad22a61c4856529e6535483987fd0c0e182c7f88e18903f1bd445447179b9e11f4627874b0ffa3fc4813908517963664598465395de141c3298b85188229c484387510e8a42945e4865514320094624465395de1a8c2a384b908fa2e1c539838906d2194c6288855119e21143a892491b1e05c484486070c16196c0a28c03267a037c8108e188ca71bd433f8717103e423435f86111806194c0928bcb1c23041ca774aef95de373e5c28c41188e32fe1c48b0181aa13e46644aef88fa29cc627874b115b0da445687fc929713e48394947887641ca2b1c5471406158c09287fb197e309247bd09916710e962f385eb129506a66e783a5035212e45c78547170a23dc1c690751a0e159c2de87fb0ffa3fb43a28ff1211205c4091811f12ee2c0457786a31c1e28fc9ad8b6706c61b5c36a85e7128d383e8ad862d014d2bbe47b8b8f171a19748138b67014e366451f40a7a11632cc05380a50bce17ac4bf43a59c1e2bbc2a285670ff6201439183a499e350e4985819d063a33c2577ce0f06fa38440d4854728ce159c06a87fb0ffa20147f68ff10e46422469089f129ba20b47098bf116ae23f45774e13944a28e45368a5d2616067418e829106e24cea707c5471c221a8c25c85670ff61ff47f688411fe2383c1c590751a0e4784303860b2112384c70cc97b18822f2c1b186d70daa251e2f58641128d384e7088e0f0a8e159c3fd8fed273a0474844838b1a0e196c42091e10ffa371c1888291231e0cd46bf935b14e50e9643683a49c23373c0d485470ace1fec707886d0aba1c147b34e0f8352151c2b387fb1fda421c6284e0593d20bea701d08d182d06a60d48dcf8a8e163c2b34ced8dea1c5c40f861119d91396046842c88e7084c10a843c835315646e78b850a8e159c4bb87fb0ffa2c047f687c91fe242245bb908d26121a4c30186f5170e2e3421990270fb211cc5b3848907ca139409a81330352009c8f88a3e9bff151c2b387fb1fda37e43fe8ff121122c868428b209bf342246004dcf8ab215742a385670ff61ff47f68ff11b9e42349848693072e0e248438a0102e23104065811d210a2cc437a8c4f204e2f2c8c789dd215637660738dd1817a05f26e7c5470ace1fec7f690891b8d37161b8941f1b8a25c26e3d087180533661c48cd89b8b06741934dc3954a2d8c28e8c8e9b672ce453d851d189136ae7308f37049e3d9a6d4c37112e136965aa851d152d2c46402872306fa51ca4fac5430f7225dc3fe8b3723b62c420d4cff119661794a0f802706e2) (ReplayFast.packedGroup 6 0x3b4240855f07961c046418b4f0a86247460f90890ea23fc431585e5196605dc548455f89020654076838909ea421c4bd87510ab205dc37e8d2f0d323fc431585e50bf632cc51744f59902320c27c86fd29e6380a240c38b0a8a1b6c0ca80ed06661c0424085070c5218ac68986030bca1a0c37086bf11f22112240c02518be2d1c27b891d29e6305a199c38b004a320427c88b30e96535415a8c170ffa196c08e8ff10e5a409c5f042f7862a161a076c19506660874076847d05ee0f2c380888285ef087417b9085107a1e7c40a42f782ee0bda199c55f01da0654199847d17560f2c0bb8ba909f22792199c1950abe03b423e8481160e2e4c199850702ee13d2199c47d0a8a2ea427c85650ffa233c199455f81da06542af894708fa120438083cb18de2d5c2a383890a0e15ec48e831b184e2fc4844812505160d8c1248f70928f0e2c0ca80ed0abe05dc0ca8701079603b423e8481128e139c27a88838c56339c68944f58e020f2c48e84f50c5218ac68986030a360fcca4c90de89eb29fc60688cf09e91d8637e908c8abf1d840bb888309f2157c23e8a97119e1d4464d86fd2112423461248839106279623e85470aca1ff47f888cf204e2a6452a94f30ade2992441c47d152e233c3fe88158a8e15923b0c177110613e423e8a970716151423e88cf108a1d4436f86e1273a422461289ef0cb616f4303811d028a1cb496c8bef0c8e18b440a87609107151423e85650ffa233c2a285650ffa3fc43fd8841152e472481394d50cb6521c08e8a650e5a295242dc4f9146d21568428b0c866705dc52242f789f23692142d08529e62c92076c0ed032a151c2b387fb0ffa21047f8828505ee0f2c380862b0c5217940bb8603249232cc52642f785ee0a142a385670ff63fb4199885b0dfa423442a485b89f22eda199c5470666159a42ac54709f234e2199c7fb108249243018629076a3e1a17bc2f7050a151c19987f902ee1bf4846885a8ff3159c3fe8ff1176e25dc4dc9027161a2dd41b6830d02ee34f2199c2851abe151c2b387fb1082363c32d8fed273a04741c682850ffa1cb40bb8ff109ba0da442a42858a8e159c3fd8fed0712421c50080cb050a0ccc3fc83cb0e02344c6d585cd0c511fe627384910dd61bf484687f88dd713e464d43338a8e159c3fd886d15ee0ed47a34285850a0bde28387011f890a161c48a0101960a142ac86fd1a5e1a646d5908d0dd6280c315831928510a1614282f711062bba17bc1770a8e159c3fd8fed210e1ff419982f7141d0cce7f8877a850b151c2b387fb1fda0e240b8811d1402421c420885f1b1e492457b838f0cb609640bb83b50e5a0cca076c19501da0a144f24a1389ee2e6a4f2c3cb0a8e159c3fd87fd1fda3fc44f2908521122c3448e8b8093cb151c2b387fd0ff63fb4380838d1a0e4e7432d811d053a286427389e50b82284a50cc7010a023f12509c177262a28f214ec38f062a500419b91b8850b0654076829d05091fc62a384f71a690a761e5870109ce0e2450080d50fe213dc6374285832a05dc2b487fb1fda421c0ca80ed0e020f2c50985690ff621b42808f6e81db065414280ed1aba286424884e70712280406580d5053a1fe61c987f91b552866273908d296a1fc62a2838b1a0e159c500865b0ff6032c7f687f1273a158e827949881db0a140ca80ed0ac605dc42dc85b06d615a43fe87451a8a28642ac839320fa4d1437786990632442457f81ab1ac2507c0728d0d1435216e42d85690ffa3fc42ac907d02ee1a6426e8cf115f9216e42d89b88ac703b41428563032935862fd929e99e317ec315456395de15641c986ef0cb615a41c487ff0e3651942b14aef90be15a43fd8fed210e2bba501c17719e103b62b487fd1fe21d141428195073612e45078177140613742a3909915fa32cc99e908b22b6507c220844920b21f140768f56940742342b487fb1fda421c577856914061fea142c1950dfa0a146b08d5d296a0e2c83a860d053b13dc14e4d61850a065437e88831372220c6afc1771a8b15a43fd8fed273a331402f838d20e634242de87fd1fe21d14a79811f11e6383c51e485b82ee15a43fd8fed273a331402f838d20e634242de87fd1fe21d1426e885b023e383a441c5690ffa3fc437e885f02ee0ecc1da8883194a1d144b894f319b93296a798a6c9347370c4b88aa4910753cc6b090271789217e1c48a0101a215a43fd8fed210e521c3fe8ff10e8a535483985bd29e6158c08f89570cba029c0bb8a64850b065437e828509ce3574a5a85450716341c2b3865b0ff63fb41c5939d023a138482783b519490a160ca817705091dee64d902717e10a1614285690ffa1fec7f681950dfa421c17b877b0ad21fec3fe82f7071228047f6908710820e3c9248259076a0cca151c5690ffa1d143fd8369267a53c43ca80eb0c5a0a8c38e4797a10a36948138b1686671e7c3fd91b905120ccc1b4836314a90bde7f6838f0dfa0dac18682f68ef7358459e885f17e10bde14891b91afe2cf2142c1950dfa35140bb8195076a0bda076c2850c5e03b43cb877a85ef065417b85690ffa293469e888306d62dd217bc5470ad21ff47f887450ff621040ca838f071a363c8dc8ca50cb60a4417b89a309ba49f457e851f0a2a53c4a0f933d0c7a4164a0d4d4582ee0c4c2b487fd1fe21fec1c786fd0766)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d2a583cb070ff5110622087fa962b1ff47f887fb169a409c9e9830d16292d5e30186130dc61644a1b4b2589121f620d1c1a304092c5e04680e6961b1ff44e848978a8a0e043394115822a225c57f416f83964974181811d02de256a583c3b527a52bb61ca90b09513185c3144a1986ea084405e8d10933708441e142319a7e2b1c4e3813683b30e540ab8375042202f41e190190a56076411848a1822a225e087877b81b2036c00f46eb8396424468041d98186036406d899a81e32a2407880ed03b21bac1bf85470ef6225c3dc88dd1431225e4da85470ff61ff47f68ff12112225c842943911422caa44bc7fb1fda0dfc402872329ba151c844935b177e11f4a75477b86fe151c34388970f721dec50cc9b526b62fc43ed85e50bde1c945ab404b8002012a3bdc37f26b62bbc3bd87a1106a53748428b16912f0dfc2a387fb100a3fb43918fe102e6537408e80cb143614ac86e8cce8dd7151c37587b91432225c57685e50bde1c945984aeda6b6300c5e5908906c64b7250cc9b518a1225e3bd8aef166220d484246eb8a8e1fec3fe8fed1fe242243758b210e4a179436b836326b62ee2375c7fd1fe21fec4da81570dd60eb418893d30ed3421459c46eb8ffa3fc44da86eb17a642141b18b3911421b5a375caef0ff507663b4837f0a8e2a2407880ed0dd607140ec85650f7213e450c8c2483b318641bf85470ff620147f6872321123f840b994dd023a032c91081d904e51bae3b4837f0a8e2a24076889715da1bac3fd8fed211224946194aed81e21da42ae87050a8e0d74452c88d114a4e1a446c37f221d076657691f105260bec0e681d9064e22349c04aed86fe151c1ae86731785225e1bf8547112e1bac3fd87fd1fda3fc40b980cb0a5624948428b628a570e540ab8375042202f439289531a2214aa44bc37f0a8e2bbc3d087fb106a53742b287b909f21dec1bf8b070a262bb444b8b54960f421458e477b82ae0dd410887252826141471e83c28ed3151c54480f101da1dec2ac8943038a1a2434787690ff61ff47f68ff121122c844e6c2430e491dee0768547151203c43bd86eb19d21ff4a798ff1139a302a57fc39504e649ec0ea803c939b0e540ab89cd210a2ce41088af79a460b041e1477b81da151c54480f10ed21fec3fe8fed1fe24224577877b16411da62a385650f721da2577c3950a763fb4420940f0f020ce410b81d5007a38140b5477b81da08441e18725017a0dd42a391f11c7a1dec57787b91b192bbe3fd87fd1fda3fc48448c09204e2ee2544c0f122e1286e188917c890b0c442424a1986ba4a6a490c5470ff61ff44028fed0e4642241e482111816297ca078335203d23de3a28a7b214a407c1b88bd28f9323dc53d477b8a8e0714a09941110561bac30180cb0ff61ff43e48ff112421dea078c17701e1055607e815494071fec3fe8fed0e8a42248529099161d1e6e3fe94770f3525ee3fd87fd1fda1d148448cdc8dd715943dc86ea80270da400942f7a14a426458f41ad824a0e1470840f181e203b41e5897b13ca1c041e58547140615943dc8a990722139c17b8a3114ca42141b381ac94071fec3fe8fed1fe242248428a29053a28e24f2c39104222474380854713ca1fec3dc8a990af629924f2cfed281e4224536497b879617ac28e870103820f2c2a3879b0aca159c3dc84e7119e1d4484482f716491e6e3fd87fd1fda1d1484490a5163e0a7458745eb86da247480f87510ffa151c9e890890f72309a078c0ed01e215a62ac898481e303b425c80f109f215a42f545e789f2179a38ec123023e16f470745eb89f2091c10785e79156151493b85650ff61ff47f89085204e28a45138441861a4f4a107c4f90a3a0da494185eb25060da428e84f90a8e1d2ca7987fb0ffa1d147f8908b02c2456c65980a5088203f407f863d0c7e179c78b879b091e354c107871d16560e343ca456986da15a43fd87fd1fe2407c81388c384220e44a078ca508962972078c0ed072212e44bd8dc301e236922f5cb1f162e230c2d2843308fa17ac36e45698aca15a42a289e4854708441518a9914aa27bea0793c48547407c3fe874a81e31514219847d0f7225dc3fd87fd146e3fb442087451fe249fc1b49375071a503c9ce8d8f02c2456c31780f1091e081c0a282a292f7151c1b6839112f61ee454b93d1193525ee10887fb0ffa407ca078aa484bf0e0c0dd825e91572a644558a3891f31c543db48838a0e0bda40ace0d237612ba361c31506091a0e8528b1485ef1a1c17b455f991e2aec2a38d290aca1ff47f8902717d20dac0bb830d052235fc54844f5a79e32ca199c31528021a1c361835525ad06562a28c811166305c5078177102903b6076819506662e742a188830abe1c043418701053a283c0bb874309032dac8528a42866712041b3819501da0ccc27a83cb19061c044bd44f5866612041b3819501da13d447c86fd12f7421c9b9862a866712041b3819501da0ccc380894723c221147f893cf0dad251e38089470af6305a4a3c701053a283c0bb874317c2429454448f9871225ea40aca89202a2f82240c0ed032a12045ce8b050a862054441cba307961bf45d0908d09f253cc5bc48158abe1c0448e868396f215ee092843b21bd157e5d084f90aca49dc3fd87fd16f23fb44208ff1273a363c813811d0cb61cb45b54481832a) (ReplayFast.packedGroup 6 0x91c0538ca109f240541d68bf70896083a053c0ed048e029c10788e0814f0e442a38211014e034427c8b630ac9029e1c8836d0a8e112c05387b90546324a053d01f0ff900fe076803f014d1c7e4bb8a288d3b2a7c5498a330a8a1f5a066ca7b058229d2053c0a705820332053ca9f148e21d4549403f81da029c01f43b9971e095c62b40a78a8e0ee434e80a709da095c4dc40a78a8e029c616469d8d3a34143fe8745214a255412b8379171e226c5ba469d98ae247417443b985820ee434e8c052666004a34ec69d0e3e159c3808749919e211421d92488e3f1ff43a287fb1fda1c7c9ce469d8aca1fec7f6908916f615943fd884123c212167f68912877315741d885670aca139c0be8701062a233c42286c70cb6363a1d8c7fb0ffa1d14852909907622ccc5e683111b510ec6380829c86a3210449e42a184ae2e3a01fc0ed007e0a842a3835109f215943fd8841194a49dc51e932714cd0d46525825715390a86076803f0a8e0d4415084f91372095c1d6d4f318590d461a884f924ee15943fe9351180a2dec467885e86a30b04068cc2b014f42247f68012807f03b401f80d1014d0ba628e8b5c81a3151c0688dc309f215943fd87fd1fda1d147f8909910aa51745ae40d185d213e42b287fb0ffa21043a28ff126a2426427c8b0911b20e3466482b51b1e034408f865f1c1d0ba647082c19a0a1fec7f68598807f03b401f80a7814e2a7c066c2571499029e1c68955153a29d4523874b09f25354a4387fd0cb604747f8872d117900fe0768547007e029c06682a1976e328412bc38912a9029e0768547007e159c3fd87fd1fda1d14852825709f2029c62b945d171d029e2a385670ffa1d14852836d0ff20e244aa80a717ed095e5fe8c5d06e20c344d140a7861a25c201fc0a7007e033627c88ad0ac900fe053838d12aa2ebc62a89fd04ae20cc0098369108a1d443fe83c11b1e49249ce81730aca2fd44d785bd0c0e047c09180cd04b2051c0a287490e9a1e5496c883f054214b4989803f0e29029e1c689550ace341c83a87fb0ffa196c2de8fed0e8a3fc49ce90a5023a047c09182570cba029c39689831c1d095e3a289af18aa08c61868da8814f24cc05341c38f42133c9b44195875a0d4424240ed832a070c0768257228e186c160867f0ab21b2c0ab853b0a0208c2160c67f228e1564248853b0a0234fc1d884db158e12b48a783db0d8a0ba434e4257858203c412b835d07720dfc60f85138a8e4a6a1dcc8dd04ad0b06076825703860dfc0ca851302271a1c1ca815706e60c442ce82912672286c67b90a9004204cc1dc935f0226007c16482170581144e0ca868701e2144c12b835d01da070c4138b4f17d2151c248853b0a020bac1a184f7028e051408e8c6711ce2564270863d102a2b9c2568281032610846dc482795de234a36ec217067214ec0b58aff01b600f2289c0ed0386095c10880bd06ea0904199c5e51119065607882570a26065407686dd06660dfc30c86250bca443a404c37f25351b762a2838106ba249494d8c1c8a27095c0e1819501e203b40ec81c506ba0ccc2a283810dba225c12b8381038603c40768aef0f4250249b48be70502144c57246dd924a2d3212bc0ed01e2065436e81c30a8e095c6008df9024a1d447f8935b179226d462490df06c61cde3018ad90dad095e4da81d918922cbc1b386870a8e124429d850115de1fec41a85670daa1b5c12b863d0bca12b431283db27b2080236ec19501e2311c27c868301da06540788c47038607146248aef0ff61d2a341d4f3180119be1ad854706fe209c09445e984a221122bdc35906b628ba2afd42b01cd110655d8d28866731241bf89a4838745c40cac17701da15a40788333152206540e08be9214a1d0c7f681c30a8e422460f888318ce11fc641433381da06540e18701066607041c880f1128e1104273855f0af6298a2afc38d0a8a0da42af9375106a13d22afcbbd214a18a4544874310822d5a220c38d15f63322199c1950e0203b41c89401062a1a1c19b8305023a0e3414e82b5106a139c199419581e2065407685690abd06560ca81c301da03c42f4419581da110450781c301e206541238737071a24c436e84f913e6252a220c1c301da03c422085e98722091c39b89310d060a7c48a838d048e17a427c88b312961d2c4048cc88bd30d9c4e98a8f183a4dd4092883521c632cca67866f0cd616842f48648922b2d344598b228d070e342a286dd0d0613e4459894b19921594404c95108da202239bc2110a8a0e44a0787fb0aca13e49e88a8e8883151448a836b05221104186856509f21cdc5474915922a151412389310dba13e4583856492631d0c7f68841198a492423689be922b151482a844b0e861fec48a86dc838705dc0e180ed01e21c040e08569162a2a445f4854712612c562a285670ff61ff47f68745053a42243e2cbbd214a298a0e1c0f101da15a40e1855e8dbb2a3c8528be68d071a0c51741c396d6151412384b90ace1fec3fe8fed10823fc43e281c3211233149248951183a2024a6784f90c8611bc36e47c58a8a159c3fe8ff10ff621047f6839116d6091c25c8b15137e0e34a07939d198a49246c78207023e1824302846f0f8a18c41b386d70f2a17b40c38da096d715141c882110ace2d8ea0787fa83872d340e18b22937f32044df8b471012)) (q (ReplayFast.packedGroup 6 0x18649038271119a067c0da8635130e073c06c801f09362732244c37f124a2eba23ec37d13e253742448bf508fa1a72244c37d0af111f657981d117e90e96187921a85ef185401042e99fe225ca142c561007d07e65888564827f13dc63440a78dea18644ca92e925ed00fe09f803f014e45c40768013050a13b42a085650ffa3fc417b854109da15943fe8ff10ff63fb41b9815722de0ba4219847d04ae43546c580cb1e2e186410b848904e649940ea859723e208bc0fc82fa850b2ccc2a39085106a20f47f6879f21120ee42548c04827f00fc053813f002603b437e84ed0a8215943fe8ff10ade04ec142847d024e3b6209fc03f014e004c07681770ade151c09f87b90ff61ff47f68ff12112421459342f7a9e62c8201fc2f7014e00fc0bb854109da15943fe8ff100260ba423e8dff04ae0e9497486191b150e9623e89f485ef029c01f817701da2ccc2a382f6807f15740be80a7002603b401f854109da15943fe8ff1074a280c142847d29e61c7a1d2c6fd074a137618a88430d024ba42e6861108350e962a084ed0aca1ff47f887fb0fc63fb41d286191996196c3cb812721aa1334065847104e60bfc77143a58a8213b42b287fd1fe20e9423e825715fa13721d2c54109da15943fe8ff10f2d00fe2a3803f074a274409f43a58ff6280c7f688df14cd04fe5a8851d152500fe2a386fd007e0c543408ccb074a1b1c09f87f2807f0ee43fe8ff1007d0ee64e888c70ac904fe3fd87fd1fda1d143cd40a7827e366405340d1870626ea053c0a7027e03448b842fd8d960e6496d821106e2233490380d90efa009c88989c281a305dc00980ed07620344009839306e21bf49a28319263603b409d84ed0a8215943ff87410ff63fb412b8ab5024e3ae475581eb02a5034600980ed0762004c07683931136151c17e84f901a22a7217ed4f316f6308423e8cd8827f029c00980ed027e0ee417e8769017a150427685650ffe1d043fd8fed06ea14ec0b580fd258e371c5bb43b98a6e150427685650ffa1d14a798bb9214a297a09fc13f002603b41d8c21106da0e4c36586190dfa378437886ed0cfa261c48f413f82ee029c076813f09da15042b287ff0e8213b412b94f3077228f40838b64827f05dc2a3813f0f7230845f58a93174a0e0c0928e10827f1fec3fe8fed0e8a1e6c1d840a7814e36648b880a70ade004a053c0a703b2029c00980ed027e14dc3b4c4ed0a8215943fd8fed1332032c86a45378a6e1d145868c4a827f029c009821106da1b2c30c86fd268a538c37890ce814f004c07680a702ee1da41ba80bd0f921a042a084ed0aca1ffc3a086f5027e05ac07e83b88f93095c5b382db17191da65c485470ed2205c3fd40a7802603b405343ad8dea48e2053c0a70ff20eb43e447f98a8213b42b287ff0e82095c1dc8b67020e28fa3e4c54109da15943ff874104ae0ee43e4847d0ff11f264aa832b04ae1f223fccb6d020e29123e4c36d0dfa4fc42a084ed0aca1ff47f8874509ba058c36b941f01424efc6ad40a7814e151c3b4c5650f72231c62583ad86da21c2053c7fb0ffa3fb43a2853706da21c4053847d0ed1029e2a380a709f20eb43cdd0870ed32a4c8528bea8a6f29d48528bcc814f26bc54e402b86fe5372009c769014e004c076802b0a6e1d245ae835912ba144c616402b8ed2029c00980ed0a6e00ac3a48b5d0a8e0d641bf86731b2e3282015c0ed0026029c3b487490a6e2d745fb837f0056537229bc749017a151c1bf879b23e22fda0e8c0bd061e067480485370426165c04281d124391e6ea6e87a90f3e1ee464a4769814e004c07687490cde2a7a3a4c54109da179e2b287fb1fda530a053c0130bce029a2f5c34706720b2a16cc7110fbd029e16c801301da151468d87a30f523fc43cf87b9014d0e96584851d148d0b661d2801301da179c2a285eb1a361e843d187a90f3e35243dc83810a8a3fc41ae910f05b24c2a2f5c3810a8a346c3d087a30f5221043cf94a90dc235242b386031b32139c32d80310bd61d244678b3b14411d261c0827f15b233fa34ecd4f185623f456445eb919e2a721d2c01301da0e942f3c4ed29d10e961d2847d17d60e042a2835711510e961c085452956159ca3f85bd0ffa20147f88723281224cc1ae89251a9e1b5c1d286d489d70e0445443b989da4fda1d8d08916f50eb65b78867148d0336a4786611811029e8428b50802703b400980a702ee49d41d684ed0aca1ff47f88177019a1c942f286d7065625521d6c17724ea05dc1d68b3302ee0bde17b8976875b076417ecc05024a0bf417bc47d18950ba68428b30819b0b043b440a781da029c1dc82c1171221d462540a782ee004a01fd08516b6409c58c401381da00fc0538013019a03b44f282e909da0b0445542e993ca1a72009c2e900260bdc68287fb0ffa3fb43a285990f910bde28e8b328027004c68287fb0ffa248482a88f6802749d462b80131fda415498a8c0485d31c040e085470bd60ba43cd8d0485d30ba42a3870103820bdc50187490acd0bde2a383b10f7214745a840a7807e03b405380cd05ee2a7c55284ed0bce13ac3fd82db11850bde2a382f70582179c54e42f7872208441608a93281e1fec3dc420fa5560802053c03f0aba05f42a380a71a0a0b043fe8745041e0bdc428897a85470dac409420f86da407a053c0ed0a8e) (q (ReplayFast.packedGroup 6 0x2e5248ac1890c55244e64a847f18e923de2a285431531239e27387b128f9238627b8c6c91bb17e431548d58a1a2252466cff11129231e33d93d8849719549b8416d824a09240b6824f049648da461c0c10bfa263245fc37f117d22f637e86191a151a4696f91b88d171a4434588ad83121cfa0f7c38901aa4784306884910961ddc3ab826303de22ae1c491fe91530c5c31582ed0d810a1637a8681050a4ba2451c6f51111225e29d934d114202d43bf47f385164c543f987509113186431446238362188a441cef108ca46d49a048819e1e06c455c4875a10e0946128875090e30a2c0dd918b02624dfa437c5e5243121b62f292e083df06e490a41bd837a07ba39fc45f20d60f7c39f486790be37c2406c3371019217e20b84130832378a038c07120c6228a42ac05107c501e603c813881bb003406e48518116021c00f47178e2e32f464e414f9b96053c73681471b5920ce05c922e904f172401048178016046a240c37f0902537216ac38d0412183406a877105aa098a40acd6b21111ee63dc8c5a902721143a889189003036493d47f9a20a4e723f9c35f0f12490c3b847e382763b223ebca8d152a11ec54147c9850209f455f47c58aa621ba384c3c50e111ee60128c4c8f5b414422f479b958a0a2c5654797871a04c433890bf26f513be27791ce8ee72e9c0dd8aea8ed340a49224759824e437a38fc55110111c5e27884f318ed1c2622f846107c210e400f46f18aa642da375c1d700411a762a68880845b0824690877304591a0e1ca86ea89d3428c18543bb89d20e820c3c64d077506160c281870f290b5616a87ac8cfb04ec75c4673a6b2421a31ac553164a40ca2cbc533096100fe01f918a8a0b0dc4282456186d23302289d33f0c4d129e3ac89d487570eac6aa43bf877e0fea1d8c5690761120643687a088830a44167440184fa10020b7c31702dd105e7cd8fc3082e37b21dfcad70b96413c13940dd801603721dcc363196d0dbe322859a8663047441442a38662196c67d8262851b1584852422f845e004c076828d05463064621837f06ba144a151cd050ff63fb42768683024e3f82146c28d0252024c0b9428d845e004c076828d05460dba146c177002608bc1dc80ed051a0a8e68287fb1fda13b42a082a30e2e1a0a146cc191516321c62184f906f6120414643b981da004c0b9822f06de13b409d94f3024e34143fe8ff10e8a298c6598257211617945bc80a120562c8c11486fd1d710dbe60c88b5190d0bee2a39014833316a40cc412985f608bc076801306de13b41dc81770d060dfc09443b9a9e62ef2094c4ed0a820d5c094436f98322f8c1b181250a8e0d0c1df42fb845e004c07682fb09da34143fe874529e61f1217dcc1915160ee45f1429d8b021102117c01306de05cc2a380ed0952129c14e815706e645bc31a85970c3247c4070827324ca075411782fb0c830bc414945978b2e3fb43fd8d048c6b310c38b8c868b2f530ca3a8d1686df05cc00980ed094e165c68287fb1fda18d434086f519960dba31ac2a305b6530c5e4459798862f8c1ae837f11d6151c0948c8709ee1a0437a92e918c2184430a82e8894f05dc14e44818a8631f2220c615094d0a7614e917086df530c12b8b848547530c623429d81da004c0b9829d05460c34148836b1a0a1ff46bf86fd276a095c52142a381da004c0b9829d1a0a1ff43a287fb1fda095c86a84810196067e37e8619033d0a765458547053a2f8c1b5830d052235fc3fe874b0aca321c27386f90d02278a14ed015214a0a8c6434173802603b41b781730e9232220b9c36f053a004c076844102e60e042a2801301da165c1c0854506ba4a6c6cb8c1882e703b400982c1070215144e28be306ba50243ed8129270e0d0c3d087a90bae13dc0a28fed10821e7c47381732952159c32386410b7a11b4384916288830e042a284410b2f13b417544418062321a1b7c01308823124009836f17d20a740768013191234143fe8ff109da34a44aa8291061a0cac96586d486df03b40098c8906de0b6c647436f8e020a741b780ed002632242768d2904ae0c549da8ba288830a7400980ed05820efe0bb8c42853b0a7400980ed06ba19bc5458a910a8213b41c0812885471c043a6883f09e90a7614e8013054634142cb87fb0ffa3fb43a290a508820efa2f3c3111111110668287fb1fda166412b8c4903822e8a1dfc59917d10a8e14e80130bce0a8c16084408547004c1df85970546283a2f3c2c118910a8e1488d050ffa157415187048b2f0b0454843bf9a0a1ff43a287fb1fda166454890a517d10a760768547002632245458c4301da004c1df8c870e020a745f18a0f06d60c6c4588c19067e4b5446f429d871a4294083874329de0a744ce43bf871a13e493b90151a120ad460c83bf17c515e686d8cab1a4e25022b0c10726c914de1b6934489130a2c068447d8b2e05aa174c59105d10ee62a381ac85d3143435f42858c22185420d419f919a200446a403f8eae212c9bd4013833e00fc00986f507920ba43d1419f807e03b40cf82850a8213b44ba8564850b0d642a3828506fe19ca142c7d71925067e0cf803f01da392c1428b5b0a8e1c5a0cfc19f0e9200fa142c5410bcd067e142803f002603b42a3819f0f521e7c1dc419f8a8e0dd40ab86cb08fa12241088399133628640ec82fd123e) (ReplayFast.packedGroup 6 0xdfc1ac9369210621743d049a3871a0e245c749a18e861d1442e94c091db23b45c14967971e30fc3f68c5090bb3fb4420885c926330fc23f8c5091cf2fbc23f8bdc910304741a1485b949a2a6454387ed8712035423f8a008f071fb45c4474f872e0c2a338c1931101179e33889308ac74e44313441d883a179a1f4c6190dea189a161cd8f273a1e0432d8562848b127422a40f185860912051c3950422055c57b40738aba0a7c04980a3045e03c41b88211072201cc06093851a59028e051822e84f341cc6848cc904f20ad2051ceef22e205dc14f80930382028c27384f909ee0fa42b7874f10b62a145528367112a3fc41e0474f861a0a44273836b1afe1ec41e094b487d3028c27b84f909ce0a7c04981c107d2216c5358a8506ce237c218c74f11290fa629c84f709f2139c4738491100615844d08c128147151c14f809306d615943fd87fd1fe2028c148856f061a4f4c6bf80b31472533c31e8d532742044400f81d5244e01ac9a082031449028e14f809311120a7c04981c107220fa42a385650ffa3fc43a294f306d615745368c331656259c1b4933d211632cc8ad80fd01fe041405082290146179431e863f184e118c49080b307c23054462906b08fe12e42188f671e2e0ed43c18d7f001201544ec43e98a8e15943fd88411fda1ff4a79838d281e4e749248d8f040e047c16c83e914d50b662de8ff122b618b416c43e98a8e15943fd88411b1e49242de8fed273a047ca078207071a1ff47f894f30cba0b645328a290c0a0d9ca67864313450b667f883691966456c1f487950b42175c16c49a390823fb41c6940f273a49246c78207023e16f41f482d90f29222637e888893431d4446f499d8a0241a24ccc49515a90f4606d83d08167085c06c84390166027a4cac03b26f9227644e8f18903f148428a80bb103d263e1488aed00020b224c6c2010c51261e28693768be34f043fe45a7a96217c42d38de893070f54213497ba74227da4bbc40f1f5d25d628b920e834702240d149719ece4e547264965951224524abc045234d247e10c827481533dbc0548f7891e308441b89112910b399c7d9846b1f89207e073804708b9129e25388aa902716142c086a08127024c10dc2570251026610d80990c491f7637e862a890b365c0be40f19b3205f2077c3731c61024e078812912e203bc04984850e0222c440f822e890b08bc0bb87dd153e009454940938ade024c242947d045e030447840ef825225c4078891f06d6255c077822f0fba0c6c38088b1067e35fc3a89087192a204c7a947dd887e239c3ee40ef825225c4078891f12ae0dac5198885153e03bc54e831b0e02006c09d8a67024a3b22077c4f901dd255e1c986fd109215bc458931b12ae1214473822e890b0e242a3856519921fec06a848492af28cc510896504f63ca248fc17712e1004e21f801281e3247c21f80f0923f04a44b880ed02ee247c4ab87dd09f213dc4ba802518f6200c552495786361c0432a85010d911f761c4854719921594a7980d50ff61ff47f88977184a2994613895701de456c67994d50c5a181c30587dc92eb25d454b497786d60e3c148830d237235fc54c4975900631b24a3c27b1eb903be1b380ee923f03b437e89198ab241f4479c8dd0d3121261b589748ef340ec0f140ef84120e242a38565056a49dc68490730b4a1fec32f865d0c0e17b43ca87df01de1c4216bc2d704c50976104827b04b9097e3bc825e85ab4784422884910961ddc3ab82d491db009461b484f804a317240fc341066a47aa3f5d0870ea21d144c88f5c83371d6c0cd47c38142213a094c7eb0f86207c380812916de13b416094f316ea13745b241298f861fac094881f0a8e05dc51d85391006170448f8b68903f1f0c09487eb0aba2dcc3a587fd103e05dc4628a3a903f1f0c5b987eb0e961ff43a287fb1fda13e4a798b650a8e23b425c876116ea0e344a58d09273a331432e8123023e2db4067846f1e2e05dc51d933d091e041438a47eb8f862d9c1bf81290cde28ec3f5895516de02fc40f84e709ee2da41ea9379259a1944937864b0be600823f5c7c316ce0dfc2a3892516e51f0e3f58971045e251c3e1817711e613b448c48f38a8e1594a7987fb11e63fb45bd859917011f0e1178701063625dc27387c292ef05dc2a3870106360dac2b294f30ffa23cc51e89739afe0cfc45849478fd6024c4b849199232291a479c7fd0ff60c6c1b5838f0522179c8dc8a4c909f0f54966940721e11fae4b887eb09f205dc1b5894712e6151ca7985650ff61ff47f688410e8a3fc44278b8111e633149ce92491b1e422c99e915b19660244091811f0bae197432f80330c8625fa4b9c977149a0e3c148830d13421d2a4a3c4f9045e05dc2ae86fd0ade25cc2a385650a721ff43a28ff1118a4cf48ad9247092203f431e89470d3125cea798a3c8fd708bc0bb8a4b12e605dc525854706d653cc2b287eb16fd25de51e88b3149925d618c934492e7139c3d88d5c92e308bc77791708b1b16349e3495d8b2a11949a0495183fa27eca24494787be12d24a0c7fd118b14e43a28ff1267a422c8ad88c5196524f6066898e9263198453549218a724b441ea8d6525991f762a285650ffa3fc483983690b4a1b541f487dc923f1ff427b8564918b028407e863d0bca118496688c49233139c27684f70f62)))) (q (q (ReplayFast.packedGroup 6 0x1f6c27387a10bca10c690c903281a70e2400880d311da140427b94d5056a169432d811d0bca49b4835413f82ee0b04012822f1926312c13a813f135d07e6049822f0022086c0fc843117ee2fc440185cc88630da400890a5020e1d0c3a685f11fda20fc27384f7210e225463741f9843608bc049801103f2297454f885b167a0d8c27f843083f3086c049822f002202fc26581f917ee2fc41e585cd8fda2f7a0fcc3890a8e00441b181f90fb613dc73d85e501aa4b3463744cb82ee08bc0088c5712ce0f2e05f83ca88b7151438c42fb8252004422d8a4c81db0c541c78690802301cc10d82fb114603b4008854706fe0d74492880917ea07145e140ed802203b45e68bd1038a132a1ecd4f317710bee00881290b9a086c117801101da151c17d86f51216437440483d90f8e2c3c3e58bbe87b32c643e58bea85f7151c2e6837d043608bc008835d0cde24944048a5b17ea2f0c05f853d0ab234ac846869305f6188406a87ed2a1e11846e68bdd07b2149c21c84e70bf327e426f45cd843600440768bcd0b9a13e46768bd08b9b0e2400880ed199203545e544cb916a2ee217dc92517dd0b6e5238a930f9628ca009c7e90a0210dc88f85cb21d5004617d822f0026132c16d86f51146242c00882750a8e0dfc17584f7172a2cfc3e58c688b1f0d5c2a3837f06861f6c175811d0bca139c93684608027132c1178013002319fc2ac81570d9612443f4850109b610dc21c8ac7002200f42e5947b1c61004e26580ed05b61bd4451801289bb115c81f43cba11e10e41e544cb90f60d8c17d84cb09ba0dfc11780bf06c614f43ed85e50a8e0bac27384610a4e15641a1811d09be1a3c344873e89bb15640ab822f01da1b2c3f4843909ba2e340e28c0911be53cc3a884e709ee3fc444a8c3c89bb313c3f683cb1879132e43d83630996151c2c7822f0aca139ca3e8ccf119a1e8a265c0ed043631521e5d38d09fe0f542658851136200f21e3c479114214aa17dc0ed22e10a7643d8a9684a3151c649856510062382076c17701da0f2c47780730dfa0e4c2a3822f04361374451890b122a17348e1867726360f1c301825102522c645f58947158509461288a4714661cac51042518f060a74584896316f503b603986fd0aba03b46638251045e086c52b8bf512821d2a128c6fd0c32496429f8ccb0cb6331c117821b0c4e17e42f989a904a221a4533425190d2405461540ed81da08bc10d81290dfa24641c48bf516022faa076c6fd043609440768a47153a32fc5494251845e086c37e891905f6094449148718a020c7c43848e792ca192c9bc48718d921b1c41c86510b12267a12bc25712d520663a288188fef397c72d84bd1ca903b692388f301d91f76071812e8f87358c89d864b13190a763c1829d035a2c9a3c1c1ad15910a76104819304f63b940dd8f391841004e0098c4312162ccc14e8a75214a1d0c7f68782853b2e2405f83890f061d44a16828b053a30122f3c33729910d9658e88e706ca52b4a6580fd0f850bb6176862a8b9b0c7c315862912a217342f34749871221c22f3d35312a250a40db800b209515061ed9292819b033462e866718150eb60c48626865718543144275817e502c1ea850d211e260c03789db2201095e2f38aa50cce29b210dc22f09da0b6c03983ad043602fc0bb8749024e53cc4aa825724d22ee41bc81290196186436e827484370b6c1d6832b1146086a195c74905b613b42a085650ffa3fc425c83ad00e608bc2ae895504ae0cac09486d70c32179431386fd118a29421d6c2db00e613b42a085650ff63fb41d681770e9216645e943ad85b613b42a085650ffa3fc43a287fb1fda01cc11784b90fba1d241608bd314ba1c041b4908b22b632cc86a890b014218f42f280cb163e249c073822b07591f7616d84ed0a8215943fe8073045e12e42ae88c514ba4d4452d43ada0a204ba16dc4ed0a820d8c1d685650ffa3fc436b85e50fee1f741b184ed0a8215943fe8ff10dae179416d83ad02ee385c12b919917191f761d6836309da15042b287fd1fe21b5c2f287dd22e11fde37a862a875b0d8c14f84ed045e150416d85650ffa3fc436b85e5075a02fc0bb82c1139e0a841268e171672235449887f6854313b42a08565100a1c8c01582a0939f385c62e47f78fee2ae21d6c36309da15042b287fd1fe21b5c2f287fb1fda0b6c22d83ad139e2746380862a939f166455243ad88b60b041d649c790a2502a1d6ce1714f50a7637a92e9075a1a0414e8611243216447758188938b504c111484f849a072c18b81fd12a24144a87448f939e2e3c1c18c0a81a7213c62740cf8e1e11bc06980cf0fb21c542628631091d2576a6e8ff7204d088e2fe8223118603048bb422d84fa08b249ec1e512b91c2636d893c8a9314e438444ef8a9213ba4dfc39524a9033625c80cc9347154465d404180824e6a12ec38304b9217e273885e830f16140c348c39186470a478c37f13451bc605c88f08d3b151c378458b8a8e1a7214ec58b053923be2c088ee937704a45b84093853e024a4dcc3750a7605aa4dad0191a4926be1be8ae884930e0c124434582b2271a0ccc33d068900e601c8198903b1fdc78747ab8672503a307c60f1c3608a4705460f9e261eac7b545f18a8e17c42b2435f86be064c91945d9a10a4f4c41a44358bb2183c21a881c934b) (ReplayFast.packedGroup 6 0x3fc06787fb106a159c3a5836481eb00441c68031016a08bc401809306d2034c5eb8bef09ee21342d285f1177e179407e89e904f207542a440b5806200442a28369012608bc0b980c10436034c123893316322fac4d080f502c2422c5fa810501fe033c3fd88350aca235427b8bd8802300c41b48093045e05cc060821b01a600445fb8b1f0a8e2fc429c880317be13dc23f85650be253c43fe80fd0c7a1d147f89037211632cc8288cda8063034c05a8093045e086c52b8a5510c2004452e803114a2030451380f514b61c0408184f711ce294a081c0b501a600c4528801114ba218410d8093045e29540608a2701ea296c3808367071a151445d856481eb0d9c1c6854509f21d2c4a58d09056a33242d287fb0c12181432e811f08de17b43f087850fb1030606087ee8063034c05a8093045e086c52b8a5500222974059803106ba4e5c52d8a4f138a1a1c51389a5050228744ac8317039627ec4fc40ed9046456a069c09301a6139c11780ed0f6203d42a284f7214a1d0c3a28fed10821ff42b382c30436217463440f5845e03b406984e70f6214e410d80b501260044a5a84f7214a041c63a87430e8a4b642488fed0ffa18f4637934d095a33442a180510ace046c07a866f11be1fc44989507072a1b0a076c22f01a6139c05a8093002203b427684f702062a1c54085450922042c53789370e0228b43e1887101fa230c50f838d03263bec78387f3062a2982081c0d3045e024c27680ed06c602cc27380b507aa22544e38427107e1254391938b29f203d4328864b0402259449f86250e0217cc0c4821f07e6040c9fd8a7482170d8c27540ed86c608bc27380b50216151427c84f701da2a1444a883503f220f2085c0111ab1040e05a801114da29ec145897906ae13b427b87a3153e094454340d381a60554081816f02160e34839860306c616942f28ce282df53cc05a845b14d5042e2a380b502de1592081c5470126091c1b085f10aca042c08187fb0ffa033c40c416f8ff620147f6872311be502452f415581a602d40b780111949034e0aa854501a60962067c8411fda0e34662939d2492363c0c280ce84b3024c0b981550a8a096418a93d30ff6159212cc155016a151410d80ed071a0b4c8398d0919920ad42de846f023e3c5c318879908b6534a0b9c0b522e105560aa816f86c2041c2f84155845e02d404980110a720d8c10d8a9f11ee1c642b28aa50ff61ff43ff86871fda3fc43a0816f0daa289431e9379269a055454340d38f9a159205ac093002205cc03980b501a6096427684f909ee0a741ae824d05424e5c16083cb17ba2eec5eb884f134a0a0456042c197b209d45fa42a196320f2c589429d97ee0f2c5ef425981a60dfc3e880d382ee02d4039801102e6034c0bb80b500e600445e9854502e602fc04985650ff63fb4420825921ba16942f2821b259a2f3490c849115de0b0212cc177002205cc29e83c707b1034e27684f7179a0f2c5e340b581a60d5c00881730126151c1bf8ccf1cf61e8406580b5017e039c12c88db00da00f471883350f5509660088173017e034c1ab854710120dfc70b853d04b20f2c17584f7296a541c2c74259802205cc0698357199e1ea43cf837f1c2e151c4ae8567194209d448940d382ee034a128c789271a509c9bc40d386c60944008817301260a7427384ed09ee02cc12c82751872034c2f286d7106a3fb457788df17fd034e24880bf0a7a543c230921907be10dc81983bd106a2b1c06986d4853b00440b9836304a215142b285a50ff61ff42f28fed10823fc436a863d017e086ca8792cd20d648641ef8527086e0a7415082c18126237c9ce87811b1e301408e904f26b90a86049818d1dd61bac3c0429d80221574382851284b300440b984f909ee51841e58c3c84a305dc0398093002205cc1268b39017e086c62b83cb10f630fc4988c5d09ee04fca798ad3109e302a0b7c39502dd012e108839512a60804108839512a6408c0eb804b048608f209fc1e50ce104a628686c481db116c54b40d38c7a1dfa049c22f0a8e024c09480d3071a0d8c4aa80ed214a041c4d085f1174a13dc4018b9281db024c069838d12aa04a443d854701da292c5238a45027e28fc01587a10f5207e642e9468827f08bc2808a4500221c0409f8a4109ee11fc7e240ed845e024c06985390252151c0bb80bf01da0f2c0fc802b19d6163a0fcc491025221ec1b18547171a2e0c28084f70b4a15942f284310ff503b60bb809301a60e344aa812910f60d8c1178b89175e09d45ca84f719f9034e0498129045e00441b180d3149a0bec0838bb10be2200c50940d38022024c0948547045e05dc4788b8f05420bac5d884f707962e6a049c547012608bc1c481f9004a034c1b482c101da2fac4018bd709ee17c4839856529e6535466480ff0ff61ff412c82d881db07e40698547058219bc1b48025071208bc8528107202a1d0c3a294ef0be23fb442087fd024a139c27b8cc5249209443d88c0d04b203b447640d383f20094049822f01a6295414e8363099629cc6c989af11aa13dc53f44cb858200945498501045e0e240088701027e29fc27b90731992094c7b7413f8a020f549378d1281a7024c0fc82c1004a08bc0bb80d317d62f2c1e5835d135e13dc5eb40d3845e02fc0bb81f9071221ec1b1813f0796124406989af0056)) (q (ReplayFast.packedGroup 6 0x9bc4ad8d01013e01340138d14809b05ec0d781b30c420134047815d02510136310804c82bb03940ae412989de4a0c09485f882bb2454286810702de07ea04fc17b22fe0b9411e804d01ca023c04f852102ba06ce34885450a3a1a3a0aec17b22fe013437e817b0c061c046bc87dd02ba437c093879f25061d320aec32d032626ca026c6b710ce17342f784fe80030ac40bd8603072a05dc0788303060a072c1368267023a435c1a989530d9600044be8119050618f402680e50d6e143408389248233437c336404d8c7a0b9402684ef27621a42078c39508960dac148830d02ee283c0bd815d01fa03c443581f103aa046413382c70c7a468c49286b701ca069c85489530cae1d7a08cc0f110d6075c08c872c81e306cc17f89230366072c0ea815d01fa05ec5078177061a0dac225839504ce0b1c31e91a30c66249417286b704020394021834901e2013496c84ee858f072c0ea8291059232a44c741b382ba05ec507830d05220dac2258395266e0b1c1e884290d5a45ac01d82c90dca1c0434b82030b0a06ca214c395266e0a4434684d909a6080421480e3008609bc10b89f8885310a42db8e4487a30a44186815d02320b1e2e486952706432a0aec30d06d6112c1ca815d058e17242e8827301c6227a163c36b0522057418682cb0c664d7c1638395101e114c48d83d127b9227e14886950ba24cdc101899482bb0dac186903d058e21ac39681d503ae057444f826702330a44186938306d60e5448c8291061a4e0c1ca8801219604644fc4925a5b21432491c291061a4e0c1b583951002352c0eb891b0526310248dc291072a2466163903d05964d7c0ae864f101d2456072816f2a05244e3118f1b1c8611b478744e9872a13a2481c5f50c42240a487c90f1235063e7a4818f1cf1243e41780511fe50e2e487843507160f62487c38106fa0cc247bc2b505f6198c3e648f385f609e41c3879506da4b8a476c66d12c2105a067c553019d239e7708df702863a5a470cc3914de153409394ee91bf37c446a88db081a37a246dc41912ed1c7e21a845b0fb60d7438f48d59bda3f0c2088faa919b13fc26281bb0fa122ee06a8a3e916b2adc566802515a52256194844186e21102167c2cf05220c9a3f3c7e71f09219625e84bf1dbd208601d83088fa7499c41084150fa520864108de2869b0d34432488b81fa1b9a43dc35b259d087e18b821e8e130e0497d45a58f42124427e9032819b1c240668c56883b0c4414887a1083a1e8a277c5a509de05ec51544ef911628dc2778a3926a228cc2d284fd10f513be2d286fb0b4a21ec44584fd146e28c4519837f0b4a049ca6187530eae40b442592011472142451684ef0cb6199c6aa8a28911721ec28585a490f721ec515837f0b4a0d7496783a114661e842aa8491206621cc51c487b82f61692438c5f9032619ba433cec51d12050c6ee434b9b6a3b040a48e6e858f0d2c00082c690c30a2c08382a68b4f03543ed44298852169a42fc5af0c55169e2d38203268213e242dc51d0bf102e61b88353138627fc05c884c909f10d40dd87ca909b0cdc987482386fe33fa40cc55102e1201601284f6900701cc84383308faf10d484384ea890f1054243401180221f5a38bc0110e2d1e6e008879a8ee700443b947c980221f22243c011090d1ffe00892c28ffb0044a1747fb802230a23f9c01116151fc6008890e8907004424147ef802231fa3f6c01119151fa600889ca8fb700445be47d9802229a23eac01117811f460088c1a8f9b004460847cb8022301a3e3c011185d1f0e0088c308f7300445ac47ab802232423d4c01118e11e7e0088a9a8f33004464247838022314a3a6c01119391d2e0088c9e8e5700444c5471980223112375c01118751b3e0088c588d87004449c469180222c6a347c01117c919fe0088bf28ce300445e7466f80222fe2336c01117f519760088b288ca300445a9463180222d2a30ec011166917e60088b5e8be7004457845f180222b122f6c011157d17360088ab28b83004456545bd80222b422d2c0111469163e0088a768acf0044551456580222a0a2aec0111115151e0088a8c8a8b004452c454380222a82289c01115f114360088a2289ff004457144f980222b6a27bc011152913b60088c2289d7004462644cb80222baa262c011173d11fe0088a4888df00445d6445b80222e9a21ac011171510c60088bb2882f00445f643f38022325a1ecc01118b50f1e0088c8c86cb0044651433180222ed2196c01116c10bee0088c7885d7004463542d9802226b2160c01118c50ad60088c76854300445ed429d80222e5a13cc011168109661c68553099221143a88d8f02e2196c19842518aa60dfc092939721120cb49bf422fa9862a7a0d0c5fb0341012e2f285fb00b2012a10dc6930bf107e6347861c80f3125403c41c38d9a1b3c0104131837604c47524173866a39020b7cdc9044e08a470341558e2a1f52081cf2122563d1204ac54b0702070c28e8fed10824e746628d8f249219b426287d9012a11bc21a40f5a6564e72069cd6b232d0306433885f082e10547cf40b580222cd4a228bce812700443dc8b8a80e7004464c40318d0e4bf2008c073006202d411788030a72024c00880c10a021704422875105850306049822f006200442a2836902e60304069824701ea26840b0908b020a) (q (ReplayFast.packedGroup 6 0x114404d862482d308cc134826506a605a450383450bba1892128c23501ea10b413382f100ee412c12880e71a620866132821884a308d407a842d04ce0bc403b904b0b6a0bc403b9049026e00740648211043305f41d7948d06a503d611a821901e903de2d983e281eb413c178807701ee44fc0dc811d04a2196c15c80f518290ae617187930eae0e149ce81710aa231ba133c23501ee44fc17880770372427c2e985d10022094608e813701f2136c29f855505f61f343fe90890ea61e4417182dd11ee0a2c150831b04a21baa11ad13f05e201dc0fb823520ba46941338a0b0a2a148c99790e7208e0c2465882b9064a34ec193432587224b6c1ea926285730c9425886b91511099e248913e81ef44fc17880770ab2099c0fc8cdf01ed099e2ac80770ef203e409b4219a09e004207bc0f705e201dc89f839904ce1b2c8739047026e00740ac80f9043209944e189bd05723fcc0be42198d960e6496d8159003a156419c817d01de26f4073821902ce0d1219cc5590d96039c0bc80c908ae14d425742678ab20bc41c98319254607e48d240f7a27e0ce42ac82f107264a8c3658077076a0ebc92886ef04ce186c07b864d06a6439c1a4433985e20c8c17880770dea0ce40f986291146347a19cc07720ba4134a71923a84eb03848f8413f86fe0edc21883630fe2330c70b847f08de333c34387a10f461c8c2808fed10823fc422d855102e2047408f8d3f21e6449419886e10c12181413a84c5017e04fa13ac9d5261618bc19c413f88b6217414f8275209e23ec65387f3027e0c5c2f643b7876623ac21a43b382ee4a0c23f43ad8a8a1f646b3854286af421c27643398f0a191c3f042ffa3fa05ca164c75125a506ae2fd81ab0cae4762163c07522d102e63be80b88557154c1a14299828a0d0a141c55109ed09be1b4892b073d09b67f884f4842f1f640dd847e83eb0d741b3861c83e307c4338835b0a8907c61ab83610b1d07b63ec85430cc6159a0dbd417055503c633688b30cdd02ee1c28795040e366a025c347219900b69f087ca8023235446d88de800305ec000865b01e222240bb80bb0cf61a143438701123a0044336867f0d221a741c681270b3200b43ab93570759004605d80010d0e1a1400d8339001e100c18a891d02ee222402580f1036e1a1c34e80110a260cb4468874a80231a1c32d838d020e4294a7687430be61ee43d58fed108200440c98cc50dc611c477f41b78e020c5448e86870cb6159c277850d0f3e154c1c68193024e16643ab884b0dc6180c558862305fe3a6a05dc1771112000432d80f101761514337866d1b1e21147f881b727a201320dbc17701e21514000865b111219b46c788451fe232cc2f2915b0c7a211c38d874506d2248415084fb0d5502ee0bb88890002196c0db856706ca02ec80941b782ee000432d8d8f108e1c6c0db85430c8a1a9a0dbc0010cb617a46c740bb906a20f442083a71b1e42942b3404d8d224214347404b862602ec026804a81770c4c0e58391076e0ce4496404b86260e44000892f068e35dc10b83b30396012c07893ff017624a493240bb8b9207f44fd81b713f24472026c1cb1179012e1b681f501c20364025902a8023079410e81b1237643647c68dfb045239e2000c17b009a004400080f1048e0ed49e780ba808303940208cf881770da436b92f50dce20d4083810501fe033c336404d80020ed4665401182f6000400881771996159c07881770a8a0c4c2868395062a150c02684ef032619141b184f7017607b42a385ef142a216442287510c061e04132891283db064c4618f0f10ba20d40cfd3cf212902ee4f78544809b08444f74011876a00060bd80010fea05dc00887010dfa013405d85670a860d8c9e98645106a1b5205dc0010fea004438086fd009a05ec05d815da5060d9205dc01100021fd437e804d27a63652026c17b02ee03c42a2866d27a24f4c34881b30e8620d426788c329964dac659401182f600044df81d703aa1fd41ca817701e2252437683b70c460cdc1aa8305023a189c2f280bb075a004431e804d0cda4b9c9ce404d82ba01349db850c809b041c02685130ed2429205dc15d005a4edc2868513009b041c6b5838d29dd00b62a2868f0cda1fe484c400181e20e540bb8001129205ec1db8337060a047418181cb04da0134016861902ba02ec9db81b282bb13bc348832d20ae0e34708412982de385205dc283035d013608e850d0be242943a18fed273a067c289402d81660e5400083b7066e0c0c13681d703960c1419e833b02f625240f8800f01e2184c30c88c30a72106c7a5804d01ce168c1e280bb271a03e41ea89ab29f604a46dd8f0f1dfa00b4739412990e207b41138ddf065a19843dc404d816609b40e581f1001e039409483d5011627e489e804c82530394947808f008e01360268f868177168c05d83c513f203e42ad851109b900b60168486809b3e0c7118e5115c23df2008c9c9093604e2000c1f1001e0ecc000400f872a480a000c17b02ee03c4000800f009a04a40d9862104de072c13681fb0e020a0c35b8f870086022c0ae8011250617e2141d0d9008a039a137c17b072a05dc0f8826f01c6080c9a081fb8b9a143428e84fe83e3099c8ac41298002003c04fc6210a9101360138621203100061ca817701e200041a38299052e046c00f877b0166) (ReplayFast.packedGroup 6 0x1f1c94187d481e306b407841ed8fb215140f68dfd0acd0d2e4328edb098e3f5a1a4c21106da0e441a943399da23ebc2608fba864b44143eb4301a55a0c8a17dc13305250bae26a84d708a90b260448085003d0b0e3bd8272828f0d2c4b78145028e36ba160c47309410306060842f00b90ad63ff8eb0853b0f9c02e42798002436c4218d27112109468b48624847b375475e81431d05089e30b9284836f1f3c0db8e09044e38aa0dbc22504523c320d5d283082d067614681b72876201a0b1c65d0a3a1f42040c08100b90046216801082c302cc40f801e8023004402e413788aa20c2016c6710f0600b41ec40f588561f4c02e409586e611f2041c53906d21d147f8856102c632cc293886c80bb067415a8137047a1bac13c8c3f00ba30e4041908d01ea30dc26482c88107067411e86eb04f21bec61f405d833a08f461b8279187e1bac02e816109720ad409b855701062e0c84383890eba1bec3a888e1178e277c3a280fd0c2242641d581ab1659020e0ce823d04f230fc42b86ea80bb03d402e8095070a094202ec0f50cce13cc0ce823d056a04dc095828d178e351c07f810502c20da413c8c3f12da15348c587510ea61d143a08791205a42640b18153099a2cb4052805d05fa1c2c5c18727089a020a0b0c19d047a30d43758279187e155c14e87510ea61c6c0b080950dee379a150c68b1aa905860ce823d09e60ad409b83690e8a058407e816301423fc4375853504f230fc659915b0bca18f423183df0df6118421b83ab01ea199c355429d833a08f461b86eb04f230fc42b9087170509e60ce823d0dd60ad409b827904b230e213cc27926a2025213cc23d033a0e3437586ff04a21e7461c425189720ad409b819d047a1bac37f88e129da03f419c8bc6847b05ec12882eb0ea208f450782c301e908f612882b5026e0a8408390a525064b6437387430e8e02542f2878b047a1474160827901ea18f418a82b5026e0a840839509043a3a2c78388a9237509e61508251056a04dc85287432506025408386e70bca1d1c3c5823d06c221844b1822709f20c7c7a9423d856a04dc1b08279123a0db407a828b10c20644479823d014e081c8e3829c85d70ad409b874505d6429415042eb9fe21d1412882b5026e0dac99e8cb301fa0bac04a831b12e50bae15a8251141e03d409281370d4622cc18082fb0ad2491c14e86030d320bac3f581ab04f1094615a81370e021bf404a82fb25060a8412887451fe24cf48ad80fd0c7a354c45980f484a30ad409b8701012a4a0c15086fd05f622cc12842c385864222180c13b0a221c5c76e42b582f206740bb86ea84a30f0407a419d833a09441a4817906ba04dc15a8251064a0dfc2648904833b0c040ce834984a205e409b86fb06fe253216cc5f50c22189a0cec09505b20ad41288b9b06fa09f413f835d168a2b7c0bc813706de06745ef4301856a094437f8349060209420cec17f033a399407a42d984a2215c16c43498f3a0c9216cc2b5064a094416c8879026d05fe187817e856b0ad41ae838107421e8c1288179099204da16cc17904a10ad61288179026e0ad41ae81370702330c9cb80f507924b3c1a442b5812a4d444d3812284a30d7415a837f05b2094417d835d038a0a7453e82ea85b303d41ae880905871544175425186ba094415ad2cf0f51094612882eb004a0a741ae838107421e847f688410a020b0a128c35d272e03d41c082d9012a048c1d081370f422bbc14e802505d5025615a8251075e31b404a8c7b004a2e6404a8c7b078a30f415a8179026e1f94108901f066a503c46943c582f60ad204ac3c5026e02541d7cb43075e14746324095856a05ec61e837f06d21bec1e883d71b52507c15e80951fe232cc3a282b518ca233ca50905908921994a7f43d79bae30f21e8cc3d19862f721d7c2b5012a05ec61e4095856a0f1409b809518f621cc1e2813706b60eba1e2c1790569025615a825918e631b4994802501ea2e6404a89c516850ebe9678c72869310745ec4345866e0cd4a8a43398a66142c1348d3a864b31d41928137067221ec61f433982f60bea192c17905f5048e1ae838107421e8442092490aa63fb48cb83430f463fc43a2933d1966456c84585a10c7e00cc0a88123023e024432f85d712fd0ae61ae870884d3145ca7e42678aaa1ef2132c13b007601ac18b808e84a305e409b42358bc62e420b4c6850c2e075c2ea41378aca04dc0bd8a6e826f05a42b28555026e2a1c1ae85a5199d0866563914e82d3370454041378aca1bec6e0879d150103d607a8bff06ba1f340bc8a61026e214c607413781ea37045ff40f582f61f3204dc433134501de11a80f5085e099c03b83db038501de178823501ea10b415c913f09aa135c217807704ce442c0f9904b02d2439c8238137003a05e40bd82190646026c073826904ca19a44e1409b88ae032404d9182843300740f9821901ce115c064809b1a3209442998a068137026c24f8ff2843308cc555416b8702518a0b4c2f1046a03d421682b9227e135426b842f04ce05a41eb845708aa0bc415c84d909ae01dc885904b2092411c09b82190a7a281c0b58437075e0dcc010832313922c5c35c82330c4d086610c8b168573439c66b4251887a178448f4169a27e08d407a842d09ae10bc13382f100ee412c1289049026e05a40738167140e))))) (q (q (q (ReplayFast.packedGroup 6 0xf8a201c3d909d6183421a43f186624ee43ed426f84de26ea1efcef50ce1094612880f485ef1bd44518629140a50a417b43b1a2de0dcc0be43ad85b20e4617b862887070634185435f865a144c0c9866c86b310247ce406780ce0fc216fc41d04b509de13b8b2e85bb10a41a581e685af049460242c78c520b1c07a42cf917629ca15ec4a1043b160410e801507fd0a9e167832885431bec15042a386ba1c8214cc5810a810a0e141834b081a3792141cdeb082a3e6213bc4d5169908762c183df087908361ad835909dd082e7198fd1088e3f0a103c35b053107a6000817c837f0c44343899c82db3fb406941098fde18c47d084c48203087421a861d04f616f2068c51d0fe5028e262827d014502ee6e087b8814f05f4029c2770fb2029c068847f070a02ec2a2836b024a04042a188b30ace042439e816d21121d4c3ab8791109618649a285690dfa2124a71879f0276143432d945909e60b8c07e815303720a4c0f581e91dee09cc3bd82bd00a6038487884d682db14fc4c24109870a3fb414181708203034423f80bb0382151205dc101017613da080c2770fb20a7c068847f0722029c1b38543075a1e7c16f85690acd02ee2a882770fb20a2c068847f070a0e44053836709de15740928869211202ec3a887530eae1e1c3b887911096081c106820b05ba06e42e282710202180c2869249063e159c37c8ced0fc50406145819306be06fc153852d0212040438a40d184ee1f6406885450516029c2778383285a1d4415140d181a2150c44d80a709de082413b87d907060d9c1c98567262a1d443aa87710eee13dc06a860d05ae4d52068c6a301a1029e13b87d9014e150c459856702da0ec423f416d814e034613b80d0814f12bc13b84590fb215141458363014e11fc1c184030ace11340b693150a1a1d443a9831f0ee21e4416e81b904aa24a4724444d8fb2116498a920b0911100e053847f0a8a09dc3ec847719da14343a4879e814f100c0538566880709dc3ec838508b20e442a2828b262a1d4c3c882dd03724c62151d08709ed09de13b84d90a8509de1c787011162151448e84ef062a000423f84f704ee085c28642778712035484387550eee18ac277820912a206e413182850c1a159a10bc19304f6100a068c3890a861f6422c88b30ace0e4c37e84f701aa154484387550ea61ddc3c880d10a1a21242a283ad10d209dc3cf40d18fb2091c10b844d0546034226cc00108fe20142b386fd0ade13dc2a290870c8a1d447f8819e89af150c00087d92426159c37e8569199618642b1435786ae1f6a22cc1250fb106ae1f981ab09ed10266f784091f59110e287891087d709ec1f540a38e32028c3f643eb83263bda1dbc5f90d2233543f943b38e0a3d4a1d5caab0dfe232c3638cf1140a118a1bdc85f29710dbe22c80c085fb398c72e840b1cb105067f981410b2d0ab61b286450cd90a3e1d5861113bd09be1db843084c3457407a41d188620ecc4dd41bd80c611ac1f580ada14e1012051c4d501461f44056837b06ba1a8c1cd83a10f4636646e28546815b1a3c3228442814713541bf80a30a8e02b41b7868e815b1354051854703a21354051854705fa13141568371053e0dfc169835d0fd220dc8058cff0f421e8c3d386430c7e17943ba87450ede09bc792933d0322028408280ff0482081c3ca81bd051e1c4439a87df015a175c048826085fb028c2a387e905fa048c1e342ad84fe07460bf84fe81470dfc15684d701460744262827f09fd135e475868e855b02f41ae83a30f461e2429d91f108f21a3c07e8ffb0c8a508415644d58c6205e4277857b0c62135c5a7885709aa2c1226bc6311412340c3d184c9169113561be8a7d168d134e6f98fc9081a3ee2267c6c110264afa266c7b5099a3e042638f8a899b12fc3f3401985220dc49c282110de245dc1ca80190475051e0608051028d12be18d8701116212bc4e885f5067e4bbc260c6c90d8e118c31444b18b4e13b2257c4e70e020db4458817b02ee0de419f831b0a6e24740e086550a020b2c3ff80fd095e4cf43a18fed09074e7424144afa8ae1e7a253c7011556143c465862b0bb6118c2c3449f8d9e1e0c90083d8891f004425180f486cf0da41b384ee890f0cb428e83c688f711ec2de44838e965174198447d917e1eaa23dc8bf0be511ce45f846e88a339d4228859688c718cc41344518b92008a225cf6308163d6a224c34127be05ca07bc04701ed000e2998002836f2074307840b036d10be1b88240885b1dec3df42ff86820cd417f41e79eb63ccc0f38f0a885722646a183d708533cc47aa81e71e1110162028482879b10141e643cf880a0f3a1f6c40507d90fae20283ea80bb11ec02e441d89f6017220ac41500b9106620c805c882313c402e440f88220172206c40f00b9102e206805c8813102c02e4407881201721a5c40700b90ce61a5833884f31be413c434d869e0d32018c3950061086e2ac821a8837154425344139e76123a0c3c593030d07e62ac81f887770e341dd416d870605b2201c1e511050f9e0e189e687b742d406042998aa60a646704017802e205a1ebc41300b90f4633884eb0f96163c2a881ac878b04d406d81d509d104fe09f89ba875f4b4c22d421d8f921fcc13f85cc83db13f40084129843a1eb409440f183da03c41b0c365250619b2078c55301e2) (ReplayFast.packedGroup 6 0x3be062908509ba4b4c3f740c5818a1942076c0ef0736013402880ed06ba0dfc1d087a31fe21e843ba84910ab21b2c0be83971a56071434981570a76180c30886150c4214c408191f104de043439f8109087a027419480151c9223940ef879504aa3c82086c4970c7a402a085c53b0922543c8a583e10946086a084c73f004206840849085076d040e05f919e81df0d741bf83a10f463fc43d08fed098603bc05f80bd09ba4b4c27c943881df0e6c26191f106463d2a076c4910ab21b2c7a9908d1a6e11dc0be80e502ca059c05f8dd31d0214c40a49335233e3dbc17a8ccc815f0d74137827d098a194204ac35d07024a1a026c39b0db60d741c0804d005d01ce13f84810be1014603989eb06620d741bf801307421e847f680d301960144295817c80a30dfc1ae80510a260e843d18ff1065a0f1c140817d1dde0d7c2784051802601cc4f58331072a35ac1ae81cb00a20c3c440933680a30d740288d6b06fe19b41d08343259e330c3d087a30f4a04743a580a71fda3fc438d80d3078e032c1e58d570d060d94156865b083a1aa2028c37f1056013606589c101a500be6b5835d270e0134017817d0026180c028845b1b262b64a1c4051804a365c09f404d9ad60d7438288a4805f05f41ae80131ad64e1c301802f0e0a18a2017c39506fe0d741d087a1281e1e8c7f88d6b06ba4e1c301852b005e0d741dd831102160132017c0bf0db900b62e685ed0a261004265401380a21f2c1ec801326521e0a009c0af00a20f642a7807b0f961cac01787fd021a004c296808111664c5486f94410d9e1d443ab86090c0a03f47f8884b0dbe19ac01680a7035a03b4659402d8f124d6c29d867108f24d341dc861d0c7a43ba009c01300a20f643e588b30d9d004e02883d900f6245c0a7810d00a20f640578013005a1c6402e9085021e1f1430e85e501dd00b6a878901017e14f42f281f508ba1b4c293863d11c5004e0a7810d000e01441ec87cb015e040c05f801303ea187416a871f012a140433890511bfa196c0d185e50da618f444b81cd0059068e3129219043206da009c0bf02ae0dd42fe824d0eda23ec67789b50025040e38c84090205053e08680af00a20f642a7807b0f961ff405383d106d253bc45981fb0daa03f4367863d0a024c04259824b063a0b441f1410fa10a1b5c30e836311fa19c2086c05107b202bc08684030c06153c3e587fd02fa22cc98a86cf0ea21d5c2838ff11096189436f85e50cb60f2c38c90850dae1b4430e83630c7a02f44cd86710d8a0aec4dc410d80a201ec86f83d88207421430e40ef8e4a1c7a028c05106660d7405792eb12c10256059853d017e03bc04a831d021a02140d140c5a5a61972017c02f015f0e74275402f805e3d4c0628705015e0d741b181f506d219c447e80a6815f1c14028854f005e1ff408187cb021e20d49cf86e10dbe35b4301865b0f0618942f286d30c7a02ba087d3330f95040e01787fd07461e840d98f46815f1404362405187b213fc3e1402f818a1ff401781030e0a1ae4a4880af005a0d7402884a10f8501461ae839f0f463fc43d088410a9e1cdc370402d8ffa0f641e8807b005a14ec24884ad269a014408782cd0a9e4784370871f0c060b0a081c7fd029e0f6403d82cd0205053e12e8f668207153c23a407b824a1f2a017c0c503ca07cc0fb8ef700f604ec03b84d1015e3d9c6e989711ebe00bc11981a91ee502be35e870480f703140f981f702061c1435e86b929220044288913d209e01ec062814f1a9a09741e888a10efe02bc58b41039ece09749d187ca818b14b4062912b0ffa06d43e584eb07b2040c09283270a9e0ecc15a846908d648fc92442b59ece3ac435e8076836b14b4062912b0ffa0d741ce8103064e0e7c3d08841076606d47b386bd0d6601dc27082b487673d7c35e86b300ee13843ff8eae836b11a423386e110121f0a081c1b91e8e06d4081439d86ba12220dac46908d63d3c09e8e48818b05f40628f4707663c8412e87cb109e049475690e70a1a0e744cd8a19036914363e581251d5a4d6c09d439d835e02d477b425d86ba1ff41ce87a103670d7424484a110ba1f0a062c17d06423664190817d018a3bbc28640c583ea1f2c1ec80930c3a049412e90df0366180c06280ef021a0b0a29bc85f290514b62e085bd142e144a28bc0e30181143628687c30cba05ac3e8451183fe40ec008450f8ffe19f2286c1f5272e07ec1e3c32d210a0f1a26ec65d210a1f42101c2110a0a003c3be41a38406068c26e44ff86ba128227dc4eb00ba1c6227cc6510bde1fba041c3a101061e8a27bc9650926261a27ad1fb0c55031e2fe88e9018e2602278d1c31ded046ea61859907b101263b2811b009e012442644ed8cda21a43e14235846a090226ec1cd003d02b605683ec89b71894274861e89b336246bd8419195d0d662058e2885070a0c1ac44d7863e1b22260ca05098113161be8a7c84bb42140fd87cb02d61f0a0fdc83f0e4620d47f69311262a0f620d9c1f50e3212843e840538fde014c2628025078e18c406a8551035a421c0d9875510921ddc12e81fa89ab05dc05344a19ad62022244c07309d64e5c276447f850217bc38c447782fa47c419144318fb610c4459833088b317b43ed89bb28aa0cc210ac215031a4562226c4ed004a1f0a214c8ed0ce1102605e80c30342)) (q (ReplayFast.packedGroup 6 0x19b498a87d4815f002433c86370c6602bc00487ff0cb6027c0bb80a70e0218a4301886306f21a7470884ed0faa00fc33f40af80121c0418f883909ce1ffc366809f02ee029c314807f0bca01644a88da3046614e42ad89ab08aa43c407380fd00fa053499e409f80120c7c03f93f305ee0cdc33b93d680f700c4004867100261f2c03d83630dea33b4451828b086a13ac45582490a1d00c603f85e50062029c04f80a507be002418b807f0002247438089510c5228140e982e50d821a0430f40a5918e002204fc009118e0a440048317014a02bc976809e815f00c41b5817c814b0a4400484a9062e01fc2f281a5013e0cd41aa836b07b252ec36b409f852200c4053800900fe179402c801b013e0294192933c814b03f432a83a4813f0e54854821e8063002404f800902ee0c5c03f8031050a026c20181cb03b22542018c177001200c40048ced012501fe004862b0c4a1c0437a860300260c5c0528687006202bc21a83d9249221143a280b7118e13ac03f861d041207ba05bc0a7214a06fc33840318d0e0c5c01881cb28960a5c4fd877a815f002431586f50e02189430180a2814b002431586f50e021894301809b0147014443b802e813f0a4418b90c881370f643ac878280e301c404cc093005f00bc028407f817a0dd40d089b50469014e6e88240809f09ec098403d9b7e07ac7764009809e01fc37e862900fe0024027861903a21bf401e80a70356421c13687508013013c03f86fd0c52014c3a8804f001218641ab804f0c32014c3a883af00fe013c424861900a61e3c3a886fd024a0e4c84488ab0a7e1dcc4cb86ee80a7013c03f86fd109200f405380090e8a3fc48458cb30142179431386030c321854904809900a6358434c87ff02762b7475588cf1199014e0538ff11966137427c8053119e026c06840999fe232cc2f2915b0c7a1d1484580a1118a061c39f407f82fa00f6004803d02ee1f2c03f8d991dde187438c9085106a3fb4844855109d501fe0bb803d0ce200f4004804f02ee1f2c145836300f60e14367853b204e483441a80fd0f1a1e5423c8d4105c218743c1865b041215644a18434809f002400984d50012013c3e1836500fe1d4440a407f8ffa004c7f89013196619b42f2807f065a028c243407f9b520ed4315404f8012013c078800902ee004a027c009002613541c6800900260da4027807f013e028c4228751013249249ce82470c0618942f286e725ea32cc0758033019e20d2051c36906d61d147f8908b196602842f2845f132208ac1108ef70ee2383414483191afd027e2fc88b30cb902663a88cc5262a12c203fc009009e004c2fe862b076a36a442292490c061db2027c013009e4f44218844d004a22cc1f9404f82c622cc42d87ec809b182c3038648801300240278177014e0c341b582911afe0f04004804f05220dac0bb80a7061a01346bf87510002200a027c07f014e013c026815d00fe028c004404f80fe002400081d1009a013c336407f82ee00260268009007a1b3c382861d02fa01fc41a90850e323bbc3388645033d01fe0be803d009a0f641c68841093e2bbc049404d809a002401e81f50c3a05f4367807f086a0e2410480990ce21914052860309d61f5c06a86730ea21d543a982891fe21ddc3a0905f04c61c640dc80bf0d161d3c0578783211a04d4099809e815f047425c84f300e2157a052c17d072e34ac3c1945d0ea23fc482f8719017e1a2c05286f2813305f40ab91f101320ec203fc17d072e1864400807f0ce20a4413a91f124ca09cc05b889303aa190400f407f838a1e0c30c861d02fa191403f905f0e3202fc3458943014b21bc84a407f853e049c2a681f5106a20ec7f6878b02e2435419780cb0552499405a404d8ec205dc053856f0002074400483890176345ca7687510d221d1484c88c50d1d0026169804d015e000437e81770ade1d841b681d127e2242c0538369071202ec68b875d024e1d44347841708361d14245908b014202943378d170ea61d042f886c30ea2049c2799459020a03fc0a9807d00fe0024073871101ba1dc427a941c817719fc43a87aa815f013401e86cf02fa07646cc80bd0a7609bc23c838901fa51643c185591a56124430a8903018e042c24b873e809b01346cc817d009a366405382310ea200043e08802809b01340bb80a706c205dc051c00103a2013e01281aa809b00f436786712506029c0ec8092807b00f41ae839b009a014405183990c32013c26180af018a02ec6c39084818b4b3c3cc40af8a7641044508478809f00f41ae804f014e23146eb404f814600f41ae839b009a014405f8eef049a03bc076868b199e04ec19180af254e1e8470090d31fda031409482251d365124828804f21e103b61cd804d00a200f405180ef06ba03b44a140ef9dde02fc30c811d0ffe1a2c08a86dd1c6226241a240a3807a028a076c53f068502be3ff813b06463ab2051c35d06fe0e843d08fed0b164b3c8cb87ab01aa11ba01ec35d07360134028855906fe12441d087a10f463fb47f880ed0986055c29d80ef007a028c84294392616179431e80c702020314057830f0762045c2f540c7817a0dd41a68240807b0e6c02680510ab2055c36584910a7614c421c80bf1dde10dc0578479018e24042ff803d094a193456340ef8ab207140fc89430d12273407780bf1159) (q (ReplayFast.packedGroup 6 0x2437a8ced0af2143a00dc031002a00040808009004200b437a8ced007a0d74239801b20a206bc23282c712ad006e1ae88bf003500b6016803d804200540008031001210d430e867107d6085c82881b108ca54ac060402d802a00c40fa8001071604041cf87a11fda034c065802e804300c400a80010b7a00b40048031002a07d4000810119da0054018847a802b000401880090e02005413c8ced02ee0e4c3ff80a71162008402585f10b1600f2010c701072622c447781770d960b64485836d19e216441d4802120ee4fac24983470092145425a82e91ad1012e0188009002a09e40bb80a70e020e4c45888ef00020774676813b0ffe162c01e89bb0cfe1a4402787d4807b38440d683890fb500560048701002a18a200dc7b907d619fa00ac009000200c4301804b002a1ffc00d831b007a05dc05384590712020403f867f28aa1fea03fc54b00fe38443ea407f837601fa040c66d0d3a384203fd0bd26f500f62e085130f361e5c2f9401b8012012c00a8701003612bc1b588b1067e00c4004809f099d006e004870102ee029c0008031002a482401e80af0c550056004804b0e020004018891d062a283c0bb8015014e0004018893d0be617b43ae85f0802b0e3c00d831500ba1a140bb8701123a206ca7b932d002a002c07382ed0191017619b85e71a4e0c0a025c00100620024025838f00360c5434383370bce0c0c09a881a8097180c004870100ba012c2c4807f0636027c360404b80ba176c0048701009612bc18d88b10c02339c2d88d84809701740188603010206c40bb804a815f16549ea93408103002402e851b0e02020428086be810305dc053836900ba179405d407f82ee002438080311186242c025c0a7000200c401e804b065a1974a2a86908097029c02589bb0faa097c05b404b87d6064c1f8402b8f0613ac27d829d1efd0006004804b07d2000401581c10026044c0be402b80fe002402583e90026000431286030c26185c01581d90146004c34383c507b2187492488451fe2421438c8591112d00ae05381f10852041ca6c87430e8a21043d1802b24920f6203fc04b00bb2744004403d8b82144c6cf85f08003002402583e90002274400940018012012c02e83e9000200f4188829100fe00bc06c80db03d20dcc4bd407f807a00240ca859d00960fa400087830c3a046c3a8874500fe029c84c908b0e320284463873e80ff365c004403d8012012c1f48001006202041ec87830ce20e3434e81271c22029c0ec807f00790206004804b07d200041bf805106ba0e8404090550f410206004804b07d207d4028940d25d64e1a03fd051035e11940058250807b00043c181270012012c0ec8031016a18742de805d1dee1f7401e847f045202fc47a80811b4d00f67818ea105e200f202ec04b0c4a184c03f8008809700242f2804b1146004c0e08177014e0da402e80af018a041ca6c863d2661031602580091146004c02e813b0ffe05dc05381c1015e0a348df84e7018a0efc20c840f1d9d031602e80090096228c00987010bca01643148a8909ee0a6450286bf038618041008639069102be00980090e021f54336867f087600fa02ec04b0012228c009870100ba18a4502807f8c2e164202ec04b0012228c00987010c520024280804b1146004c3808177014e17942ed86bf077a217c44584b2809717944468001001248b41ec805d0096075c4638243031218742ec871880bb0e5402e86211002002435c86bd00960bc417381d503ae179403f84b3240a007c02383dd07fe004203fc0fd022a1b9c053405d80120c4402581d7245a00040188629140a04f402e913d118e090c010819710be03d4097802f016901760258629140a002417981d71a3a00c4025813d00120c440eb922d00021aec2838497048606240cb802f016a13ac38c805d1e1d012e004922d0002012c03f86030c42176c06280c7078a033c947850100120c44018912500224f541848047015d033e0008009245a012c03f86030c42176c062861705d1031e0008009245a012c03f86030c42176c062861705d20004004922d009601fc30186210bb6031430b83bf118e008442f80f504ca038c27440c5801200c434386b5031a217c2d885cf015f10ac05185bc80ff012c004807f0d6618a203fc07f04e60e5413883470012012c18580af0c521af435c849708a616bc28b40af84e6036c1389141027203e41a380090c521af435c80110c76099494a845280ff09cc06d839504e20d3c1a390230012012c342816919ce15fc31486b900fe2b5c86591cc80ff002431486bd0bca016417585168097002402586850c2e26fa025c009072a02bc03f804b0d0e26fa025c009072a02bc03f862904e226fc02584530d624a52057c67b282901fe3018001001248b42f28031048608040fa85b10b2a2164289404b877e0e5401880090c5209c413989bf00961ac44108010806300c4199807e80f70d74155403180fe0024018807b063a02bc00982f70cee0a52057c00900f60c74018807f02ee21241b581c10e0222c40539429140a0cfc04f86c105960ef407e933d0e8a1d443ff8482813f1954004407b806201fc2f2800900f60c7c3808177014e0da404f80af0d8202ee31e86d9106a20f47f683a7214a02da057c09f00121c04502862900fe17240579305004216b428084d6816f) (ReplayFast.packedGroup 6 0x16e02d809f00060394310805d0176180c00d802b003e42d405991ed047e01d2059c01b0056007c0a08f8880b7180c04f800301ca006c015801f216a0024042806b00da02ec310805d01660c9c34d84cd1d8603dc0808223091a0da40db805a8203104c04182d681ef0494533408386b6020a059c00301ca01243108461086e25d402e80bb01c6006c015801f216a02cc26d84e9060e1604011837902e6071c0a081b7113213bc5538aa917aa2aba059c05d0c4202ec301800301ca006c015801f216a00248a290f70446123403ac1b709de0da402d92cf166e4d4459c405b96a22ccc4b08b5c80470ca44ee83268043104420e8bae803f026c0048003003e03dc00380490a5212440c5853108aa10dc312805b0226008200fc01f0136006c0048003008e1244294808f000e008c82c81fd050e04140018009008e026c2488529000e008c1f1818b0579008e04d8529008e04a408c89f9208d007e24880090006011c036808f00ea072c00f9047039e4544082401f8012000c023806d011e01d40e581cf013603dc02480b3003e001c24c8a07086e454401081050046040203ac0030012011c036808f013612443bc81e303a64542001c003001201d407391110022457431240fb853604ec34d80fb0956126a070c0e1175e04545d440e181c2241c5c48a4702462ec2070c115148a2eac6818b868007002403a80e701361244003801109b2115c00140758012038400891ab00ea069c0018ad70136001c08f4141883a1044079411f8c4a124422a40d7823e060c389876b024a0722033c46b00c6093c40880d702561cec3dd80668267047c38340f380ba04ca004c0c1001a01bc079805b229e002431440f3801a030403780e50a5e0f6c8e285270a4210e426f8049207e3394079801e827f217c1f1413d80fa239a081c0b707f9037e7e48fa306963ee2004c009027e005409e80df0096013c00a8a0d209e45448e2805d0b1a124408190f3058a0afc0fe9512827f005485a813c81bf005406f85810b5e454406040df802a014c02e80df027e339c1fd413f901642d40609059237a20c40ff803b028e2254180413d80060302004c015001a28340044135802a0044015801501ca003482c80471062183c11f820b04ed04ce54e8c5500e2081c650411588221a7c08a4003928a001c248809b00e61364298821d07c621540058002822b104414e8fa8801b003408a41319fb63f3c2058fc0801b003420583d71f2d00367cd84071f55000e039800309b2003439841298092056c80b411b8b5a1302081c4910205046608685bf0189045e7e98fb708163f1a08acf9f1f860d2c7d7400185420002089c4510001043e1d5800081ef03dc000410daa020002085c28f000104262218000820f129c000410591720002001c0030001040e73a80008203050400040f18b2e0002077c1ed000103b6134800081bf243c00040dd84ce000206dc8c9000103666f3800081a7096400040d191960002067c8b7000103262648000818f22bc00040c590520002061ccb5000102fe5558000817b215c00040bb90fe000205bc79d000102d64af8000815f253c00040a7905e0002052cff30001028ea7f8000813f3544000409b8aaa000204cc4fd0001024e285800081031424000407f8a060002039c533000101c637d800080d3155c000405d8dfe0002029c703000101462ba8000809f15c4000404b8ada0002024c535000100f62a98551192900c62b58000805b001c122402b82f60002010c9ed0001006e0bc8000802b15cc0004013a60a188441c4009800215cc00840018026038400a817d00360004018800901ba00ac37a802d0cee36643258021217500ae00a8001071600ac1ae87390026032c0b6402b802a000404940138026006c00a8dd880270054004801b0092004c3148603005a00040518092804313d442640138042012c00d8009009200b431285e5007a00c400d802b002a0024024802d00260004028813f00e6208a025c6030042000400a8009003601240168013006200ac04d8051027e0d7403982a308f90086009801b000200c400486870042180c310802f00961af40278053026a26da029c01300121a1c00d8053068e0d04109830b026627e4013916480a7006c00a8052809f006c0158009009200b4009807d101a0dd408e80a7237e0462025c30722b204d40998027048205cc02e402f80da206a010c0310056004c00486870036008431293d5005e0dd405e83c3089221341098305018627e2010c031003600040048049005a005435e862503b6090c1fc8d6f004101260528012805f00540be40138056006c00a80310012004c37a82d919e20ea4016864b06421b02016c6f519e20eb2015c01b002a002401580130dea0b6467883a9052a0e42015c01b06e20024148831125de00b401582150092231c0174049801200042548311002a1a140388306805f006c00a824300a500ae0158087001200042548031103618942f2801b1b3200ba01ec0150002100c04d402f800200541c580a709c6024a015c02d003600241888d7509520a449778371003600540188009011e01b4034806f042a47ac017802a805b006c00483111aea00c4016808f061201b425b402d80121a1c28380de8043023c06e80988037006c0048015004212140094021803600c400a80010202)))) (q (q (ReplayFast.packedGroup 6 0x34ea02dc05d00b602dc033c05d0c5602fc6738da3218e1a842d680b480b702840848521211d015608e865b01b9011631e80da80873f0c7d584bf1da900260048db6806b10546fb402f9d7e3af41a58eba80130024768402d81320302014c081014500866d88e8f081a3a42009c0151f9600547d2800b86963ef2004c40d1da900167e58fbd081a37da000c005005a0204049802b002600a401080e301322084002800b0a5e10dc293845f002a0004036913110fa16b4314802f08c60b941ca8969060a193c19440018102024c0158013005200140058001013200ac00a8021000a002c22f85e50036242c5818009006a227445a403591e2083496784e305b5002604c8021000a002c00a809301022084071802b002600a4314890b16061f7400482470c2e13a489790f101be44c402a806700120b7404b8e3880530c9c01a8f868043004c00a806e8027002c00a809901022b5c02b80e680170264040800b002a4574314400b81ca00540408283005a0012004c05b1ec50016040809300560054002800b0132208407180e5004214dc0048029008601143ee818101060d2c314803500263b2c7aa8e271ca60b4c075846b00ea1c3c7988247005d020e04c800b001201143ee8181008600a404080150a6e008407280e3104200140098f970b5639647148ed1088a024402f80eb11f20f4a004c00b0102023c03680150a6e026401080e501c62084004800480eb11ac048881080133ef41a58f551e623b2c71380091ca500d6193803480b73d541a58f5a80772d446e08b3080170054015803101260204039803b09461274252905900160dec42f8329064e0a9c073844106760cf4298809d0c4e1774300403b8102005402d4005802a001401d808100b7026402d406f81020a0a01dc005002a026404084a5007604fa002c015010214dc049802b0102026441080e301ca01bc898808f005201143ee81811ec63b5472e8e2d1f363e1c7488091044a16ac1948005053e066a037cf630102026441080e301ca0054010805500da019e76a8e5d1c5a3e6c7d58f350b8e0244127803701ad00860378020807700ec74a405b84c218a202bc06f0205002e04084a5002a026409f800b0076011c4868021094a02640408015027e00ec023823d081a376a016c081002a00c431585e500b200b201acf7d06963e0a010ce3f0c51007e00a862a80273a3c1a58e8c8013024403340038012000c0098a0d0c56000c009801f216a008402e81348043007c00180130822006c0048073141a416485a802b01ca06dc11f84ef166602cc063820716b9004e21f8003003e002402380e500b6147c03492190b5e004c0e38057004200d403a8115010501d601a80210cb6016c034801b0056007c208841d00ea2a740a88ca0806b00840018009008e038c00f80e500b648642d7851f0026071c0978057216a0bf421f82650d5e020c01a83591c5900d6001801f216a112c0488035044a2ab439787350ec6027c2058f3303ce3b44127812c813f350c8c98fc88107000c071801f025e42d417e80e5113238cc04188a7044a3da2041c5a91fa90086001801f002642d401082650672000c072805b2432008402586bf0caa18f400f85e5003600ac0418bcd276229d2041c37f06ba3fe41d0402395ea2b3c51083810b3500860018009008e038c00f80e500b648642d7851f0026071c02b804b00d214fc00d802b216a020c41083270046203401083410c0608ec05d889d0152027c567408380b6012c04180bb88223f62041c05b009618a4301800301ca48642fe80130bca01a4071801b0056007c85a813101060c3c6c0885901533254650841d1109020e12b80cd06fe020a010c0030012011c00980570201004e00180e500b6486402580690a3e02ec009802103a603da010c05b0096038436380130a3e01a400180e5243202ec0f285e5003e42d407182fd005607f48ac8191125e03ec2ed861f0bfa16ec0548105110a0354010410596a22e941168c4a8153000c00f90b505fa104405488851c6e44a479e40fb80b6012c07086c702010386009805b0a3e01a4025800301ca486405d80090b5e1494291801b0056007c07080fb020a045689785c90201041607d802b0036016c29185250096000c0729219001216bc28f80690176004c07080e3003e44ec8b593e5020243dc37440fb80b6012c00180e52432147c03480bb0026174407bc1cb1a250386364818d0caa17dc2ef837705f22542009c05b009618a400f800300b6147c034804b01ca486405d8085001216bc07180130d8e03840b080fb0401038602d804b003e04ec770812700b601a40158413003e006c16b808301ed02ee0048003008e006c00f90b500fa023c410806d0c5202ec00986c71f123b0c266841d028a3284a208c2a8027004c34d40bb860e176c2e481130c3e34cc00b409f841a4e1a02dc00301ca0024024801f013e001c02d80bb0c4a01742f2844f00b2275c298849509263ba40c48003003e42d408b8009008e038c17e801b0056040403685d1011e089c0fb80e104a6063a080c00301c600ac00f90b504e6041408a84110202096c5c3410584e6000c00f90b5022e0bf4082827319260b7c5d2410581aa11b423880211f51040600180e304e6006c00f90b5022a104412d887b148902ce208841d16b501d6208841d18a9) (ReplayFast.packedGroup 6 0x2605880b8800f3f2c009800701c60394001808d00123dc471c8091003e3ef4031846b1f1e01dc0058f3f07da093c890401f800e000c0718009003e3a5c0728e390066004c04884211f4a11147c783cd05661ecc3db8f3f0e66060c03080ab01fe1c52009c0e31cd1001e7e580e5000d002e2dd85c7234a3cfa003c0310016001c212807f010e038c09c8e6901d2018c2358fa51c7200dc222809100260084202403181c6002c7708007084a03947e580651cd211ac7d28e39006e111404881bd0026101409080218afa0552005c00708463ef2003c0010062001c0058fca800f00040038fa500d6062c010403180d6040a00fc0b722d500260048e691f7a11ac017400981ca38e400084211dc23e3c0718fcb1f4a3dc47348037088a024400f80091e7d007e02f8183049e035c2bb83cf02661eba004d0fd01ba44f2000c00100ae007a000c009016e007c01c8001006100e605b83ee8063001c6b980218006011c24e8031026e18aa00fcdf71f9610547d28003094a04f2009c06308d602b2006c12700750026009800c8003000c02c83e501ea00c402e8001126a32bc00f8dbc800301741f28059000603d42528021091e134c00081e5032206041528abd040a07fc3ad8825007e0b4c187831305e60bc46fa80090b8618b4263803900362f3452b81230ce900fe07a800300b618a43158233007e039a02ec3e500b2000c07a84a500420004018840d1afa35ec00f820503fe050c89f8008803f000c82c8245003d01660018001010a01640c5849d011200c402e8007026d017600f800280b70054001405980060f94009405192764e14160842e805b0f54016404581921e8a01dd4790ff23172017c02b00a20114017801b00b100be02e804512160144351804500d2017402d88dd021601b419180b7027600f406786cb0076019c0178cf51d5a1274828845708aa05ba036c045016e0174034805b11ba042c09d832b052601b400080690d96039416488ad092604a2036c04500d2017446e810b007a02dc067813b0012019e093916c80bb006c033803d00b6011405b805c8077011405b803a80cf01440228059816e016202ec62922ba001429b801280b7011405b801b0056000c01e805900a30144029c093002e000a028c0510056313a028c01b008a02dc64994c31fda1e843a987410ea21d142a6812700b6326c034807300a2000427380bd17520df454b88d717de0caca77908b01fa02840298c8121322d5416c8cf1110e1ca2029c04500b6326c034807300a2000419580bd175222b43278d210e522d52022c05d008a01c464d8053189e016e1c0801b152e284468b80d3192501160388053008a006c02cc05913c232546258123152501666e0935118a1011602c8015008a000a02cc05300e23144069801b14e5011601e805907921e8c7f880c91532409c985804517e101661ae838107421e84025801528a50156072808b085a214201fc081222100f603880690185005e02e801700d2036200bc017007e0c5c01e403f80ba18ac049811b01a100f602e80b7007e18f400b831100ba18ac2f2803d00aa016402d8bd306d23c0202dc05900aa00fc02e862b0c7a005c18885e506b6016c5fb92e72985016e1ad805d0c561794780405980aa0174315803f0c7a005c18885e5007a23041b486d9106a20f47f683a7214a16645e6405580ba18ac01f85ad002e0c4405f85e5140a006c01e8093118e19643af859f0402334c0088983277e01f407290c705fe21341c1811d00aa29ec54f8a25149a0d7413f88be80ab025451f8a7514e229cc20d9355097605d201fc01700ba281404980b50d0e063442f85ce807b017418a862b01a216b4083401780ba02dc02d809300ba03b401f865b102618ac00d80bf140a17942e4930508c601640e1863900de14fc87c806d06fe261c089806701fa00f402a82370422039411c8353002209ac8b48d0f002e02541ae807501062a7a03ac12b298622fc0a587510ea61d143c8815f05c607ac512406d80ba00fc4098093017e281423180ed130e024c02e802b007e02fc2e4806f21f214fc98286391026070c31585e500b2180c502801b01da019c01e80550422044c11c835301fa0de40368e3514f501be02e80d8807f02d431e805b00ea01bc02e802b0c56006c05f85e50c064eac01f8a5e80eb02d431e805b00de0174015862b003617949d58a7a80df02d402e839b017e281404986c70caa0ba419085cb09c9016e00d80a100b600f602e807500aa024c05f86030c56179401580ed007a0254036c06d007f00fc53a406d870e024c0928553007e0674a77806d179900f602e807500aa024c01580ed007a315c53d81270a9a0e140ce94ef00da2f4a01ec35d00ba33c403a80550c561794049810f017e03b401e8a9f045e15343a88ff10db218f405a865b10d2297418e837100de03c201ec37f00ea00f402a406f9972416c87c403d80ba04940ce809301da01bc5fb803d01070494049806d29dd01be02e812506ba18ac2f2809301da1534a6194ef0ea203f47f8806f0db10156049805d017e180c31585e5005603b402a8c0b14da0dfc03a8c2d024e1534a7694ef178a01b607e806c80eb017405b405581da025452f838d0aa601d47f688410b3205c44848055180901d61b48743106a4cf436c80fd00df18f4078406d80e6)) (q (ReplayFast.packedGroup 5 0x15844198173085e000c9c291df092a124c1f383f70ecd002e003835b00120dfc50487a1030a048a004c001000e005c01e801b0012002c5528a9d024e01ea005c00706b600240008017007a001441692cf0f421e8c4fe8ca1190e3fb43a28ff10aa6194c0a8871d273900260008081000e0dfc00b803d0036026c248835d07421e843d1903301922a92003c007000200f4002802b00360024005800d1892315c093854d09e60a345e98db30b7200443a89089001e302a008c001010201cc4678561000601e4769400f86e2000401e802b1a2e43541bc88f10196084400786f120820ac4107400d801200ac002800b26a2310c4598c05000e14749418b33179a00341018b88801b0094017400b8012001c0008017007a0014015801b1326317462a838d024e53b42cc800d21be2f443a8875706e23fc4425901f22b632cc6c78b8d0b4218b40264009800e000400b803d005600240698c5c801300ac0008007007a002c06487510012302c0928385103200ba004c02b0002001c01e8005001603243a88491016e01cc9418bd3003636cc04d817f05f6000401e8005005600bc1a69087171e0e5437880190332003c004400b81a6001e0008017007a0014015801b14e229ec53c88b326a2297c53a809b00fe29cc0128433147e18d41ca8835210a36742778505263207543be4005800a000404087b0800b006c0158013000e1794000800b00a629e401e85fd14f60d9c9a886d314ea20d404d807f00223fb48198cc50a4e126400282ce801718f40054013801618f400d80070bfa08342f28ccf0f463fc484e400b80020f5404080490052002c28c4011805a0002005c015000e03941b740078002020400988fe8007000c017400580aa0002001c00b00223e1c000808d0056005c00f9117015e002c00f8077005600040468017222e3eac001800501c63f0c1948007009e012c00d8ee922d6007407c8021097a1fdc6c184710a62266483c8fcc80430004046802b007a03c431e870d1a86008a00fc00b1f8600c4010801e8063002c08640218016010a00fc001002e001c015801b01e602342a880e3000600147d58021003e1a9476a8fc9028a4464748401f8002005c015803d011a0ca42a88d831dae007c72f814508e23a4c7e682bb056e07846a140218002005c005802b007a023419483270006001432d82ef05e6007c1498851084e350c7068213055d007e56782b915e9004e0008087011a0102005c003002a001c6f740058002056c0ac88511959000e03e800101020042000c003000a000c00a80011f9600d47d24005802a001a000c0010006005400380048003000c20f80150001) (q (ReplayFast.packedGroup 3 0xdfc2a98709273a061432d811d018a05ac0918a8a8007000c005800f0aa6001c004837f00360d741e4807b0e121e843d1811d0cb606147f880c50246223a007c00b000e0024000803d00360d7466787a311d629740648bf6801b003400d84ef000e0024000803d001623640918b5c801b006c2778007041a01146674003800e0f24001809b0002001c00287a31fe250e42f2930b0c7a0294053811100a2039401383f501dd000e0008007001200f400d800300162a7c45983c914ce1e8482a8350801737040034003800e0d6c967800b000216e40038005010201cc1bf803d19120f242718f250f46179422380a11b52) (ReplayFast.packedGroup 1 0x3001a001c00d820d0016333c3d180091fe2000401e80050036421454880c919110026003801b000608340028009199e1e847f6800b001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34296 : (runProg 6 (evenMask 217) (s34296,get4 s34296 0) p34296).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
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
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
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
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3963 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4133 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4477 := (m.poolC true [26, 37] [16] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4481 := (m.poolC true [26, 38] [16] 0 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4609 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [38, 59] [16] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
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
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h12 h15 h28 h46 h52 h62 h64 h72 h76 h80 h88 h103 h104 h106 h116 h120
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u79 := (R u15 Z724 15)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u126 := (R u62 Z3158 62)
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have good : Claims4 f s34296 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3762,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1039 u116 116),Z4683,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨Z1815,Z5654,Z1815,Z1815⟩,⟨(R Z2785 u126 126),(R Z6921 u28 28),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u12 Z161 12),(R Z4159 u103 103),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1212,Z5151,Z1212,Z1212⟩,⟨Z2041,(R Z5793 u103 103),Z2041,Z2041⟩,⟨Z3032,(R (R Z7237 u64 64) u88 88),Z3032,Z3032⟩⟩,⟨⟨(R u12 Z462 12),Z4388,(R u12 Z462 12),(R u12 Z462 12)⟩,⟨Z1407,Z5420,Z1407,Z1407⟩,⟨(R u106 Z2271 106),(R Z6354 u88 88),(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R u120 Z3308 120),(R (R (R Z7516 u28 28) u52 52) u116 116),(R u120 Z3308 120),(R u120 Z3308 120)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4524 u103 103),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1557 29),Z5531,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2506 113),(R Z6612 u104 104),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3559,(R Z7698 u28 28),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3842,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1105,Z5082,Z1105,Z1105⟩,⟨Z1848,(R Z5681 u103 103),Z1848,Z1848⟩,⟨(R u120 Z2868 120),(R (R Z6981 u64 64) u88 88),(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨Z247,Z4258,Z247,Z247⟩,⟨Z1316,Z5184,Z1316,Z1316⟩,⟨(R u106 Z2171 106),Z5861,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3051,Z7315,Z3051,Z3051⟩⟩,⟨⟨(R u12 Z516 12),Z4426,(R u12 Z516 12),(R u12 Z516 12)⟩,⟨(R Z1460 u76 76),Z5443,(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨(R u109 Z2319 109),(R (R Z6428 u52 52) u116 116),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3337,(R (R Z7567 u28 28) u88 88),Z3337,Z3337⟩⟩,⟨⟨Z922,Z4556,Z922,Z922⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z5556,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u49 Z2527 49),(R Z6688 u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3614,(R Z7753 u64 64),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3880,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1145 u88 88),Z5105,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1934,(R Z5717 u103 103),Z1934,Z1934⟩,⟨(R u62 Z2953 62),(R (R Z7089 u52 52) u116 116),(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨(R u72 Z289 72),Z4314,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1350,Z5342,Z1350,Z1350⟩,⟨Z2199,(R Z6058 u28 28),Z2199,Z2199⟩,⟨(R Z3100 u116 116),(R Z7346 u28 28),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨(R Z564 u79 79),Z4458,(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u93 Z1490 93),Z5468,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2383 45),(R (R (R Z6512 u28 28) u52 52) u116 116),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3434,Z7630,Z3434,Z3434⟩⟩,⟨⟨Z946,(R Z4590 u103 103),Z946,Z946⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5593,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2588 49),Z6803,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3653,(R Z7796 u64 64),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4137,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1172,Z5128,Z1172,Z1172⟩,⟨(R Z1974 u104 104),Z5755,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z3005,(R (R Z7151 u64 64) u104 104),Z3005,Z3005⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z4351,(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨(R Z1383 u28 28),Z5384,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2239,(R (R Z6148 u52 52) u116 116),Z2239,Z2239⟩,⟨(R (R Z3235 u61 61) u64 64),(R (R (R Z7387 u52 52) u64 64) u116 116),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R (R (R Z694 u13 13) u16 16) u46 46),Z4495,(R (R (R Z694 u13 13) u16 16) u46 46),(R (R (R Z694 u13 13) u16 16) u46 46)⟩,⟨(R u29 Z1506 29),Z5502,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R (R Z2456 u46 46) u64 64),(R Z6566 u64 64),(R (R Z2456 u46 46) u64 64),(R (R Z2456 u46 46) u64 64)⟩,⟨Z3493,(R (R Z7660 u88 88) u104 104),Z3493,Z3493⟩⟩,⟨⟨Z986,(R Z4625 u103 103),Z986,Z986⟩,⟨(R u106 Z1756 106),(R Z5617 u103 103),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u113 Z2719 113),(R Z6840 u104 104),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3706⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3767,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u29 Z1044 29),Z4692,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1820,Z5660,Z1820,Z1820⟩,⟨Z2804,Z6950,Z2804,Z2804⟩⟩,⟨⟨(R u72 Z179 72),Z4167,(R u72 Z179 72),(R u72 Z179 72)⟩,⟨Z1254,(R Z5157 u103 103),Z1254,Z1254⟩,⟨Z2083,Z5806,Z2083,Z2083⟩,⟨Z3037,(R Z7243 u28 28),Z3037,Z3037⟩⟩,⟨⟨(R u12 Z473 12),Z4398,(R u12 Z473 12),(R u12 Z473 12)⟩,⟨Z1411,Z5425,Z1411,Z1411⟩,⟨(R u106 Z2279 106),Z6366,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z3318,(R (R Z7525 u52 52) u116 116),Z3318,Z3318⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4532,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 (R u15 Z1567 15) 29),Z5536,(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨(R u113 Z2510 113),(R (R Z6630 u52 52) u116 116),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3564,(R (R (R Z7712 u28 28) u52 52) u116 116),Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z35,Z3854,Z35,Z35⟩,⟨Z1111,Z5090,Z1111,Z1111⟩,⟨(R Z1866 u104 104),Z5693,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u120 (R (R (R Z2891 u88 88) u104 104) u116 116) 120),(R (R Z7003 u52 52) u116 116),(R u120 (R (R (R Z2891 u88 88) u104 104) u116 116) 120),(R u120 (R (R (R Z2891 u88 88) u104 104) u116 116) 120)⟩⟩,⟨⟨Z267,Z4270,Z267,Z267⟩,⟨(R Z1329 u28 28),Z5316,(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨(R u106 Z2180 106),Z5978,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R (R Z3075 u28 28) u64 64),Z7330,(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩,⟨⟨(R u12 Z521 12),Z4432,(R u12 Z521 12),(R u12 Z521 12)⟩,⟨(R Z1465 u76 76),Z5449,(R Z1465 u76 76),(R Z1465 u76 76)⟩,⟨(R u109 Z2323 109),(R Z6448 u64 64),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3353,(R (R Z7577 u64 64) u88 88),Z3353,Z3353⟩⟩,⟨⟨Z926,Z4567,Z926,Z926⟩,⟨(R u80 Z1638 80),(R Z5563 u103 103),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u49 Z2531 49),(R Z6719 u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3618,(R Z7769 u104 104),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3884,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1149,Z5110,Z1149,Z1149⟩,⟨Z1943,Z5724,Z1943,Z1943⟩,⟨(R Z2970 u42 42),(R (R Z7107 u28 28) u88 88),(R Z2970 u42 42),(R Z2970 u42 42)⟩⟩,⟨⟨Z298,Z4326,Z298,Z298⟩,⟨Z1355,Z5357,Z1355,Z1355⟩,⟨Z2210,(R Z6070 u104 104),Z2210,Z2210⟩,⟨(R Z3104 u116 116),(R (R Z7352 u28 28) u64 64),(R Z3104 u116 116),(R Z3104 u116 116)⟩⟩,⟨⟨(R u12 Z580 12),Z4470,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u93 Z1494 93),Z5475,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2393 45),Z6534,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3455,(R (R Z7636 u28 28) u88 88),Z3455,Z3455⟩⟩,⟨⟨Z962,Z4600,Z962,Z962⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5599,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2612 113),(R (R Z6818 u28 28) u88 88),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3680,(R (R (R Z7805 u52 52) u104 104) u116 116),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4142,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1191,Z5133,Z1191,Z1191⟩,⟨Z1983,(R Z5762 u103 103),Z1983,Z1983⟩,⟨Z3011,(R (R (R Z7162 u52 52) u64 64) u116 116),Z3011,Z3011⟩⟩,⟨⟨Z406,Z4367,Z406,Z406⟩,⟨Z1389,(R Z5391 u103 103),Z1389,Z1389⟩,⟨Z2247,(R Z6190 u28 28),Z2247,Z2247⟩,⟨Z3254,Z7492,Z3254,Z3254⟩⟩,⟨⟨(R u80 Z713 80),Z4510,(R u80 Z713 80),(R u80 Z713 80)⟩,⟨(R u62 (R u29 Z1510 29) 62),Z5511,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R (R (R Z2461 u16 16) u46 46) u64 64),Z6574,(R (R (R Z2461 u16 16) u46 46) u64 64),(R (R (R Z2461 u16 16) u46 46) u64 64)⟩,⟨Z3501,(R (R (R Z7667 u52 52) u88 88) u116 116),Z3501,Z3501⟩⟩,⟨⟨Z992,(R Z4630 u103 103),Z992,Z992⟩,⟨Z1783,Z5624,Z1783,Z1783⟩,⟨(R u62 Z2743 62),(R (R Z6850 u52 52) u116 116),(R u62 Z2743 62),(R u62 Z2743 62)⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3774,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u93 Z1070 93),Z4706,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1827,Z5667,Z1827,Z1827⟩,⟨(R u120 Z2815 120),(R Z6958 u64 64),(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨(R u1 Z195 1),Z4172,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1281 93),Z5164,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 (R u106 Z2110 106) 109),(R Z5823 u103 103),(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨Z3043,(R (R (R Z7266 u52 52) u104 104) u116 116),Z3043,Z3043⟩⟩,⟨⟨(R u106 Z495 106),Z4402,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1443,Z5432,Z1443,Z1443⟩,⟨(R Z2293 u76 76),Z6384,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z3323,(R (R Z7546 u52 52) u116 116),Z3323,Z3323⟩⟩,⟨⟨Z883,Z4536,Z883,Z883⟩,⟨(R u93 Z1581 93),Z5542,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2514 113),(R (R Z6656 u52 52) u116 116),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3575,(R Z7730 u28 28),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3866,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1128,(R Z5094 u103 103),Z1128,Z1128⟩,⟨Z1871,Z5701,Z1871,Z1871⟩,⟨(R u49 Z2907 49),(R (R Z7015 u64 64) u104 104),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R u72 Z276 72),Z4280,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1341,Z5321,Z1341,Z1341⟩,⟨(R u106 Z2185 106),(R (R Z6008 u52 52) u116 116),(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨Z3084,(R (R Z7335 u88 88) u104 104),Z3084,Z3084⟩⟩,⟨⟨(R u15 Z531 15),(R Z4440 u103 103),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u29 Z1477 29),(R Z5456 u103 103),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2328 109),(R (R (R Z6472 u52 52) u88 88) u116 116),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3373,(R (R Z7591 u52 52) u116 116),Z3373,Z3373⟩⟩,⟨⟨Z931,Z4572,Z931,Z931⟩,⟨Z1645,Z5576,Z1645,Z1645⟩,⟨(R u113 Z2555 113),(R (R Z6758 u52 52) u116 116),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3633,Z7778,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3938,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1155,Z5116,Z1155,Z1155⟩,⟨Z1957,(R Z5731 u103 103),Z1957,Z1957⟩,⟨(R u106 Z2986 106),(R (R (R Z7122 u28 28) u52 52) u116 116),(R u106 Z2986 106),(R u106 Z2986 106)⟩⟩,⟨⟨(R u15 Z317 15),Z4332,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1359,Z5368,Z1359,Z1359⟩,⟨Z2224,Z6084,Z2224,Z2224⟩,⟨(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64),(R (R Z7364 u52 52) u116 116),(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨(R (R u12 Z589 12) u28 28),Z4477,(R (R u12 Z589 12) u28 28),(R (R u12 Z589 12) u28 28)⟩,⟨(R u93 Z1498 93),(R Z5482 u103 103),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 (R u15 Z2397 15) 45),Z6542,(R u45 (R u15 Z2397 15) 45),(R u45 (R u15 Z2397 15) 45)⟩,⟨Z3462,(R (R Z7641 u28 28) u88 88),Z3462,Z3462⟩⟩,⟨⟨Z970,Z4604,Z970,Z970⟩,⟨(R Z1736 u42 42),Z5605,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2616 113),(R Z6826 u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3690,(R (R Z7818 u52 52) u116 116),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4148,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1196 u88 88),Z5139,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1996,Z5774,Z1996,Z1996⟩,⟨Z3018,(R Z7203 u88 88),Z3018,Z3018⟩⟩,⟨⟨(R u1 Z421 1),Z4372,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1394,Z5403,Z1394,Z1394⟩,⟨(R u12 Z2251 12),(R (R Z6210 u52 52) u116 116),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3261,(R (R Z7501 u28 28) u88 88),Z3261,Z3261⟩⟩,⟨⟨(R (R u15 (R Z747 u13 13) 15) u16 16),Z4515,(R (R u15 (R Z747 u13 13) 15) u16 16),(R (R u15 (R Z747 u13 13) 15) u16 16)⟩,⟨(R u93 Z1531 93),Z5516,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u80 Z2477 80),Z6584,(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3521,(R (R (R (R Z7677 u52 52) u64 64) u88 88) u116 116),Z3521,Z3521⟩⟩,⟨⟨(R (R Z1015 u28 28) u52 52),(R Z4638 u103 103),(R (R Z1015 u28 28) u52 52),(R (R Z1015 u28 28) u52 52)⟩,⟨Z1791,(R Z5631 u103 103),Z1791,Z1791⟩,⟨(R Z2757 u56 56),(R (R Z6863 u52 52) u116 116),(R Z2757 u56 56),(R Z2757 u56 56)⟩,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3822,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u93 Z1083 93),Z4727,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1836,Z5674,Z1836,Z1836⟩,⟨(R u120 Z2822 120),(R (R Z6974 u88 88) u104 104),(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨(R u65 Z226 65),Z4186,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u93 Z1293 93),(R Z5171 u103 103),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2122 109),(R Z5831 u103 103),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3047,(R Z7308 u88 88),Z3047,Z3047⟩⟩,⟨⟨(R u106 Z505 106),Z4418,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1450,Z5437,Z1450,Z1450⟩,⟨(R u109 Z2315 109),Z6410,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3331,(R (R (R Z7556 u52 52) u64 64) u116 116),Z3331,Z3331⟩⟩,⟨⟨Z907,Z4544,Z907,Z907⟩,⟨(R u93 Z1594 93),Z5548,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2518 113),(R (R Z6664 u52 52) u116 116),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3593,(R Z7740 u64 64),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3875,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1141,Z5101,Z1141,Z1141⟩,⟨(R u109 Z1906 109),Z5711,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2934 113),(R (R (R Z7026 u52 52) u64 64) u116 116),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u72 Z285 72),Z4296,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1346,Z5330,Z1346,Z1346⟩,⟨Z2189,Z6046,Z2189,Z2189⟩,⟨Z3091,(R (R Z7342 u64 64) u88 88),Z3091,Z3091⟩⟩,⟨⟨(R (R Z560 u76 76) u79 79),Z4449,(R (R Z560 u76 76) u79 79),(R (R Z560 u76 76) u79 79)⟩,⟨(R u93 Z1486 93),Z5463,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 (R u106 Z2360 106) 109),(R (R Z6492 u64 64) u88 88),(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,⟨Z3384,(R (R Z7612 u52 52) u116 116),Z3384,Z3384⟩⟩,⟨⟨Z936,Z4586,Z936,Z936⟩,⟨Z1659,Z5587,Z1659,Z1659⟩,⟨(R Z2574 u116 116),(R Z6794 u88 88),(R Z2574 u116 116),(R Z2574 u116 116)⟩,⟨Z3642,(R (R Z7784 u52 52) u116 116),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4132,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1164,Z5122,Z1164,Z1164⟩,⟨Z1969,Z5744,Z1969,Z1969⟩,⟨(R Z2994 u126 126),(R (R Z7139 u52 52) u116 116),(R Z2994 u126 126),(R Z2994 u126 126)⟩⟩,⟨⟨(R u72 Z329 72),Z4345,(R u72 Z329 72),(R u72 Z329 72)⟩,⟨Z1376,Z5376,Z1376,Z1376⟩,⟨Z2235,Z6130,Z2235,Z2235⟩,⟨(R u62 (R (R Z3183 u46 46) u61 61) 62),(R (R Z7376 u64 64) u104 104),(R u62 (R (R Z3183 u46 46) u61 61) 62),(R u62 (R (R Z3183 u46 46) u61 61) 62)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4484 u103 103),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1502 29),Z5494,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2420 109),Z6550,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3467,(R (R Z7652 u88 88) u104 104),Z3467,Z3467⟩⟩,⟨⟨Z981,Z4612,Z981,Z981⟩,⟨Z1751,Z5611,Z1751,Z1751⟩,⟨(R u49 Z2693 49),(R Z6832 u28 28),(R u49 Z2693 49),(R u49 Z2693 49)⟩,⟨Z3699,(R (R (R Z7822 u52 52) u64 64) u116 116),Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4154,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1200,Z5145,Z1200,Z1200⟩,⟨Z2003,Z5782,Z2003,Z2003⟩,⟨Z3028,(R (R Z7227 u28 28) u88 88),Z3028,Z3028⟩⟩,⟨⟨(R u65 Z447 65),Z4378,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1401,Z5411,Z1401,Z1401⟩,⟨(R u12 Z2261 12),Z6268,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3297,(R Z7509 u88 88),Z3297,Z3297⟩⟩,⟨⟨(R u80 (R u72 Z818 72) 80),Z4520,(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,⟨Z1553,Z5523,Z1553,Z1553⟩,⟨(R u49 Z2495 49),(R Z6604 u104 104),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3542,(R (R Z7687 u64 64) u88 88),Z3542,Z3542⟩⟩,⟨⟨Z1029,Z4675,Z1029,Z1029⟩,⟨Z1811,Z5644,Z1811,Z1811⟩,⟨(R u120 Z2772 120),(R Z6905 u88 88),(R u120 Z2772 120),(R u120 Z2772 120)⟩,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3763,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z1040 u88 88) u116 116),Z4684,(R (R Z1040 u88 88) u116 116),(R (R Z1040 u88 88) u116 116)⟩,⟨(R Z1817 u103 103),(R Z5655 u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2787,Z6925,Z2787,Z2787⟩⟩,⟨⟨(R Z164 u8 8),(R Z4160 u103 103),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R (R Z1224 u8 8) u56 56),Z5152,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R Z2052 u8 8),(R Z5795 u103 103),(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨Z3033,(R Z7239 u28 28),Z3033,Z3033⟩⟩,⟨⟨Z465,(R Z4390 u103 103),Z465,Z465⟩,⟨Z1408,Z5421,Z1408,Z1408⟩,⟨Z2273,(R Z6356 u88 88),Z2273,Z2273⟩,⟨(R u120 Z3310 120),(R Z7517 u28 28),(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4529,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1564 29),Z5532,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2507 113),(R Z6624 u104 104),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3560,(R (R (R Z7699 u28 28) u52 52) u116 116),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3847,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1106,Z5083,Z1106,Z1106⟩,⟨Z1853,(R Z5682 u103 103),Z1853,Z1853⟩,⟨(R u120 (R (R Z2888 u88 88) u116 116) 120),(R (R (R Z6986 u28 28) u52 52) u116 116),(R u120 (R (R Z2888 u88 88) u116 116) 120),(R u120 (R (R Z2888 u88 88) u116 116) 120)⟩⟩,⟨⟨Z255,Z4260,Z255,Z255⟩,⟨Z1317,Z5186,Z1317,Z1317⟩,⟨(R u106 Z2176 106),Z5867,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨Z3052,Z7318,Z3052,Z3052⟩⟩,⟨⟨(R u15 (R u12 Z517 12) 15),Z4427,(R u15 (R u12 Z517 12) 15),(R u15 (R u12 Z517 12) 15)⟩,⟨(R Z1462 u76 76),Z5445,(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R u109 Z2320 109),Z6434,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3339,(R Z7571 u88 88),Z3339,Z3339⟩⟩,⟨⟨Z923,(R Z4558 u103 103),Z923,Z923⟩,⟨(R (R Z1630 u16 16) u64 64),Z5558,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u49 Z2528 49),Z6694,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3615,(R (R Z7756 u52 52) u116 116),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3881,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1146,Z5106,Z1146,Z1146⟩,⟨Z1936,Z5719,Z1936,Z1936⟩,⟨(R u62 Z2957 62),(R Z7094 u64 64),(R u62 Z2957 62),(R u62 Z2957 62)⟩⟩,⟨⟨Z290,Z4317,Z290,Z290⟩,⟨Z1352,Z5346,Z1352,Z1352⟩,⟨Z2204,(R Z6060 u28 28),Z2204,Z2204⟩,⟨Z3101,(R (R (R Z7347 u28 28) u52 52) u116 116),Z3101,Z3101⟩⟩,⟨⟨(R u12 Z567 12),Z4466,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u93 Z1491 93),Z5470,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2384 45),(R Z6514 u28 28),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3451,(R Z7631 u64 64),Z3451,Z3451⟩⟩,⟨⟨Z957,(R Z4592 u103 103),Z957,Z957⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5595,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2589 49),Z6808,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3656,(R (R (R Z7797 u52 52) u104 104) u116 116),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4138,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1174,Z5129,Z1174,Z1174⟩,⟨Z1975,Z5756,Z1975,Z1975⟩,⟨Z3006,(R (R Z7152 u52 52) u116 116),Z3006,Z3006⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z4352,(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨(R Z1384 u28 28),Z5385,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨Z2240,(R Z6168 u64 64),Z2240,Z2240⟩,⟨(R Z3237 u61 61),(R Z7394 u64 64),(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨(R (R (R Z695 u13 13) u16 16) u46 46),Z4496,(R (R (R Z695 u13 13) u16 16) u46 46),(R (R (R Z695 u13 13) u16 16) u46 46)⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5507,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R (R Z2457 u16 16) u46 46),(R Z6568 u64 64),(R (R Z2457 u16 16) u46 46),(R (R Z2457 u16 16) u46 46)⟩,⟨Z3495,(R (R (R (R Z7661 u52 52) u88 88) u104 104) u116 116),Z3495,Z3495⟩⟩,⟨⟨Z988,(R Z4626 u103 103),Z988,Z988⟩,⟨Z1761,Z5619,Z1761,Z1761⟩,⟨(R u113 Z2720 113),(R (R Z6842 u52 52) u116 116),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3769,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u29 Z1050 29),Z4698,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1822,Z5662,Z1822,Z1822⟩,⟨Z2805,Z6952,Z2805,Z2805⟩⟩,⟨⟨(R u72 Z180 72),Z4169,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨(R u29 Z1255 29),Z5159,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u45 Z2095 45),Z5808,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z3038,(R (R Z7247 u28 28) u64 64),Z3038,Z3038⟩⟩,⟨⟨Z476,Z4399,Z476,Z476⟩,⟨Z1412,Z5426,Z1412,Z1412⟩,⟨(R u106 Z2280 106),(R (R Z6378 u52 52) u116 116),(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z3319,(R (R Z7533 u52 52) u116 116),Z3319,Z3319⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4533,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1568 29),Z5537,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2511 113),(R (R Z6632 u52 52) u116 116),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3566,(R Z7716 u28 28),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3855,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1114,Z5091,Z1114,Z1114⟩,⟨(R (R Z1867 u104 104) u116 116),Z5695,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R u120 (R (R (R Z2892 u88 88) u104 104) u116 116) 120),Z7004,(R u120 (R (R (R Z2892 u88 88) u104 104) u116 116) 120),(R u120 (R (R (R Z2892 u88 88) u104 104) u116 116) 120)⟩⟩,⟨⟨(R Z269 u8 8),Z4271,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R Z1330 u28 28),Z5317,(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u106 Z2182 106),(R Z5982 u88 88),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R (R (R Z3077 u28 28) u52 52) u64 64),(R Z7331 u64 64),(R (R (R Z3077 u28 28) u52 52) u64 64),(R (R (R Z3077 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u12 Z522 12),Z4434,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u29 Z1468 29),Z5453,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2324 109),(R Z6456 u88 88),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3357,(R Z7579 u28 28),Z3357,Z3357⟩⟩,⟨⟨Z927,Z4568,Z927,Z927⟩,⟨Z1639,(R Z5565 u103 103),Z1639,Z1639⟩,⟨(R u49 Z2532 49),Z6751,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3619,(R (R (R Z7770 u52 52) u104 104) u116 116),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3885,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1151,Z5112,Z1151,Z1151⟩,⟨(R Z1945 u46 46),(R Z5726 u103 103),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u106 Z2975 106),(R Z7111 u88 88),(R u106 Z2975 106),(R u106 Z2975 106)⟩⟩,⟨⟨Z300,Z4327,Z300,Z300⟩,⟨Z1356,Z5358,Z1356,Z1356⟩,⟨Z2211,(R (R Z6078 u52 52) u116 116),Z2211,Z2211⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z7356 u52 52) u116 116),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),Z4471,(R (R (R u12 Z586 12) u16 16) u28 28),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨(R u93 Z1495 93),Z5476,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2394 45),Z6536,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3456,(R (R (R (R Z7637 u28 28) u52 52) u88 88) u116 116),Z3456,Z3456⟩⟩,⟨⟨Z967,Z4601,Z967,Z967⟩,⟨Z1712,(R Z5600 u103 103),Z1712,Z1712⟩,⟨(R u113 Z2613 113),(R (R Z6821 u88 88) u104 104),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3682,(R (R (R (R Z7807 u52 52) u64 64) u104 104) u116 116),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4144,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1192,Z5135,Z1192,Z1192⟩,⟨Z1984,(R Z5763 u103 103),Z1984,Z1984⟩,⟨Z3012,Z7174,Z3012,Z3012⟩⟩,⟨⟨(R u1 Z408 1),Z4368,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1390,(R Z5392 u103 103),Z1390,Z1390⟩,⟨Z2248,(R Z6192 u28 28),Z2248,Z2248⟩,⟨Z3258,(R (R Z7495 u52 52) u116 116),Z3258,Z3258⟩⟩,⟨⟨Z722,Z4511,Z722,Z722⟩,⟨(R u93 Z1527 93),Z5512,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u80 Z2468 80),Z6576,(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3505,(R Z7668 u88 88),Z3505,Z3505⟩⟩,⟨⟨Z995,(R Z4631 u103 103),Z995,Z995⟩,⟨Z1787,(R Z5626 u103 103),Z1787,Z1787⟩,⟨(R u62 Z2751 62),(R Z6855 u64 64),(R u62 Z2751 62),(R u62 Z2751 62)⟩,Z3724⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3811,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u93 Z1076 93),Z4707,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1829,Z5669,Z1829,Z1829⟩,⟨(R u120 Z2817 120),(R Z6959 u88 88),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨(R u1 Z201 1),Z4178,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u93 Z1286 93),(R Z5166 u103 103),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 (R u106 Z2115 106) 109),(R Z5825 u103 103),(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨Z3044,(R Z7270 u104 104),Z3044,Z3044⟩⟩,⟨⟨Z502,Z4403,Z502,Z502⟩,⟨Z1444,Z5433,Z1444,Z1444⟩,⟨(R (R (R u45 (R Z2312 u13 13) 45) u46 46) u61 61),Z6392,(R (R (R u45 (R Z2312 u13 13) 45) u46 46) u61 61),(R (R (R u45 (R Z2312 u13 13) 45) u46 46) u61 61)⟩,⟨Z3325,Z7547,Z3325,Z3325⟩⟩,⟨⟨Z894,Z4541,Z894,Z894⟩,⟨(R u93 Z1583 93),(R Z5543 u103 103),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2515 113),(R (R Z6658 u52 52) u116 116),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3578,(R (R Z7731 u28 28) u64 64),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3868,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1131,Z5096,Z1131,Z1131⟩,⟨(R u45 Z1873 45),Z5706,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2921 113),(R (R Z7016 u52 52) u116 116),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u72 Z277 72),(R Z4282 u103 103),(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1343,Z5322,Z1343,Z1343⟩,⟨(R u106 Z2186 106),Z6030,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨Z3085,(R Z7336 u88 88),Z3085,Z3085⟩⟩,⟨⟨Z554,Z4445,Z554,Z554⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z5458,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R u109 (R u106 Z2356 106) 109),(R Z6476 u88 88),(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,⟨Z3375,(R (R Z7599 u52 52) u116 116),Z3375,Z3375⟩⟩,⟨⟨Z932,Z4578,Z932,Z932⟩,⟨(R u80 Z1648 80),Z5578,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u113 Z2556 113),(R Z6767 u88 88),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3635,(R Z7781 u64 64),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3963,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1158,Z5117,Z1158,Z1158⟩,⟨Z1960,Z5738,Z1960,Z1960⟩,⟨Z2987,(R (R Z7131 u52 52) u116 116),Z2987,Z2987⟩⟩,⟨⟨(R u15 Z318 15),Z4334,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1360,Z5372,Z1360,Z1360⟩,⟨Z2225,Z6086,Z2225,Z2225⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),(R Z7370 u104 104),(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u28 28),Z4479,(R (R (R u12 Z590 12) u16 16) u28 28),(R (R (R u12 Z590 12) u16 16) u28 28)⟩,⟨(R u93 Z1499 93),(R Z5483 u103 103),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 (R u15 Z2398 15) 45),Z6544,(R u45 (R u15 Z2398 15) 45),(R u45 (R u15 Z2398 15) 45)⟩,⟨Z3463,(R (R (R Z7642 u28 28) u64 64) u88 88),Z3463,Z3463⟩⟩,⟨⟨Z971,Z4609,Z971,Z971⟩,⟨(R Z1737 u42 42),Z5607,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u113 Z2617 113),(R (R Z6828 u64 64) u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3691,(R (R Z7819 u52 52) u116 116),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4150,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1197 u88 88),(R Z5140 u103 103),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1998,Z5776,Z1998,Z1998⟩,⟨Z3023,(R Z7204 u28 28),Z3023,Z3023⟩⟩,⟨⟨(R u65 Z434 65),Z4373,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1395,Z5405,Z1395,Z1395⟩,⟨(R u12 Z2252 12),(R (R Z6212 u52 52) u116 116),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3263,(R Z7503 u88 88),Z3263,Z3263⟩⟩,⟨⟨(R (R u15 (R Z748 u13 13) 15) u16 16),Z4516,(R (R u15 (R Z748 u13 13) 15) u16 16),(R (R u15 (R Z748 u13 13) 15) u16 16)⟩,⟨(R u93 Z1532 93),Z5518,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u80 Z2480 80),(R Z6598 u64 64),(R u80 Z2480 80),(R u80 Z2480 80)⟩,⟨Z3531,(R (R Z7684 u64 64) u88 88),Z3531,Z3531⟩⟩,⟨⟨Z1017,(R Z4640 u103 103),Z1017,Z1017⟩,⟨Z1799,Z5638,Z1799,Z1799⟩,⟨(R u120 Z2763 120),(R (R Z6871 u52 52) u116 116),(R u120 Z2763 120),(R u120 Z2763 120)⟩,Z3738⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3823,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1091,Z5074,Z1091,Z1091⟩,⟨(R Z1839 u52 52),Z5675,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨Z2828,(R Z6975 u88 88),Z2828,Z2828⟩⟩,⟨⟨(R u65 Z227 65),Z4187,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1299 93),Z5178,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2128 109),(R Z5836 u103 103),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z3048,(R Z7309 u28 28),Z3048,Z3048⟩⟩,⟨⟨(R Z506 u76 76),Z4419,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1452,Z5438,Z1452,Z1452⟩,⟨(R u109 Z2316 109),Z6412,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3333,(R Z7563 u64 64),Z3333,Z3333⟩⟩,⟨⟨Z908,Z4550,Z908,Z908⟩,⟨Z1606,Z5550,Z1606,Z1606⟩,⟨(R u113 Z2519 113),(R (R Z6666 u52 52) u116 116),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3595,(R (R (R Z7742 u52 52) u104 104) u116 116),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3876,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1142 u88 88),Z5102,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u109 Z1917 109),Z5712,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2942,Z7059,Z2942,Z2942⟩⟩,⟨⟨(R u72 Z286 72),Z4302,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1347,Z5331,Z1347,Z1347⟩,⟨Z2192,Z6048,Z2192,Z2192⟩,⟨Z3094,(R Z7343 u28 28),Z3094,Z3094⟩⟩,⟨⟨(R (R Z561 u76 76) u79 79),Z4450,(R (R Z561 u76 76) u79 79),(R (R Z561 u76 76) u79 79)⟩,⟨(R u93 Z1487 93),Z5464,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 (R u106 Z2362 106) 109),(R (R Z6502 u28 28) u104 104),(R u109 (R u106 Z2362 106) 109),(R u109 (R u106 Z2362 106) 109)⟩,⟨Z3385,Z7614,Z3385,Z3385⟩⟩,⟨⟨Z941,Z4587,Z941,Z941⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5588,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2575,(R Z6795 u28 28),Z2575,Z2575⟩,⟨Z3645,(R (R Z7785 u52 52) u116 116),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4133,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1167,Z5124,Z1167,Z1167⟩,⟨(R Z1971 u104 104),Z5746,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2999,(R Z7145 u104 104),Z2999,Z2999⟩⟩,⟨⟨(R u72 Z332 72),Z4346,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1380,Z5377,Z1380,Z1380⟩,⟨Z2236,Z6134,Z2236,Z2236⟩,⟨Z3211,(R (R Z7377 u52 52) u116 116),Z3211,Z3211⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4490,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1503 29),Z5496,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R (R Z2433 u79 79) u103 103),Z6552,(R (R Z2433 u79 79) u103 103),(R (R Z2433 u79 79) u103 103)⟩,⟨Z3488,(R (R (R Z7654 u52 52) u88 88) u116 116),Z3488,Z3488⟩⟩,⟨⟨Z983,Z4618,Z983,Z983⟩,⟨(R u106 Z1752 106),Z5612,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u113 Z2708 113),(R (R (R Z6833 u28 28) u52 52) u116 116),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3701,(R Z7832 u64 64),Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4155,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1202,Z5147,Z1202,Z1202⟩,⟨Z2031,Z5787,Z2031,Z2031⟩,⟨Z3029,(R Z7231 u88 88),Z3029,Z3029⟩⟩,⟨⟨Z455,Z4379,Z455,Z455⟩,⟨Z1402,Z5416,Z1402,Z1402⟩,⟨(R u12 Z2262 12),(R (R Z6270 u52 52) u116 116),(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨(R u120 Z3298 120),(R (R Z7511 u64 64) u88 88),(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),(R Z4521 u103 103),(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨(R u29 Z1554 29),Z5526,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2497 49),(R (R (R Z6606 u52 52) u104 104) u116 116),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3545,(R Z7690 u28 28),Z3545,Z3545⟩⟩,⟨⟨(R Z1036 u88 88),Z4676,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R Z1812 u103 103),Z5646,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u120 Z2773 120),(R Z6906 u28 28),(R u120 Z2773 120),(R u120 Z2773 120)⟩,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3764,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z1041 u88 88) u116 116),Z4690,(R (R Z1041 u88 88) u116 116),(R (R Z1041 u88 88) u116 116)⟩,⟨Z1818,Z5657,Z1818,Z1818⟩,⟨Z2801,(R Z6947 u88 88),Z2801,Z2801⟩⟩,⟨⟨(R u72 Z173 72),Z4165,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨(R (R Z1225 u8 8) u56 56),Z5154,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R (R Z2053 u8 8) u56 56),Z5802,(R (R Z2053 u8 8) u56 56),(R (R Z2053 u8 8) u56 56)⟩,⟨Z3034,(R (R Z7240 u28 28) u104 104),Z3034,Z3034⟩⟩,⟨⟨(R u12 Z470 12),(R Z4392 u103 103),(R u12 Z470 12),(R u12 Z470 12)⟩,⟨Z1409,Z5422,Z1409,Z1409⟩,⟨Z2274,(R Z6360 u28 28),Z2274,Z2274⟩,⟨(R Z3313 u126 126),(R Z7520 u28 28),(R Z3313 u126 126),(R Z3313 u126 126)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4530,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 (R u15 Z1565 15) 29),Z5533,(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨(R u113 Z2508 113),(R (R Z6626 u64 64) u104 104),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3561,(R Z7703 u28 28),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3850,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1107,Z5087,Z1107,Z1107⟩,⟨Z1859,(R Z5684 u103 103),Z1859,Z1859⟩,⟨(R u120 (R (R (R Z2889 u88 88) u104 104) u116 116) 120),(R Z6987 u28 28),(R u120 (R (R (R Z2889 u88 88) u104 104) u116 116) 120),(R u120 (R (R (R Z2889 u88 88) u104 104) u116 116) 120)⟩⟩,⟨⟨Z256,Z4262,Z256,Z256⟩,⟨Z1327,Z5191,Z1327,Z1327⟩,⟨(R u106 Z2177 106),Z5974,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z3055,(R Z7320 u88 88),Z3055,Z3055⟩⟩,⟨⟨(R u15 (R u12 Z518 12) 15),Z4428,(R u15 (R u12 Z518 12) 15),(R u15 (R u12 Z518 12) 15)⟩,⟨(R Z1463 u76 76),(R Z5446 u103 103),(R Z1463 u76 76),(R Z1463 u76 76)⟩,⟨(R u109 Z2321 109),Z6440,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3351,(R (R (R Z7572 u52 52) u88 88) u116 116),Z3351,Z3351⟩⟩,⟨⟨Z924,(R Z4560 u103 103),Z924,Z924⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),(R Z5560 u103 103),(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R u49 Z2529 49),(R Z6708 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3616,(R (R (R Z7758 u52 52) u64 64) u116 116),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3882,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1147 u88 88),(R Z5107 u103 103),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1937,Z5720,Z1937,Z1937⟩,⟨(R u62 Z2959 62),Z7100,(R u62 Z2959 62),(R u62 Z2959 62)⟩⟩,⟨⟨Z291,Z4318,Z291,Z291⟩,⟨Z1353,Z5347,Z1353,Z1353⟩,⟨Z2205,Z6062,Z2205,Z2205⟩,⟨(R Z3102 u116 116),(R Z7348 u28 28),(R Z3102 u116 116),(R Z3102 u116 116)⟩⟩,⟨⟨(R u12 Z569 12),Z4467,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u93 Z1492 93),Z5472,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2385 45),(R Z6516 u28 28),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3452,(R (R Z7634 u28 28) u88 88),Z3452,Z3452⟩⟩,⟨⟨Z959,Z4597,Z959,Z959⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5597,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2590 49),(R (R Z6812 u52 52) u116 116),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3668,(R (R Z7802 u64 64) u104 104),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4139,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1186,(R Z5130 u103 103),Z1186,Z1186⟩,⟨(R Z1976 u104 104),Z5758,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z3007,Z7154,Z3007,Z3007⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z4358,(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨(R Z1385 u28 28),Z5387,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨Z2241,Z6178,Z2241,Z2241⟩,⟨Z3242,(R Z7489 u88 88),Z3242,Z3242⟩⟩,⟨⟨(R u80 Z708 80),Z4502,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u29 Z1508 29),Z5509,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R (R (R Z2458 u16 16) u46 46) u64 64),(R Z6570 u104 104),(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R (R Z2458 u16 16) u46 46) u64 64)⟩,⟨Z3496,(R (R Z7662 u88 88) u104 104),Z3496,Z3496⟩⟩,⟨⟨Z989,(R Z4627 u103 103),Z989,Z989⟩,⟨Z1765,Z5620,Z1765,Z1765⟩,⟨Z2734,(R Z6847 u64 64),Z2734,Z2734⟩,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3771,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u29 Z1051 29),Z4699,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1823,(R Z5664 u103 103),Z1823,Z1823⟩,⟨Z2807,(R (R Z6953 u52 52) u116 116),Z2807,Z2807⟩⟩,⟨⟨(R u72 Z186 72),Z4170,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R u29 Z1261 29),Z5160,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u45 Z2096 45),Z5810,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨Z3041,(R (R Z7251 u52 52) u116 116),Z3041,Z3041⟩⟩,⟨⟨Z491,Z4400,Z491,Z491⟩,⟨Z1440,Z5430,Z1440,Z1440⟩,⟨(R u106 Z2282 106),(R (R Z6380 u52 52) u116 116),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3320,Z7534,Z3320,Z3320⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4534,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 (R u15 Z1569 15) 29),Z5539,(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨(R u113 Z2512 113),Z6636,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3572,(R (R (R Z7718 u28 28) u52 52) u116 116),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3860,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1117,Z5092,Z1117,Z1117⟩,⟨(R (R Z1869 u104 104) u116 116),Z5697,(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨(R u49 Z2895 49),(R (R (R Z7010 u52 52) u104 104) u116 116),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z270 u8 8),Z4276,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R Z1333 u28 28),Z5318,(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨(R u106 Z2183 106),(R Z5998 u104 104),(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨Z3079,(R (R Z7332 u28 28) u88 88),Z3079,Z3079⟩⟩,⟨⟨(R u15 Z524 15),Z4435,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u29 Z1469 29),Z5454,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2325 109),(R (R Z6464 u88 88) u104 104),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3359,(R (R (R Z7582 u28 28) u52 52) u116 116),Z3359,Z3359⟩⟩,⟨⟨Z929,Z4569,Z929,Z929⟩,⟨(R u80 Z1642 80),Z5572,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u113 Z2553 113),(R Z6752 u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3620,(R (R Z7775 u64 64) u104 104),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3886,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1152,Z5114,Z1152,Z1152⟩,⟨(R Z1946 u46 46),(R Z5727 u103 103),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z2976,(R (R Z7117 u64 64) u88 88),Z2976,Z2976⟩⟩,⟨⟨(R u15 Z314 15),Z4328,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1357,(R Z5365 u103 103),Z1357,Z1357⟩,⟨Z2214,(R (R Z6080 u52 52) u116 116),Z2214,Z2214⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7361 u64 64),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z4472,(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R u93 Z1496 93),Z5478,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 (R u15 Z2395 15) 45),(R Z6538 u104 104),(R u45 (R u15 Z2395 15) 45),(R u45 (R u15 Z2395 15) 45)⟩,⟨Z3458,(R (R Z7638 u28 28) u88 88),Z3458,Z3458⟩⟩,⟨⟨Z968,Z4602,Z968,Z968⟩,⟨(R Z1734 u42 42),Z5602,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u113 Z2614 113),(R Z6822 u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3684,(R Z7813 u104 104),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4146,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1193,Z5137,Z1193,Z1193⟩,⟨Z1987,(R Z5765 u103 103),Z1987,Z1987⟩,⟨Z3016,(R Z7176 u88 88),Z3016,Z3016⟩⟩,⟨⟨(R u1 Z415 1),Z4369,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1392,(R Z5394 u103 103),Z1392,Z1392⟩,⟨(R u12 Z2249 12),Z6198,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3259,Z7496,Z3259,Z3259⟩⟩,⟨⟨(R (R u15 (R Z745 u13 13) 15) u16 16),Z4513,(R (R u15 (R Z745 u13 13) 15) u16 16),(R (R u15 (R Z745 u13 13) 15) u16 16)⟩,⟨(R u93 Z1528 93),(R Z5513 u103 103),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u80 Z2471 80),(R (R Z6578 u52 52) u116 116),(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3506,(R Z7669 u88 88),Z3506,Z3506⟩⟩,⟨⟨Z1001,(R Z4632 u103 103),Z1001,Z1001⟩,⟨Z1788,(R Z5627 u103 103),Z1788,Z1788⟩,⟨(R u62 Z2752 62),(R (R (R Z6857 u52 52) u104 104) u116 116),(R u62 Z2752 62),(R u62 Z2752 62)⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3813,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u93 Z1077 93),Z4708,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1831,Z5671,Z1831,Z1831⟩,⟨(R u120 Z2818 120),(R (R Z6971 u28 28) u88 88),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨(R u1 Z207 1),Z4179,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u93 Z1287 93),(R Z5167 u103 103),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 (R u106 Z2116 106) 109),(R Z5827 u103 103),(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨Z3045,(R (R Z7271 u64 64) u104 104),Z3045,Z3045⟩⟩,⟨⟨(R u106 Z503 106),Z4404,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1446,Z5434,Z1446,Z1446⟩,⟨(R u109 Z2313 109),(R Z6400 u64 64),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3327,(R (R Z7553 u52 52) u116 116),Z3327,Z3327⟩⟩,⟨⟨Z903,Z4542,Z903,Z903⟩,⟨(R u93 Z1590 93),Z5545,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2516 113),(R (R Z6660 u52 52) u116 116),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3589,(R Z7733 u104 104),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3873,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1139,Z5097,Z1139,Z1139⟩,⟨Z1894,Z5708,Z1894,Z1894⟩,⟨(R u113 Z2928 113),Z7017,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z282,(R Z4284 u103 103),Z282,Z282⟩,⟨Z1344,Z5328,Z1344,Z1344⟩,⟨(R u106 Z2187 106),Z6034,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨Z3088,(R Z7340 u88 88),Z3088,Z3088⟩⟩,⟨⟨Z558,Z4446,Z558,Z558⟩,⟨(R u93 Z1484 93),Z5459,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2357 109),(R Z6484 u88 88),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3378,(R (R (R Z7606 u52 52) u104 104) u116 116),Z3378,Z3378⟩⟩,⟨⟨Z933,Z4579,Z933,Z933⟩,⟨(R u80 Z1651 80),Z5580,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u113 Z2557 113),(R Z6768 u28 28),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3639,(R (R Z7782 u52 52) u116 116),Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z88,Z4126,Z88,Z88⟩,⟨Z1160,(R Z5119 u103 103),Z1160,Z1160⟩,⟨Z1967,Z5740,Z1967,Z1967⟩,⟨(R u106 Z2988 106),(R Z7137 u104 104),(R u106 Z2988 106),(R u106 Z2988 106)⟩⟩,⟨⟨(R u15 Z320 15),Z4336,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1374,Z5373,Z1374,Z1374⟩,⟨Z2230,(R Z6100 u64 64),Z2230,Z2230⟩,⟨(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64),(R (R (R Z7371 u52 52) u104 104) u116 116),(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u28 28),Z4480,(R (R (R u12 Z591 12) u16 16) u28 28),(R (R (R u12 Z591 12) u16 16) u28 28)⟩,⟨Z1500,(R Z5485 u103 103),Z1500,Z1500⟩,⟨(R u109 Z2409 109),(R (R Z6546 u52 52) u116 116),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3464,(R (R (R Z7646 u52 52) u88 88) u116 116),Z3464,Z3464⟩⟩,⟨⟨Z979,Z4610,Z979,Z979⟩,⟨(R u106 Z1749 106),Z5608,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R Z2626 u116 116),(R Z6830 u28 28),(R Z2626 u116 116),(R Z2626 u116 116)⟩,⟨Z3696,(R (R Z7820 u52 52) u116 116),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4151,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1198 u88 88),Z5142,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1999,Z5778,Z1999,Z1999⟩,⟨Z3025,Z7206,Z3025,Z3025⟩⟩,⟨⟨(R u65 Z440 65),Z4374,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1396,Z5407,Z1396,Z1396⟩,⟨Z2259,(R Z6250 u28 28),Z2259,Z2259⟩,⟨(R u120 Z3295 120),(R Z7505 u88 88),(R u120 Z3295 120),(R u120 Z3295 120)⟩⟩,⟨⟨(R u15 (R Z750 u13 13) 15),Z4518,(R u15 (R Z750 u13 13) 15),(R u15 (R Z750 u13 13) 15)⟩,⟨(R u93 Z1534 93),Z5520,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R Z2482 u104 104),(R Z6600 u64 64),(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3536,(R Z7685 u88 88),Z3536,Z3536⟩⟩,⟨⟨Z1018,(R Z4647 u103 103),Z1018,Z1018⟩,⟨Z1800,Z5640,Z1800,Z1800⟩,⟨(R u120 Z2764 120),(R (R Z6872 u52 52) u116 116),(R u120 Z2764 120),(R u120 Z2764 120)⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3824,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1095,Z5075,Z1095,Z1095⟩,⟨Z1840,Z5677,Z1840,Z1840⟩,⟨Z2831,(R Z6977 u88 88),Z2831,Z2831⟩⟩,⟨⟨(R u65 Z233 65),Z4188,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1304,Z5180,Z1304,Z1304⟩,⟨(R u106 Z2164 106),Z5854,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z3049,Z7313,Z3049,Z3049⟩⟩,⟨⟨Z512,Z4420,Z512,Z512⟩,⟨Z1454,Z5440,Z1454,Z1454⟩,⟨(R u109 Z2317 109),Z6414,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3334,Z7564,Z3334,Z3334⟩⟩,⟨⟨Z920,Z4551,Z920,Z920⟩,⟨(R (R Z1627 u16 16) u28 28),(R Z5551 u103 103),(R (R Z1627 u16 16) u28 28),(R (R Z1627 u16 16) u28 28)⟩,⟨(R u113 Z2521 113),(R (R Z6668 u52 52) u116 116),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3596,(R (R Z7747 u64 64) u104 104),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3878,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1143 u88 88),Z5103,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R Z1920 u103 103),Z5714,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2946,Z7082,Z2946,Z2946⟩⟩,⟨⟨(R u72 Z287 72),Z4310,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z1348,(R Z5332 u103 103),Z1348,Z1348⟩,⟨Z2197,Z6050,Z2197,Z2197⟩,⟨Z3097,(R Z7344 u28 28),Z3097,Z3097⟩⟩,⟨⟨(R Z562 u76 76),Z4451,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1488 93),(R Z5465 u103 103),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2364 109),(R (R Z6504 u28 28) u104 104),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3432,(R Z7617 u64 64),Z3432,Z3432⟩⟩,⟨⟨Z943,Z4588,Z943,Z943⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5589,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2586 49),(R (R Z6800 u52 52) u116 116),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3649,(R (R (R Z7786 u52 52) u64 64) u116 116),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4134,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1169,Z5126,Z1169,Z1169⟩,⟨(R Z1972 u104 104),Z5751,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z3000,(R (R (R Z7146 u52 52) u104 104) u116 116),Z3000,Z3000⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z4347,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨(R Z1381 u28 28),Z5379,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨Z2237,Z6136,Z2237,Z2237⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7382 u64 64),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z671,Z4491,Z671,Z671⟩,⟨(R u62 (R u29 Z1504 29) 62),Z5498,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨Z2435,Z6554,Z2435,Z2435⟩,⟨Z3489,(R Z7655 u88 88),Z3489,Z3489⟩⟩,⟨⟨Z984,Z4619,Z984,Z984⟩,⟨(R u106 Z1753 106),Z5614,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u113 Z2713 113),(R Z6834 u28 28),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3703,(R (R Z7835 u52 52) u116 116),Z3703,Z3703⟩⟩⟩,⟨⟨⟨Z141,Z4156,Z141,Z141⟩,⟨Z1203,Z5148,Z1203,Z1203⟩,⟨Z2032,(R Z5790 u103 103),Z2032,Z2032⟩,⟨Z3030,(R Z7233 u88 88),Z3030,Z3030⟩⟩,⟨⟨Z459,Z4380,Z459,Z459⟩,⟨Z1404,Z5418,Z1404,Z1404⟩,⟨(R u106 Z2269 106),(R (R Z6272 u52 52) u116 116),(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R u120 Z3299 120),(R Z7512 u28 28),(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩,⟨⟨(R u80 (R (R Z826 u76 76) u79 79) 80),(R Z4522 u103 103),(R u80 (R (R Z826 u76 76) u79 79) 80),(R u80 (R (R Z826 u76 76) u79 79) 80)⟩,⟨(R u29 Z1555 29),Z5527,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2498 49),(R (R (R Z6608 u52 52) u104 104) u116 116),(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3546,(R (R (R Z7691 u28 28) u52 52) u116 116),Z3546,Z3546⟩⟩,⟨⟨(R (R Z1037 u88 88) u116 116),Z4681,(R (R Z1037 u88 88) u116 116),(R (R Z1037 u88 88) u116 116)⟩,⟨(R Z1813 u103 103),Z5651,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u120 Z2776 120),Z6918,(R u120 Z2776 120),(R u120 Z2776 120)⟩,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3765,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1042,Z4691,Z1042,Z1042⟩,⟨Z1819,Z5658,Z1819,Z1819⟩,⟨Z2802,(R Z6948 u28 28),Z2802,Z2802⟩⟩,⟨⟨(R u72 Z174 72),Z4166,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R (R Z1227 u8 8) u56 56),Z5156,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R (R Z2056 u8 8) u56 56),Z5804,(R (R Z2056 u8 8) u56 56),(R (R Z2056 u8 8) u56 56)⟩,⟨Z3035,(R Z7241 u28 28),Z3035,Z3035⟩⟩,⟨⟨(R u12 Z471 12),Z4397,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1410,(R Z5423 u103 103),Z1410,Z1410⟩,⟨Z2276,Z6362,Z2276,Z2276⟩,⟨Z3317,(R (R Z7521 u28 28) u64 64),Z3317,Z3317⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4531,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1566 29),(R Z5534 u103 103),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2509 113),(R (R Z6628 u64 64) u104 104),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3563,(R (R (R (R Z7706 u28 28) u52 52) u104 104) u116 116),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3852,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1108,Z5089,Z1108,Z1108⟩,⟨(R (R Z1865 u104 104) u116 116),(R Z5686 u103 103),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R u120 (R (R Z2890 u88 88) u104 104) 120),(R (R Z6995 u52 52) u116 116),(R u120 (R (R Z2890 u88 88) u104 104) 120),(R u120 (R (R Z2890 u88 88) u104 104) 120)⟩⟩,⟨⟨Z265,Z4266,Z265,Z265⟩,⟨(R Z1328 u28 28),Z5313,(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨(R u106 Z2179 106),Z5976,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R (R (R Z3074 u28 28) u52 52) u64 64),(R Z7321 u28 28),(R (R (R Z3074 u28 28) u52 52) u64 64),(R (R (R Z3074 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u15 (R u12 Z519 12) 15),Z4430,(R u15 (R u12 Z519 12) 15),(R u15 (R u12 Z519 12) 15)⟩,⟨(R Z1464 u76 76),Z5448,(R Z1464 u76 76),(R Z1464 u76 76)⟩,⟨(R u109 Z2322 109),Z6442,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3352,(R Z7575 u88 88),Z3352,Z3352⟩⟩,⟨⟨Z925,Z4565,Z925,Z925⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),(R Z5561 u103 103),(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,⟨(R u49 Z2530 49),Z6717,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3617,(R Z7767 u64 64),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3883,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1148,Z5109,Z1148,Z1148⟩,⟨Z1940,Z5722,Z1940,Z1940⟩,⟨(R u62 Z2964 62),(R Z7106 u64 64),(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨Z293,Z4322,Z293,Z293⟩,⟨Z1354,Z5351,Z1354,Z1354⟩,⟨Z2209,Z6066,Z2209,Z2209⟩,⟨(R Z3103 u116 116),(R Z7351 u28 28),(R Z3103 u116 116),(R Z3103 u116 116)⟩⟩,⟨⟨(R u12 Z574 12),Z4468,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u93 Z1493 93),(R Z5473 u103 103),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 (R u15 Z2386 15) 45),(R Z6524 u28 28),(R u45 (R u15 Z2386 15) 45),(R u45 (R u15 Z2386 15) 45)⟩,⟨Z3454,(R (R (R Z7635 u28 28) u88 88) u104 104),Z3454,Z3454⟩⟩,⟨⟨Z960,Z4599,Z960,Z960⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5598,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2591 49),Z6815,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3675,(R (R (R Z7804 u52 52) u104 104) u116 116),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4140,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1187,Z5132,Z1187,Z1187⟩,⟨Z1982,Z5760,Z1982,Z1982⟩,⟨Z3009,(R Z7157 u64 64),Z3009,Z3009⟩⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),Z4366,(R (R (R u72 Z402 72) u88 88) u104 104),(R (R (R u72 Z402 72) u88 88) u104 104)⟩,⟨Z1388,Z5389,Z1388,Z1388⟩,⟨Z2242,Z6182,Z2242,Z2242⟩,⟨Z3243,(R Z7490 u28 28),Z3243,Z3243⟩⟩,⟨⟨(R u80 Z712 80),Z4509,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u62 (R u29 Z1509 29) 62),Z5510,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),(R Z6572 u104 104),(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩,⟨Z3498,(R (R (R Z7666 u64 64) u88 88) u104 104),Z3498,Z3498⟩⟩,⟨⟨Z990,(R Z4628 u103 103),Z990,Z990⟩,⟨Z1770,Z5622,Z1770,Z1770⟩,⟨(R u62 Z2742 62),(R Z6848 u104 104),(R u62 Z2742 62),(R u62 Z2742 62)⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3773,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1065,Z4700,Z1065,Z1065⟩,⟨Z1825,Z5666,Z1825,Z1825⟩,⟨(R Z2810 u56 56),Z6956,(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R Z191 u76 76),Z4171,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1278,Z5162,Z1278,Z1278⟩,⟨(R Z2107 u42 42),Z5815,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3042,(R (R Z7259 u52 52) u116 116),Z3042,Z3042⟩⟩,⟨⟨(R u106 Z492 106),Z4401,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1441,Z5431,Z1441,Z1441⟩,⟨Z2285,Z6382,Z2285,Z2285⟩,⟨Z3321,(R (R (R Z7540 u52 52) u104 104) u116 116),Z3321,Z3321⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4535,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1580 93),Z5541,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2513 113),(R (R Z6654 u52 52) u116 116),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3574,(R (R (R (R Z7722 u28 28) u52 52) u64 64) u116 116),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3861,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1127,Z5093,Z1127,Z1127⟩,⟨(R (R Z1870 u104 104) u116 116),Z5699,(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R u49 Z2901 49),(R Z7011 u104 104),(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R u72 Z275 72),Z4278,(R u72 Z275 72),(R u72 Z275 72)⟩,⟨Z1335,(R Z5319 u103 103),Z1335,Z1335⟩,⟨(R u106 Z2184 106),(R (R Z6006 u52 52) u116 116),(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨Z3082,(R Z7334 u88 88),Z3082,Z3082⟩⟩,⟨⟨Z528,Z4436,Z528,Z528⟩,⟨(R u29 Z1473 29),Z5455,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2326 109),(R (R (R Z6470 u52 52) u88 88) u116 116),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3372,(R Z7586 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z930,Z4571,Z930,Z930⟩,⟨(R u80 Z1644 80),Z5574,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u113 Z2554 113),(R Z6753 u28 28),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3632,(R (R Z7776 u52 52) u116 116),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3934,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1154,Z5115,Z1154,Z1154⟩,⟨Z1956,(R Z5729 u103 103),Z1956,Z1956⟩,⟨(R u106 Z2982 106),(R Z7119 u28 28),(R u106 Z2982 106),(R u106 Z2982 106)⟩⟩,⟨⟨(R u15 Z315 15),Z4330,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1358,Z5367,Z1358,Z1358⟩,⟨Z2215,Z6082,Z2215,Z2215⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7362 u104 104),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u28 28),Z4476,(R (R (R u12 Z588 12) u16 16) u28 28),(R (R (R u12 Z588 12) u16 16) u28 28)⟩,⟨(R u93 Z1497 93),Z5480,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2396 45),(R Z6540 u104 104),(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3460,(R (R Z7639 u28 28) u88 88),Z3460,Z3460⟩⟩,⟨⟨Z969,Z4603,Z969,Z969⟩,⟨Z1735,Z5603,Z1735,Z1735⟩,⟨(R u113 Z2615 113),(R (R (R Z6823 u52 52) u88 88) u116 116),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3689,(R (R Z7817 u64 64) u104 104),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4147,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1195 u88 88),Z5138,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1993,(R Z5767 u103 103),Z1993,Z1993⟩,⟨Z3017,(R Z7177 u28 28),Z3017,Z3017⟩⟩,⟨⟨(R u1 Z420 1),Z4370,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1393,(R Z5396 u103 103),Z1393,Z1393⟩,⟨Z2250,(R Z6202 u104 104),Z2250,Z2250⟩,⟨Z3260,Z7498,Z3260,Z3260⟩⟩,⟨⟨(R (R u15 (R Z746 u13 13) 15) u16 16),Z4514,(R (R u15 (R Z746 u13 13) 15) u16 16),(R (R u15 (R Z746 u13 13) 15) u16 16)⟩,⟨(R u93 Z1529 93),Z5515,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u80 Z2474 80),(R (R Z6580 u52 52) u116 116),(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3512,(R (R Z7672 u64 64) u88 88),Z3512,Z3512⟩⟩,⟨⟨(R (R Z1011 u28 28) u52 52),(R Z4637 u103 103),(R (R Z1011 u28 28) u52 52),(R (R Z1011 u28 28) u52 52)⟩,⟨Z1789,(R Z5629 u103 103),Z1789,Z1789⟩,⟨(R u62 Z2754 62),(R (R Z6862 u64 64) u104 104),(R u62 Z2754 62),(R u62 Z2754 62)⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3820,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u93 Z1082 93),Z4726,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1833,(R Z5672 u103 103),Z1833,Z1833⟩,⟨(R u120 Z2820 120),(R Z6973 u88 88),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R u65 Z221 65),Z4180,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1292 93),(R Z5169 u103 103),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2121 109),(R Z5829 u103 103),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z3046,(R (R (R Z7282 u52 52) u64 64) u116 116),Z3046,Z3046⟩⟩,⟨⟨(R u106 Z504 106),Z4410,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1448,(R Z5435 u103 103),Z1448,Z1448⟩,⟨(R u109 Z2314 109),(R Z6402 u88 88),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3328,(R (R Z7555 u52 52) u116 116),Z3328,Z3328⟩⟩,⟨⟨Z906,Z4543,Z906,Z906⟩,⟨(R u93 Z1592 93),Z5546,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2517 113),(R (R Z6662 u52 52) u116 116),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3591,(R (R Z7735 u52 52) u116 116),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3874,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1140,Z5099,Z1140,Z1140⟩,⟨(R u109 Z1905 109),(R Z5709 u103 103),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2933 113),(R Z7021 u64 64),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u72 Z284 72),Z4294,(R u72 Z284 72),(R u72 Z284 72)⟩,⟨Z1345,Z5329,Z1345,Z1345⟩,⟨(R u106 Z2188 106),Z6036,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨Z3090,(R Z7341 u88 88),Z3090,Z3090⟩⟩,⟨⟨(R (R Z559 u76 76) u79 79),Z4447,(R (R Z559 u76 76) u79 79),(R (R Z559 u76 76) u79 79)⟩,⟨(R u93 Z1485 93),Z5461,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2359 109),(R (R Z6490 u64 64) u88 88),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3382,(R (R Z7611 u64 64) u104 104),Z3382,Z3382⟩⟩,⟨⟨Z934,Z4580,Z934,Z934⟩,⟨(R Z1654 u88 88),Z5585,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2558 113),(R (R Z6773 u52 52) u116 116),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3641,(R (R Z7783 u52 52) u116 116),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4130,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1161,Z5121,Z1161,Z1161⟩,⟨Z1968,Z5742,Z1968,Z1968⟩,⟨(R u106 Z2992 106),Z7138,(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩,⟨⟨(R Z323 u8 8),(R Z4340 u103 103),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1375,(R Z5374 u103 103),Z1375,Z1375⟩,⟨Z2233,Z6114,Z2233,Z2233⟩,⟨(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),(R Z7375 u104 104),(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4481 u103 103),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1501 29),(R Z5487 u103 103),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2411 109),(R (R Z6548 u52 52) u116 116),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3465,(R (R Z7651 u64 64) u88 88),Z3465,Z3465⟩⟩,⟨⟨Z980,Z4611,Z980,Z980⟩,⟨Z1750,(R Z5609 u103 103),Z1750,Z1750⟩,⟨(R u49 Z2682 49),(R (R Z6831 u28 28) u104 104),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3697,(R (R Z7821 u52 52) u116 116),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4152,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1199 u88 88),Z5143,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2001,Z5780,Z2001,Z2001⟩,⟨Z3026,(R (R Z7209 u52 52) u116 116),Z3026,Z3026⟩⟩,⟨⟨(R u65 Z446 65),Z4377,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1400,Z5409,Z1400,Z1400⟩,⟨(R u12 Z2260 12),(R Z6252 u28 28),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3296,(R (R (R Z7506 u52 52) u88 88) u116 116),Z3296,Z3296⟩⟩,⟨⟨(R u80 (R u72 Z817 72) 80),Z4519,(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨(R Z1552 u126 126),Z5521,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u49 Z2490 49),(R Z6602 u104 104),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3540,(R (R Z7686 u64 64) u88 88),Z3540,Z3540⟩⟩,⟨⟨Z1023,(R Z4648 u103 103),Z1023,Z1023⟩,⟨Z1801,Z5642,Z1801,Z1801⟩,⟨Z2770,(R (R (R Z6873 u52 52) u64 64) u116 116),Z2770,Z2770⟩,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3830,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1096,Z5078,Z1096,Z1096⟩,⟨Z1846,Z5679,Z1846,Z1846⟩,⟨(R Z2839 u103 103),(R Z6979 u88 88),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z244,Z4254,Z244,Z244⟩,⟨Z1307,Z5182,Z1307,Z1307⟩,⟨(R u106 Z2170 106),Z5856,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z3050,(R (R Z7314 u52 52) u116 116),Z3050,Z3050⟩⟩,⟨⟨(R u15 (R u12 Z513 12) 15),Z4422,(R u15 (R u12 Z513 12) 15),(R u15 (R u12 Z513 12) 15)⟩,⟨Z1457,Z5442,Z1457,Z1457⟩,⟨(R u109 Z2318 109),(R (R Z6426 u52 52) u116 116),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3335,(R Z7565 u64 64),Z3335,Z3335⟩⟩,⟨⟨Z921,Z4552,Z921,Z921⟩,⟨(R (R Z1628 u28 28) u64 64),Z5554,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨Z2522,(R (R (R Z6672 u52 52) u64 64) u116 116),Z2522,Z2522⟩,⟨Z3613,(R (R Z7748 u52 52) u116 116),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z61,Z3879,Z61,Z61⟩,⟨(R Z1144 u88 88),Z5104,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1924,Z5716,Z1924,Z1924⟩,⟨(R u62 Z2947 62),Z7086,(R u62 Z2947 62),(R u62 Z2947 62)⟩⟩,⟨⟨(R u72 Z288 72),Z4312,(R u72 Z288 72),(R u72 Z288 72)⟩,⟨Z1349,Z5335,Z1349,Z1349⟩,⟨Z2198,(R Z6056 u88 88),Z2198,Z2198⟩,⟨(R Z3099 u116 116),(R (R Z7345 u28 28) u104 104),(R Z3099 u116 116),(R Z3099 u116 116)⟩⟩,⟨⟨(R (R Z563 u76 76) u79 79),Z4452,(R (R Z563 u76 76) u79 79),(R (R Z563 u76 76) u79 79)⟩,⟨(R u93 Z1489 93),Z5467,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2382,(R (R (R Z6510 u28 28) u52 52) u116 116),Z2382,Z2382⟩,⟨Z3433,(R (R (R Z7622 u52 52) u64 64) u116 116),Z3433,Z3433⟩⟩,⟨⟨Z944,(R Z4589 u103 103),Z944,Z944⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5590 u103 103),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2587 49),Z6801,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3651,(R Z7795 u64 64),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4136,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1170,Z5127,Z1170,Z1170⟩,⟨(R Z1973 u104 104),(R Z5753 u103 103),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z3004,(R Z7150 u104 104),Z3004,Z3004⟩⟩,⟨⟨(R u72 Z380 72),Z4350,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R Z1382 u28 28),Z5381,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨Z2238,(R (R Z6146 u52 52) u116 116),Z2238,Z2238⟩,⟨(R (R Z3234 u61 61) u64 64),(R (R Z7386 u52 52) u116 116),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R (R Z692 u13 13) u16 16),Z4494,(R (R Z692 u13 13) u16 16),(R (R Z692 u13 13) u16 16)⟩,⟨(R u29 Z1505 29),Z5500,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2440,Z6556,Z2440,Z2440⟩,⟨Z3491,(R (R Z7659 u64 64) u88 88),Z3491,Z3491⟩⟩,⟨⟨Z985,Z4620,Z985,Z985⟩,⟨(R u106 Z1755 106),Z5616,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u113 Z2714 113),(R Z6837 u28 28),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3704,(R Z7852 u64 64),Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u12 Z149 12),(R Z4158 u103 103),(R u12 Z149 12),(R u12 Z149 12)⟩,⟨Z1206,(R Z5149 u103 103),Z1206,Z1206⟩,⟨Z2035,(R Z5791 u103 103),Z2035,Z2035⟩,⟨Z3031,(R Z7235 u88 88),Z3031,Z3031⟩⟩,⟨⟨(R u12 Z460 12),Z4386,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨Z1406,Z5419,Z1406,Z1406⟩,⟨(R u106 Z2270 106),Z6350,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R u120 Z3307 120),(R Z7513 u28 28),(R u120 Z3307 120),(R u120 Z3307 120)⟩⟩,⟨⟨Z830,(R Z4523 u103 103),Z830,Z830⟩,⟨(R u29 (R u15 Z1556 15) 29),Z5529,(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,⟨(R u49 Z2505 49),(R Z6610 u104 104),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3547,(R (R Z7697 u28 28) u104 104),Z3547,Z3547⟩⟩,⟨⟨(R (R Z1038 u88 88) u116 116),Z4682,(R (R Z1038 u88 88) u116 116),(R (R Z1038 u88 88) u116 116)⟩,⟨(R Z1814 u103 103),Z5653,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2779,(R Z6920 u88 88),Z2779,Z2779⟩,Z3760⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34296 ok34296)
