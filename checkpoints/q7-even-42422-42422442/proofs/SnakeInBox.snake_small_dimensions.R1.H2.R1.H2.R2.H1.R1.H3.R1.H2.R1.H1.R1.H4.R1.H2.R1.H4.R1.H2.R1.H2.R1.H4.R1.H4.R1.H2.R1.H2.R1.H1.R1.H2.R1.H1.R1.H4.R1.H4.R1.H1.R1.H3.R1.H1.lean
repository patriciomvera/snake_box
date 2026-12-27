import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1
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
private def s32995 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490077) (lf 1153055660864077932) (lf 57349)) (node (lf 221203) (lf 7526983236581629083676) (lf 221203) (lf 221203)) (node (lf 516123) (lf 140754334023716) (lf 516123) (lf 516123)) (node (lf 1826971) (lf 130851950297110) (lf 1826971) (lf 1826971))) (node (node (lf 1122313) (lf 3490125) (lf 1122313) (lf 1122313)) (node (lf 88859811120682653817520134) (lf 95668786282536) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1630279) (lf 130857722667116) (lf 1630279) (lf 1630279)) (node (lf 1925315) (lf 936857579513495584) (lf 1925315) (lf 1925315))) (node (node (lf 10671480967) (lf 13087473688) (lf 10671480967) (lf 10671480967)) (node (lf 12684992653) (lf 112162266251316) (lf 12684992653) (lf 12684992653)) (node (lf 100344827939109294114947140) (lf 8707754990291166740488) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1135037413930598572) (lf 1099005863434027044) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 87421443301523) (lf 16913031292) (lf 87421443301523) (lf 87421443301523)) (node (lf 134702322458773) (lf 138004279689228) (lf 134702322458773) (lf 134702322458773)) (node (lf 65426781003847) (lf 9076536752677232869390) (lf 65426781003847) (lf 65426781003847)) (node (lf 2072701) (lf 1062977068562481220) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1597579) (lf 3162407) (lf 1597579) (lf 1597579)) (node (lf 990895282651873420) (lf 95667980976156) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 2056363) (lf 1062950677531951160) (lf 2056363) (lf 2056363)) (node (lf 6241755165) (lf 1044942875756363798) (lf 6241755165) (lf 6241755165))) (node (node (lf 110511187370117) (lf 3391835) (lf 110511187370117) (lf 110511187370117)) (node (lf 31338833174565) (lf 138549740404776) (lf 31338833174565) (lf 31338833174565)) (node (lf 48933703852101) (lf 140754334695542) (lf 48933703852101) (lf 48933703852101)) (node (lf 16443613413) (lf 1108004263508508704) (lf 16443613413) (lf 16443613413))) (node (node (lf 1543675923) (lf 963856087936163868) (lf 1543675923) (lf 1543675923)) (node (lf 12819226791) (lf 8265105215404137693238) (lf 12819226791) (lf 12819226791)) (node (lf 8707854109071898083468) (lf 1108013060809736200) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7986913395) (lf 130857454321702) (lf 7986913395) (lf 7986913395))) (node (node (lf 6715326495144419672198) (lf 5829873772398985314328) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 93696104730989123407855638) (lf 891797948303196180) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 122609976533143) (lf 1108016359747272718) (lf 122609976533143) (lf 122609976533143)) (node (lf 25636552766) (lf 1153040265150922822) (lf 25636552766) (lf 25636552766)))) (node (node (node (lf 10000343173) (lf 3522863) (lf 10000343173) (lf 10000343173)) (node (lf 53328528777241) (lf 138548935098396) (lf 53328528777241) (lf 53328528777241)) (node (lf 4228309039) (lf 1062958374113345606) (lf 4228309039) (lf 4228309039)) (node (lf 1585320401323032608) (lf 1108016360284143638) (lf 1585320401323032608) (lf 1585320401323032608))) (node (node (lf 42333143932939) (lf 3457393) (lf 42333143932939) (lf 42333143932939)) (node (lf 15637749925) (lf 11543412780) (lf 15637749925) (lf 15637749925)) (node (lf 114912455598217) (lf 7969669054559328321544) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040911015) (lf 7674593222366639472676) (lf 16040911015) (lf 16040911015))) (node (node (lf 46732801155093) (lf 1135014319756378152) (lf 46732801155093) (lf 46732801155093)) (node (lf 16308936883) (lf 7896125307828606435400) (lf 16308936883) (lf 16308936883)) (node (lf 5436448841) (lf 140746883858444) (lf 5436448841) (lf 5436448841)) (node (lf 138554908754100) (lf 9076734934150581715000) (lf 138554908754100) (lf 138554908754100))) (node (node (lf 48932092846103) (lf 7379454317788934766616) (lf 48932092846103) (lf 48932092846103)) (node (lf 135801968320663) (lf 140754333909014) (lf 135801968320663) (lf 135801968320663)) (node (lf 5973401673) (lf 1044925283435839508) (lf 5973401673) (lf 5973401673)) (node (lf 3350935) (lf 1108013065641574480) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2617368583) (lf 3178821) (lf 2617368583) (lf 2617368583)) (node (lf 99517413531813) (lf 112160789856286) (lf 99517413531813) (lf 99517413531813)) (node (lf 1663171) (lf 138004280311896) (lf 1663171) (lf 1663171)) (node (lf 827459) (lf 882806686598234144) (lf 827459) (lf 827459))) (node (node (lf 11611119757) (lf 3441021) (lf 11611119757) (lf 11611119757)) (node (lf 15772016811) (lf 7896026214343152943150) (lf 15772016811) (lf 15772016811)) (node (lf 7181279307) (lf 1071947979906400264) (lf 7181279307) (lf 7181279307)) (node (lf 9224444023324234301610) (lf 8707755005684329529380) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 810733705035423890) (lf 13422362691) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 93091568007182266614972436) (lf 130852286693384) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 64327135158341) (lf 140753058758668) (lf 64327135158341) (lf 64327135158341)) (node (lf 1112522164304265398) (lf 1153056756886061112) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 119307280507029) (lf 112160387203096) (lf 119307280507029) (lf 119307280507029)) (node (lf 3825541145) (lf 135250333057056) (lf 3825541145) (lf 3825541145)) (node (lf 123159866687640) (lf 8707800032884510294036) (lf 123159866687640) (lf 123159866687640)) (node (lf 3162383) (lf 1108016364713328728) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473695) (lf 140753999085686) (lf 77978150488493595035746308)) (node (lf 1269899) (lf 92369446043676) (lf 1269899) (lf 1269899)) (node (lf 1548467) (lf 127554490163238) (lf 1548467) (lf 1548467)) (node (lf 2056395) (lf 7305649325995941199894) (lf 2056395) (lf 2056395))) (node (node (lf 9740205152082650513412) (lf 3490127) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 100616656707719) (lf 7527082322370501181480) (lf 100616656707719) (lf 100616656707719)) (node (lf 1035945575462789314) (lf 1108015258624950299) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 8929278100447367282850) (lf 140750776483872) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 96217938911367) (lf 918841536568459288) (lf 96217938911367) (lf 96217938911367)) (node (lf 8707709974640019669132) (lf 138550545711156) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 112713566560397) (lf 1044949471886704648) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040935654) (lf 1153051257985663012) (lf 16040935654) (lf 16040935654))) (node (node (lf 100615985504407) (lf 1008916280780783688) (lf 100615985504407) (lf 100615985504407)) (node (lf 9002839869819446395028) (lf 1130537656284774412) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12618104419557713788950) (lf 1044942875219492878) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 1711436585126035516) (lf 140753059217476) (lf 1711436585126035516) (lf 1711436585126035516)))) (node (node (node (lf 1089541) (lf 3326247) (lf 1089541) (lf 1089541)) (node (lf 10551816850933027127318) (lf 8264925057125391384604) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 4094074909) (lf 140754334187576) (lf 4094074909) (lf 4094074909)) (node (lf 15101304989) (lf 1071965573032230934) (lf 15101304989) (lf 15101304989))) (node (node (lf 110512261243017) (lf 3318163) (lf 110512261243017) (lf 110512261243017)) (node (lf 10920724715757726105608) (lf 9298059825442386935848) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 12101460473106039095364) (lf 5534689829625983565832) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 16443547813) (lf 135255500439584) (lf 16443547813) (lf 16443547813))) (node (node (lf 82814444134824463330082835) (lf 10940039198) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 16040583343) (lf 123158724870216) (lf 16040583343) (lf 16040583343)) (node (lf 5033746447) (lf 1153051256106614792) (lf 5033746447) (lf 5033746447)) (node (lf 16309182643) (lf 1108016361357885478) (lf 16309182643) (lf 16309182643))) (node (node (lf 7896026205551489900678) (lf 7526974227183351070744) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 135802102669491) (lf 138004279754772) (lf 135802102669491) (lf 135802102669491)) (node (lf 9076798002144061571222) (lf 1044917586854330388) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 17249042656) (lf 140753059233862) (lf 17249042656) (lf 17249042656)))) (node (node (node (lf 11074117765) (lf 3522869) (lf 11074117765) (lf 11074117765)) (node (lf 1297089471455658008) (lf 1134992876326518812) (lf 1297089471455658008) (lf 1297089471455658008)) (node (lf 516143) (lf 140754334302278) (lf 516143) (lf 516143)) (node (lf 141302345490641) (lf 891802890870751264) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 9887797112474035109892) (lf 3252619) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 15637881001) (lf 7527172396562072010796) (lf 15637881001) (lf 15637881001)) (node (lf 128107668971721) (lf 1153003977105915912) (lf 128107668971721) (lf 128107668971721)) (node (lf 9076870068535266164902) (lf 7674674287159932289060) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 83418980840616371656237074) (lf 107213927120940) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 64325255864371) (lf 9298122895628379537484) (lf 64325255864371) (lf 64325255864371)) (node (lf 14027432137) (lf 1044936278015410188) (lf 14027432137) (lf 14027432137)) (node (lf 974963) (lf 1071975470918729784) (lf 974963) (lf 974963))) (node (node (lf 31337759285257) (lf 95667712540696) (lf 31337759285257) (lf 31337759285257)) (node (lf 9076626847213796245654) (lf 101165472088096) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332287332377) (lf 1071957876316504084) (lf 53332287332377) (lf 53332287332377)) (node (lf 3514795) (lf 1153051260938453072) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4765048839) (lf 3293509) (lf 4765048839) (lf 4765048839)) (node (lf 125906229502117) (lf 138549069316126) (lf 125906229502117) (lf 125906229502117)) (node (lf 55531042086981) (lf 140751985139800) (lf 55531042086981) (lf 55531042086981)) (node (lf 843811) (lf 127555697311776) (lf 843811) (lf 843811))) (node (node (lf 112710479093893) (lf 3359103) (lf 112710479093893) (lf 112710479093893)) (node (lf 59926403964941) (lf 117659421818926) (lf 59926403964941) (lf 59926403964941)) (node (lf 15772246155) (lf 7969822176946659196936) (lf 15772246155) (lf 15772246155)) (node (lf 8389501005) (lf 1153030367264423972) (lf 8389501005) (lf 8389501005))) (node (node (lf 1237015) (lf 13691805772) (lf 1237015) (lf 1237015)) (node (lf 134702591025331) (lf 1107960283042897928) (lf 134702591025331) (lf 134702591025331)) (node (lf 64327403610133) (lf 738668406630514702) (lf 64327403610133) (lf 64327403610133)) (node (lf 7986913337) (lf 1071965576119238724) (lf 7986913337) (lf 7986913337))) (node (node (lf 101715094446217) (lf 138548666662936) (lf 101715094446217) (lf 101715094446217)) (node (lf 101716973658265) (lf 747687708499165220) (lf 101716973658265) (lf 101716973658265)) (node (lf 761931) (lf 130857454174228) (lf 761931) (lf 761931)) (node (lf 3195157) (lf 130857723297900) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 1335429) (lf 3211553) (lf 1335429) (lf 1335429)) (node (lf 85835946946058649289785356) (lf 9297915703657241051164) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1564851) (lf 1098969578946330662) (lf 1564851) (lf 1564851)) (node (lf 6510321749) (lf 9002749780780306956310) (lf 6510321749) (lf 6510321749))) (node (node (lf 10268778631) (lf 3424597) (lf 10268778631) (lf 10268778631)) (node (lf 127005875364007) (lf 7379517376979811090472) (lf 127005875364007) (lf 127005875364007)) (node (lf 1035945575395639430) (lf 138005085798516) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7315693605) (lf 130855843004448) (lf 7315693605) (lf 7315693605))) (node (node (lf 1171593) (lf 878296495806578716) (lf 1171593) (lf 1171593)) (node (lf 11142112669538808283150) (lf 918833285667848244) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 130306960629957) (lf 1153035862943596552) (lf 130306960629957) (lf 130306960629957)) (node (lf 16040902830) (lf 1044936279760240678) (lf 16040902830) (lf 16040902830))) (node (node (lf 118209782161559) (lf 1008918477656555596) (lf 118209782161559) (lf 118209782161559)) (node (lf 31339772796967) (lf 127553751859214) (lf 31339772796967) (lf 31339772796967)) (node (lf 122610110881943) (lf 1044949472289357838) (lf 122610110881943) (lf 122610110881943)) (node (lf 139104664527037) (lf 1108016363371151428) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 4630585349) (lf 3391789) (lf 4630585349) (lf 4630585349)) (node (lf 855771350710796430) (lf 100066027552796) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 8389107741) (lf 1130533261996294212) (lf 8389107741) (lf 8389107741)) (node (lf 15101321431) (lf 9002947939163911618582) (lf 15101321431) (lf 15101321431))) (node (node (lf 2885804043) (lf 3473761) (lf 2885804043) (lf 2885804043)) (node (lf 12416524455) (lf 963862685006069800) (lf 12416524455) (lf 12416524455)) (node (lf 119311039013063) (lf 7305577260705321746440) (lf 119311039013063) (lf 119311039013063)) (node (lf 7986798631) (lf 140753326932000) (lf 7986798631) (lf 7986798631))) (node (node (lf 12013723795) (lf 86867056287774) (lf 12013723795) (lf 12013723795)) (node (lf 1433769) (lf 123158993305676) (lf 1433769) (lf 1433769)) (node (lf 1712209) (lf 1153002877862707212) (lf 1712209) (lf 1712209)) (node (lf 8389566517) (lf 1044942878038065208) (lf 8389566517) (lf 8389566517))) (node (node (lf 13745439023113) (lf 86871619387416) (lf 13745439023113) (lf 13745439023113)) (node (lf 101717107859607) (lf 138004682407956) (lf 101717107859607) (lf 101717107859607)) (node (lf 1777753) (lf 936830091722489876) (lf 1777753) (lf 1777753)) (node (lf 2105568) (lf 140753461887046) (lf 2105568) (lf 2105568)))) (node (node (node (lf 13221798021) (lf 3506487) (lf 13221798021) (lf 13221798021)) (node (lf 1368227) (lf 7527028273677414498334) (lf 1368227) (lf 1368227)) (node (lf 12819226783) (lf 1062963871671484496) (lf 12819226783) (lf 12819226783)) (node (lf 141302345441489) (lf 1107975676205760544) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 10537246859) (lf 3449251) (lf 10537246859) (lf 10537246859)) (node (lf 1400875) (lf 8265060173910305767468) (lf 1400875) (lf 1400875)) (node (lf 8560262142083443769540) (lf 130851010773000) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1049465172316979368) (lf 7305793448880598712356) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 99516071190675) (lf 12080144436) (lf 99516071190675) (lf 99516071190675)) (node (lf 64325524332597) (lf 747682759421771784) (lf 64325524332597) (lf 64325524332597)) (node (lf 1728595) (lf 1044943974596919308) (lf 1728595) (lf 1728595)) (node (lf 7986667575) (lf 130857454469176) (lf 7986667575) (lf 7986667575))) (node (node (lf 48930482233353) (lf 9297942723055982067736) (lf 48930482233353) (lf 48930482233353)) (node (lf 31339772813353) (lf 138002668584992) (lf 31339772813353) (lf 31339772813353)) (node (lf 6510288969) (lf 7674728321559367811092) (lf 6510288969) (lf 6510288969)) (node (lf 3211529) (lf 1062977069904658520) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13355786375) (lf 3260743) (lf 13355786375) (lf 13355786375)) (node (lf 8412526037914533249156) (lf 9298077834343338311710) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 97926681115941660810297348) (lf 15973810331) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990885) (lf 140749836845088) (lf 1990885) (lf 1990885))) (node (node (lf 25840603750411) (lf 3473791) (lf 25840603750411) (lf 25840603750411)) (node (lf 11068532865973856059404) (lf 7896107279136445759534) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 44535388921869) (lf 1153022668803866632) (lf 44535388921869) (lf 44535388921869)) (node (lf 139104127639757) (lf 1071971071529975844) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 47830836387863) (lf 14362001475) (lf 47830836387863) (lf 47830836387863)) (node (lf 103916265447573) (lf 140754333794312) (lf 103916265447573) (lf 103916265447573)) (node (lf 102762974726248130400632852) (lf 140747018076174) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 206716105818168) (lf 8707800059272789360708) (lf 206716105818168) (lf 206716105818168))) (node (node (lf 828746454143238280) (lf 918817892505059352) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 101717040758936) (lf 1130517866685792292) (lf 101717040758936) (lf 101717040758936)) (node (lf 1827037) (lf 1108016360149925908) (lf 1827037) (lf 1827037)) (node (lf 3277079) (lf 135255904026742) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 1335431) (lf 3195173) (lf 1335431) (lf 1335431)) (node (lf 103914386137229) (lf 7527046286976412385308) (lf 103914386137229) (lf 103914386137229)) (node (lf 1466539) (lf 140754334040102) (lf 1466539) (lf 1466539)) (node (lf 6241820749) (lf 1071957876450721814) (lf 6241820749) (lf 6241820749))) (node (node (lf 110512261111943) (lf 3408215) (lf 110512261111943) (lf 110512261111943)) (node (lf 8486285992611741450374) (lf 112161460944936) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 40136939708425) (lf 17181925614) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906709733) (lf 127557845057568) (lf 15906709733) (lf 15906709733))) (node (node (lf 1712269) (lf 10469531676) (lf 1712269) (lf 1712269)) (node (lf 1360121175480778766) (lf 117659958689846) (lf 1360121175480778766) (lf 1360121175480778766)) (node (lf 8117504253868195217548) (lf 1153040260990173192) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 24696946768) (lf 1044949473899970598) (lf 24696946768) (lf 24696946768))) (node (node (lf 100615985488007) (lf 123158389325908) (lf 100615985488007) (lf 100615985488007)) (node (lf 65424767508503) (lf 138004682358798) (lf 65424767508503) (lf 65424767508503)) (node (lf 135804116164807) (lf 130857454125070) (lf 135804116164807) (lf 135804116164807)) (node (lf 9445872513900345000124) (lf 1071971073811677254) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 2483200005) (lf 3359023) (lf 2483200005) (lf 2483200005)) (node (lf 8191210140077751713934) (lf 112160655638556) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12684992669) (lf 140750642962500) (lf 12684992669) (lf 12684992669)) (node (lf 53332287299617) (lf 130857454190614) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 11476787339) (lf 3309923) (lf 11476787339) (lf 11476787339)) (node (lf 128105521160359) (lf 98967589650476) (lf 128105521160359) (lf 128105521160359)) (node (lf 119310502125705) (lf 1071938084301602824) (lf 119310502125705) (lf 119310502125705)) (node (lf 15638257863) (lf 1108019656671526944) (lf 15638257863) (lf 15638257863))) (node (node (lf 46730922074131) (lf 900812295390167080) (lf 46730922074131) (lf 46730922074131)) (node (lf 3691421747) (lf 16912449620) (lf 3691421747) (lf 3691421747)) (node (lf 6510223433) (lf 127552744325132) (lf 6510223433) (lf 6510223433)) (node (lf 139104664576181) (lf 1071965575313932344) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 31338296188951) (lf 7895918115857467949080) (lf 31338296188951) (lf 31338296188951)) (node (lf 135801968418983) (lf 85222217744406) (lf 135801968418983) (lf 135801968418983)) (node (lf 48934106603545) (lf 1107966880112705556) (lf 48934106603545) (lf 48934106603545)) (node (lf 3195139) (lf 1153040265822011472) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1543577607) (lf 3506491) (lf 1543577607) (lf 1543577607)) (node (lf 88253503491431971867082756) (lf 100066161770526) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 614467) (lf 1130537660848177232) (lf 614467) (lf 614467)) (node (lf 1153045214564942032) (lf 127554489204768) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 112710479093899) (lf 3219847) (lf 112710479093899) (lf 112710479093899)) (node (lf 11745468587) (lf 98967723868206) (lf 11745468587) (lf 11745468587)) (node (lf 8560262142083443769480) (lf 1044925282630533128) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15906726091) (lf 1071964474460110884) (lf 15906726091) (lf 15906726091))) (node (node (lf 99516071190661) (lf 12215148598) (lf 99516071190661) (lf 99516071190661)) (node (lf 64324987297813) (lf 127553751810056) (lf 64324987297813) (lf 64324987297813)) (node (lf 14430134419) (lf 8707836057283482812428) (lf 14430134419) (lf 14430134419)) (node (lf 135805189939383) (lf 9076861034940148318264) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 84628054252196339615170568) (lf 100065759117336) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 3825655833) (lf 15973179424) (lf 3825655833) (lf 3825655833)) (node (lf 123709622509721) (lf 7674737328758622568468) (lf 123709622509721) (lf 123709622509721)) (node (lf 3178765) (lf 140753059381336) (lf 3178765) (lf 3178765)))) (node (node (node (lf 11208417415) (lf 3375437) (lf 11208417415) (lf 11208417415)) (node (lf 25841275035655) (lf 7379472340983537303592) (lf 25841275035655) (lf 25841275035655)) (node (lf 918844288368394372) (lf 135255500742774) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1990887) (lf 130855037599776) (lf 1990887) (lf 1990887))) (node (node (lf 3154370575) (lf 774702703288090648) (lf 3154370575) (lf 3154370575)) (node (lf 15906218155) (lf 1008901980485746734) (lf 15906218155) (lf 15906218155)) (node (lf 44535388872717) (lf 1071964472581062664) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104127590573) (lf 1044953871812329508) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 84022336846697872777953286) (lf 15033172035) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 134702591025301) (lf 882790748511567884) (lf 134702591025301) (lf 134702591025301)) (node (lf 48934106587207) (lf 7969732108252646506510) (lf 48934106587207) (lf 48934106587207)) (node (lf 206715971371064) (lf 1044953873959813188) (lf 206715971371064) (lf 206715971371064))) (node (node (lf 972878684850651272) (lf 963853888913047576) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 499755) (lf 1098968479434702884) (lf 499755) (lf 499755)) (node (lf 1810587) (lf 891795194289324054) (lf 1810587) (lf 1810587)) (node (lf 3375389) (lf 140753999036534) (lf 3375389) (lf 3375389)))))) (node (node (node (node (node (lf 90117) (lf 3522845) (lf 1153056760375722092) (lf 90117)) (node (lf 1286299) (lf 711654508668895260) (lf 1286299) (lf 1286299)) (node (lf 417835) (lf 828753601303609382) (lf 417835) (lf 417835)) (node (lf 1728715) (lf 1107967979624333334) (lf 1728715) (lf 1728715))) (node (node (lf 40134926082057) (lf 3359055) (lf 40134926082057) (lf 40134926082057)) (node (lf 88859811120685952352403462) (lf 6715425583125804515368) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5839069255) (lf 138004683128940) (lf 5839069255) (lf 5839069255)) (node (lf 1925283) (lf 127556636950560) (lf 1925283) (lf 1925283))) (node (node (lf 11745222791) (lf 900803493189935128) (lf 11745222791) (lf 11745222791)) (node (lf 15906349229) (lf 12080283700) (lf 15906349229) (lf 15906349229)) (node (lf 100344237589254090412032012) (lf 1071965572092706824) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1067481769849749676) (lf 1108013062688784420) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 100615582834835) (lf 918844288233209928) (lf 100615582834835) (lf 100615582834835)) (node (lf 6936804533563976614036) (lf 1062934733606715404) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 65426780905495) (lf 1071957875913850894) (lf 65426780905495) (lf 65426780905495)) (node (lf 1711436585663037532) (lf 130857454567492) (lf 1711436585663037532) (lf 1711436585663037532)))) (node (node (node (lf 1335443) (lf 3211559) (lf 1335443) (lf 1335443)) (node (lf 8117414155484147122316) (lf 7379481341585722294300) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 9224227824150015983770) (lf 130854233006136) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 8389369885) (lf 1071964473520586774) (lf 8389369885) (lf 8389369885))) (node (node (lf 11342651529) (lf 3440987) (lf 11342651529) (lf 11342651529)) (node (lf 22542605918217) (lf 7527172394363048755240) (lf 22542605918217) (lf 22542605918217)) (node (lf 44535120437257) (lf 1044912088490803208) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906676933) (lf 140751984590880) (lf 15906676933) (lf 15906676933))) (node (node (lf 5570207763) (lf 1008913529384468508) (lf 5570207763) (lf 5570207763)) (node (lf 11745419407) (lf 112163608428616) (lf 11745419407) (lf 11745419407)) (node (lf 5436432455) (lf 140753058725896) (lf 5436432455) (lf 5436432455)) (node (lf 7852679251) (lf 1099005863568244774) (lf 7852679251) (lf 7852679251))) (node (node (lf 7895918115861830975622) (lf 6198808653873847435288) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 93696104730988573316399126) (lf 936833944576983060) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 135804116066455) (lf 675621310113693716) (lf 135804116066455) (lf 135804116066455)) (node (lf 25636552766) (lf 1062977068696698950) (lf 25636552766) (lf 25636552766)))) (node (node (node (lf 11074084997) (lf 3391797) (lf 11074084997) (lf 11074084997)) (node (lf 1297054836638056472) (lf 918820091528314908) (lf 1297054836638056472) (lf 1297054836638056472)) (node (lf 4228309023) (lf 130855172530246) (lf 4228309023) (lf 4228309023)) (node (lf 1585320401054597152) (lf 140753461493782) (lf 1585320401054597152) (lf 1585320401054597152))) (node (node (lf 42333143932933) (lf 3482023) (lf 42333143932933) (lf 42333143932933)) (node (lf 128105521160357) (lf 117659287601196) (lf 128105521160357) (lf 128105521160357)) (node (lf 128107668906181) (lf 1044917586049024008) (lf 128107668906181) (lf 128107668906181)) (node (lf 16577781959) (lf 1044926384021225508) (lf 16577781959) (lf 16577781959))) (node (node (lf 29139004465157) (lf 11544059948) (lf 29139004465157) (lf 29139004465157)) (node (lf 12282388627) (lf 8265105225299742343240) (lf 12282388627) (lf 12282388627)) (node (lf 6510223437) (lf 7305649320498383061004) (lf 6510223437) (lf 6510223437)) (node (lf 134706416615604) (lf 1153035866164822072) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 18143619751945) (lf 7895963151853741735960) (lf 18143619751945) (lf 18143619751945)) (node (lf 7010591510958326464662) (lf 90170355646496) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 5973401625) (lf 1153011674492731412) (lf 5973401625) (lf 5973401625)) (node (lf 3416479) (lf 140753059315792) (lf 3416479) (lf 3416479)))) (node (node (node (lf 4764852231) (lf 3195205) (lf 4764852231) (lf 4764852231)) (node (lf 99517145063557) (lf 10603888670) (lf 99517145063557) (lf 99517145063557)) (node (lf 1728707) (lf 1062968269717995608) (lf 1728707) (lf 1728707)) (node (lf 827427) (lf 891813885987192864) (lf 827427) (lf 827427))) (node (node (lf 13758603405) (lf 3473789) (lf 13758603405) (lf 13758603405)) (node (lf 15771984011) (lf 109962840309806) (lf 15771984011) (lf 15771984011)) (node (lf 5167996939) (lf 1153012773199069192) (lf 5167996939) (lf 5167996939)) (node (lf 1941613) (lf 1071965573971755044) (lf 1941613) (lf 1941613))) (node (node (lf 810731505810817156) (lf 13423370312) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 93091568025198314593222676) (lf 138004682309640) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 46734814781461) (lf 9076861010750892507148) (lf 46734814781461) (lf 46734814781461)) (node (lf 135805122822326) (lf 7969885260326791331908) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 101715094462601) (lf 10201235480) (lf 101715094462601) (lf 101715094462601)) (node (lf 101717107974313) (lf 138005219033120) (lf 101717107974313) (lf 101717107974313)) (node (lf 119311374549144) (lf 1071971070456234004) (lf 119311374549144) (lf 119311374549144)) (node (lf 3424531) (lf 140753462034520) (lf 3424531) (lf 3424531))))) (node (node (node (node (lf 1106053) (lf 3490079) (lf 1153056760912593012) (lf 1106053)) (node (lf 1286173) (lf 7527028272577902870556) (lf 1286173) (lf 1286173)) (node (lf 1548459) (lf 138004279902246) (lf 1548459) (lf 1548459)) (node (lf 1663131) (lf 7674584207470803320854) (lf 1663131) (lf 1663131))) (node (node (lf 79791760605869319544422404) (lf 3539279) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 127005875314855) (lf 810740297540993064) (lf 127005875314855) (lf 127005875314855)) (node (lf 963880284776317062) (lf 1108015261108060268) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1876069) (lf 972891874627551264) (lf 1876069) (lf 1876069))) (node (node (lf 783713206178758790) (lf 107212584943640) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1433647) (lf 7527172400960118521908) (lf 1433647) (lf 1433647)) (node (lf 130305886871693) (lf 8707800026287440527368) (lf 130305886871693) (lf 130305886871693)) (node (lf 131407344877742) (lf 1108016361223667748) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 118208171548823) (lf 112155823800387) (lf 118208171548823) (lf 118208171548823)) (node (lf 9002857884217955877012) (lf 140754333827084) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12618104419557713690646) (lf 1071964472983715854) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 14020088509751603462204) (lf 9003074065242245660740) (lf 14020088509751603462204) (lf 14020088509751603462204)))) (node (node (node (lf 872488965) (lf 3375401) (lf 872488965) (lf 872488965)) (node (lf 10551816850933027127310) (lf 9297942725255005323292) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 8389107765) (lf 127556503429188) (lf 8389107765) (lf 8389107765)) (node (lf 16980353229) (lf 1044949472826228758) (lf 16980353229) (lf 16980353229))) (node (node (lf 7379454317793297612932) (lf 3375457) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1333096278779019272) (lf 918826688598081576) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 119310502125765) (lf 666607513789169672) (lf 119310502125765) (lf 119310502125765)) (node (lf 15369543845) (lf 17181769760) (lf 15369543845) (lf 15369543845))) (node (node (lf 10134659219) (lf 10603749406) (lf 10134659219) (lf 10134659219)) (node (lf 16040452239) (lf 138551887888456) (lf 16040452239) (lf 16040452239)) (node (lf 183623811153990) (lf 1108016359344619528) (lf 183623811153990) (lf 183623811153990)) (node (lf 9224480056519836713138) (lf 140753461624870) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 7896026205551422750854) (lf 6420178589958019465240) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 105015777091751) (lf 1062934734143586324) (lf 105015777091751) (lf 105015777091751)) (node (lf 9076770979996205891734) (lf 9002686729286012026900) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2105596) (lf 9076861042636729712710) (lf 2105596) (lf 2105596)))) (node (node (node (lf 13221601413) (lf 3359031) (lf 13221601413) (lf 13221601413)) (node (lf 303139) (lf 8265105201110486532124) (lf 303139) (lf 303139)) (node (lf 516127) (lf 1130522267685158992) (lf 516127) (lf 516127)) (node (lf 123709890961617) (lf 936838887815544864) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 9887797121270128132100) (lf 3375481) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 15637749897) (lf 7896107278036934131756) (lf 15637749897) (lf 15637749897)) (node (lf 119311039013001) (lf 828737101985218568) (lf 119311039013001) (lf 119311039013001)) (node (lf 128108541542600) (lf 1044936279626022948) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 83418980840614172431630340) (lf 11678277678) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 29140480991253) (lf 9298167931624653324364) (lf 29140480991253) (lf 29140480991253)) (node (lf 15101206733) (lf 1071957875779633164) (lf 15101206733) (lf 15101206733)) (node (lf 974951) (lf 9076770962947600744504) (lf 974951) (lf 974951))) (node (node (lf 48929945329673) (lf 7379481339386699038744) (lf 48929945329673) (lf 48929945329673)) (node (lf 9076653869361651826838) (lf 107762541953056) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 5973385289) (lf 9076626827968315326484) (lf 5973385289) (lf 5973385289)) (node (lf 3547567) (lf 1108016364176457808) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9597689991) (lf 3342661) (lf 9597689991) (lf 9597689991)) (node (lf 6641602578041397330052) (lf 918821191039942686) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 46734412128261) (lf 140754334449752) (lf 46734412128261) (lf 46734412128261)) (node (lf 106994141370981130044981282) (lf 1062950674377408544) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 112711552966797) (lf 3383707) (lf 112711552966797) (lf 112711552966797)) (node (lf 59926403915789) (lf 123156980039726) (lf 59926403915789) (lf 59926403915789)) (node (lf 1053954476615417994) (lf 1044936277746974728) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 8389500973) (lf 7969930278730879074340) (lf 8389500973) (lf 8389500973))) (node (node (lf 17044108140563) (lf 688195) (lf 17044108140563) (lf 17044108140563)) (node (lf 99517816152213) (lf 1107970729612066824) (lf 99517816152213) (lf 99517816152213)) (node (lf 64327135043605) (lf 127552878542862) (lf 64327135043605) (lf 64327135043605)) (node (lf 7986683961) (lf 1153030369411907652) (lf 7986683961) (lf 7986683961))) (node (node (lf 119307280490633) (lf 900803493995544600) (lf 119307280490633) (lf 119307280490633)) (node (lf 101717040857256) (lf 828752501791981604) (lf 101717040857256) (lf 101717040857256)) (node (lf 761883) (lf 140753058824212) (lf 761883) (lf 761883)) (node (lf 3277077) (lf 1099008067020685420) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1597573) (lf 3244321) (lf 1597573) (lf 1597573)) (node (lf 85837127663781805736280084) (lf 6420241642551826022428) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1564843) (lf 1130537658029604902) (lf 1564843) (lf 1564843)) (node (lf 6510321741) (lf 7969741119849947774998) (lf 6510321741) (lf 6510321741))) (node (node (lf 13490004103) (lf 3490133) (lf 13490004103) (lf 13490004103)) (node (lf 127005875298439) (lf 7527091329569755938856) (lf 127005875298439) (lf 127005875298439)) (node (lf 1646665) (lf 135255903395958) (lf 1646665) (lf 1646665)) (node (lf 7852564549) (lf 1098992666072973344) (lf 7852564549) (lf 7852564549))) (node (node (lf 1712271) (lf 878300893853155356) (lf 1712271) (lf 1712271)) (node (lf 1360121175480811558) (lf 109963377180726) (lf 1360121175480811558) (lf 1360121175480811558)) (node (lf 121509793800333) (lf 1044953869933281288) (lf 121509793800333) (lf 121509793800333)) (node (lf 131407344877742) (lf 1071957877524463654) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 100615985488019) (lf 1008918479804039244) (lf 100615985488019) (lf 100615985488019)) (node (lf 34638441930791) (lf 138004279705614) (lf 34638441930791) (lf 34638441930791)) (node (lf 135804250415303) (lf 1071971070053580814) (lf 135804250415303) (lf 135804250415303)) (node (lf 139104127525053) (lf 140753461870660) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 1409392645) (lf 3457325) (lf 1409392645) (lf 1409392645)) (node (lf 999886538786652302) (lf 7527091322972686172188) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12685058221) (lf 138004682801220) (lf 12685058221) (lf 12685058221)) (node (lf 15101321375) (lf 1044953870872805398) (lf 15101321375) (lf 15101321375))) (node (node (lf 9597722763) (lf 3490145) (lf 9597722763) (lf 9597722763)) (node (lf 11342766217) (lf 1134999473396285480) (lf 11342766217) (lf 11342766217)) (node (lf 128107132035271) (lf 7674512142180183867400) (lf 128107132035271) (lf 128107132035271)) (node (lf 6912794663) (lf 134156391448608) (lf 6912794663) (lf 6912794663))) (node (node (lf 14161207443) (lf 107212987596830) (lf 14161207443) (lf 14161207443)) (node (lf 1417385) (lf 138552156323916) (lf 1417385) (lf 1417385)) (node (lf 5436448841) (lf 9002686724887965515788) (lf 5436448841) (lf 5436448841)) (node (lf 7852433461) (lf 1071964475802288184) (lf 7852433461) (lf 7852433461))) (node (node (lf 31337759301653) (lf 7379409281792660979736) (lf 31337759301653) (lf 31337759301653)) (node (lf 135802102669479) (lf 1130537656821645332) (lf 135802102669479) (lf 135802102669479)) (node (lf 53332287348821) (lf 972858889278324756) (lf 53332287348821) (lf 53332287348821)) (node (lf 17249042656) (lf 1044953874765119568) (lf 17249042656) (lf 17249042656)))) (node (node (node (lf 7231862348606289805445) (lf 3359035) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1400995) (lf 94568603549726) (lf 1400995) (lf 1400995)) (node (lf 105015575691422) (lf 1130533262801600592) (lf 105015575691422) (lf 105015575691422)) (node (lf 9445746397716005191888) (lf 140748494503968) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 11610988683) (lf 3506553) (lf 11610988683) (lf 11610988683)) (node (lf 3154485291) (lf 963864884029325356) (lf 3154485291) (lf 3154485291)) (node (lf 7969930299079227113608) (lf 1107960283042938888) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 128108541313192) (lf 7674728330355460833316) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 99516339626131) (lf 13087703092) (lf 99516339626131) (lf 99516339626131)) (node (lf 31339638464533) (lf 828747552714588168) (lf 31339638464533) (lf 31339638464533)) (node (lf 5839167571) (lf 7969930265536739541004) (lf 5839167571) (lf 5839167571)) (node (lf 7986896951) (lf 1099005864776204344) (lf 7986896951) (lf 7986896951))) (node (node (lf 48932092911641) (lf 98966247473176) (lf 48932092911641) (lf 48932092911641)) (node (lf 31339772813337) (lf 15570526240) (lf 31339772813337) (lf 31339772813337)) (node (lf 6510288921) (lf 7969876226739257507860) (lf 6510288921) (lf 6510288921)) (node (lf 3227913) (lf 130857454731352) (lf 3227913) (lf 3227913)))) (node (node (node (lf 10134610055) (lf 3293511) (lf 10134610055) (lf 10134610055)) (node (lf 8412526040113556504708) (lf 963857187447930910) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 125907840344261) (lf 16846274792) (lf 125907840344261) (lf 125907840344261)) (node (lf 1876163) (lf 936856480001851424) (lf 1876163) (lf 1876163))) (node (node (lf 2080497675) (lf 3506559) (lf 2080497675) (lf 2080497675)) (node (lf 11068532865973856010252) (lf 918829987132964910) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 59928551710789) (lf 7969876220142187741192) (lf 59928551710789) (lf 59928551710789)) (node (lf 139104127639725) (lf 9002947946860493013028) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 47832447000599) (lf 14362894422) (lf 47832447000599) (lf 47832447000599)) (node (lf 134702859493557) (lf 1130484879725854732) (lf 134702859493557) (lf 134702859493557)) (node (lf 102762974726246480931749908) (lf 7231862345302922264590) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1693418338862694456) (lf 1071971073677459524) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 972861642219094152) (lf 7896125281440327368728) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 101716906541208) (lf 972867689868099620) (lf 101716906541208) (lf 101716906541208)) (node (lf 1810643) (lf 140753461477396) (lf 1810643) (lf 1810643)) (node (lf 3375385) (lf 17181819112) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 1597575) (lf 3260709) (lf 1597575) (lf 1597575)) (node (lf 846763051944411276) (lf 774704903452196892) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1466523) (lf 1130517868027969592) (lf 1466523) (lf 1466523)) (node (lf 8389369941) (lf 9002839852772854530070) (lf 8389369941) (lf 8389369941))) (node (node (lf 10268778629) (lf 3424599) (lf 10268778629) (lf 10268778629)) (node (lf 8486322021408760414342) (lf 11274977320) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 48933703852103) (lf 1130538762775740532) (lf 48933703852103) (lf 48933703852103)) (node (lf 16443580645) (lf 1062968266563715104) (lf 16443580645) (lf 16443580645))) (node (node (lf 1712265) (lf 13087506460) (lf 1712265) (lf 1712265)) (node (lf 11745452199) (lf 123157516910646) (lf 11745452199) (lf 11745452199)) (node (lf 8707800064226900869260) (lf 1062977064535949320) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 24696946768) (lf 1071971071664193574) (lf 24696946768) (lf 24696946768))) (node (node (lf 118208171532423) (lf 138551552344148) (lf 118208171532423) (lf 118208171532423)) (node (lf 65424633258023) (lf 698140415546802196) (lf 65424633258023) (lf 65424633258023)) (node (lf 118211661586583) (lf 1108013061212389390) (lf 118211661586583) (lf 118211661586583)) (node (lf 9445872513899808129212) (lf 1153035867104346182) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 4630683653) (lf 3408175) (lf 4630683653) (lf 4630683653)) (node (lf 18144022470681) (lf 10469670940) (lf 18144022470681) (lf 18144022470681)) (node (lf 16980091053) (lf 140754334285892) (lf 16980091053) (lf 16980091053)) (node (lf 1585320401323098192) (lf 1108013061749260310) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 13624270987) (lf 3285391) (lf 13624270987) (lf 13624270987)) (node (lf 128104447402121) (lf 100067101294636) (lf 128104447402121) (lf 128104447402121)) (node (lf 128106595147913) (lf 1153002877594271752) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638257831) (lf 140753863868448) (lf 15638257831) (lf 15638257831))) (node (node (lf 46732801122323) (lf 918826688060915747) (lf 46732801122323) (lf 46732801122323)) (node (lf 3557187603) (lf 123159664394326) (lf 3557187603) (lf 3557187603)) (node (lf 663625) (lf 1062926485121400844) (lf 663625) (lf 663625)) (node (lf 139104664461493) (lf 1044949475107930168) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 48930482233367) (lf 8264852997332330070040) (lf 48930482233367) (lf 48930482233367)) (node (lf 105015642742935) (lf 127553751924758) (lf 105015642742935) (lf 105015642742935)) (node (lf 53332287348809) (lf 140747420729364) (lf 53332287348809) (lf 53332287348809)) (node (lf 3219847) (lf 1062977069367787600) (lf 3219847) (lf 3219847)))) (node (node (node (lf 2617319431) (lf 3522875) (lf 2617319431) (lf 2617319431)) (node (lf 88255274378863047984037892) (lf 7527091324072197799966) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 680003) (lf 1130538760359821392) (lf 680003) (lf 680003)) (node (lf 1153045214564909264) (lf 130853024088096) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 10537246853) (lf 3375485) (lf 10537246853) (lf 10537246853)) (node (lf 11611234443) (lf 100067235512366) (lf 11611234443) (lf 11611234443)) (node (lf 8560262142083443753096) (lf 1071946880394756104) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15906726059) (lf 7674737337554715590692) (lf 15906726059) (lf 15906726059))) (node (node (lf 99516339626117) (lf 12214362166) (lf 99516339626117) (lf 99516339626117)) (node (lf 93089501971846011145191444) (lf 138004279656456) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 16309182611) (lf 1071975467965939724) (lf 16309182611) (lf 16309182611)) (node (lf 135805928259798) (lf 1153051259327840312) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 84628054252200188107194376) (lf 7379517368183718068248) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 31339638497305) (lf 16846274592) (lf 31339638497305) (lf 31339638497305)) (node (lf 119311441666201) (lf 1044943975133790228) (lf 119311441666201) (lf 119311441666201)) (node (lf 3195149) (lf 9003074076237361938520) (lf 3195149) (lf 3195149)))) (node (node (node (lf 13355901063) (lf 3391821) (lf 13355901063) (lf 13355901063)) (node (lf 56628003282983) (lf 7527046293573482151976) (lf 56628003282983) (lf 56628003282983)) (node (lf 8412634141899923931268) (lf 138005219967094) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892547) (lf 1098986069003108384) (lf 1892547) (lf 1892547))) (node (node (lf 9961448981879698046982) (lf 878296495538143256) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 12684992677) (lf 9298122879135705120814) (lf 12684992677) (lf 12684992677)) (node (lf 51132727140365) (lf 9002893888271801679880) (lf 51132727140365) (lf 51132727140365)) (node (lf 130307497500845) (lf 1071975469576552484) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 84023517438318590189256710) (lf 15033983072) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 103915996881045) (lf 936833944040112140) (lf 103915996881045) (lf 103915996881045)) (node (lf 65426915254343) (lf 1044925283033186318) (lf 65426915254343) (lf 65426915254343)) (node (lf 2072827) (lf 8707836088069808390212) (lf 2072827) (lf 2072827))) (node (node (lf 1269787) (lf 8265105198911463276568) (lf 1269787) (lf 1269787)) (node (lf 499739) (lf 1107975676205760539) (lf 499739) (lf 499739)) (node (lf 1827027) (lf 936831191234117654) (lf 1827027) (lf 1827027)) (node (lf 3391773) (lf 1108016366055506028) (lf 3391773) (lf 3391773)))))) (node (node (node (node (node (lf 155653) (lf 3359007) (lf 1108019664724607092) (lf 155653)) (node (lf 1302683) (lf 6346436651858344083484) (lf 1302683) (lf 1302683)) (node (lf 11584834534455200006170) (lf 1130511269750145062) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 2056403) (lf 140747554947094) (lf 2056403) (lf 2056403))) (node (node (lf 9740061028098481635332) (lf 3408207) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 100617059377319) (lf 98967321215016) (lf 100617059377319) (lf 100617059377319)) (node (lf 98531217821732469624815622) (lf 1099008061853302892) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1990851) (lf 130855171833888) (lf 1990851) (lf 1990851))) (node (node (lf 11745353871) (lf 900827138058944536) (lf 11745353871) (lf 11745353871)) (node (lf 15906218125) (lf 117659824472116) (lf 15906218125) (lf 15906218125)) (node (lf 100344827939109294114947084) (lf 9002902895471056437256) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1135037413930401964) (lf 140753058955300) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 118207768879251) (lf 109964249694280) (lf 118207768879251) (lf 118207768879251)) (node (lf 9002857885867424759972) (lf 1130533258238197772) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12618104419557713788998) (lf 7305793436785970806798) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 1711436585663037500) (lf 1099005865581510724) (lf 1711436585663037500) (lf 1711436585663037500)))) (node (node (node (lf 1597587) (lf 3260711) (lf 1597587) (lf 1597587)) (node (lf 1302559) (lf 7527055294175667142684) (lf 1302559) (lf 1302559)) (node (lf 1548349) (lf 138004682702904) (lf 1548349) (lf 1548349)) (node (lf 15101305037) (lf 9002893895968383074326) (lf 15101305037) (lf 15101305037))) (node (node (lf 13490135177) (lf 3490139) (lf 13490135177) (lf 13490135177)) (node (lf 31338833174537) (lf 900812290088566824) (lf 31338833174537) (lf 31338833174537)) (node (lf 48933166948361) (lf 1071933686255026184) (lf 48933166948361) (lf 48933166948361)) (node (lf 15906676901) (lf 15973810208) (lf 15906676901) (lf 15906676901))) (node (node (lf 3422740499) (lf 774706001822973982) (lf 3422740499) (lf 3422740499)) (node (lf 16040452263) (lf 13422461000) (lf 16040452263) (lf 16040452263)) (node (lf 5436432399) (lf 9003074032256896827400) (lf 5436432399) (lf 5436432399)) (node (lf 16577896691) (lf 140753058971686) (lf 16577896691) (lf 16577896691))) (node (node (lf 7896026205551489900690) (lf 6641530511643681980440) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 101717107957927) (lf 1130517865612050452) (lf 101717107957927) (lf 101717107957927)) (node (lf 9076798002144061571270) (lf 6789077440436839301140) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3129406) (lf 130857454583878) (lf 3129406) (lf 3129406)))) (node (node (node (lf 13221568645) (lf 3424565) (lf 13221568645) (lf 13221568645)) (node (lf 10625756950164884652056) (lf 7896125283639350624284) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 516151) (lf 138004682817606) (lf 516151) (lf 516151)) (node (lf 123710025179345) (lf 747687700647411744) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 42334217805837) (lf 3506545) (lf 42334217805837) (lf 42334217805837)) (node (lf 128104447385737) (lf 123156845821996) (lf 128104447385737) (lf 128104447385737)) (node (lf 119310502109321) (lf 1071939183813246984) (lf 119310502109321) (lf 119310502109321)) (node (lf 16577781927) (lf 1153012775078117412) (lf 16577781927) (lf 16577781927))) (node (node (lf 46732801187861) (lf 11543273516) (lf 46732801187861) (lf 46732801187861)) (node (lf 16308920467) (lf 1135019264605585484) (lf 16308920467) (lf 16308920467)) (node (lf 6510223433) (lf 7674584201973245181964) (lf 6510223433) (lf 6510223433)) (node (lf 138554908639412) (lf 1044953873154506808) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 31338296188949) (lf 94568200896536) (lf 31338296188949) (lf 31338296188949)) (node (lf 9076653869361651925158) (lf 91269867290656) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332287332425) (lf 7969822183543728963604) (lf 53332287332425) (lf 53332287332425)) (node (lf 3449251) (lf 9003074071839315427408) (lf 3449251) (lf 3449251)))) (node (node (node (lf 2617434119) (lf 3227973) (lf 2617434119) (lf 2617434119)) (node (lf 125906229469349) (lf 117658348077086) (lf 125906229469349) (lf 125906229469349)) (node (lf 1613893) (lf 138004682965080) (lf 1613893) (lf 1613893)) (node (lf 942183) (lf 936849882931986464) (lf 942183) (lf 942183))) (node (node (lf 13758734477) (lf 3506557) (lf 13758734477) (lf 13758734477)) (node (lf 8633859947400709554314) (lf 112161863598126) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 15772262603) (lf 7305739390291907379208) (lf 15772262603) (lf 15772262603)) (node (lf 8389501035) (lf 9002902910864219226148) (lf 8389501035) (lf 8389501035))) (node (node (lf 810733704834072708) (lf 13691543628) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 101716973740197) (lf 1098963530357309448) (lf 101716973740197) (lf 101716973740197)) (node (lf 64327403610181) (lf 140753461411852) (lf 64327403610181) (lf 64327403610181)) (node (lf 1112522164304265398) (lf 1044943978355015748) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 119307280507017) (lf 117657945423896) (lf 119307280507017) (lf 119307280507017)) (node (lf 101717107974297) (lf 17181138976) (lf 101717107974297) (lf 101717107974297)) (node (lf 1008925627905540248) (lf 1071975468502810644) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3490067) (lf 1153055659521900632) (lf 3490067) (lf 3490067))))) (node (node (node (node (lf 1138821) (lf 3522847) (lf 1138821) (lf 1138821)) (node (lf 18143888187405) (lf 756690504942682140) (lf 18143888187405) (lf 18143888187405)) (node (lf 1548443) (lf 1062940781927301158) (lf 1548443) (lf 1548443)) (node (lf 9224371956932425629850) (lf 7969732112650693017622) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 9740205152083657170950) (lf 3375445) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 127004935774343) (lf 9297969753449839362088) (lf 127004935774343) (lf 127004935774343)) (node (lf 1035937878814244998) (lf 1130538762238869612) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7852630117) (lf 127557308121120) (lf 7852630117) (lf 7852630117))) (node (node (lf 1171597) (lf 963853888912908312) (lf 1171597) (lf 1171597)) (node (lf 25841409253391) (lf 900818887158333492) (lf 25841409253391) (lf 25841409253391)) (node (lf 130306155323589) (lf 1071971069650927624) (lf 130306155323589) (lf 130306155323589)) (node (lf 131407344877742) (lf 140753461608484) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 100615582834823) (lf 112163272949836) (lf 100615582834823) (lf 100615582834823)) (node (lf 9002857885867424645268) (lf 698139315632504846) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 12618104419007622332438) (lf 7969885230639977381902) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 141304224719085) (lf 9076861041537218084932) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 1409359877) (lf 3457321) (lf 1409359877) (lf 1409359877)) (node (lf 10551816850382935736334) (lf 98966515908636) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 4094009373) (lf 138004280148036) (lf 4094009373) (lf 4094009373)) (node (lf 14832738461) (lf 8707800033984021921814) (lf 14832738461) (lf 14832738461))) (node (node (lf 1138699) (lf 3408225) (lf 1138699) (lf 1138699)) (node (lf 11342766245) (lf 7896125290236420390952) (lf 11342766245) (lf 11342766245)) (node (lf 128106595147973) (lf 6789068426640514777096) (lf 128106595147973) (lf 128106595147973)) (node (lf 1892455) (lf 130857722282016) (lf 1892455) (lf 1892455))) (node (node (lf 12013707411) (lf 13087522846) (lf 12013707411) (lf 12013707411)) (node (lf 8781505959233624260750) (lf 13690896460) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 183623811153934) (lf 140753461379080) (lf 183623811153934) (lf 183623811153934)) (node (lf 2007157) (lf 7674728341350577111096) (lf 2007157) (lf 2007157))) (node (node (lf 1253401) (lf 6641539518842936737816) (lf 1253401) (lf 1253401)) (node (lf 105015777091735) (lf 1130533258775068692) (lf 105015777091735) (lf 105015777091735)) (node (lf 9076798002144061472918) (lf 1153003977911222292) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 17249042656) (lf 1153051260267364422) (lf 17249042656) (lf 17249042656)))) (node (node (node (lf 11074183301) (lf 3408183) (lf 11074183301) (lf 11074183301)) (node (lf 319523) (lf 92369580261406) (lf 319523) (lf 319523)) (node (lf 12819292335) (lf 127557308735568) (lf 12819292335) (lf 12819292335)) (node (lf 141302345474265) (lf 127554354970656) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 9887797121271134789642) (lf 3408249) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 128105521160329) (lf 918828887621337132) (lf 128105521160329) (lf 128105521160329)) (node (lf 128107132035209) (lf 972852292208558088) (lf 128107132035209) (lf 128107132035209)) (node (lf 128108541542568) (lf 1071957877390245924) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 83418980840616371656237060) (lf 11677491246) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 64324987412517) (lf 1008923970718318676) (lf 64324987412517) (lf 64324987412517)) (node (lf 15101206729) (lf 7969876222341210996748) (lf 15101206729) (lf 15101206729)) (node (lf 974935) (lf 1153040264211398712) (lf 974935) (lf 974935))) (node (node (lf 48932092846101) (lf 783709903683698712) (lf 48932092846101) (lf 48932092846101)) (node (lf 9076653868811560468630) (lf 138001863180320) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 48933972287513) (lf 1153022669609173012) (lf 48933972287513) (lf 48933972287513)) (node (lf 3383707) (lf 140753461968976) (lf 3383707) (lf 3383707)))) (node (node (node (lf 10134560903) (lf 3162439) (lf 10134560903) (lf 10134560903)) (node (lf 8412526040113757855906) (lf 7896125284738862252062) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 97926090784102505085681668) (lf 129757942603884) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1892581) (lf 130854232195104) (lf 1892581) (lf 1892581))) (node (node (lf 7527046286980775231620) (lf 3408255) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11068532865973856059428) (lf 138550143057966) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 1679437) (lf 1071957875511197704) (lf 1679437) (lf 1679437)) (node (lf 7315497005) (lf 1044949473765752868) (lf 7315497005) (lf 7315497005))) (node (node (lf 17044108140551) (lf 1597524) (lf 17044108140551) (lf 17044108140551)) (node (lf 134702322573477) (lf 1130538755527983112) (lf 134702322573477) (lf 134702322573477)) (node (lf 102762974726248130400632900) (lf 130851413426190) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7852466233) (lf 7969930296323065118788) (lf 7852466233) (lf 7852466233))) (node (node (lf 119309428007061) (lf 7896107267041817853976) (lf 119309428007061) (lf 119309428007061)) (node (lf 101717040857240) (lf 891802896575283236) (lf 101717040857240) (lf 101717040857240)) (node (lf 680011) (lf 9076861015148939018260) (lf 680011) (lf 680011)) (node (lf 3162391) (lf 1108015266275442796) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 1138823) (lf 3277089) (lf 1138823) (lf 1138823)) (node (lf 85837127663781805736280076) (lf 6715389547731715719196) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1564827) (lf 1107976778201088038) (lf 1564827) (lf 1564827)) (node (lf 8389402717) (lf 9002758787979561713686) (lf 8389402717) (lf 8389402717))) (node (node (lf 92919001325703) (lf 3539285) (lf 92919001325703) (lf 92919001325703)) (node (lf 6715398561535624495238) (lf 7896026211044618059816) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 44535120453701) (lf 138005220016246) (lf 44535120453701) (lf 44535120453701)) (node (lf 7852564517) (lf 1107999865461932064) (lf 7852564517) (lf 7852564517))) (node (node (lf 1155209) (lf 10469269532) (lf 1155209) (lf 1155209)) (node (lf 1360112928808026126) (lf 112162400469046) (lf 1360112928808026126) (lf 1360112928808026126)) (node (lf 130305886822541) (lf 8707836055084459556872) (lf 130305886822541) (lf 130305886822541)) (node (lf 24696946768) (lf 1153022670817132582) (lf 24696946768) (lf 24696946768))) (node (node (lf 118208171532435) (lf 117653516222531) (lf 118208171532435) (lf 118208171532435)) (node (lf 31339772698647) (lf 1062934733740933134) (lf 31339772698647) (lf 31339772698647)) (node (lf 119311441649815) (lf 1044953870335934478) (lf 119311441649815) (lf 119311441649815)) (node (lf 9445872513900345131228) (lf 1153055658179723332) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 2483134469) (lf 3506477) (lf 2483134469) (lf 2483134469)) (node (lf 999903581552459926) (lf 7896026204447548293148) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12685058205) (lf 1107993268392067099) (lf 12685058205) (lf 12685058205)) (node (lf 14967038111) (lf 1071975468637028374) (lf 14967038111) (lf 14967038111))) (node (node (lf 11476770955) (lf 3514795) (lf 11476770955) (lf 11476770955)) (node (lf 15637749927) (lf 9298167911833444024360) (lf 15637749927) (lf 15637749927)) (node (lf 114912455614601) (lf 7969660047360073564168) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040927463) (lf 135255903092768) (lf 16040927463) (lf 16040927463))) (node (node (lf 7748434236364146507923) (lf 1008895937332641822) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11678351528) (lf 14362001492) (lf 11678351528) (lf 11678351528)) (node (lf 6510223437) (lf 882782497342226444) (lf 6510223437) (lf 6510223437)) (node (lf 68727329169461) (lf 9002893914660080746552) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 48929945346069) (lf 7526983234382605828120) (lf 48929945346069) (lf 48929945346069)) (node (lf 135802102669463) (lf 140747891441684) (lf 135802102669463) (lf 135802102669463)) (node (lf 48934106603593) (lf 127553281196052) (lf 48934106603593) (lf 48934106603593)) (node (lf 3162371) (lf 8707836094666878156880) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1105927) (lf 3391803) (lf 1105927) (lf 1105927)) (node (lf 1466531) (lf 95668115193886) (lf 1466531) (lf 1466531)) (node (lf 565315) (lf 130855843004443) (lf 565315) (lf 565315)) (node (lf 1013431976714764496) (lf 828753594659684384) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 13758472331) (lf 3539321) (lf 13758472331) (lf 13758472331)) (node (lf 3154468875) (lf 1135001672419541036) (lf 3154468875) (lf 3154468875)) (node (lf 8560226109437932765320) (lf 140746615422984) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 128108407095464) (lf 7969876235535350530084) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 86321931657349) (lf 107214463991860) (lf 86321931657349) (lf 86321931657349)) (node (lf 64325255864357) (lf 972862740790706184) (lf 64325255864357) (lf 64325255864357)) (node (lf 5704933395) (lf 1044949472155140108) (lf 5704933395) (lf 5704933395)) (node (lf 7986667575) (lf 1108013064030961720) (lf 7986667575) (lf 7986667575))) (node (node (lf 48932092846089) (lf 7379508360984463310872) (lf 48932092846089) (lf 48932092846089)) (node (lf 3825655861) (lf 16846225440) (lf 3825655861) (lf 3825655861)) (node (lf 5973286937) (lf 1044942875622146068) (lf 5973286937) (lf 5973286937)) (node (lf 3293449) (lf 1099005866923688024) (lf 3293449) (lf 3293449)))) (node (node (node (lf 11208351879) (lf 3342663) (lf 11208351879) (lf 11208351879)) (node (lf 1368103) (lf 1134993975838146590) (lf 1368103) (lf 1368103)) (node (lf 112713432342661) (lf 134155989114996) (lf 112713432342661) (lf 112713432342661)) (node (lf 1876131) (lf 127556502716448) (lf 1876131) (lf 1876131))) (node (node (lf 3154239499) (lf 3539327) (lf 3154239499) (lf 3154239499)) (node (lf 11611234469) (lf 7896125293534955274286) (lf 11611234469) (lf 11611234469)) (node (lf 51132727140421) (lf 1044942874816839688) (lf 51132727140421) (lf 51132727140421)) (node (lf 130307900154029) (lf 9076734923155465437220) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 47832446984211) (lf 15033172003) (lf 47832446984211) (lf 47832446984211)) (node (lf 101716973625493) (lf 85221546655756) (lf 101716973625493) (lf 101716973625493)) (node (lf 102762974726248130400518164) (lf 7305649321597894688782) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1693418338862694456) (lf 9002947964452679057476) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 972878684850667668) (lf 8265060162915189489688) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 516157) (lf 127554355945508) (lf 516157) (lf 516157)) (node (lf 1810635) (lf 1153055654958497812) (lf 1810635) (lf 1810635)) (node (lf 3408153) (lf 1108019664321953908) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 1204363) (lf 3309861) (lf 1204363) (lf 1204363)) (node (lf 990878240020267148) (lf 7895981168451274506268) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 2056371) (lf 127555698122808) (lf 2056371) (lf 2056371)) (node (lf 6241820701) (lf 1153022669743390742) (lf 6241820701) (lf 6241820701))) (node (node (lf 11342520453) (lf 3490135) (lf 11342520453) (lf 11342520453)) (node (lf 8486322024707295297670) (lf 117659019165736) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535120453641) (lf 140753864188020) (lf 44535120453641) (lf 44535120453641)) (node (lf 15638241477) (lf 130856379940896) (lf 15638241477) (lf 15638241477))) (node (node (lf 114358739894408) (lf 918841536836894748) (lf 114358739894408) (lf 114358739894408)) (node (lf 11745452175) (lf 138550679928886) (lf 11745452175) (lf 11745452175)) (node (lf 8707854109071898132620) (lf 130857454075912) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 3014736) (lf 1044953871946547238) (lf 3014736) (lf 3014736))) (node (node (lf 118209782210711) (lf 1008923977362178134) (lf 118209782210711) (lf 118209782210711)) (node (lf 65424633159703) (lf 85222083526676) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804116164759) (lf 140753058775054) (lf 135804116164759) (lf 135804116164759)) (node (lf 9335178535360133824700) (lf 1044953874094030918) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 4630814725) (lf 3457327) (lf 4630814725) (lf 4630814725)) (node (lf 53328528793629) (lf 117658213859356) (lf 53328528793629) (lf 53328528793629)) (node (lf 16980091037) (lf 127556637646918) (lf 16980091037) (lf 16980091037)) (node (lf 12986944727638820388896) (lf 140753058840598) (lf 12986944727638820388896) (lf 12986944727638820388896))) (node (node (lf 7453250302387237781643) (lf 3375473) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12416524453) (lf 109962706092076) (lf 12416524453) (lf 12416524453)) (node (lf 119311039013061) (lf 675614713043927048) (lf 119311039013061) (lf 119311039013061)) (node (lf 16577847527) (lf 140753998102560) (lf 16577847527) (lf 16577847527))) (node (node (lf 29139004497941) (lf 918841537642201128) (lf 29139004497941) (lf 29139004497941)) (node (lf 12282405043) (lf 138552827412566) (lf 12282405043) (lf 12282405043)) (node (lf 794705) (lf 130851279208460) (lf 794705) (lf 794705)) (node (lf 138554908754148) (lf 1071971072872153144) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 31337759301641) (lf 6641584554839210524696) (lf 31337759301641) (lf 31337759301641)) (node (lf 135802505322663) (lf 1062934734277804054) (lf 135802505322663) (lf 135802505322663)) (node (lf 6510288983) (lf 7305649324896429572116) (lf 6510288983) (lf 6510288983)) (node (lf 3260675) (lf 130857454665808) (lf 3260675) (lf 3260675)))) (node (node (node (lf 4764803079) (lf 3350935) (lf 4764803079) (lf 4764803079)) (node (lf 88255274414891845003001860) (lf 9297978755151535980574) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1614019) (lf 140754334384208) (lf 1614019) (lf 1614019)) (node (lf 1153045214430691536) (lf 1107976775717404704) (lf 1153045214430691536) (lf 1153045214430691536))) (node (node (lf 11610988677) (lf 3391869) (lf 11610988677) (lf 11610988677)) (node (lf 15772000427) (lf 7379517380278345973806) (lf 15772000427) (lf 15772000427)) (node (lf 1663051) (lf 1153011673687425032) (lf 1663051) (lf 1663051)) (node (lf 16040943819) (lf 7969885242734605287460) (lf 16040943819) (lf 16040943819))) (node (node (lf 6641530511650192507012) (lf 963877534855512118) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 93091568025198314593337380) (lf 1062934733338279944) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1089988771729391762) (lf 1153040261258608652) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 135805928259766) (lf 1108016362565845048) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 84122774184073) (lf 8264961083723387158552) (lf 84122774184073) (lf 84122774184073)) (node (lf 3825639465) (lf 134150821412896) (lf 3825639465) (lf 3825639465)) (node (lf 123709622395033) (lf 1071965572898013204) (lf 123709622395033) (lf 123709622395033)) (node (lf 3244301) (lf 9076861052532334362712) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13356032135) (lf 3440973) (lf 13356032135) (lf 13356032135)) (node (lf 88858040197222780681601030) (lf 8264916056523206393896) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1026930679425286276) (lf 17181769883) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1892515) (lf 1107993268392067104) (lf 1892515) (lf 1892515))) (node (node (lf 10671480971) (lf 10939990040) (lf 10671480971) (lf 10671480971)) (node (lf 11611185293) (lf 100067638165556) (lf 11611185293) (lf 11611185293)) (node (lf 59928820162573) (lf 1153029265873731592) (lf 59928820162573) (lf 59928820162573)) (node (lf 139104127393965) (lf 1062977066414997540) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 84023517546404981246148614) (lf 16912769148) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 134702859460773) (lf 1130517865075179532) (lf 134702859460773) (lf 134702859460773)) (node (lf 48934106488855) (lf 1071946880797409294) (lf 48934106488855) (lf 48934106488855)) (node (lf 2056435) (lf 1071975471724036164) (lf 2056435) (lf 2056435))) (node (node (lf 237595) (lf 6198817663272125448220) (lf 237595) (lf 237595)) (node (lf 516147) (lf 1107975678689460260) (lf 516147) (lf 516147)) (node (lf 1827019) (lf 972859988789952534) (lf 1827019) (lf 1827019)) (node (lf 3440925) (lf 140753462198380) (lf 3440925) (lf 3440925)))))) (node (node (node (node (node (lf 155659) (lf 3440927) (lf 140753864867956) (lf 155659)) (node (lf 1269907) (lf 6641584557038233780252) (lf 1269907) (lf 1269907)) (node (lf 1564861) (lf 972868789379727398) (lf 1564861) (lf 1564861)) (node (lf 1728667) (lf 7231862349700968775702) (lf 1728667) (lf 1728667))) (node (node (lf 9740205143286557491204) (lf 3457359) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 96218610196615) (lf 7379508369780556333096) (lf 96218610196615) (lf 96218610196615)) (node (lf 118210990497927) (lf 1130537662727225452) (lf 118210990497927) (lf 118210990497927)) (node (lf 1990819) (lf 1107994367903711264) (lf 1990819) (lf 1990819))) (node (node (lf 96217938911371) (lf 918817891968114712) (lf 96217938911371) (lf 96217938911371)) (node (lf 130303739076749) (lf 123157382692916) (lf 130303739076749) (lf 130303739076749)) (node (lf 100344827939107644646129676) (lf 1153030365385375752) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1135037413527748780) (lf 9076861023945032040484) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 87421443301511) (lf 963880284506996808) (lf 87421443301511) (lf 87421443301511)) (node (lf 9002857885867424759956) (lf 138004682342412) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12617969311018801217558) (lf 7969876223440722624526) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 1711436585662906428) (lf 1108013064836268100) (lf 1711436585662906428) (lf 1711436585662906428)))) (node (node (node (lf 7158066364012550996100) (lf 3309863) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 18144022421519) (lf 7895990175650529263644) (lf 18144022421519) (lf 18144022421519)) (node (lf 4094074925) (lf 1130537659237564472) (lf 4094074925) (lf 4094074925)) (node (lf 16980386013) (lf 1044943975268007958) (lf 16980386013) (lf 16980386013))) (node (node (lf 13490266249) (lf 3539291) (lf 13490266249) (lf 13490266249)) (node (lf 31338833158153) (lf 7896107275837910876200) (lf 31338833158153) (lf 31338833158153)) (node (lf 48933703852041) (lf 1044913188002447368) (lf 48933703852041) (lf 48933703852041)) (node (lf 16443547845) (lf 134155988795424) (lf 16443547845) (lf 16443547845))) (node (node (lf 5570224147) (lf 810734798842003486) (lf 5570224147) (lf 5570224147)) (node (lf 12819226767) (lf 117661166649416) (lf 12819226767) (lf 12819226767)) (node (lf 5436399631) (lf 9076861008551869251592) (lf 5436399631) (lf 5436399631)) (node (lf 16443662547) (lf 9076861025044543668262) (lf 16443662547) (lf 16443662547))) (node (node (lf 7896026202252887867526) (lf 85772107743256) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 101717107957911) (lf 127553751908372) (lf 101717107957911) (lf 101717107957911)) (node (lf 8191327264458147414166) (lf 7969669061156398088212) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 25636552766) (lf 1108013064970485830) (lf 25636552766) (lf 25636552766)))) (node (node (node (lf 10000375941) (lf 3473717) (lf 10000375941) (lf 10000375941)) (node (lf 1297089471455674392) (lf 8265060165114212745244) (lf 1297089471455674392) (lf 1297089471455674392)) (node (lf 4228243487) (lf 140750777180230) (lf 4228243487) (lf 4228243487)) (node (lf 141302345490649) (lf 828752495148040224) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 9887652997285959254020) (lf 3277173) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 12416524425) (lf 138550008840236) (lf 12416524425) (lf 12416524425)) (node (lf 128106595131529) (lf 9002686722688942260232) (lf 128106595131529) (lf 128106595131529)) (node (lf 15503777959) (lf 7305739405685070168100) (lf 15503777959) (lf 15503777959))) (node (node (lf 83418980732527781374738436) (lf 13087637548) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1482805) (lf 8265105227498765598796) (lf 1482805) (lf 1482805)) (node (lf 123709085556937) (lf 1044925282898968588) (lf 123709085556937) (lf 123709085556937)) (node (lf 2023543) (lf 8707836081472738623544) (lf 2023543) (lf 2023543))) (node (node (lf 48930482233365) (lf 774702704428941336) (lf 48930482233365) (lf 48930482233365)) (node (lf 9076653869361651925142) (lf 101158828113947) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510288981) (lf 1044936278552281108) (lf 6510288981) (lf 6510288981)) (node (lf 3482023) (lf 9076861048134287851600) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4764917767) (lf 3260741) (lf 4764917767) (lf 4764917767)) (node (lf 99517413499013) (lf 123155906297886) (lf 99517413499013) (lf 99517413499013)) (node (lf 46734412161093) (lf 140751984590875) (lf 46734412161093) (lf 46734412161093)) (node (lf 843843) (lf 972878680487821344) (lf 843843) (lf 843843))) (node (node (lf 95118293049477) (lf 3539325) (lf 95118293049477) (lf 95118293049477)) (node (lf 1417261) (lf 11677630510) (lf 1417261) (lf 1417261)) (node (lf 13758980235) (lf 7674674271766769500168) (lf 13758980235) (lf 13758980235)) (node (lf 7315693613) (lf 9076689887159191650340) (lf 7315693613) (lf 7315693613))) (node (node (lf 810733705035423876) (lf 13690830915) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 101716973740181) (lf 1130537656016338952) (lf 101716973740181) (lf 101716973740181)) (node (lf 48933972254741) (lf 6051207674188580175886) (lf 48933972254741) (lf 48933972254741)) (node (lf 7986913369) (lf 8707755023276515573828) (lf 7986913369) (lf 7986913369))) (node (node (lf 119309428007063) (lf 123155503644696) (lf 119309428007063) (lf 119309428007063)) (node (lf 101717107875993) (lf 17181925408) (lf 101717107875993) (lf 101717107875993)) (node (lf 123159866572952) (lf 1153040261795479572) (lf 123159866572952) (lf 123159866572952)) (node (lf 3522835) (lf 1153056759033544792) (lf 3522835) (lf 3522835))))) (node (node (node (node (lf 1204357) (lf 3178785) (lf 1204357) (lf 1204357)) (node (lf 33537050976269) (lf 8264898035527627112476) (lf 33537050976269) (lf 33537050976269)) (node (lf 2056381) (lf 138004682555430) (lf 2056381) (lf 2056381)) (node (lf 1810525) (lf 1044925283570057238) (lf 1810525) (lf 1810525))) (node (node (lf 9740205152083657170948) (lf 3391829) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 100617059360903) (lf 100066832859176) (lf 100617059360903) (lf 100617059360903)) (node (lf 8486466154191170060422) (lf 140754334613612) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7315693637) (lf 1062963868517138464) (lf 7315693637) (lf 7315693637))) (node (node (lf 14026924173) (lf 1008913529116033048) (lf 14026924173) (lf 14026924173)) (node (lf 34637770711055) (lf 7896107282434980642868) (lf 34637770711055) (lf 34637770711055)) (node (lf 114912724033677) (lf 9002947931467330224136) (lf 114912724033677) (lf 114912724033677)) (node (lf 16040935598) (lf 1153055656032239652) (lf 16040935598) (lf 16040935598))) (node (node (lf 118207768879239) (lf 963882476215304259) (lf 118207768879239) (lf 118207768879239)) (node (lf 1499191) (lf 936833944174329870) (lf 1499191) (lf 1499191)) (node (lf 119311441748119) (lf 1044943974731137038) (lf 119311441748119) (lf 119311441748119)) (node (lf 141304224653501) (lf 1153051260133146692) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 2483101701) (lf 3375405) (lf 2483101701) (lf 2483101701)) (node (lf 105014031999119) (lf 7379508363183486566428) (lf 105014031999119) (lf 105014031999119)) (node (lf 8389107757) (lf 1062957274601717828) (lf 8389107757) (lf 8389107757)) (node (lf 16980353181) (lf 1071971070590451734) (lf 16980353181) (lf 16980353181))) (node (node (lf 1006739467) (lf 3440993) (lf 1006739467) (lf 1006739467)) (node (lf 128104447402149) (lf 9298077839840896450600) (lf 128104447402149) (lf 128104447402149)) (node (lf 110514274869385) (lf 7231790284410349322248) (lf 110514274869385) (lf 110514274869385)) (node (lf 7986798663) (lf 1108015258624950304) (lf 7986798663) (lf 7986798663))) (node (node (lf 14161191059) (lf 918821190502998046) (lf 14161191059) (lf 14161191059)) (node (lf 1433773) (lf 117661435084876) (lf 1433773) (lf 1433773)) (node (lf 183623408467982) (lf 6051171644292049518604) (lf 183623408467982) (lf 183623408467982)) (node (lf 8389566549) (lf 7969876246530466807864) (lf 8389566549) (lf 8389566549))) (node (node (lf 18143619768341) (lf 6715326495137909162008) (lf 18143619768341) (lf 18143619768341)) (node (lf 135802505339063) (lf 130852286791700) (lf 135802505339063) (lf 135802505339063)) (node (lf 9076798001593970114710) (lf 828743699054985236) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17249042656) (lf 1108016363505369158) (lf 17249042656) (lf 17249042656)))) (node (node (node (lf 13221666949) (lf 3424567) (lf 13221666949) (lf 13221666949)) (node (lf 1351843) (lf 7379454321087469649950) (lf 1351843) (lf 1351843)) (node (lf 12819292319) (lf 138004280246352) (lf 12819292319) (lf 12819292319)) (node (lf 141302345474257) (lf 130852889853984) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 9887797121271134789636) (lf 3424633) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 8560118005452542083208) (lf 7896125292435443646508) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 128107668906121) (lf 127552475889672) (lf 128107668906121) (lf 128107668906121)) (node (lf 1049465172316979368) (lf 1153022670682914852) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 86321931657363) (lf 12080930868) (lf 86321931657363) (lf 86321931657363)) (node (lf 33538930286629) (lf 738675560167014408) (lf 33538930286629) (lf 33538930286629)) (node (lf 123159329734856) (lf 1044942875085275148) (lf 123159329734856) (lf 123159329734856)) (node (lf 974903) (lf 1062977067757174840) (lf 974903) (lf 974903))) (node (node (lf 31338296188937) (lf 7895990173451506008088) (lf 31338296188937) (lf 31338296188937)) (node (lf 1515577) (lf 114359611818016) (lf 1515577) (lf 1515577)) (node (lf 5973385241) (lf 7305793440084505690132) (lf 5973385241) (lf 5973385241)) (node (lf 3178761) (lf 1153055658985029712) (lf 3178761) (lf 3178761)))) (node (node (node (lf 11208302727) (lf 3211591) (lf 11208302727) (lf 11208302727)) (node (lf 8412490009117514285188) (lf 8265060166213724373022) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 97926681079912863791333380) (lf 138004548878444) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925349) (lf 1107986671322202144) (lf 1925349) (lf 1925349))) (node (node (lf 1171471) (lf 3441023) (lf 1171471) (lf 1171471)) (node (lf 11068532857727317475340) (lf 900815588623450158) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 44535388921925) (lf 9076626821371245559816) (lf 44535388921925) (lf 44535388921925)) (node (lf 68726792233005) (lf 8707800041680603316260) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 30238650343447) (lf 14362632278) (lf 30238650343447) (lf 30238650343447)) (node (lf 134702322573461) (lf 140747891343368) (lf 134702322573461) (lf 134702322573461)) (node (lf 102762089264516544363790356) (lf 1107963581577822222) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 206716105818200) (lf 1044949475913236548) (lf 206716105818200) (lf 206716105818200))) (node (node (lf 119309428007049) (lf 8265042148516679974936) (lf 119309428007049) (lf 119309428007049)) (node (lf 833265998702641304) (lf 936838892849070116) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 1558296054108602394) (lf 1153051256911921172) (lf 1558296054108602394) (lf 1558296054108602394)) (node (lf 3211543) (lf 140753327947884) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 1204359) (lf 3178789) (lf 1204359) (lf 1204359)) (node (lf 85837127663780156267462668) (lf 94568469331996) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 2056383) (lf 140748629696550) (lf 2056383) (lf 2056383)) (node (lf 6510321693) (lf 7674674279463350894614) (lf 6510321693) (lf 6510321693))) (node (node (lf 110511187370119) (lf 3359063) (lf 110511187370119) (lf 110511187370119)) (node (lf 8486322024707362447522) (lf 109962437656616) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 48933166964805) (lf 17181818907) (lf 48933166964805) (lf 48933166964805)) (node (lf 6778560549) (lf 140751447654432) (lf 6778560549) (lf 6778560549))) (node (node (lf 14026907785) (lf 10940022812) (lf 14026907785) (lf 14026907785)) (node (lf 1360121175480811534) (lf 12214501430) (lf 1360121175480811534) (lf 1360121175480811534)) (node (lf 8707854109071898132676) (lf 1071975467697504264) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 3014764) (lf 1071964474594328614) (lf 3014764) (lf 3014764))) (node (node (lf 118209782145171) (lf 117660831105108) (lf 118209782145171) (lf 118209782145171)) (node (lf 65424767508519) (lf 130852286742542) (lf 65424767508519) (lf 65424767508519)) (node (lf 135804250415255) (lf 1153040261392826382) (lf 135804250415255) (lf 135804250415255)) (node (lf 9445872513900345131196) (lf 1044949476047454278) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 4630618117) (lf 3522861) (lf 4630618117) (lf 4630618117)) (node (lf 999903581552459918) (lf 109961632350236) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 16980091061) (lf 1130538759554515012) (lf 16980091061) (lf 16980091061)) (node (lf 1843297) (lf 1062977065475473430) (lf 1843297) (lf 1843297))) (node (node (lf 13624254603) (lf 3162467) (lf 13624254603) (lf 13624254603)) (node (lf 101716168335497) (lf 95669054717996) (lf 101716168335497) (lf 101716168335497)) (node (lf 128107668906183) (lf 1044916486537379848) (lf 128107668906183) (lf 128107668906183)) (node (lf 16577798375) (lf 17181818912) (lf 16577798375) (lf 16577798375))) (node (node (lf 1220629) (lf 11275624488) (lf 1220629) (lf 1220629)) (node (lf 1466419) (lf 15033172052) (lf 1466419) (lf 1466419)) (node (lf 663629) (lf 936825693675978764) (lf 663629) (lf 663629)) (node (lf 112434676543674628493180980) (lf 7674737348549831868472) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 18143619768329) (lf 711652309645639704) (lf 18143619768329) (lf 18143619768329)) (node (lf 100617327796375) (lf 140754333892628) (lf 100617327796375) (lf 100617327796375)) (node (lf 5973401685) (lf 130851816079380) (lf 5973401685) (lf 5973401685)) (node (lf 3187075) (lf 1071975472529342544) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1006706695) (lf 3440955) (lf 1006706695) (lf 1006706695)) (node (lf 29140078370853) (lf 98966650126366) (lf 29140078370853) (lf 29140078370853)) (node (lf 581699) (lf 138004682899536) (lf 581699) (lf 581699)) (node (lf 1153045214564942040) (lf 936839987327189024) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 95118293049483) (lf 3187075) (lf 95118293049483) (lf 95118293049483)) (node (lf 7181033515) (lf 9298167914032467279916) (lf 7181033515) (lf 7181033515)) (node (lf 8560262138234951729288) (lf 7674584199774221926408) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16040960235) (lf 1044942876695887908) (lf 16040960235) (lf 16040960235))) (node (node (lf 99516339658901) (lf 963877534721294388) (lf 99516339658901) (lf 99516339658901)) (node (lf 64325255864341) (lf 1130522262853320712) (lf 64325255864341) (lf 64325255864341)) (node (lf 16309215443) (lf 1071971069919363084) (lf 16309215443) (lf 16309215443)) (node (lf 135805995245751) (lf 140753059119160) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 84628054252200188107210772) (lf 7896017195049270280216) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 3825655849) (lf 129752774836256) (lf 3825655849) (lf 3825655849)) (node (lf 123709622509769) (lf 1071964473386369044) (lf 123709622509769) (lf 123709622509769)) (node (lf 3326217) (lf 1108013066178445400) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13355835527) (lf 3375433) (lf 13355835527) (lf 13355835527)) (node (lf 30239724216359) (lf 94569274638376) (lf 30239724216359) (lf 30239724216359)) (node (lf 1026932878649893058) (lf 138005085749364) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1925351) (lf 1062957271447273504) (lf 1925351) (lf 1925351))) (node (node (lf 2080497671) (lf 878287699444989976) (lf 2080497671) (lf 2080497671)) (node (lf 11611234445) (lf 963865983540953134) (lf 11611234445) (lf 11611234445)) (node (lf 59928820162629) (lf 8707745983091911983112) (lf 59928820162629) (lf 59928820162629)) (node (lf 139104127590605) (lf 1153035864822644772) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 47832447049751) (lf 15033720928) (lf 47832447049751) (lf 47832447049751)) (node (lf 134702591025317) (lf 738675560435449868) (lf 134702591025317) (lf 134702591025317)) (node (lf 1761367) (lf 7674584203072756809742) (lf 1761367) (lf 1761367)) (node (lf 206716105588792) (lf 1153035866970128452) (lf 206716105588792) (lf 206716105588792))) (node (node (lf 972878684850667656) (lf 9298077831044803428376) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 499763) (lf 1062939682415673380) (lf 499763) (lf 499763)) (node (lf 2056413) (lf 828744798566613014) (lf 2056413) (lf 2056413)) (node (lf 3424537) (lf 140753864818804) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1335435) (lf 3326245) (lf 1335435) (lf 1335435)) (node (lf 990895282651873428) (lf 6715398554930970476572) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1400987) (lf 138004280049720) (lf 1400987) (lf 1400987)) (node (lf 8389369933) (lf 7969876227838769135638) (lf 8389369933) (lf 8389369933))) (node (node (lf 13490004101) (lf 3359067) (lf 13490004101) (lf 13490004101)) (node (lf 1384489) (lf 123156577386536) (lf 1384489) (lf 1384489)) (node (lf 48933166964745) (lf 140754334679156) (lf 48933166964745) (lf 48933166964745)) (node (lf 15638241445) (lf 1098997064119549984) (lf 15638241445) (lf 15638241445))) (node (node (lf 1204243) (lf 107212853379100) (lf 1204243) (lf 1204243)) (node (lf 16040452267) (lf 7896107283534492270646) (lf 16040452267) (lf 16040452267)) (node (lf 8707854107422429315212) (lf 1099005861554978824) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 24696946768) (lf 1062977066549215270) (lf 24696946768) (lf 24696946768))) (node (node (lf 118209782145159) (lf 1135024762163740739) (lf 118209782145159) (lf 118209782145159)) (node (lf 93696104730989123407855654) (lf 882790749048438804) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 135804653068487) (lf 9076861011850404134926) (lf 135804653068487) (lf 135804653068487)) (node (lf 3129462) (lf 8707836089169320017990) (lf 3129462) (lf 3129462)))) (node (node (node (lf 9463472261) (lf 3506479) (lf 9463472261) (lf 9463472261)) (node (lf 53328528793625) (lf 123155772080156) (lf 53328528793625) (lf 53328528793625)) (node (lf 1564735) (lf 138004280164422) (lf 1564735) (lf 1564735)) (node (lf 1585320401323098144) (lf 9076861016248450646038) (lf 1585320401323098144) (lf 1585320401323098144))) (node (node (lf 1155085) (lf 3408241) (lf 1155085) (lf 1155085)) (node (lf 11342749833) (lf 112161729380396) (lf 11342749833) (lf 11342749833)) (node (lf 128107132035269) (lf 6789077433839769534472) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040911047) (lf 7305658340891777351716) (lf 16040911047) (lf 16040911047))) (node (node (lf 46731190542357) (lf 107213658685480) (lf 46731190542357) (lf 46731190542357)) (node (lf 12148170899) (lf 138553498501216) (lf 12148170899) (lf 12148170899)) (node (lf 53331750395977) (lf 1107962482066194444) (lf 53331750395977) (lf 53331750395977)) (node (lf 1135041812513980596) (lf 9002947957855609290808) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 48929945346057) (lf 92369177608216) (lf 48929945346057) (lf 48929945346057)) (node (lf 135802505322647) (lf 130852286808086) (lf 135802505322647) (lf 135802505322647)) (node (lf 53332287348761) (lf 7674584206371291693076) (lf 53332287348761) (lf 53332287348761)) (node (lf 3293443) (lf 1099005866386817104) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1543626759) (lf 3547567) (lf 1543626759) (lf 1543626759)) (node (lf 88255274414894044026257412) (lf 109961766567966) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1630403) (lf 127557845606488) (lf 1630403) (lf 1630403)) (node (lf 843877) (lf 140748628738080) (lf 843877) (lf 843877))) (node (node (lf 13758472325) (lf 3416479) (lf 13758472325) (lf 13758472325)) (node (lf 11745452171) (lf 819750795330633774) (lf 11745452171) (lf 11745452171)) (node (lf 630859) (lf 1044926382142177288) (lf 630859) (lf 630859)) (node (lf 15772246187) (lf 1044943976207532068) (lf 15772246187) (lf 15772246187))) (node (node (lf 702645114753925252) (lf 13422362659) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 93091568025198314593337364) (lf 130851010732040) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 48933972369477) (lf 130857454108684) (lf 48933972369477) (lf 48933972369477)) (node (lf 135805928128694) (lf 140753461772344) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 101715094462613) (lf 109961363914776) (lf 101715094462613) (lf 101715094462613)) (node (lf 3825639449) (lf 135247849324571) (lf 3825639449) (lf 3825639449)) (node (lf 123159866687688) (lf 1044949472692011028) (lf 123159866687688) (lf 123159866687688)) (node (lf 3260685) (lf 1153051261475323992) (lf 3260685) (lf 3260685)))) (node (node (node (lf 7305658333200028598407) (lf 3457357) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 88859811084653856798556166) (lf 9297933724652820332584) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1026932878448541828) (lf 17181925608) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1990891) (lf 140750642249760) (lf 1990891) (lf 1990891))) (node (node (lf 11745222795) (lf 10201096216) (lf 11745222795) (lf 11745222795)) (node (lf 15906218149) (lf 109963242962996) (lf 15906218149) (lf 15906218149)) (node (lf 59928551661581) (lf 1044943974328483848) (lf 59928551661581) (lf 59928551661581)) (node (lf 1135037413930598604) (lf 130857454305316) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 84023517546408279848181766) (lf 16912449603) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 134702859460757) (lf 127553751842828) (lf 134702859460757) (lf 134702859460757)) (node (lf 65426915254295) (lf 9002749776382260445198) (lf 65426915254295) (lf 65426915254295)) (node (lf 2056427) (lf 1153040265016705092) (lf 2056427) (lf 2056427))) (node (node (lf 253979) (lf 86871887822876) (lf 253979) (lf 253979)) (node (lf 516139) (lf 140748495478820) (lf 516139) (lf 516139)) (node (lf 2056415) (lf 127553415413782) (lf 2056415) (lf 2056415)) (node (lf 3473693) (lf 9076897092324469669996) (lf 3473693) (lf 3473693)))))))
set_option maxRecDepth 524288 in
private def p32995 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x164633f87128b1f16442c7860ca3270ed477a5191811a463e0e88e4aa31b1c048c5c67f0e7916b622a86930aca11c22d5c5ab0bf616b2857c07d215d46263539112a30f11748175185836e392a8c1c6af0b0612128c0c08b22ff22a43ea517d83ca01b405543cb8d8601c424743c9879210441e5517b8d361b428bcc595091d45de00581a2a2eb0934152827f224a022a8b9c6870cf20c8c03a82988913117c244482582fa20948b8c8bb0fe10e3603b848c87130e342048388a2df18c432a509380fa424a8b6c18b0c6a16a28b5c593091145a625f869d0d95399e0d48daf0396399a0d4c1c903aa36ca0d2c1a9002e06928b3cccf1c9a0a9c7344745849e0124135474187c2274a383c7450ce21d0206cc01d01b240ea382c7070cde1c128b2c6250a4120ce4618832a2c71cc43998b38a2c31eac32d483790be20da8afc2d3062d45763558272a2b71b5c3854237881a101c3198236a2b3189c3d543a9875e0ea42115157889a0f0a8aac12b0345454e33691518cde1c2a8a5c87b11be2212418d14b1061096e125803505d6096a8a7c12b02c545363bd87ac8ec71c943a1475f8ebe19e43b1514b91be23b2825c2052096183232ec45d0c4a11fa32dc65d0be2196a47ac8f510b7101442f885aa29323bc427c8d1109d451e22e86a708fd4516336870a8443080c11043678c6619520aec36702b9450e12982db004d2d9688d808c96ab2d943b38b54a2831ad4384513f872e0a0289ec30b0e1944ee00c8688a2730ca438551378d7e1c2289ac45700d21212899c32b0e1d231e45d88c6a2630cf4211512f87160fca7a2c7690ece3d12896c04f02bd44ae12886c10d1144a612681b7073a0214893c281224b1c443e751238266163c2ae51218112206640c911f91b21f4288cd1112232022288ec089223721b488cc8d70f9d23a647488eb1119445e3978bb2a22b15b4470889191a22242889c45d098a011423e511188ae0934410886d05021d44242510f89861b2a46ec6b50d991f0e46e87c3115a18fa886c8e1119f1dcc3e2c7c5119d442e30a8782a2131154237510791ae21b2882c5f90c161462881c39715214406125825a9b4b070c0db81cf1b492e6e0e181b7173543fe21587848e4f1df439350fd8f1a1eaa87dc2f908451c9e393860ca1f304ac0af50f789be184c2815033889e40ca87ac1ff088605bc11450f383fe111c07c822aa1e31d343cf50ef885e1bbc3c44235840a08d2876c6110b8a18ea403d08b100d1e6e315879aa1d714f47e641678ef61e643cd87250d421a220b0c161001e059a874c04f08f1439e3e887bb80121eec3dc46dd8dba13aa248c07b0921439632090e38f4a438680788aa8fef23443fb449188be168c3618490a1bf1a7423b50dd84a20ec415c829aa1b7164c24750d984a21aec15a8298a1af1a6c36650d5867a0f12869c01d0345434621b843b04e5433e09581a68917117c24550cd88ba093c0288026a19712b485f45118d46144423f50c991b21fa2863cb99172e1832862c6ab00a211ea861c8a910d112c646c881889171654258848aa18312cc85fc6b9216542f60968422a17701341c08162903f164c3b047c18f82207a85cc027017b082405e50b786420c6c21150b588be122a859c45f091942be22f90aea15700740d54805a1562012813c7c71011221e8138886a1631b5c38450af8d8e1232856c6c505350a76128829c8a8f151c32a48018c522002441c883215723ac45550a98cfe1cfa853c6c3214b117c24850a3a11a1902850c45f0d8e124284fc2510d8e0a7284ec8650fbb23243ee509b91d6220a3f5c8bb0fd5212631285188f971f2c42450998c4e10dc84bc77b0f35425646c8862a1271b1c14d489791d6225a848c7fb11591f1e3e38886a11f237c418508da02e22b244ec8b51139422e3e2889a90a3227445a8850a10b080c842508990d222a440e40eb8c5a03aa843c84511a21ff2842c62f087a0882841c73108561e1a840c6d70e0141fe835871aa0fb1f1442783a0a0f71adc36546d58cda1d72369c6d30cda1b5283cc6790cfe1c2283bc66d0cde1c2283ac7c911c941ce35e875ca0e322fc38f506f8f3e41b638e906b91d223ac45e5069a056236a3e6c7cd11d21e92833c6b50da5419682190638dd6238c830c71b11831f1c4605043885a410a82fc7a320bb403c46d505b91da405c826c429209941661e6905788320cb282ac25304aa108a829c77b08761bf43ce50518ece3a62827c7cd10960e82826c6230e621e1a3fdc8df0ff5412e09982349087237c421504988c2118c30650478b6e154c2b850458aa61622821c6230dd61e22820c33d05b30b642198422a07f07f43118212a07b10d40ab821ea077088410e843502c540e619c83a0a06f0f9c0fb50358c461e1a819c205031208d2818c69b0d9540be353847ca05b205c388c8d710411c3e38786770e2121063e58840a0571f3447488b6a0531d3c3d048b78e9e1e7a3dbc7b7116e19aa813c8c311e102561f38095031a07da812c7a520470c5c810c8f1107b230c41e483991d620e280fc12b004d40761028236a0371c6c3c49019917e405e46f88dca02b23ac402501383fe112c3d2822b202323cc405c8b51015403e47588e88bd317a429640eb840603ac400c43904411f263e48800a01b14f4320421f8406087a054c0a903f1) (ReplayFast.packedGroup 6 0x2d433086b908be2fc45f786cb095a3b4c3498ef30e4a1a2436d868d0eba0ee41de84228d1b1a2c3c8873c8cc3197c76d805d0cc23b6c34691b11dea017434591b701121f544548827221e3b0483983971ddd443e34591ba8d1b3b6c345868d1ddf4444764468d8d1a46d4775468d816a1a2c3468ef30d26443c769468d8d16476477b40b59dde1a3c769845d016a1ae48e840b58cbe3b6c02e80b50cc31aec35b8ec11dea46c48db9118816b0174777868f1da61a34779868b221e3bac33087d710ba21d48d38ef50e4a02d2330d18f000102d6330865f0fae1f5442e88a910ea209c24291b30aee15f48e38ec0811f3bb405a808ea30b06fc02c9184816b02d441491eca1f70c0c87d51ef8dfe1c0c3c890faa3db1a648f3c29f0d99473634c829f23531adc36646af84a20a6a05ac0b50d720a7c3578eeb23523bd4366869b0ece3bca8d4c29f23823b4c0188eeb23523b0402d82a51d92473443188d90fa2463c04351a98d720a7c12891a90535470635c84ad0d3a1b428d4ceeb07660f047648e0b03aa01648de869d0d363b4c7799185806216b488f80868d5f2d9405acedb0d5e3b2405a88298d6a3bc2237c4c30da50dc61bc8742816b0a7c05a8eeb231e0a7c02e846f10523b04359837123ce1d721b8d18f071e01741b88e0b076a11be77a91a710da235c3e7808700623b4c34e86cc86e3017422b857d090a21b443888d711761f3c3f891c0816b46a40d683f1235206b48db88291d821acc126805d071e461436686730cea19bc34e869b1da602d443488a9104e0dc205acef308ae3bbc237847109fe15ac6a280b51b7d0dc6141913d1de102d65f88bef1de2011c89c83f3067a0dc41e68423025602d40135185876a461470551a9a36e20a476086b300ba115c04387d70faa21744548875104e12142bb91a923ce1d8477a91831c16079c1f851e78ce21b328d4c24d071e0a0c18590dd8d9a19bc8d4482980ba115c12886bb21ba0a6c705838f07663bd48c1858310da21c446b88bb0f9e1fc44148eeb037e4706043800502f920a602e91b7230a021a357c2a523823b02047ceed0d5e20a404791e39d92477e35c86992221474e34c91dea27f1ac489f408f96ca3bac8e9876b1de9023636b870280030234000808ea3a72d9477586b908be479c760805b23ba1f4446c886323c63b248e691d2a3d712b436551e78d7209448f38ec9057247a61d9829aa3cf2d9477591e38d321db477b91d91de546be22a803108e1433e0ef90cea35b1ad438648299dda20a435751ab88ba46b2414cedb0d3246bc76491e31d8220a48db91b10d6e444616486cc90531acc126805d105209fc18580890fae1f3c42e88d710ea444477a86b7235646ca414c05d08ae20a4410885d11ae21d43e78485011a02242e191e5a36e3baa8f1c69923c31aec8efc2b90d9946be02e91b51dd646dc04487d50f9e22a446b882723b63b04359907322220e3c77a86b7235e3bc28c5d18b0dfd476e34c91bca3b31c943c6873ca38f1d841e08e0a8d5f3bb477786af16ca3bac8e38ec100b6476476491dd0fa2236443191db217e12b47698455006211c423785ad0ace473427f8ef31b7e3bd46a28379073a011c70581df229d473622a91cca3bb117c044802900623b4c256869d08f9476e02d824d0fa21f5446c88a910c6209c14086670d623bd485f84ad1da6473601884710b5a159c8e68ef306f236fa8eccb651dd6016c0ea808d0fa2236443187d51152209c02d876b1dea472c1c7839523aa168c70551cb849a09f4185870f1de1471e5b28eeb0d7209448e58ec905720a6c1d98ef50ece471a8ebc2e10845475635c845f091e1d8425687251da6473c77951d39da64746256848ca23f447c4314219843205928e7c0310b59473601885ad1de61a6c3b151cb96ca3bac8e4c76d238f3bcc34d91bca38b0934358839d05012d9635c845f096e1232357ceed1db61abc5b251c3a0ee1b32357c05d1dda46dc04487d51152209c357838f20e63b0477691c1a34a3bc28dfc7250eb546b602791aca37b1aec8ddc2b50d9941ce12686b305011abe02e91b701121f5c42e887508ae1abc705918320e63bd2357c7cf11ae1aba8dcc6bb21b91abe8dc8ef50d5e444476082510d760ad414d5073a0e641e477851b98b2e1d7a8dbc02900623b4c22e869d235b130c23e5127849a06f41ca9127011946460e78e4a96cb3b6c02e8eeb236a3b245b28ec104a21aec15c90dd0536382c1d981bf1dea023488d91a696cb3bac76d805d08ae1acc8d88b65236a3b2402e83b523221adc8d651b580ba07543b5876d011a3bd477987d70faa1adc34d872510ba22a443a882723663b048398ef10d9a0a143875073a0e63bc28d9c457049a1acc1408485071e15dc3b04b659c1615f40df8b65090946b6359824d08ae1f5c3ea885d115221d4413848504fe15dc18591aca3633b6c775805d1dea469c43688d70f9e46428d7c6b3049a115c839875f0cfe15dc3858485061621cc8cd827ea35b1d848d5c67f23531c3477851978616465c77851a788ae1abc2bd8484a34b0c9486c51a3871e3bd42bb875ea05f002c00d902ea3430c0417b8422a33f4254437519d86f2058a8cdc8a9104d466612686b3093e115c72581d1011a1f5c3ea885d115221d4413848504fe15ec1858ef11dea465e35e91958eca)) (q (ReplayFast.packedGroup 6 0x22d442c4dbf89ce14721d2c3a5084535de35e875a9a8b1a848f74cd7808a13148be43c184a20f0485640d98c5a036243ac25110e9223e361916a8e4f237c44741338e4e1834099855c97e300740b249d780fa4282238c45508e10a0612682808f231b6c3c849d585620ec41f849cb805a072c04549c383da178a44dc5ef11362344451490380ee429243ac6c523d121c639286c50eb5211e88f808a8b3f07a44234599853e1b4a092c59f0b31023e776808f09261b4c09282c91dd921b603d8bf08f73117c03d85a3091d123616586ce877b117c2464125824a3bb435c808f0926117c1de848d80e212321dec7b91d823b2466b82a500b6049477683bd00f6382c436869d1da600c44388ef50d6244a47254871811e3bb434e8ed3094a3bac09286b908be124c8b5486d824a3bb435c87ed011d0ef6092808f092642fc7764125877a04923f0c8d70fc10ef61de8eec90d3124c7774863815e03ea410c05d036204844104825803a042a410c39d0b06209483941259db6023c7768ec910423bac24f812519ad208604784931dda20840bd8cd690a707ac423c0410155208676d808f1dda12647698821105b1a748d548219db61ee47608eed1d920a948db80691b7e072441086b71dea1f5488748219db63bb404784991da61a743f6c4930d951f5641088d70f9e0212003c00702f11ee6776808f09260ad436940f391d6214c202408f9dda023c07987b900e2335c03d8e0b0d72436c77582c910da1b323dcc07b00e201f466b80551d823b241528e0b037a0e543468ed30062022c3ea88a9104e472a346c6b90d191d861529126850726cc14189ca81e73bb4079808e8cd319dc3664591a3420472079c0f3077b3bc435a82c923850a0e228823081e703cc76482831dd605ec04c91788507133c0bdc2cb0da503ce7648edb19ae0a0c0798eeb03aa05ec76082a51db61acc7758cd708ae015400087d70faa21744548875104e12148398577071e4662143c57d108d05ee76d8cd7050603cc77591c91d9103ce764805501e601e476091b723221acc152845722ea022c18587d70faa3bc442e88a90d6a21d44138485221e41cc2bb8ef5071e4652079d1b71d920154705817b01e63b020bdc1bd10e103ce7648e0b037a46dc02a800b002e01d46bb8e4b044e021c3e980f31192204c0af820b048a18dc3d88ef6828f1a6404640f39b7e048403a8d770d76115c02a87d10fae1f3c46c885d11ae218c3dc88750fda460c77a814709863b4c0798577138503ce3e788d70fda1f5c42e88750fa223643dc8457090a05ec33480f30011051e6df812100ea35dc35d80551206051c004917b0e4a0a241438761139615dc078817a85073b6c02a882d00f2063c0c68ec11d92335c15283bd1dd60a0c77a86b3049a06b400087d51152209c8cb827e877b1acc152824d035a46dc8ba808b06161f5c3ea8ef110ba22a41de86b510ea209c77a85912365211e22b8846905b3b6c02a8ec919ae382c4348ec10d7620b400c89d50d760a3c86e49d5852e0c9477849c39b7e270c77986930ad611c24e1c69b0e4a1d0c39e8761067a10dc1c14847854a211a438c2a5011644943f8486d8d3a1a6c76991851de521a615286b3224d20b641681f6908f1acc8cd87f0905b0a7c70581ad19ae3b2402a91b701161f5445488270fe20ad476047f1872a41ca3f4c7250eb904961659178811f023c66b8eed024a0d8622f86b909761232154c25121250a6e0ee80aa850701a488841479b7e3b24779838906ae2752092cedb011e335c776918f024a0a0c70591b91d8246c426784c71dd63b4c3598069035a115c04f8e4b038e36fc0958147090a21bc46c8863022a351401b85ad233a3bca141c283099e3bac0dd8e4a850706b416680ab008236fc0d78e4a828f15dc2bd9193034d0496776808f19ae3b6c8c791b1098e3b4c2678eeb059a04546a28037024a46e476081111de21ad4366866f0d363bcc2d6913d05050496776808f19ae3b6c8c791b1098e3b4c08a8d45006e027c05284cf1dd60b3422b8e0b00ce15f409286b3090a21bc43888d91176218c3f487f10b5a3bcc72581471b7e0de41f7838f02fa047c0b14147806e04842b3820d028d049676d8eeb1c1615f40338eed011e335c16683cf08ae3b0412886bb05360e3c1d98ef50b56460c4e1887105521d9c45d882d1de61fc4461817d108e049409083611b7e0de44eb42838d6609346bb806308ae21a443088a911ae209c4368283090a469c8d151b1859a1b4a23ec45d08f9466e4148484a31f3b2416586d3099e3bac8bcc76b0eda3bd4779913f8d6e435a88cc8d70fd9144e22e804b0a2544468d38829221f093489f50db896e3bbe16486d297e31ae422f84b722f12fbe19190d896cb19ec33e80269053466c43945138a2a11ea284c5130a121832346c69d23d516662cc860c816b117c35b84b721b5023e776808f016a0a7c3464791863a0be405c82e48d1b1a2c41486cc8cc31aec36643bd80b60e5c140882111ae1f3c000808903aa47921dcc05d234d02d6331865f016a19841dc8ef5077a3b0402d91dd0faa22a44138281072e478a1dec3b91dea02d43308b651dd61ae48e9876b1d910ee632f80b50cc22d94775866307723b0402d91dd0fa21f5446c88a910c6209c140838f23be475476485a3224e382a1dcc2510d16) (ReplayFast.packedGroup 6 0x17c42fe85190e9a2d1a6b3c0a5001128be3b6876b1dca44fc77348d7811e149c46b80091ace3b740388a2e9acf12e476f48d7801216c46b38e0f08ca134403888d69c1f3b5c00484af1dbd11b62b3846c9b7b1adc6a3c6990d9934be6a180371b7a45ac2b380c9213a11b24d1c20d13452fb631387949687102c1104a918d4611fa527c3a7034d28be85286bf1df527be35f90a481330b2c0048099011e0b1c6bd85271dbe12e477c90a71c1d276e31285169367149c75f48d7a14a1afc77f400991ae023c004806f117235d4159912491af002403788d71172023c8d288ea91af002403788b92246023a004c17b00110a0e3498470801335ec00489ef1dc6235c517808f0a4e38245f68ebf1c92089c52782830376178c76e428393660a0c1188277089e276a527ca911a5e293a4f7cee311ae0024517808f058e351c5a185271d8e392429e81b913de45c44d94a4f93822a9c0b88a4e9523270455381731521437e20383cc9c0f011434e847a91af235c36982cb11ad35ce2fe865891af3b8c00488d69ad31adc36849af844e26ba004c1150011359e293808e9a5f113c1184b438a4e38241138e4896830cfc09a48c98d3a228a461c6b7237d20561a18134801300246bd866381461b4a004c08f1dc600242938d428013023c5178009118607ac0d688151dc6232422a8d4700be02bc01b84f90a4e36f48b5812101921f643ee87b510ca198c88448c98a4e3b4240ac8151af6370489348159dc623242938ed11a8639248b5803709f202bc11380c90fbe205429c82449193382424a8e069187002451790df1ace35e48748d750afa35ec04788c31ae634bc27c8b411af235a446486390d3245945a15175a33e1212874c071116a35ea86fc08f21d2370486f88eaa22317f432a4ee1856601bc4684d478a4e3822461c8c300e222d48888ef8801300246bd869d119337046ba808f11462362004c009008a023c8748dc1119243a48d890e9011e01146e091870a4e3b74763876d1dc923260f581ef2312149c4644b0b846617ec6a348c98712350c7248ec71b7a3b9477088c906ae08743168b0aa2e318cc119516b9a8639241068dbca2bb02bc3dd50e9811e3b8c89150b99dba18e47244ee380e242d2707d0e91d95370603888b49a8f08c41198411082617f409a90b891d7149c77140098012011445dc69d08f90026517808f11d601c40378d7b00123932031c4e70179002645d81ef1d9607ac0d68edf08ae018c7078d471d8637041ca8121044e02bc019824d02f245c40045059889a4162894c4f92211449e6ba84951ae5449646888d8a247149c76f511189423b5a4f6c5bd0ba627b2414c82920e53b8627684f909fa3b4477090f78d4611ea874c76b1e0528be0368a2f0da623aa86fd077114523261e783891b7a350c4648ee491d742d4475808ea1bb101c1e248eb91d63b7a83cc0d1004d40ee83c8d769ddb04ac8aa81a7089e35f6319901c945f01b404783311afa28ba76ac629086a08826bec70f11b128be85a870f1dc523ae2938d7a91bf18a410e48d98a4e35f246bc08f0bc622ee45d8ef891a30c943608298919308341ab8a2e9187230c76e84951da9230e250849b1da122ee24d8ede91731b1c24748b58d72123a078c0f10f7504ce82481329167016c8ba48a9840640ea143c069050d229e22e8eec914b07b48ce48a38d6a1232450c45723051fc603487f082bb04b40ae41a9839e06a242fc53521ed084e0fe8212845707fc115425f8496097a12cc24b04b10976125825c842b07f410a421783fa085a108c1fd042111b622a846c845b07fc116422983fe08a213ec24d04f9121622b848484ff093413f412990be04a2406c85f1019200e42f880290af22d442b47e3916a1f8a449c8b51165222645a8892910322d4444485d916a22023ebc85d0fad1efe45487be90e722a4439487f918621fa3dec8d10f792116468884490ab237c42a47e591be1f9243dc8df10f521664758858909723ac425481591762052409c8c910251f6e46c87da8f6b235c3da466b917219aa2f7c8a70bdd227e45185ee90b3227c2f74857914a17ba42ac8a10bdd101642c84048fcf215c20247e590aa1012094c7e702511f8e3f281288f7b1f8c09440098f7a00223dac7b500111efe3df8008a1b71e34350918ca1a31afc24450c58c520d9a839c06920e50ee624f83b8871b117c1c650ad849e457212dc69104b5427e23191228dbb118436e479b8ef61e6a849c45d21d1122e03d848aa0a7093c868451188ba1442820c45d21bd20061018800826b081c09a472b8efa1caa172c25305c90a661288298852f094414b44eb88c213aa10dc20304350876101821c8447080c1114273849e09ca138c24f04e109b6127826c84df093c137429584a20a5223cc45d08f111fe22e847e8dc31dfc37047998ef61e623cbc77b0f2d1e563bd8794891f117c247455d88c61572135c24f04d508ce10282328473081411c4231840a08c23cec77b0f3940d6218903488f7117423d447788ba11da1e0c07907811ee636187b89def01e48dc479184a61e425f7c07517dd3bd603e909e9de711748624ef18c56414a776c50f08f53bae0c080269db703f40134ed386de108a764c13703e9382e2f784051c162292760c6bf21650f2e25c845f0b260f2a289c6a30a25392e22690409c17))) (q (q (ReplayFast.packedGroup 6 0x1c3a122cf590cce23646938d9f00ae05e47c6803101121f3c88c8711236e3c9c1228e3f0fe20e543b08fab0d5a3fb40bfceaf035a089c0fb817f096e15dc2444245835a199c46c8d271b3e015c0bc8f8d006202243e988130f9e1c443e89095018e46dc7938ffb025607847578fdd0b5a3ffc3f388691c12235c12282250652382c1c782810d5a3fb4385869b1f8f19fc3a148d7818e082c46b81649c173fec19484529c1318dc3d890029bdb031c095866711b2349c6cf805702f23e3401880890f9e441c8db8f270342069403d85771f561acc24248698fce199c46c8d271b3e015c0bc8f8d006202243e884b1018e0d1c43448d791b2349c0bc8f8d0062199c6cf805701121f4484a91090962031c02680471e0e358c06291008fcf05e47c680c70d2e3c1c7f682c1238d1ef63f387bd0f7521a612e83811e0d199e7fd88d91a4e05e47c68fed0d6a12647d5849309463f1c2448577094a3f744368e3f236e3c9c6cf80570cce1f3c88c8eaf036e089c0bf83951eb21fb6164913e8ccf05e47c688d91a4e12647d584a51fba3fb44368e3f0062367c02b909c89f703cc41782f089e3031c8db8f2711b2349c15182a51e0e3d648cb8fec82f305e47f6434ba27a09fa0bccd9f069612fc0bc434b818e1a74107c04f08f9031e8db8f2711b2349c6cf80571bda00b41a58f59054a072404287d101e2425471f80c70cbe1acc7d58fed00f621b47ee9199024700b42528d80818f367c46c8d2700ae46dc7938ded005a0d2c7ac82a5039202140788e3f0f9e1c443e890c9212a09fc140830d061e0e447f680c71f1a11541078fc70946149c7d5886d1fba38246c0846d1e0e1a2c27c82c10246358c1abc04904dd083e7fd86b511b2349c0e4802d02323abc6b1820d041e3ffc34d87ed0d96237426482c11fba3824783420f8ad60d5c0a640c79bda46dc79388d91a4e00b46cf834b1eb20a9402b81c9010a3fb40638f070d3a3fec35a820f2395031e34e8ffb0d6a0b0406386cf02f3235c7e340c791b2349c0168057039202143e887db02323abc6b1820d015e031c17384f081e31f3c88c87110fa2093477383950242199c13e80f102f113c6355805104de0b047f6420f8fa212c446c8d27005a3fec1a9825d1fda1a5c35a90ce824723646938ded005a46dc793834b1eb20a946cf8057039202143e887db049a322417382fd1ac602bc06580c70f7613c427d820f0246382a386c35304b10d2e6f68fed11b2349c38691251f5646dc79391d91e0e0a8c7fd86b5005a367c02b82c921d20d2c044470da36e3c9c46c8d2723b23c1c151802d1b3e015c386886901151c36164834ba2463fec3e787110fa242548db8f2711b2349c8ec8f0705461ad41e7802d049a367c02b8c8923723eac22b86b30a4e09fc7e3830b01ea1c343dd866f0242460c1a586971f1946e68dc8fdd096e1b4a8dcc8d91a4e00b48dc868b0d3a474a8eccffb23ab1a7c16188dca3a736047c651d1809a465a3f6c69b0fd9472e7e386cb11af12b446b4219808e0862003c227000d472603c83b10d5d471e02686a9070209c28e1c04b08f116862d090a4a3771aac028847ea37323747fd5151a2a23fea8dbcffb064a46d63878ffaa36719fc3378742a36300ac04451ab82560dd40b151a58d5612f48d251a78d564696028847ca13b4274042414b829609728d1c1d50001229e34e84bf114d46760288d78a337013c8c348a78096229a8ccd0cb1f1935e61578d78a32f0b0c34f919586ea09c28c9c07d219546361aa918ca32301ec85f518f8d2e44228c6c69504b944a634b9128a30b1a7c3665183897e1b3a8bec4e50dc145e635c86cea2d721ac3eb8088903700ac042414b9036052a8b2c69d09861b4289fc4c90da5449e35c84b70da1449646c8d270362072c71f886d1fb9448e24986d2a1d32364693849d09323f1c867d1691f1942e603c8d78a14f1b1c14c50a185ea108a84ec1b71d5d3bee03780aa9ddb00ec1a9825c9dcf01941ca82809dcb224444f4edd8d5209c276dc33d089a0f1a768c5f10b513b1e072851a9d7f061409a4e49858a010c0378d7881f71a7c137400780be1f8488c800701f5383e2fd86549c1300f434b8d8106a621ac3e0825c9b03159c2384d7f8afa126c2424d7b8d6a1b2a6bcc6bb0d3e1abc14c82711c9609ba6bbc6ab04e11e8647a87a09aeb1aac1374d67808a11e26a1c2fd04dd23ae021826a91b3236408d8fc691b33fb40888d9f0a4e3eac1b0c07106c1235e2938faa90371fac40d484d82ae10d4290c62d043d0d2e3e887cf09621c4412e910104fe0a04213834b05a611043f2884d0741146e28d85f50a4111b601d846c836704ac76d915482f304840d98178801323ac46b8d750012023c77088d89a5f18fc42a88ac968f0cf41c14a2f8d8a0a624d9c2e10d1123ae004806f011e0acc46888eb11af002403790a0813341dc46e40618d6a351a004c061001202646bc84cf1af502660308099011e235c6ba8d7b11b22374338869b1afe1d9c6bb8d8091af002425d8d7a80c3023c00488d7097626cc047852700c2002446b84c70976133c04c8493011e392476e8ed1217228bc7638d67012604546a180af006e13e46978b471c12089c47586b511ba1a2c33791090e1a218418587e101f52d1e0478ed11a8613e48aa8eed219e0eb41da901d1dce) (ReplayFast.packedGroup 6 0x5dc3d39275a02208b2937d26f062d49ce03c8294a4e31a94136526f901620fa188c27706210d7612b82ed08060d72936c61124d7171c31d52698d521a943ce52678e1e3fca921c5c72485499630986ed0a864322931c2d305e14986377861f0f15497e21e9096a4bb187c877525b826e15ba92cc0a307d207e292bc5530b6e162292ac5e324a718c432c52518cfe1c0a927d00f23f949363e688daa4971f2c46a5247912215c2920c28f22ad239e473909ca3b3476452f520988561cd43c352059bda16228f8c74f0ee547668ec89df241203ac5919241165248148f89246a49310e4070821b029e055464685f50122009c8a181110179491e57f8b251656491639a842b0c32171c3c388e51126490e2a1863aa48347ec90452398b6e15c491c888ca477154c2db874d0ae223a43d15209a39628dc904923b16564904465862708762c9430e85d9164e154c2d881ff08961d343d188ed10aa490c3ce872d0edd490e37e84df164549062ec8b27247f403c91ec44b23f948ee59285d920be2c9a91cc4df10b1417e225874d20be4272904ca372412472a764c5b7045a15c40b48ec8a46f01ec0fb522f8a96189432a5209a41248bc91b522b81ba48aa91bcb2b0862188c3c39235a466236a917c627244e2c8c29b84df246223c43e3852d01f20cbc5715209a45e4822919d00f2463112c3d2522f8e5a10ec31392270f3a2c8c3718537245b112c83f522b81a6009a914c33d070d489e2a580e50dfa47a2912c5fd0a39488e277856ca443147490fc519243b1a8c23e521b90ae239290cc7cb1129485e19c91f78e6a47da90ac61b0ee6382c3c352138eaa0e848a4d1490f45484626f8500a41f1cc4595520d86662a5a905c72f16494826592872f165547c621991cb02ae47c2903c5b10bb22c9c59281770ea24112902c43b239618bc6465203887247c28fbc42b23ed48060b281f28ee31d3c3d18fff0ee147ee21c91fa91a71f3445e48898aa6187439981450ef215c444488d2a3ff200c44a51fd8e9a1e8a8fdc6291919472e8e58a36a3f303e411651f786be21144708786a3eb09841c251f381c242121cfc277073d47c6070821aa3df1d343a78b1ea3db18c42ec8656a3d7137c29651e9a22214728f2c8e523c7224c31d51df8e9e400c45b51d9835a08fc8ec51dd8c36420a8ecd1d323b218a4594507fa0fe1e928ecd1d9191a474a8ecc43923a728dc4ef823b14bd40ce3199032a39708f459451b98eaa1e8619c87a09e4f114479351b78d8612228dac8870a55466626f9124a32f1d3482f4eaf9d5e14b28a8c13d042544f633b86caa24b1e94443852ca1d3186c3978786a19f238c43f90c989be141284ec72f2069407e82e8786a0071dcc7ffc7c511dd3fee42e88f29fdb215c4794fdd912215b27e3c6a11f8e1c0a7d5c7550f453e362138619018a3d660a282169e4f04146be4e098a0a382410b4f07888a1d3c82f90829d5f409c1164e3f9082222a705c7c511c1382643f87fe9bdb227447943bd8d860ef26e0c6a904d9367e47087c50ef1358e6ca8e99044e38ca693c4eb0c19323607082208feb1fec3fa4c898d421cfc33f86fe935f013413548d982d21d1c1e348d78a9a1b4a434c69f04d9211e3148220904b01ec85a47e780b6127c359808b223612123dec69f0ccf010c137465f89763702278c1c91dda2064000434f807a463484485ac866f01cc80f430f8d6609fa141c073104a06aa063c0c71ff60cac8da42498fca20ec18b421980ee3b020bfc03103aa211c2d641798ad60a0a063c8d91a4e46dc79380c702f20a8c278804d1e0d05e646c8d2702f23e3401880c71b3e015c7fd866701121f4484a817f043207b47ee85ad1ffe09247f6830d8d362372124c17f05923fb210ccfed236e3c9c46c8d271b3e015c33381791f1a00c404487cf0e220864140838f02fe1f4425880c723a20b2478383ef0d2e09161a3825c843305fc33388d91a4e367c02b81791f1a00c404487d10962031c32f8fed23a23c1c12e834704320b241f7421991b2349c0bc8f8d0062199c6cf8057011205fc8db8f271fda1ab43e78711071e09f418582c922a21b320bfc66711b2349c6cf805702f23e3401880890f9e1c443e884b1212a11540638137236e3c9c1268c89191a322c7ac824502fe0e3c1e483c506860a04839827d135e05a419b833d0cbe3eac186830f08e23fb422f807b10da058c7ee8219009a157c6b18f07015e09741a787bc82ff09140bf82491bda40746f680c70256199c46c8d271b3e015c0bc8f8d006202243e78711236e3c9c7fd8635034e01ec7d586b31c1209fa124c0c702fe06b40f08eaf1fba199c46c8d271b3e015c0bc8f8d006202243e988130fa242542d68fff0fce11c4063812b10d2235c2e38248935f031c33388d91a4e367c02b81791f1a00c404487d1212a07847ee85ad1ffe21a409582450f9e1c448db8f27191a322c8398fab1fda117c03d82192182047210cc0470432059482a907882ff3d6433388d91a4e367c02b81791f1a00c404487cf22321c448db8f271c7e1fc41ca87611f561ab47f6817f1eb246dc7938e3f072a236469381bd048a367c7578231135d09167ac866711b2349c6cf805702f23e3401880890f9e1c448db8f271ff6091471f839504fa3826185870e848b09147048ded08a246d2704cffb089a)) (q (ReplayFast.packedGroup 6 0x4c161e683f0a1eb22dc80890f48ec330345de8c4118423144359849d0ec14c0e34c86ce850f127c1435301837e15f43f352fb98564bec61e52ff8ce619d401352d38d46011426092d2a5fb1a0433985490e054bee24b8c5ea5f34bec1028969125a25ec11e92f8a5f7080c48d52f98a6a2f3a8d6c6d723594bde103820908ba01140134b79892a30aa5bbc20704122ddc8668b789033206412c52f59ad216a2979c4bd08ed2de6015803116f14bc65628a17047a294a977d00d25db48cc455513d8d3244f438152e98d764ba25bbc02f00562dda975c49309323b0461e520b809a482a974c2af0d994b8e35192e2a5cf083c5ec52e58d7e42c2971c50d01194b8602e8484a5bf117422f84d6a5bb081c101815ea5b71a8c96952d987661d724d0c22713414b5e10382050b2a068a96ac6a3097a4b4e286847aa59f017415392cea5a30a94967c1d501152d96103820916c94b361078bd6a5971ad48b452c9a2d644225fcc76717f14b1e1068bd2a58b1aec14c439b8f4e0e6c18952c386ee09b2960c0c504294afe30b9150a57b4214023905ea57706540cd8026a57307f430b8854a4170e0490552ab88ba118428b52a98c264322943c7390e761a2293ac8b721c218fa935c44f0c6a067411a52618cf219b43a1525f89b6134c35c90a4a487113c0c48230a47318d40c58232a44318d40c58234a04b112481251d9889e066411851d384560bce402863e85df0bcc1fc82eea1df3dbc68484991f2d339624a84a319c93dd62518d22841f083c8e98a5f1eea2ca48778b2301c6211c21a8aff210a2cac21289df0e620f7c59285cf1b3e43a2877ca5f041e476455e91d321de421429b92a9164943be2258b2b0c3e4934877521b887a1e62904c5530b7215c28e5c44b24e93dd611f89de841f297c8ec820f1ee941c6317925ea0bf18bc9554f75a3962af48388b230c5a038c10e908502ae1c1c8e58b2901c618b410e90851656417c30a8b2502aa48240ff86eb0f12236c4728893243648747ba853124d53dd628c84dd0a7a216431d855f1ee9486e3d79000a1531a848548700a0e32af43769070a4171aa41395209885e109c5958aff21ff18bc87f5071a0e22cac8e59085164a02fc26f8b290a86184c282887b115a481e3099242a0e32ca455e84df0a6a07fc838861311b6238c42c887f0a022c942af8ec8a0e3184c877505f82ae2c9439a8afe9e8310d49434ec98c264794877420f94be476482f9209157a083c30786251646189c5958b250dde0314216920b11b6238c472887f0f92085c0ff84df10b2158c283420f957a083c26f80c50c421bb429b850510f641c2107cb230a96486c595844b25422c9c55e842d240e195491e85fd11da23bc47987fb0e4e422c405874d1d92083c0fa8169164a08b42a98f40841f2c8c55e842d026e488410b80bf0a3a146437b820e9e83089c2c4858d0eda149c79e903b1e813b26593874d08963b24910c61d16493b265938b250aa616dc76482270b11481e2a5844b25422c9c0ff85b1164a18742a9874d0f4623b447787fb10aa422c3e284dd240e2c4c3b78b250c3a1cb43998aff086e0cf41c383850f3a04dc0ac86a5042e11f405f8518a437152c9508b27157a482c91f88daa417188c216920b0f0d482652f81ff23b228dc31492b3157a2bfc213923916564ae45928735257a2c9c2a9921b24c22c8c91084dd10ae2394904526196562bfc5928735084e498495d88e4a437152c591926109be486a95ecb2b15fe2c9439a8abd084e07fc2ec92a10a62152c3828b230f0e137c37588e311ca215c43f85010abe1c1c7ed52bb964a07fc2a984df10ad4ae630d8b24a4734acc57f862903fe421495580e3026e2c94591811925422c9c2a986190e6648e2910c62901c6488446f52b78abe216295ac18f03ed48860aa9220a5631d3492b505fa0be4acc95883e5146e2cac58988b711da405c9059034a56718a481e52b1a0be297c31383e907ca2c4c3a792b125421d7c959862725422c9c0bb874f0da638ec93b88250a4e3e9a959c6d31f814ac6298906ea1ff055c955505f94be476487f905ea55f038c84252ad8e9a154c26f86191fda1e8a955c43d043d43fe57f8627079e43fc592873325564a8459385b70e9a400c91852aba10a14c455e92a9817e038c59186ed09be186495450ff957a28dc87f85310a962c8c3768621018a137c954c505246621e287fcaff157a189c9508b27164a109c1e7861d028a1ccc2db85530ae222543e5836306be2a5c19c83e71625417e1e791d921fe0f9c55e8aff16560d7454b4845a0be2c921aec731085e1bac3c288e111c62114419835ca1ff297c8ec90fea54f038c10e50ff957a2bfc5898b2b0dd61cc487f88db11c6225c460920722c214c438d52a58f56195a951c6231e0d4a8631885d90ca94a7e3188656a53b1b1414b529b8c2a420a94cc893252f14f431d5295a46a410a949c25706b549de225875524ed4a4603a8294a51f0b4c37680c505e14a361699288a5171ee445c83c4a48f491c470527b888e49ea811d0230f494a2607c831686c7109c12b83dd06c54a1e0ab821aa50b1a9413752838a8641fa757c44709be03e47574e3f81f214b618b8e3f0a594a0630f927fa46a1e2293ec61f0f111e863a787a0a4f71e94169902381f2408a93cc74d0ee71dcc7ff87a2a4ef) (q (ReplayFast.packedGroup 6 0x2eea27ac207082a106c1028699235213d40d186cd07e21aec1e64875853e05d41038205177201b40d181a1076a13d45e9481f8086091227ac6d30c02181c25d84cf0b4905d614f881f00520114021803f008205d433786770dae26ec17386f50de613d45ba8bc317961a5c08d8bcf09f221d412f881d2186463c24986cf17a521d65ce834706b232245ee44f58236002c01f8041008a081404f820f0d9e044485992fb260e21d462184f49377207c0ba86770cde0a7c588811b001600fc0208043008a08145c1809f041e1b3c08889bb21664bea588c81f007e010402180450236182c2fc85190e0a103420d8b7517862f2c5ce8bcf09f22f943c6838b16222f725c1c60b081a18042fc841b0a32196438283f30f1a0e2a5bdc6990e0526ee30585f90a3208141078875035e13d436989ba89eb06bc101820516f613d45c749bb840a2e4411389bb0a7e26d2528c69922f121d65cf8ba3092a2e845d38699224d05d640f803f0082010c022829f0c1618042fc811b013e044428c88750cda1bfc5c1878d0cb21b4c1f885e714a21b0c0ba4a5182d2105420d8a509707103420d912e94a30f34363876290eb207c0208043053e103420d88750d4244ba43ac40d08361bfc897801100264a1c1f9481f853e182c2fc811b0222207c055811510ea294428c8b5d0e060cbc14f80ab16ca182c2fc8a510a322e0c5b280ab0926456c9868bd8970718042fc845f22b64be498386551886133c6264b5d840e082497f4a51898e4bdc9858bd2934310342fc87050e061a843cc4875840e08243408683004d207e038811102360a7c04986d30ec7313461e8527172113d610689a082eb181c30081690b4e2e9c6158c3d02ea317a122c2ff250905d62be8567036a27e2058c175016231441228b5d099a31b2122c1750162314440f84f5185e1d8c5fb8697007a05d42498a510fa242543e79107096221d4620808118c6135c8e783b9190a322c34d86b70e4a1b343a1829f0489294643a8c4100ba13d4617876317ee00f40ba8493016231440448087054e308463687ed14a2318a5bbd11f139521d60ba80b110ea3142528c1d117ad22ee43587d700011d8e0ba80b118a21d8c6208875896631b23b1c175016231443b18c63103f132463647638ec6010c5ae805d009a2eac01481750926072c043876302ea010c24084f50b62135c160869f16ba1f3c88383b9103d1d8e63682c102ea31b40588c510992318c3b1869f04e20ddc610876b103f46a46454763816231440ba8c6d099a2d742598c4100ba13d461784c918c61a7c2498c85239e218443591070fae0ee464586b70ec62eac8f389ca8ec705d40588c510992318c64291d10eda308227ac0b118a205d425f8c6c82eb05d400584f5185e22ec636414b8d2a0d640a544f5840a4b340ba800b003602c46288415083613d45ae8499094a31b46208c630d7204ec03d87ed206230841e18c850ed21b2c6458671103d1d8634f82c10d9d13d6058811b18a105d60ba8c6c890b1a9c9794275a05a44020bac0b118a20814860811b18822d740ba8275056a30340588c51218231041028bd7041e12140bd8b5c890b01a40588c51040e08245bb849f0932318c617882d0fda433434e8bf705462eac206841b18420e0c0e480850fa21f3c2588711231a443c6428763191509d60588c5102362d748608c41040a2f5c107849f227e318a0bac8a7185e126496640b1816205d43468c6c83f703c404241758ec2121209dc2070412094403e802681631d845ca932304ea2fdc6178697007a115429885f90c16145c3b08b95049605d45c181fb0406082408a8b5d0946015c43a808914161f441739095096203b48c7847104ba011c27a84ef084e2eac2b1813b0f7602c41788859105d21d614f827517ee0a8c1538c0d18da21d46104a0b8d2e00f44fed12122011d860ba810d170509d60ba8b830a6209d41608c6c890b4c8c5ca427585fa012430582030bf208240768d750a2d05d66408b9504ea05d498a8c0c84eb35fc9908b5d0a62182c2fc80bf0a3a124c2518ef3185d05d66bf8175053e31b434f931c82eb35fc127932116ba32045ca85310c1617e405f851d040e080c1048c6d02ea43341608c2f09f224f45058027009a4c9c5eb41758056016c04487cf220e1c443e88275049a182c2fc80bf0a3a080c102807700e631045de876108ae1acc8398485058605dc0ba8a5113fa03043dd4d7f9afe31b298ac323262935fe6408b951afe2fbc6064d7f97ee4cac617932d26422d741518d7ea65b14c430585f9017e147424990409aff4c845ae805b005632045ca820501121f3c3889107259a081425684c31882318c35990731afe121413f838f177a15dc1858282a6574c845ae802b19022e54251912910d62fbc3eb8c0d00b64ca61518088a64332040888b9499034c845ae85271902310435f8071216612ec6364b1186b215ac5885327841a2eaa43acef70d761804303807d10ea42cc85284b70b514c9603c83b105294c8e2938c40a6430204077931f817e14c408e531d91ba320298dc5dd0bb2122298cc00b02154c5e11e8a60a62b0824102931380ea042a988c62308621e22987cc43260d4c361038209040a083c04f80a5004e4c2e10182052613245c47e823b1251429e03e90a69887149c62153078c1618042fc8607218d) (ReplayFast.packedGroup 6 0x3847a04ba78c2e18fa5d1c17104512e8631f90e10f452e7e2d990448bdf137c30c85ee973b062422783c2973740741074b958c4608525c8c62d04412e3e37e879a971b010c15f8244860f012418382729707013c23f4b7f8d42462a5bac6510f512dae14e83310d5d2d9615e92c296ab01cc0854b4f8d2e00f45a7434b8d6601a4388834a96a700f434b910096a3006c89d4b4fa21242248804a6f897e4b6a4ddc9350392460440e49a1847a269a278c69709e124d634b8eec8ec7428c3c4417580921d8a09dc0b102ea04ec49a89a1137643f45c149bba39a0dc409d8935134226ec53782a318221d9c60a4a6f97f22ff24ddcc0705462fca4d0c29f0d320bfc12284b50092351c33b8703220a152436949358d3219a635d91e6896b0144122413b896a04ec34c829f0d9a19e439e878d16dd12d609d83710d320a7c8d48b5516d505d6058837102760a7c0ba84b50d4a091417f804d00924b0c014805104da0d1c5ac8c5f174e2dfc63a8c2b0396159c349812310ce1fac963814c896b04ec5374175827612d40ba8c1c896b04ec14f8245096a0a7c0058b7486e304ec14f860b0bf226ec1b889350d4a091417f804900a2146433489a1096b12d45ac49a1926a0a7c122800b11a231c435292e8926b0a7c09d8371126a2d3c4d08c1c969f0a7c09d8371126a05d44d0c6990cc124d649a8b4f16a20a845a94371853e0dc40058245137604ec5b2830513421a648d486d30d9a1aec5c6841508361ec408e85dd00e64c124d0cb65060a0a7c1b8800b048a26ec09d89a110e92d9614f83710016091409d8b6514df29bc43a4b6596ca0a7c4dd860b083e10542fc869900c21b4c36684c30d761464086832d06692e365b78b8397fe0a8c60b4b65853e0dc40058245137604ec101820901da268443a8b5d8d3219a24d0c07502390dc64dd813b053e081c20a841b041226841b8824505fe01248668b830cd21c0c33b86d7023a4c545ae90b3214a176c2ca859326092d7610284d516b2313461e849d25cd19a63348b7a86e326844dd813b053e082410283710da61b34261867716ca2e0c381832f060a27d6085811c86e326ec09d829f10ea0dc414c90a716ca04ec43a9315023a27d402584d486e326ec09d8875262a268419783710cee2d9438180df02390dc614f813b10ea26ec98a840d08360dc408e87b10f561e344fa85dd0bae0fcc852838b09aa2c4602792dc93eb04ec28989f486e304ec43a89bb262a0944103820906e21174013804b02390dc609d887504a226ec103820906e2009c22f84d513e90dc609d8875053e1abc1c791c9065e0c2c46889bb262a268420685f900522e0c38187050cfe1e641b889f509261354852857716c22f4c5dd8b9b00b2021c3e79119000e05f40908b8c934326ec09d829f0cda19bc35186990d4a2d745c1887505322c4419789a090eb21d45ac4b838c1617e406f8518962327d426a87b10bae4292539c047023927d65ac8b1117a526ee14f89f514e626ec26485490a9a2e0c43a8b8f0cda19bc14c832f0f6226825c7ca73053e26ec26489f5170621d409d8175183a15342a484bd023210342fc8b91065e0a6433c867716ca2e3c37f4b9194e626ec26489f5170621d409d8175183a09442a68549097a0464103840d0bf2082497e87030e0a009c33f8b8f80a60dc45bc4b839376152426486a505fe02346384b798f621e624ddca7313ea0a7c4dd913f17a608141078209040e433461592eb18e126ee53989f5053e26ec43a8b7591a231c2588c205041e21d461590af093230f24ddc9f5053e26ea539c9f5053e002c12292d514e62c444ddc7ed13752c46102887517a601f440f820e94e727d414f800b048a132443a8a6f98e2291e360832522b527d609d8b59053e44fa25ac4b5183926ee0d08935926a0a9c1528be8926b300c1518bea90eb30241518bf4903f30f424c8c2a896b0a94604417596b20a9c5fa413b853e05d409d81a11dc231c2257c19103e9068635d930282eb04ec0ba829f103e1b4c0d0413b82ea0a7c40f84af0c0217e409d81a1099a21d209dc13b00de124c25789350c0217e408d84b4926b3b8498a84cb099e4c3c626413b88be027c09d417582ea307434c84af0c0217e408d8c23114621d62498093099e12d632a84b48ec71a94183826e896b080c98684b509eb246c11e897a896b081449644af97a612bc8ed8bc4895f05d45e4829f054212d20d0cbf5054230220bac17503c607bc14f86010c0e13d40d0869909764bd432f41a189ea05d40f78bd318be06846158205014a046c10784a1189906860d0817503c607bc30085f9040a4b4c97b84af0caa083c08882050ba22eec5c88227126913d608881a102ea0a7c27a86990da602845b286cc89eb05d40f181ef03d22f4c3b192d30c0e18042d38b9118be081461e8ba718562eec2b382270afa29ca25ac81f178506860488175834205d414f806d177601845df41a190ea0a7c0ba860b0c0217e4303811509ea26ec0d08bbb076a12d42d28cd713ea132c2eb851909264be498649f5840a083c08d8c4d16f230f225ac175053e21d427a8bbb022a081496b8c5f096a02ac107811b008a31342508c2a896b2dfc62f860b040618042fc8205096a12bc28c8655189a30ac27c8639148e29bc11d89f48343081c10281a1177526ee10382050346))))) (q (q (q (ReplayFast.packedGroup 6 0x201411553778ba64dda9beca4d07ae29629bdc5d10b8e2c925a2c6150c2618445a253798b7a29929bbc5c713c53eae9818faaa6eb174c3bb5373956e10bc5765371802e002c0b2536f82ee08b29b6c6850ce61d0a6e3d263106320c46064bbf818a1bb45df4d499a9208346e3536b9c8e21a47345369a4621bb49b3d31511e14d965f492710e8a146a82ecc0d20ba31029b1c33917454d8634c90808e7f1aa439f49bb806226ea9afc6a504e54d765eb82730d4a145a8c0d181167d4cee99d8a9ea68f039c0aa821a9eb34d1c5834dc19b8249c43ca439f885218747ac42e584ee0f5c172839ea6b70a54189807903e103a6316815501d14d662e18c0d0e9a4d529abd02926ab3ffc3bb5021a0420c529a9d05b181944a605f90848f0b1bac3c240e981d208725dcc74d1fcd2e8e16984270fc91e1639887849697112c5d191fc95af003400e8162869b417c95e8162850b1134142844b177244a41e242eda02e1e1484787e5069a0bb2568cad116961bb456b4ad18dd22b425c7c43b171d4d4621d8422a69f230438e51498d4a1bfa843c429210e4d021d0c3d307410e8e222914907454d3633e86830e114d2e2158c40a0eb4d0483a91dca10f0514843534982e6473a99cc623267122ce24f86b311654d1e1ef89e686bf0514399835ea68b1ae434452d58aa615ba909c44f25a92efe93190a1177d075e0eb87fca37311048dc48cf91c20f7c46751cf888a484a5ced2430312473c5ce43198d3e09c218ac31907fe0c528cbd19720994d0e371851aa6734ce48265341885218740a28212a3ef188c0a291f6a67f19b439f4d7780a235da99ec69b0e7d4cee58d83d1160d421e843835ea67323943e48c02a66f17f428c53358092011c1c14b218e9e2c82999c74d2663403c3cf532f8016057a6a1c4371a861e72996c04f07050536131814ca657112c1145327889608aa3b8c3d70ee145f68be8b1aa61b4c340218382a63b4c7487453238d361cf433c86cca64319ec35e8c75004d4c762e7872f1b3d4c564608716a61b0e0c981826ea6171a9438051d78efe475a0ccc1990326009a360c6c10d5d4b0e96187bc969b173c5a653078dc61e5a392c7250daa1cf24c9cded0b09075e3fb81d6932326444c98026a60b1d545fa85b90aa605cc9024357a6060d5c1c148d98896405480788d8a6070e0c3548386a5ff01ec0d34c51867a314297ec2d319114be630f86e90f15350e1c286a51a854bde020815e974723cc4058ba2a5eb428417852f3a01e3032975c63504714b7630e92dca5d313dc5f952e788920c5a96ec13f0b9e15d296dc7cd0ff14b5e09f88e6a5ab18d40ce8238a5a31b0c3ae52cf8ea2154c2db81770b114b36362875ca1cf439c04551cfa39e0f1a963d225145e0f1a8c5d18b1cd14b0e1bc905e8a0b14142f68570a5831ec484b47f58fea076a95fc61d257d27764ee8a9ea57f04fc10952a9831a4902942ca9f07c2279a814c4412051482609f9208a4fb19ec340870893bb0f5c1f089dc84d31aec134526f85fe0e12913c015052944a63a38169225140fe218903ea243112c890923096431d345905225867a0f0a90dd0f5163532062188c80a20b10c43119104a42b08d4039901ca3eb236c8f3d00f17e909a6366843304d1476e2f08fe684d309a434d8384a39f1b1403a8298a39b1adc3ae48e7886240fc40188e6a31f1574306518b9cb20a946675183889247f2762c36b0845338e78a8ce3054e3b128c0c6e9166145f61ec89e6a2f301bc35750458b7241128adc00b0529320681f9035026e32028a8d14d17cd44ee3878eb6985f10cc6178382895f0f94257512f88260c220a6c159070505260c784870b5500160a68005029144a65dd9121a02208a246ccbbb11b208a288cc255191944163c49075172943362f89224a173183c81e50a38efe0b742114eeb830e3baa084c6230862428c10941078212041a856c72f0b9e4852851d0752069428641987fea05b01e414c4fab8e7a0e1a776c15302b6009a703d01521e5360620c840b083e26ca6bfc41908160e12083c107004d35d60a880268e570d043954d43870a0e1c026826e95a31bac5684c8d867e009a645c2a1169d3226879844724dd321680b878a99031cb41c54c7585be0cb24d9d0551366108a638c04901f531b6617838a86cb10cc1b290a098c7012c23f431380de0a52172c403062502e605c82e498bf0b748be4c51889e108a621c0491a853106374927c985f106418448358a0a217441a4c23886a087a078c06501e13086224907e8ee311143b84c1d80b64b4260bc49f259d3056313922698230abc85c40d9801a0362606c4490f49302629a92a8980f090495f435d87ba0d72601c42922a12ffe21991f48e1b00e43864bfd8d3a460a5fcc0352251293e01d8d8093db04c452742018ba227b2094c20102511f8e10087e297ef10b45df4bf5888a3eaa5cac43117292d963548b6497e700f48c741a1856a0682187c069061d2fae03d92d68d7f12948e74179807605e22d0c6bf0b41228621c8c8c911f117c447406780ce2282183c6a5060d2e0e3538b8297d301446ba47bd8c5e486a162c2c50f792f762638e06917301f445c4bd780a242b25e4c44b202a403c5dd82290e8e05a42d44bc58c262f0e2a18640977f18849604bbd8a7a41fa5ddc44b0f452ee614291569757) (ReplayFast.packedGroup 6 0x9c6021827109ee13e41cb804d281e1a7c621940f048a2e121cbc4f909ee2e04a07817518dd09c602183b30fd6503c2fb8aab04e20e5c1ba81ed135e22840b0439787661faca07877b155e1cbc021940f07661fac8e38c77184e503c49e877f0efa105c20e824f0d3e1a2435d86b7078a304c64d8397152509c6a0783b30fd61dec557861b127a1f7c55184810efe1df42ff8417083a181412784d10d3e474434486bb0d6e0f142d28a930e5e2ab4222923a80870ecc3f5940f174a09c40218aab281e1dec557873f222d09c6a0784f709f22eb40ba8b7280870ecc3f58ba507721df43bd873d076612043ef940f0efe1df4207877b083a093c5d9838716da09c400980430d12135435a8bb08773503c207877b083a1a943549303175a2ecc27b8aab155e1cd454443b3877230b42d685b10902046c26b87df0ef62d9c63b920f0eda15943b38b0d183e31ec1ba83b298cb045c1104b758efa1b1496c43b3985a2ea40bc8861220e506c3be875b0eba15dc1d9913518152db65548aa50e6a2a1a5b3c6a928252d5e02691948b5b0ee45ba8c6087732d9c2648b570d3e503c98588dd0d9a1adc3ef940f186631946418c9500621a3c1dc886f212a16b45278c91238e2ec25b3c113281e1a7c36787df0bfe105c5cd8bda96af2d5c266941e96af1a7ca0793ff16ce1b4c36684c90d6e2d5c3b38b6ca7ff1a7ca0947df8fbe124ca0f46cf8d6a1b3a3f5d40f0c1217dc28c81750a2d1f7ea0e934527fd00165ea820d0386033c00287eb0fbd5076249811b2842508ca0e869f114630cc24a8c56a84712d47795421a68a124ca0786d3187d507ea0786d2a83b30b424a8c4e896b503c30485f7096a4fd428e4b758ef62dd463f5345a83a093c34f9344a83b44dc6394c638efe1df422f8c62860f0e0418351ab809a46aa968c77d25a11cfe3be877b06ee1cfaa0dc6bd18e54ffe24993fea8331d346504829905244d29a2c77f0efa117c9a25417825607840d354158ef61eaaa09c77d0ef61cf2a08c4ff2211503e160877b0f5631fa985c77f0ef64c2a89bc77f226d4c2e17f930aa7ff469c9ff4ae18e9a2b82a06cc3b09322dc24aec74d12b947363be91cca81726844f3940994ce08ec51f54078b2a2092a02c66d0eb5500e35e8712a8031dfc3be824f08ba1aac34453ff987e30b424c8b5aa7fb19c42ae53fb8466083a36ec6dd0c191d8e2a186e90ec54bf634f82c105fe09b20ebc13f03ae4afa7cdc5c70c2218fa7b5c0f925f9346621786eb0ec5341e11a820e8d2b00c4347847084bf00e434a825e853701b4020829a99fb33f47b58d069a23344468c8fa1093a3ee268cc49f094e3e6a688cd191a22126c68353f9a7f234640e68cbaa7f307540e48de699c7338c15282a119b937d61a983551be93dae7b584a51f4133f667e8d1909323dfa67ec497093e33f29fbc0e30a3531c61608c70a65300bc99453f585fa2fa2638c2fd18e144d635991349f9f00f412f4f43811e3f3c1aa8f42a65f005c9974a7f8dda29fa9f9c6230c76423481a5343915a1fec80b8b95262202fc9a144f386724d221fdc5c70e5e187c2a9926d115622b439390170ada1e1c3c183fb09e621629f8c257011d4fbe31b87b0a7db1ae424453eb8c6e4fa63d88b8e91eb0b4c47a8c0ca7cf16f431f4c8981f23222923d1dd0e6a491a9f2c07525894f8e225822c8b171d342c553e188922e829efc26b04da002c33686ae982f00bc60b40d9840603629b7c44326dd4f7634d91e0980f10a460345a180f616823d0c4450f4106ce03981b28ec718543b1528b80f64a2a9edc44515b5438e871863ea7b3165424753d7847e24b29eac38523360e0a9e9c42d04294f4613389f8a79f005400580eca79b49d455d53cb97ee2aea75fc1511d7d4f262298422a78f16cc593448f80f6123a114c2290c81318e36386888a2b145463143c1878216929e2c2e30dc12ac65588aa50b662a9a558c5c50b762ac2636cc6d08f14f0e9d88d12a78310dc3ce53bf8822101c1c24d3789fe34da9dec12f02bd4eee317879ca773377c1068d5498a3081462853b7a34e0bf428d53b588c61a1433d875d0b493bb6776821ea767118c342867b0eba16ba9d8cf7909323e729d7c6130c222cb275fc5591d7d3eae0c892248ab7156c7d553ad9de611dc84986a707114eae34d869f07094e7e9cf8478a75318543088b38a74f013c1c453a58c2e184c3088a4298db01446364a358e9e28d29d1c6130c2226329d0c437250e1e729cfc43502b6012c10d518f8c56145a1a0c33f083a0d048c74fff9ffe1de2131c26300a54e765298bf713fd4e6e06f80268ccf1a943334ebf867e3afa9ccd379047a4e5e2de8a3ca72b24a411e89169493185430b861114914e3e9c78a4c9aeb011c6ba53938ff62fda98bd31714714e465c18384a71f08f450449a1934226c412089fe934308fc4d0538d8d4611da631c6a318c53c760208d75015527e60ac8052900b174c4fc4229900a08a2179c2f3045127e62de85c713f13c460f9837503ed3b0e7618f1105420a9c66f4f119e220a8c6754ec39d963b0c1528cd89df33be468982a31e394e2e353873c98db10cc025804f18d94e262de85c716694e1e1e781f6a70b0cfc0a88134a707062c2ed85a6a70318543098a70991b41546468422a6ff19e4336873c9723038c5c8422b8c82)) (q (ReplayFast.packedGroup 6 0x117c46485ad13134ec424f84a51ec9261e24b8cf49193124c33d867311921b2c68948cd8ad60d644aa48c98ce619ec249845f119a125c46448cd8ce619ec249845d0d9633d2464c6cb19fd08a622182288c93114480e40698c92117403485ad1ce9192603486490b5a232424c8ccf02363a32464c0690b5a117c741464980d21924414c45f08ba39d424a8e828c9301a42d6c4930cf619cc365456387ca3eaa034c8cd00d2266432488290f02158c47389990ce61a142b5873d1d25158e4668069133219242d684310c4607f4012801b002600842a4899109be310446d88e50f9240fc2b1885880d320a4034856791922f3c5e889051d2d01a641485ad0a9a3a2c034820b004a004c2d6845f08ba153426980a502be1924414801b0ace242c32a83671b6218c40da81a31bf501a61058025002616b422f845d0a9a134c052815f014e13443248829130e159c485867b08be36c474081cd036a39946fd8d471dee3a3c72b868f00d21acc2e19175149d261e745864f1d45233641486230c8220a43d4d34f1161192641486490f021ea43f548658b8e1cbc9f9464990ca1fac22e86490c9e2f345e5904890cb117473948298b5a20a4432898708ba23344cc8bcd1cfe2f2c482c64d0c8e4122466c7810ce61a1439e845d0e5e39ea432c535130e188c43288ad11992196298845d0ff62e5405f901726221b8c28d909d131920a62d68987120a14c443288291332188c46688ad202e4c4422e87fb172a02fc371851b131923362d8863e905314c4414898c90cb24142d68865115a23344c489870b62188c96b899d0bb618fc487499d8e5e261c2d886230c7e26743a6876e9313261c29885dd10524b5c48449878a62117422f84d109a619ec339894090531894414498389fa39da49fc3e1127d250605386cc927b16f44cb493b8ba6242a482c4f909ee4412432c7fb202e40fc2b590348b5b26143978865130a1e04339868508ba40d447287c9207e1cf42d68e9e90cb21944c285770f0219ec33986850e7a1d6c397874d1d7121962d88865130610c44c389050ec62622482c5d9120a4b5c4c248c98ca22f944a04865919214c4432893d128224ec4c449418ca219143258be7209124f6298893b131219445f2493b8c4618fc9f988ad0ff640fc2b5898490cb2194464c62308ba20a43128989268618fa432c865131219443f548658a624fcc39789849053118422e92ab0a321b8c05f91048acf15942b381088fd7117473f43ab899a1b4a1d2c3ab07491f7e33686770e051f760a0813d14191d4e5458a07027e26f239fc06f0b3d1aa602e802f13f9143e21786eb0c2a1e221dcc68f0771130628784c11d311a963528df90afe3a1a352c57d0af6380a2d6c5690ace39ea287c50f0b5a389c1138d8e8b5b126c6b1450f9c56089c6c844c19d1a126c74144b5a71e2a7a1cbc4f5125909c626388c882eb1b5c8a286fe808700f4238400582ea09c40028c4b00865004a078d77096a306c1bb8c590ece0e5a25ac76b072f316c35b8c4e800b503c0028397229a0ece3698c7e872f010c25f8005229a31fa162c8ad20190016a0780431aee05d400291c706ee0b142a58ef3097e1304a00840f0bee307c3b58c7b17522d6c10f8bd5035207e436293f518162e0415289a2858b0b142a5817500863bcc25f8c60858b05d48a68c6a800b503c0218d7717d20b9c0ba82c50d562d5c8d384c1097e46ec276850f068e2ea463b8c6116b62e042b4802d00090b160ba8043234e12fc63b8c1f0eda31820bac043234a05d40214271808614c40bac4b52375010e021940f268a30fc34f86cd0d6a3112021c0430766313c02183b318ae1dfc8a040438efe010c8a080432266149c5c94043876605d402187eb18e61a7c1cb8c8309ee1a3c3ef940f18862e1c01b83b910ca21ac3ee87d704e22d8c02e80870a4e2e645f78c0f054a30948e88bb103862f6a138d40f0d3e310c5c386090bfe17dc30282c505ce044486380af019505d6616877f228230ca021c3b300861fac3bf877b02ea4524618417582ea010c616417580860ecc3f5940f0efe1df43bd824f0d3e05d461b86b70d122504374893c82eb503c3ef80430d3e19843a7874d10523012021c3b30fd6115c3ef940f0efe1df43bd824f008600ec0ba868f04e21a7c2d684f7155e24f449d91090d12218435686b50d6e1b9464a87490f6d16b6138869f02ea010c1d987eb281e504c3bd86a484e305d402183b30fd6503c13886a90b591a9662c856b15661ba455545ad989e31dc27b856b155509c60ba868f008600ec1d987eb08ae1f7ca07877f0efa1dec1278c4f09ee2abc49e893b22121b9434488610d5a1c4463987b722561af46058c7b0ea641ca0bac3b30fd61dfc3bd81752292314a0bac3b30fd62d9c021940f02ea13e4555856b2616321a0bac04307661fac5b3940f02ea15ac29b8aaa82eb503c64381751711010ea078043238e0ecc3f584810fbe1dec1388c590d4a1cfc5be85ad09aa29e22d6d40f238e31643bd8a890b5a314a544c69f0efe1dec37f473fa81e0ecc0ba873f18a529e6552872f15511cfe1d987eb09021f7ca07877b18860bf434f84d515522a8c3778a788d4b09c41d986a5022a2df2352c27107661fac021839718a6503c8e38c590ef616b627f8aaf0e5e2aaa1dcc03728210e5e3bf877b2291) (ReplayFast.packedGroup 6 0x175c009899b09a2191c3d588c904be2672010c7b10037004c053867b0ce61b345da4013a4fa24cc00d80131ebe49f448081cf1a59004e00987b08037004c93e87b11d6d004e499867b004a006c34284d10bae2ec43bd88c903461d6c0098647120a097c20d841504c20f1c4a48bb2802715345d8845f08ba13544998681002647ec2308b7b20e1004e31386590c0219ec34284d10bae1d6c012801b1192068c3bd845f08ba1354249801302be00844dd879926da2ecc4a483c9067a35e41c14bb3a4fa3ad24ddc67b0d0a1d6c339845f00261174204840720a60f1c4a48e871cfa334c7288e6f1b72017415389ba976313442eb87ab13350086268802104c1266e33d86850eb6266c3a68972975b17dc2ff8658804349f433986850c66232439e86590c5200848034933975a0fc433d867308be117436684d509ae1534499926b0bc124ce5d6845f08ba19ec33986cd09aa15343d8893312f52eb65d98bad0f6223243d54bad975a2ec42648bb5a4fa3fca5d8c45f08ba2ec25d9c45f08ba2ed45d98933a4fa24cc75b4bb588be11749f78bb392f615345d8c2c909a92eb616492de975316f431d4ba588924392114c5c724e905be0b782289733268c45b4b938c7643848784b89885a4afa5c3cd2305463c92551caa31ca52e164f68422970343849364b7d9a7a393c1758eac91eb112447a4b738dd630825b7d1e50a1d2d9e2938d6c8f8718543e1878896b7174c31f4b0d822a3552556c6ed18412aae0728518954b14dc61049fd8546282a4cdd27d2011266630d85530282491a4cbc44f04690d661ac8aa49137226c822498d822200224c2c9fd12c51926082864892bb10bc93f47c189f213dc69d446188c211743e049579fee3fe43b48f5692ab39cc69b8e8e92931d3c4ae49419eea3e2240fc81f16b124fe2168bbe9277158442a47c18c5a1f02414c8291d1924ce9eb8900923f247c4b949238c2618ec764896d115a251c80b8bab23ba254a389c0e3210a1c4a48fc48312c5247630b8611123d1fd695f813f0fe9246e241852a9227178475147eb89261faa488d3931159243e29a8968921702fc9e949098a6e433a47dc45f0c6a062c93593b291ef1874466c733208d22be9a091ff0ae1076e2e6808303b51fae2f3848c8f83038c28c47938a6e4322389c6810ce6118422e862d01c6147c4508700844710f411146658c5a4a9a2d6c74d20b62eea265c6352705097e3bd82030c5e4122034c5351d910086012801302be0084034891b04be09864a0892c84bf097c340867b1e4e1c4c6f9425f92f609044804069923625b409f89008043008403487eb0ad626140bcc5ad1d5501a6012801302be36ea010c069004a004c0af80211b760d6431586270b62183c46688f7121214c432188ad0ff62fdc0bc813f0ad623ec3c9843b260d05e647b85b10a62190c45687fb17ee22bc3e284cb09261e0422f890b129204f421d89550f2e1b8c3c9869302f22184433886b220e231c3e0873704be199439085e10aee098477492e119b924261ac862711ee18ac46684930f02117429a86431eee22b445786930ad605e43fd87c51216219c4358c0717ee231c3e0895512921cdc12f8721011e0986130893f26e923de4cc813f121d23364c6813f121100861ac80690c56189c012801302be183c22e891f11ee248c48e80210f2e1b8c6dd856b0f2614d47bb47938b6214c432188ad10f64842010c62b0ce6004c010905308761e4c21b891101da244c0a08dc31bde0bac698406988ba39fc012801302be01a4466891e80d30094009815f00d2266c466c56b1b75159622490e286b30d648248565119a2f9422e8c3904060814012801302be2ed42b58933123e08ec4854565881a1e6422e8c39040608142688c690aca24cc4cd891f133208f403448cd88ba0d648248c3908be311c1018205119a07ac5b78be509320e5c2ee820e919b117461c8bb50ad625b21acc41d081e001449d8359127a255c0028c0108ba30ec4668bb692af0014600845f1892105c22e81eb03c207b4a068c2917ce0d5468385db12ad24f61c581ed07090d661ac877b0e5e26021acc45d18761a4c002840f083a0094009835912aa0e2c1c2815f132e24f42bb845d18760014600803d08be312433d84630086218443591070f82097414f913518322dd48e485ae932f19ec342899714f31d6ca0c49578cf61a143ad941912ad24f622f8c4908ba30ec2078495281a319462e4359800a30040128013068e0d640b18bb69277117461d84d118d615944cc893b18d613444cc845f08c629e449e4aa588c2118c64e8c9f0c192a8e66a82a31cbd2a2680b91dc94f3169c0c893b4941b1e8c4d1d0e10c75200e40185ee933b24b40528941920208ec48d44d189a219ec339845f08ba250436548c98c4e1dec2308463119125062a6894109a523261028a0c89a3117c22e88c90a9a1342464c48d12c51b4631885a6891b268c53c849311921b44246899c94f31b4425084971192124c22f848d02363e5a246c67b0ce612324dec6290cad267622f845d1eca126c7b746d18da22324165845d137a26744644a0d8c661832503c451244127f64b4846712d926f622f84930cf619cc3658f9c9347046c46446d19192117c22e86d11f3a267608d8fb3092a3de2368c4930cf619cc368499192a6055c48d48c988ba))) (q (q (ReplayFast.packedGroup 6 0x3baa083c013020d1c5600989b28e27004c6c046c780264aea345c013250d1a26009922a8d0b004c92441b3802606ca33dc01316151826009914282cf004c0b3460580261a22013c013004d145e25192e889eb0164389441d809a35e2091cb7702450f2e2a9861b248d0f1e51783c705290ece1de85a68733075445942cd8d321c0215dc06f0576214a149cbf9223e46c2146c2b31df5068602d9328816b1df43bd938a8087505433d804318fe0a3462480b5000a30042ff860503421adc5ba91cd09ea30641c783b520e6169c4118293096235a48b2869918765034647849504b6317408b8b8a8343010c63f828d189202d42ff8605059a16942d78293073230ec24a81a08733335c5b8849d03410b366508399008631fc1468c49016a0f2c5e0841d18d60ecc15c82cd18322dc441089c3176d10765e08ca1082e107424f851716e230641e682cd073a2a521e5c04318fe0a3462480b51dee30643a79073104612c43048c6b093e0f2c5b84609816a079c2f14399873231fa27ac77d0d6e1d6a021cc7f00860e6664c86b50aee1df453c429398fe0b2405a40439932004c1498c7f051a312405a800518021dfc3be85ff0ef6181435a82c912722aa48bd8689193e1a2c34e8c3b008621bc89a8c191dee2dd42d74043807a425425880430e6a0972149cc7f016a0b24553428da26e32620d0c7ed18b902d605a8c2918fe473465087690c12327a05acc7f052609441cc8c4918c61b1c1468c29000a30040d08b71054e00bc20b841d0d361a7464f8c3b231a207486186bf18d602d49ec83c68733004c14982510efe1df463f86bb0d120ad427a4293871e30a40028c0103422dc4153802f082e107460c83c507861ee462490731046209c258917f231a305c64f8c6b0b2e1a12146cc29000a30040d08b71054e00bc20b841d051a0e3c1cc829318320f0c0cf807b189241cc41184b1231a327c342c8c318fd0a4e146877f0efa0a2403e829318922d4463f84f59852001460081a116e20a9c207841d0d361a749d58c9f281a0d545434399882e10741e28079078d0a366148005180206845b882a70efe1df42ff860509ea01f403c8c4917821a1465085af0732160c54a8b1f051a50345a8869d18fd1a163be92cc89eb13d4650868525a23122342c4f5194230646148005180206845b882a70efe1a14413830f0616500c64c468598321acc27a8ca11852001460081a116e20a9c017877d22fe305c6358685193e463440b87111dce2f042cb87650d7a3262342c77b0e4913d660c80551852001460081a116e20a9c017877f221e208c258918d193e1c5403d8c490d0a13d464c9141059d1c566148005180206845b882a7005e306402a910f104e45fc5e08713837a0212342d02f281918263be877b0d361cf228bc01304a21dfc3be849718fe30ec35d869d0d110f2e0028c010936125c62e8c7f1876229c9698b8b04b6323a0d0c11b18fe004c1e58c29000a30043bf877d081e1dec20e82cb03423064150893909ea328435b86890d364eac5b68c9e89eb105c20e8747078a440a0d0c115034213d21e5cc5d185200146008609082e17dc20e868518320a8463f82cb0e2630ec250849518d6312443683cb14a22f041e38ca1191e145c1cc84f715251c4e62e868518fe0b2c61480051802306415086090bee2f743898c6b0936312452881150a391c4e34e8c29000a30042078417083a20b48c48cd71ad20e0c6fa8bc1078e32841cc8a828d0b3b8464c467b853e0eca27acc8f18ba001460084210c12103c2fb851d17160c2427e82eb159104be097904b080e087a268c41908160e0a177c25705dd132e00980d52735123600980db20f1118e2318df7199606c46d744639b4a32b40d78cbe88bf26fc1ef8a8488bb1f743a94179900a05e21cbc00f22ed0d661ac83971aa613dc6a6439789fa13fc7b643599f6a356427c8f7a82f32cdc59d85b913cd0096606901121e5006e1f28eda8027004c0bc802508be118c00d84cb12e60d644bd867b0d0a1d6c3d885bd1771009622f8463002605e400d84cb12e60d644bd85b112da1d3429e8460803724b4976892d089605e41ac897b0026029422f845d0036176c26985310a921e944b488f1178a230427a80250e29006e0bc801b06b31344009401b92e625ec49685bd12f605e44b6801b24da18fc487871309e905e64b1848d002605e44bd85d912e61d3433d86850eb649f422f891f1f5d05e631b8963091a177c1ac801311f60e5c3d8817886b30d643f5897a86b3258c24680130bb20d623f5c01312da1c4c4b48619130a082c4b1848d0b6214fc93688ad0e4e248c4c0905f026e264439985748d03496c82f4673820a490a268c5dd09a1159e2d9874d08c3184431d933111550d664b98203002619ec34292b30eb6254c9b6896d0e9a1ccc64d8905201509864d18c0c84bf18d432440258dd21bb44c091f3128d006e9d1891d0a921182009c01312c600944bd84d10cf6004c33986cb00362f544148bd30c961914824401b804a25ec268801306b21dec46482610406097c482864500350d6633d80130ce61b2c012897b0f56134434285e30e7a18c426883590c96068e29d8fc2804b18dc3f5801312c500863d98eb68037134431392548027004c01084d124fa117c012801b0ace1eac3bd890502224c3a012c02109a2) (ReplayFast.packedGroup 6 0xcae35582bd16ad00ce0198ea883f7031c86d8ebc82f7046469f40f18a4e35ba035d0af1d0d00ce0fd84c3006605ec66940339b7201ac0fd80331d2a130c6b786d3005a015c14f82c9056a39bc72e8c0f010a03c4701886d0a4e3a1a019c4c3114e1fb469f8e6f00660eac6698c0f06560a7c1608e5106a60962195c69d09f907ee34e81fb0656334a25fc69d0657131c4518eb483f73a840358d6f1b72020402b802d039607ec195829f05920b047378e5106a6096474a84a7010e149c3e88e87096212b412e86910a26047212ccd6f00ae229c69f80850fa212c412c825b05ce031c9718eb486571a7425f8d6f1d2a149c60841fb9b723a840358d6f001607ec701807b1d0e0cac10c86cf8d3a12fe25f84fd8d9e3ad2195c49f00ae0a7c16482c11396149c7378e510fa23a5425888a714de1c3469f82eb018d07ee6dc8ea1039600b40358d6f00ae02040b481f306560a7c16482b51cde07ec72e432b81023a8403b8e510656397403f82a30d7212b44e08bfd094e3a52195cd6f0d7601f45fe8e870433149c74a4077810231c403b807f0d762ff408e4077895a469a035cdb9043201cc035807700ea380c6698e871cba06c40168c131ca213f47508c05093e306488d913484330864728832b1d4213f626182c10da50cae5f18be1043239448658e87179a39740288db90222334c01681cb093e0b041228c7101f60c640638d3f05ce0bec17a8c190fa21f3c3ed9107226a1a9460d8e9509fa3ad4065832b015a042c117877c98370b0425f86d29833016c043421984322fbc72e421998323a1c25682191d69306660b81131d29305e0888cd30546127408681a11a7e1f4475a84b1065646b412d80c69827044466982a3005e1a74005807300ee380c74393011d42130c23e4c11a1963a1a607c1d503923a844168db89817237475a45138a26031a603cee11d69301603980770d49300600590b497cf1854398910d21052f5621e93ba97a71a6c34c87948daf08cc11885f10dad2f461bb8edc82ff12940bf41a7801e002c0d34bcf937e293411d8a08905316cc414491f8482247a20ec005083923de0a288f6930f127c4c344f387a613ca5e6c00523391cfe0028c108d7b266c35e42bb899e0aea15bc2b70e7d2f2e0ef91aa87570b2c1d54bc18d2e3f3a210c4130841142e0028e48816f142c05b46f58dea317a172c44105c92efe36293208fbb4e34636441b886a1f721a0c41b06812ee617f93b68f0b109c3c24365800a0d92278c2a709e11c4e1e78ec2829b0fa40a6442188421c4a5dbd23f11552df630a86111565243e70388aa8e170d0c0c191568dcf1dec9a842558d0619f489c8eb7049e393c20386e70f1a3acc12a8e6d0e1624dc1648ea48e1719f414f8d471d491b9e37f8943049e393c3858ead16fa1b9c3768119021a04547488ea51ada3344151890f1cf21a345dac5271d09095612a824f079e0d541c2894e8e171a0c33e82512272396a011c54d0bba0d9a008c33112960ccc4a182d3122e10b40088929129610fc8114011922e07f44a5843f0d0619f4128801100461a1c227870b0eba2564814874f1e5223b43f2839106723d744a782c707d234ac47e81c302be37c25d9c697121d2ec605385e6974f1b347f94b8b86f20fb25bdc55d1a4d2dd612882550e8e1d3c3a6895912de064422683cc9323094412989908dff1a0c33e9139080e094c1278333065e2dd437f83090232039433e867504a22dec227894b126e256413b86cd1e412dee4a5892912ca03e429b8d928dff10fc37f86e316f6245c4be8b85a6224c544714b7b8dc61bf44b28b778a6e41fa5bac32f0666006400f80ef0216113c49b894b12b2303413b90208dff1a0c33a91f301d61bfa5b8d36724612db6129825517b22f6c2114b1f8a82083a585c11b0cb52b262a589c2955318cc11a4a93a11a4f9a543d0172535075e2e781d6844718bc1114a8381f249da53cc5d11fb129469ca8976835306a40e381d103a632b20d4c1a919d2071465a41a98352070c6e24a2f945e29440db81c31b4d29465178cb5035e3302517c1c703a206ec65449c38c4a47a24ddcccf1cb20a8c72649b38a82119c7b743a18eaa0e824cec99d136637642518dce9367126424e8dd0933b32c465784951965266e101877b087a41524c8c44d06590e8619c83a0930b14dc8f549818d72240a4bdc7911709110e0bb83d50ea2110c81c4973867a49024a3c0150016251a4b6c5030bda15ba4b4c6331041258e0b885bf05e5254e228810504612526399923a928f18cc3928101046524e607c91d2926716fc31f492da5e622aa491c7330ae1247e2df8ba68a47148c42a88ed0f3d24762338500915f10dc3cc42818c3a0a02149c54d0cb50a060a288ae84eb128c14940a1805e0a8c02d82750501025e0508097004d243e01884a300b64b2245dc68f094622ec88449058166011c0094901894a468a47dd01d0daf101c110466797d2199c28d46bd8c4e18cc21e821f108e4af46be82350166004a0b3c6bd212e1b5c0b348c980ee42d240dc057103522ce28d8bd7011d20a62a98586904318942a58658902f060c0c684ca8fd7012c28a847f066f1a9c3ce40b78db202dc275401380260cda3eec0131dd91ee600993a08eff004c88c477d802632323b2c0131ae91d4e0098f1c8333004c0cc47258026)) (q (ReplayFast.packedGroup 6 0x1eac00c8333174d00664be86830cea250c380807680234d340088425086e10ec21e894f1286245c0fe80190662252c60682d311e223cc3d0883d112625640bd92e7125203bc9099243046e03c200cc67d0cea093c49b86cd04ae3bfa008c77b269a19f400c8687003e00444cd80ad20aa2db410281c914a24c24089810b25422dd43ad8c92802310fc3d288f1107a004449481fb129605ec37f894283f74d3433e86750d0e0cc419389910d9a1d744ac874f1fe105ee07c812985a64b9a008c43f0f4a23c441e88ef109e095433e868708a2113c4a5875d12b21d3c17286ff0252250c0088b9102f6259437680c6839309441298205082a2e5c494832d01f2252a0e0c7c11a6905fe4a08fc282f71a0c33a8703066624da0a3c9550f82260a094c6ff0669048e6718f151d9e0a8c67840f585423c92078c91711fa25bc48f897681972e1c78240ad8bee17e482a408d8c2a47948ee408ba03e48f203ed09f0c1901de3758ffc80eb07040de8ccc80df0aa41e040598c561e7201ec5d722dd00ee3a691fd0b864d52019c4f9092a2fcc8cf80668027004c754402b8f1a2dfa009c01319a600ac26684bb1d2a3a1c29381111add00ae3698033002700ac73e80131cde00ec25284a3007a3a8201dc0131cde00ec72e802b1cfa016475a806f1b7201d48ea8e5080eb016c34b82a3024501be75a8059002639bc01d8e5d23a2394403782c9061901be0158e7d1d721afc035c86b0fae0682030c37725f9016675a8ea1002639bc01d8e5d00b239443f68e9505920a8c0158e7d0d6a018446e80c70da619bc28b84b710c20d2c7434059802639bc161869f181500f63f68e94802700ec72e805b005639f40188bdf054a00f472880590026208c413909522fe21cc60e808b1d4206b40e481bd1b72380c095886d21763a1c75c91350d2644248d784df0c32158444d4059807a39440158e7d0926126474386b90ec1004e01d8e5d054a016c0158e7d006245ac01e8e51005639f401880131d0e0164701886d00f63a8486086bf1d2a3ae4035868f018e4bf41c08db908da31c427c8d3e80d700ac73e9109149e13dc27c8db9018e0c1c69f4059807a394401d8e5d054a016c0158e7d072a09f41858eb5235a031c1dc8c711a7d004e01d8e5d054a016c0158e7d0062447401d8e5d054a41cc1c8830f06161fc401e8e51226a004c06391ad1d69004e02d802b1cfa00c41268bdf0d1e1a5488485530c32137c009889f0fa2422c60e85888027137c701824f005639f422a8bdf0aa611a430c889f211616245278db900de01343dd80ad01ea004c6b7403d80763974152802b1cfa00c401e80590fa242542588b53231a0b9c0358e951d721a6c173802b1cfa2fcc2768eb5011a031c1dc817a80df155409485ee80d700ac73e8bf309da145c06381471d69016601d8e5d00b600ac73e803d054a00c4044403d80763974152802b1cfa00c42498499094a3a1c75086b910da380c8188eb9231a20748bf84f480770ad403a8059180e334c0158e7d007a36e401d86bb17de35bc02b806b0fa24254258807d1cde01bc8c28e5080df0a9c49a406ba246021a02ccc0719a600f46dc81c9036239bc77b8e02807b01d401e86bb005639f402c8cd300d613242598ea11d0e1a9402e8ef7205a39bc03b817f21ae3ae2035c06b227e3a82035c03d0aee22e435d86a500de40b202cc03d0aee0aec266865f1d420a6c352403d80d647447288075007a334c26682b6807b00ac73e803d1dee380c02c807d10d61f5c89f8ea1094a06fc043407d805639f489f93dd1d421afc75c40759d2a01bc9f290a700e901ae369806b19a639bc5f0849301963a1c25b84b300fa429c750841d00ee39445f7802b1cfa0d3c75c8cd31d2a35bc02b890114161f4417390950a2e07ea065c06b19a639bc35d848100de4f94962902d052e35bc70191d9037a086426481f70b56273c07c89b880ef2f845f182a71ca2013407d831906420dac16c406f864a3ad2035c25100de0104962806b053604ac26684bb004e03fc74a807581e23a1a035c06f258a1aec8bc8edb00d6133425d8e9507563a1a035c06f258a2f842858e5105763a840158e7d065e01ac24084970b562a9c5878257159500ae754802b097e334a019c2cb19a500ae75480751c0600ac743807b219500ae0198ea904b239448e88e6f17c2013c03a8e030e7e3974152805b049a20b475081d5049e04dc5ef8457093e01dc6b78905002634fc056802b0002439c1cc87e70fa21f3c2bc87db0e2241cc1c983910fc646ec27680c9019610b4169840480ef09647288ea91d6a1ad416084c680eb00cc754882d1d42096472891d11cde2f840b483531d0e0a1c72e841d055e01d403b435380663aa441682591ca247447508e6f095a466c3b68eb884b300cc754882d1d420d4c74384ad232639748c88e03037e096460990be84b300cc75483531d0e464c72e82a3095a466c75c86b9005e13f474a8bfd04b20b241aa8e6e89fb00cc75483531d0e464c72e805b054612b48cd8eb9005e20b475084a701161f4425891c1231a0b2473743539d520d4c14f82a31cba2fbc35d8d6f098f2ff410c43539d520d4c72e8bef1ade149c74a82b50d9d0eae5f780f086a700cc754882d1d42127c02783531d2a229c5378d3f018e1a4417586a886a73aa42938c171add) (q (ReplayFast.packedGroup 6 0x1a9626e851c8d2b43cc574468b8f561962344c1bf1c091a1e8e1909311bd1a16232856c803310bc00c468187be2f9a33ec42b0ec519ee2278395016635f203bc0772485181629a91988b0f41a487444cb81f243cc8138984850b18541424481a1d242347cd445b8a7a3462142d25d211a2f0a0bec33d07c60a12084d32b02124c9a0a1c9111789048630b92ee82130844398805f2672413408488e50242050c3e4817d172a45743f7445988ea497a129c0ef247108662c382528423084410c86170902116c22c92b90589120610c82110c2e07f430284cb0901181610c8211047a24aa240c4811299132e22d84590422086495c8899048223fc4a9825f0ce605a44b884cb12b514be077852e8b0f155c39542198432084211cc635052e08e2283c6b70a0e1b322b7c30f2109141e34d869917a9115e33280e30c5a03a40a78456899b1d9c3d142198432171c4b5448d82ae3afc7a0830f031e02440f9446d81de115616990248433181448c8211091a25c42668455043211b490188f888db1154332821900d2241a10cc2190a0e185422c845b03fe2164455863b0cca14d4236898a8a0f199430a8507043602fc07085868a0f10d44938507126108660c592212472086420884070d09115609b896b08aa15bc44684010f9919be31a8547046619f447d44cd8c2a19ec4b8896b0a0e24ac4a88635086a19d45c88967099a088410d85f502b61a02266c615017e03842668944891b25fc1088919091a259c29a866f12d51236276848c8d07062c91092390822101c34182190d0b087c06d85f3026a151a341c155029e151a340c5470b12407414b8413017915be22d84590c363b9422ac45508b6186c2b7467d81a20a5a33dc45b08b207fc11f8d2e8ceb15640ca8153168119be309845508b219bc89485028cdf115422d887d11221a0232fc8f30f4917de0c1818d061d16262a386d6899b115422c84cc8b0f115422c8925099a24ba22bc221080e151c11888fb030e115c15b45478202151a2aad2430966151e07e80268a0f186c2aa44b382024762254c6151526420a22bc5fd0381107621e862f0fd6088c0278b8308fe1a8c5ea421192f21624254821108b6115c4b089710b6a107447f84b3125640cc4ad84450eaa141a20ec4a912e2107448c81fd0b12187409f8455042225842da845b0ade151c446441d8b1212a44b8821112c216d422a845b0416197c20e88990e4e15bc30c861b091b12344bf441d895225c42c4821112c216d422d8457083a161c495816902e618cc2fb465f8c52162409b814118462542259c4a912e2116c22b821112c2170425945f7932e256a2c4c21108b6115c2c4874d12c217042fb46058e9a116c22b85f78b0a163684588ef0f3d162625489948ac3152c1b3454788b6116442c44a98952084429d8960890b0e4c24287948953151c2d8821112c2115c22c84a910ee426c29545478c62151c91789668a8f1584495926b12b611142a345618c62112c917854712cd12a622a84570a7612a21c6c5a70d860e32240c45b08b212022aac45508b6477439a91148a8f115c22c8537236a1e9228bc85d1189144e60084788a1b175c01e850ba2b2196a140c7330501141e4c991fc8993215426444fd8a6e449227ad1150f15133692e86ef11c621fc28342118422115422d892b0a9a25ac26689190c5243148fd803d0b62251427a897f0c3610bc397911521d113d64b886291e4e115435e9085087a4abc22787eb0e9a1d7c3878f90899b0844495896b1e4e253422d845903fa1874240cfed18190a4e31986290cb10846149862708ae11642a68211007a25c491888ef11e2422c3e384f5044e14ba108c293099a259c2a684812462404c89088ed01de05a43fd84fd11fe02942468c15023a07cc4a280bf026e10b410844fd852615343138b4b007a25c227ac45b08ae1d342c644cd88ae116429b91b52461132e22d84570eaa1632264c8ed23f9131e314865485271eac14944bf8c4a151a149c481052512ee3749310890316c42eb85dd090212ec486446d8c3611b225dc45b08ae12ce3a684b30b0912364b392af123112062eb848d0e4e12042d8841d0967422c477923c890316c422a845b132a12044cf872f0c3615b2240c4810c3218744c792af124112362eb85b1113210744b844818b62115422d856f026e04fc82f892088db115422d84590e5e3f7444f441d88b6115c0b8858681430e74050441b9eae348c1528f24880b3e2424c8fa887ab1c74835923087830f641ea89d28757189c3ce41c1861e2d0c05e4147828e07021ccc14f061d0e56319819904690e4e286938c87231854783412f840604bc306436b822a0d5616f80bc86a7104482b434fa3e64abc3ef907086971a8436c8252802300444a340978022025a18cc011102d059e0088166861f0044246430d8022132a183c01108350b6600887b8858700443b242bb80221d4a0ccc01103310ade0088724855f00445df41078022041a14bc0110d8d0a1e008868a84fb0044344425980221a120d9c01103650956008867a84a7004430240278022009a032c065238909460288bd0849f487c56442198436087420385f1046907ee31492a083933bf478f82a31a3503c608a89ba815b425c3ca84370e8501de0779024803f10d45c840198dd614f430a901a80234d3433e86750022) (ReplayFast.packedGroup 6 0x2a5429e899b0966262c5748953065e064c561830f0032421459e4a958c26150c4cd85430c26299411f844b21c9266e2df899a952714d42b34581952616fc3098a6e8803137c3cf87a50a56160420088549527184c0978a3d0a8609040a18ba515860cbc5744a8fa4622992537c535133718ec455900f21361e7c3d284df133529460348ab68d031d34340498b8c6e05e44c54a4f8a6a1d5423049fba57a453c82f499b8a5610044cbc58110b1052e225814a8c7b1d349f0412f8c7a278431e812f132e08fc12f8a60932f04bc12f863d14c2174c29e92ed0c8526566018b008213413446d9015021108ae225822a92cb154442c4961916e2aea31ec63d0c6a1924097463d8c7a26c44b2863d12c226848f99085138a1bb405f899692c318f44f4899513c519be22691308c7b18f430985d30c7e19bc31d463d915a266c31e887b12c229a48f9908514a602fc93249eb866229324e7c0ff0206009a4e5c33d23ae1ec44e0c62f20e21f7c49d499b847e259231ec9a11382266c31e89ca933727044cd89a113972f144d088ad0ff64e724cdc12f089a27044d0863722a21ec44cd8be513960cf44e78437063f108c18f8eb6939f1c1475889cf0dda285a4e7c8ad202e1fec5fb84bb158d272e198899e93830cbc097463d9342184c5ad88ad0ff643d431e499f87e639c43a0c45f07b61d024cdc23f0c262d6a41fc893107d266607c9024932f48c47fd8c08932b1ba40ff85430c26137c91888ed08d721ec80b846a93270b4c22384df1c7d26462a18aac931f1714046498b8c261f5a4c1c535173125fe5fb80c525e91fd621687f492fb11249b14979890229aa4bbd091171125c6077860492c7454c6bd475b8ba617442e389ea8c1314dc3ad40d78c12035a302c4490c0923fe1518bb2839b14d48f541a9835207321bdc37b11fd0e56227839480eb06e403a45b98b7226621d0c445074111862d98460874305cc1d0414b847e258a01cc039029511760d6845c825f14f4097466f8cde08fc29a8a6092df277c1208a3692d7174c871493b886e0a1c3cc466f8a6a2782235d2111276442a097c46b0cde04bc5728a5512cb184c977446b825e19bc4b28613004a2982234c46b08d219aa4b2c66f17490b7616d82dd09d5250658e925d157523e62238940902f184c30889f08c7b4f2c518412f8c7a2d14097463d8c6e205c47c866f0c7a2b9451c861712c9259e5c48b2c8c7b184c097c8f90cde174c31e88ab201e49ac09749658ba624b431e4911827e2c0a47cc9c913c219bc3098ba4902f244405b45c98b92023233ac6350cea205c06d80d10a8e0a5c11948178c6a19d44138589052e151c47c466f8cde49ac40b823f14aa29842e9861304c1205e4f089c9102e26c24b0c85d14c5209e21a815b043519be31b8961048208fc3378a39162a29842e98911173202dc5a2466f92c2184c413812f91fa1e9205bc6350ef641c43179085257a02dc097866e922318d410187ad229a18bc842905f257a19bc0a9812f114e02dc488496193c2276430993771731256e9bb863a91f3407420988f911f5088e27493c4809309cc0268049044508e6948823892b3078c4dd4937808a11fa3dfc613126d08e690992270471028635880a08b571efc70e45578aae16aa029c1e303be014c073495589b2134c34e88dc8dab19c436a4239a426456c11c45578aae1d724a8c2db0179253e243807e854339a472682a11cb12536022914681eb03d47ab494b811e3cec1508f1881eb03d478241cd9cce32ac66581cd1999251e10390bc928b185430989f681af009c06b80bc9287112452a494181f208aa49bc5431749243e487900c926b2c5c58a846716251b0e36186b709b11f7623b86a70fb91b8637082d88fb34774846900c842308443ec493194c6295c9a089fe925f185c3088a3a925716a42d2818f1d8124a65928a3726822bfa1c6c18b0c6a0e348b64927808a013c0f94925809e0592490d1a7243a0c2248fc69d08fd24468d98bd4817702ec27543c18782244248cc5c715cd245e0cf8197004d24464ec83df15f924368b18b090e5e2c0a483c3d9151d24162f98ed08bcf179c7514901867a0f323abc7590eae2d422b8c72f0ae123fe0028ec491fb11249ed4405880a348a47cc5f50179231616e8308914f00742ac8d2690d7064400d40e7831e21aa06bc0d701cd228e93a8b1c913f104c90a8608820f18d4228901d046a0654083489b8b8e298a0a4c5db0291220e3a782e490ef1854439c7a90c7521762e3885c90db137c95b850090d70614013485d8a86184c39786e923ca442a416c3d923bd209e2e989a2902f111c07c86048fe3176c013809725691fbe29a8b8118191fb629a808c8fcf220c93647e38b8e2ce23ebcc0d0a86268a29cc5d10a7218ea3e6c67124a11f0600b800b02c51efe0d88dcc8f7720145a689fa8f73172c3bcc7330ef11ede14790588d7b114435e47b5860a35023d0c80512251d962e38ad281cf039c01342e1865a0b8438147638e9e2c623b0c74f15291d6e376871a8ea7111483f42158852085239fc5dd097d1c7682690190e391cae23a851a8e4b10e49a3466b8d7e19aa386c2f505f6108a380c74f15c11bfe37486eb159d1bbe09a80268d9f005c2ae421184221ed2335c2110cd51b1e10887b68d7f08443df46b584221eea0a3c14712a9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x97c3de414d8ef6049c09d843703ae06b416a862b17861bc413c8335029a1ef213ccc51248619cc05c41d78276049c13c8a3f085a1c5c0828451127e301c975816903ad301e58d8279147e10b44f38b3b02e6075e4f3917d03ae2cda49fc1270e2e04144f3921316761ec4602874d0b8640ec8ed4717824e04ec13c8a3f085a07f457582d3089224fc598862b17861b8c378870f180e2c6c07988bd0e2d301e21b877b18a202e49098c059676279c3d885c30bc23f8a13cc62f0cea2dbc25987bc8277049c13c8b070276300e12f89530ce62cec0b48b1b0eaa0ce422287a7066223bc99d907c849309241298b3a97fb11244e0c3e10075148612f9349167509e6583827907e6148454f47bb8b862032093cac514ce1eec09381ad05aa18ac5e186e316e11ef63af8b2100251eee53387bb160e0cc454f82570f62394c4348eaa8a43095c1ee936a824f2b144f38a6724362ff453389e70a421eec51f843714ce279c3d8817d166e049c942813f166239c46dd862b06f21e62290c33d086e080c31787bb089a475c5a58b3b0f621ef44e0893b0a421d64148837921a92ff64f38a670f62267c19887bb9ed62baa1fbc3f7209d0e6e2e187ba81e7403c41c839b01e52f0e21b92c0974f2f5c938851e9703029448ec54902390d7e47b921906bd222e2e08776910f1d1c435485587d207c2420c5411239012621e862f24d20122403d2cf100e4dba299cbf5110e14ca1c6c38d247120363a690032305053675f9221247210440a685468ea703f4051815103e10b5616a8b308b13095c76542d596ae0b5459f85891882236c807875314ce41745758a070ce62cec5fa8b1a8ea70b5459f8b570b121ba49404589885610c42178b07147e2eac56240d781c2151c2c4818701ad1c8e0aa821c85ab2d5c16a8723065e2e9c5754723958a1bb419a872314ce19cc58d85370ea51c8e9b48ac485ab2d5c16a832f16ae0b5457584490e46299c387880d16361ec43a784fd201203bc91c875e901b137c8f98a3f03fa49ac59d8b81166d1c8e48d8aea85ab0b541988aea85ab2b1437682d5147e25fc2168dc68cd7154c7f68bf485af03bc27e42d5a1fe09ee3d88bc284f30cc409dc7b12275049e51f8621158a25fc9e9813b0ff240ac58d40378a6e137c374861f03fe111c4c2852d110a222c1fc82d505ae21ec80b8855101a21043c9921125f208b418a80370d261c8c093827904f619aa1afc42906bd2f9e1cf91ff11ed2f8e4c98aea97c302440134bdf8a6e48425e8c0f913092f360b481f682a305440ac8026978b18bc81e8bc3a0e23f1c3de4bbf87121e34617497f958a031451f42818aa616dc140413b97ee1ffc419842d0ef61bb454f813b05de25fc58382d1086e19ba5d9c4671f1d2e1e7988cf5054e3b5a2c5c621170d15c62a985708a5f23bc478908b0f8e120c2c5858502d217b4297917096ef47d492e4b5793c2279c5ab8b771e4e27245d3c537174b41b46064b6d8e4e23da474d1fd11d22db25cbd23d0e9a17043b7c8ef0f8a1dba565c1ff0b6e154c5654b7793c214dc4d8844b09be449407c832f13912d5e4f38b7713c23c9c4e4844916ae27125cac0ed02392e1e062879296ef2ddc4f04b818c3213225bbc9c50dda14dc91689b09237112426f853716ed14ce26f85331235200e0fe8f8d0aa6200a5bbc0f92249220e478883d11de213c4414b7591c6410a4c9c537132525960ff896517912dbe21a8c2302a60c3c11044c98aa61322489c6ed12252db62db92d4922718844894b5b867a0e2a5abc6ed16ed2d4e2a6850c96a3004c8288ea6969b46ec184469b88761be434d879c96933dbc7d984a51a112d1637c83aa968713ac0994aa7934e278c0a289d28d73136c35c84d2922703145fb87ff10fe1e4a27ec4df09f9052e0b7812f02962cbc58a85bf1162154c596414b82de052c0978913048208fc5978a3914c216fc84292bd089e47cc068853d157e4ebc0cc863b0462254c45580ef15ca20e40944a6d93f6254a489c12f0c6e1ec42e98912829705bc097814b048208fc5978b4514c228e45998a6d162a2fd40b9875511de422c8228b2c94db16fc596853d0b7218ec58088ab1336403c5a149958a7a2dba4c5c53d04c125e6375853d203525ae94c88f2926714f461044a98a7a2e4a0a5cb4502de04bc31b8b2f126622ac8078bf502961ebc58a816f166605bc49988ab201e16fc4569017181a04bc31b850f157e2b944c5816f09522c020a5c12f02de052c59789331156403c5fa88ad16662c5480b87fb040a30342878a39132a2b9455f833d1c9610cc0028aa6829705bc097814b0c2a4e045a58b48829725ac0a5816f126622ac807897892d704bc0b78a6d089625aa458cbf502e622c24bcca7123fa0fd44bc46818b7e1a025a1cc0d15c926564ca8a389683120c589485190a24112587c89125b92b86086908495a70f8c9124acf88663142565d22310ad1e8631b87a089a30bd426848f98a6a23e2553d0170ff6320254ac2df0cdd266e08286490966254c2f885fd03260704183498b8406392c2f08c6a91631d549024581a0c222c20b7c5810c2604bc54a816f0a86266c58c898b15d219242f888b7114223b4561887b202e1bb492e8c0922522cf20b7c6130a8605bc2df814b0c7629648f388aa82df299458c823f02dd2a562c08613025e) (ReplayFast.packedGroup 6 0x23b480b91dd166d03ce0ba8ac501e603bc082845515d503ce5838ac500ca1ebc59f86eb01e62a7c1988aeb0e1e0b4c2248c0d192e0bb447640f380ca05d45838ac501e61ebc59f86eb053e095c17783350c92097c2f885fd05aa2e9c08d86a482eb2c1c0798175065e2bac13880ef022604440328b3f01d628fc3118a67088e0d743718ec708ca10aca058b3723ba1cd40a288db11c2405441c8891045a0c5c2ba8169080616c49c391f6885741d459b435d970a28fa138c17501e603ac51f8b0700ca2cfc13885310e3909c60ba832f15d6299c07c835d0dc603cc07580e5023a3b1c215940b17022ca429d8d9104e2364a215cd6d04e235aa1aec17501e603ac1978aeb01ca2c1c0328b3f0856019459f8a3f2622236c80a862314ce43cc80d940b0a762e045944175960e019459f8ac502ea0cc41ae8a9e85df019459f86eb017e038c30f82ee8d4b3c34784832526c2032a0baca6715d6111c5628065167e2c1c0ff86eb05a605d4176c42b05d9187e51f883316e90b56352811c82eb20ec946407785a601da0b6c7b51e0103ce58380f302da0cc454f416d81e62a7c1998b3100ca2cfc0328ad10c3d03ce43480f3065e2b12079c88b053e0b5407980650f5e05b47ad816d053e0b5407980650f5e05d47af416d853e05b230fc42b0c3e1e2446d900f181a2baa445c065230121a603282e715a21c143d788691e12095c5834869853e21a47f748238d6a344a3f4c40921bd1ef6007800b03551ed679182a31a3d1afe77e8f4f054e346a35acb490942129c67a463580e6434c5aa45af9b66368c0df8caa8b57013c23d40f381e62a7a1e3c00d001627d21cdc00d263105b60b682d48627027c049802682db06b41f940f387b62c1a061c12b2259019607993e900c90306948831302390196079832f0f6203043f481ad250a03cc03291f307360fc458d80c302da3c5431a8ef5253a0a5418980790b5e002c67893bd0b550e6e060888b0f6203cc03291f30fd20f1c93581ad250a24fc2f0839b166e3d3409f83791bcd0f1e03287b101e6222c21d877b18a20be43cb416d835a1d7c3a785e107363d2a0b5c3c70785030e5758b1b04ee2a7a032c7e9035a019406089dd07e21ec43de940b1ce1030619980f280cb03cc19787e9035a1ec43de940b111603cc19992851ce2299c51f8b3100ca0b443f480f308760be43cb83791b7604fc4bf40659ce22f9444580f3067a1fa421d877b0dce0ea41d283ad002638140b6816b068e10ec032879706f20ddc6dd83090362045466a40659cbe093417382ff0f6a394c06180c10d6a1afc411881d00ca2f047558aa317ba39fa4bfcc8915f10e6e0d6839a927f28a49ac8a4a911703cc197888a923b4e345a648f785ba1832445c7b10fd206b47ac80f30e1e3d7c19983f290a307dc1bc81f2906b063441a484f8306148241ac18304f90b96478883d11de213c172483180263e9c7c38fc1092a083a417c07903ed1fa607993e905a91ee692587b88f9b48e475f854685870adc2f985f1046a08cc20881010a8e0b0c09a47bda3e603ca342c61d0b6e154c8fe84c911da13743938685231d1de60f880a326191a96475898c874318745f388f70aa602fc44686a510b105ce1d0875502e621423aecaeb004a299a38bc83d08924a22317c759079918863e6875c8a5b149c79c427984f2073c0dc8cc484f333b40db8e18824f173c3bc40f381e606b416a862b024e09e4296867317862c6c3719367116d14b609380f3035a0b543158bc30dc62dc45334279866a2bac0938ac501e606b416a92af147e10b431580a317861b8c0b3c2d3204a03bc610931f1b8d049e0798b0702ce300c5338167160e2b1407981ad05aa4abc51f8127246223b44218279166d1486051903684f305143998363066212d2124d25f00f6134a0b3cb07158a03cc0d682d5255e28fc21681fd15d60b4c0b3844900ee2c6c19c91b90491059e5758a6724f62b1209dc11d01460cd2079c9e70276059c58d844501e6097c4a98b3b02d21d543d388ef2116411459b40f384f22c1c21b81671636111409d8ac5024e2bac169870f180a19d451f852103fa10b459880f30c5620bc5e186e324c608348be87b10f323d7c5c58df28a432b1451f883103ad09e60b38b1b0276279c1e983390a42059c58d8339158a109c2228aeb04f22cc49578a3f03fa13ee4be88ed116d09e656282d30dda09e484280bf1b8d09e65628a3f12fe07f427d41678276279c9358b3b04f210dc29686490be21ec4602874d0b86059c8ed4279827649ac59d84b313ce2c1c13c8b31255e28fc09e852d020a254c0b48193061a0f7c3a685c321e223bc3fb87c503b2222c040891d165114b609d926b0e1e301213ccac5160e109c4f386ed09be14dc13c8aeb14da28fc4bf813d0c42382213cc53709be2b14376844f05a6112429680ef0462064c1a68a3f12fe188441a81d7885a4a3a09dc9e7024e5024317843d172204ec13c8bc30fbe075a1a5c5531161075e58d843d0c5e45f43d8874f0f324b0c0eb427993ce2c6c58383d3087a18bc3d883ed0e9e1e641a781d78fd23d8209dc12713ce502421e8b91040604ec22689cb024e279ca04843d172209ea0a6c739069504ee562812713ce502421e8b9116622f8c5334127958a04ec21b81270ef6075c0d682d50c562f0c3788279029a)) (q (ReplayFast.packedGroup 6 0xbce0908a3b0c2204842f3893908962e8493a82f30e8e28c40b4801a8d431ac4350802d13951ac6350802d14d11a8652492ee8aaf0e14002836a89e31cbc51d437d8b8e2c5a1b9cd231eae0a9c782436b867a4aa40a8831f84122a52016c5e7005a02164a986490bfa041404d836b056d00b62f38953030e060432485ff0be211449108105040a18dc04283e903ce00b421b87b117863a8c3cc86a10e720da41bb8715216e1f7c551830d17022ac2016c5e712a602140ef81e70ce61144910875f002619242ff8105040a0c2c0d686370f5a33546b88dbb00ae00b418f836906ee0dcc85b8e5f15461ac43ea827e863f18dc3d68ea30ece3aea042c085086e179c4a981870c9217fc2f88451040a18dc18f81f902a20b7c1bf8b78863f021421b85e70c9217fc2f8895308a2488408282050c6e07843d88bc319aa39c43cc8dbb063e177c729849309e239fc25e85150239021619885e70c6e1eb4738867308a248843af8013010a1dac75140858bce18dc3d68cd5020a35c402b8e710ce61144910875f002619242ff895305860894102830b035a16c40f08dbb005a1da418f8e53054e2df453b8557010a18fc3e788ad0fc21fec4858702863f0df41b6831e8ed339c43b48eba86ff0dfc76949b78b8e2cb24d4c5c715811e864db85b313711d6e226828f1201179e2f3812f0f41179e4d4875b27de26a431b85e693534fbc2a4853d1d2d262616f80ff09ce035405e49878c2e184c4d44977a78626244c38cfe928b42c41964863a3764e9a402c49d1f39178602090f8824718dc2f088051fcd03ee20d80fb0245084e216861704251c0e6b88cd500ae218c6a045a78e064ff430645579422116c50243fb8aae169a0b7c56512fe14e4528816f0c6e1f0c5368945136227844f189e9247a1cbc1fd88ed12ee23ca536c9a120be04dc2bb88050c6e1f0c4d881ff088e4ebc4f089e309df48f447484c911e613bc8f1416f847e18dc3e1816f14c129462b285770c6e1784402870f1d39272e529842f13952856308863c916722cc4f047a18c6e1ec43d04229942a08a450d4a29a0c6143a506c09b17c10b163fd82c493bb05bc4f2431185a60c422e9c5d3134d272e2408a62931b185c3088a0292bb18543088a74910343b4107485d8dd625722b2c97f0a7221742b248778c22262a42ec87714ca08fc11e89e5147a213487f8b35165e217459e48778c6e22043d989dd131a21da01bc0f9006d21de4e5823d0c6e1ecc4ee8a410a7a21da4eec637086a2e4409781579d7e055c7a0848d01b6034418785db08f2039c048820f03e20fa4369854f02fd272e53489cb13fe14f44328a62939710d45c8899194c621745304881932222044c6c89b047a24e62e38a3a9103264444045658aca00944bf4643888e24e22b2c53912fe190c497889b0ac9190e321898d003e2eac42ac14b13c9190e4e586431ed62b0a321c8550c86111c9d493771271190e87f937725e622ac32149cb94ca26444d1898d9756263242acebf02ae3d0406d80d1061e039c04888550669190e29e86429347294c00c8a68932343fc4c6c01f025d25fe1778ad892b717143e64919867a10d40ab8f410bee1de23e6c6150a1e15148f246a5976e4f9a177c95b05de14e43528a55047a288421a8b91175624645288ae48d4b2464177895b0c2a18fc45690170f9a1e045d586a492ef1c9c56549718a7a2e624adc2ef0a72256c52a823d15da43fc510495b8a72295457682ef21fe24bc977493f934648f23e6ca21213a2b9a3e1c01f28151a965738aed26e6120229cc5390f861a9456c44a98b7a12a2352c18915b622dc47988930d4a2b9a3e1c53905df2b643e689c9003e288412086370ba60bbc3d98aed08621f0c3758ab70e1e43ac19985490da63fca177c9c90ba6007c51082410c2e18dc1778ab715ce25dc31f47cd939205bc5724753a34e35fa392c679267d14e63a9895b0f9a2ae406b87250ea6256c3e68ab901ae28b430b8c0d11e6224c31b870f0f6214e4875854915fd1f3660688f1107a24fc0948a2d01de185c91c8b050a7a1f324adc753181a23cc44988ed202e274c0a58971161218542878ab901d6256c51649718ea6274c0a58c0d11e6224c9578a2d0c2e256e120900c8e4b2c045168613128214d426f8c0d160a23b447892b904c21f1c392494192e248e249fc68308ae2c1458086130a6a09842d98b028ea71d4c31b87b103121c3c49f875f0ec6402249fc2c306ba16c4440c92f13151d8e3a6876288c3185c0fe85530b66118429185848bd3224c44085e90c7524ce3a68a0c9117250458a47538ea6222c4d389e3003e1fbc4f048b393222712445c14b0c6e222c3158bc30dc624ca445c14b003e290430a85d3131521a6476901721d228ea3e6c5bd1346460a3dac3d923e11d4e30b8c0d11e6224c29e895a8e57201431d47258af214aa38ec5350b7a2e4a31ec5bd0c79035e90188a10e4a053c2fa80d68ddf1bb494146a58a7a49b20c4c44f067a490c1f28189173a12cc3a9461f8f361b8c5de45758a9204042a3830d0e5510ae5228a3314861d5429e8460858740f47a080db01a20b0a1aec7cd02b21f340c5809b03e50bbe31586fd17850bb69f3924f11550b563aa8bf51bda2e7a138c44723f108b604d81e90ddd05d60479271116503ce079832f160e01945758b3f181a) (ReplayFast.packedGroup 6 0x2a4c03b845715c90156308806900ee14e43418457041608940d6801b20be4af4842841d0092053c06883990aaa151c15b805501221d7c118843f2712070416a83c30ec64f843d1824311da23cc409897d11261f4c5b48bfb186a18ec251802f010d070657481c115b509ee00d863704f50f0e3eb8abe85ab1f5c58a41c1949e2b9203bc64912a604142f885fd030e060418781c10e46009a034c06900ee0b54179cb2d166a48e450380ef0c0a2b9a16ac07700d24e9438e8b2c80ef01a49d282d500ed0bbe4c58af485ab0b5417982ef248649ac0778b2f0c0a2ba2177c01b05de07f41e183cb1586250455b43cb91fa4b6c7c643c3962a2afc27d8ae485e7006c17781fd140e2cbc56180c51f1a14d426f87f90ffe1fec42c887f115a217c2af863a85df14e45038b0485ab0b5400d82ef05e6006c17682ee85e72b944018ab685ab006c17789530ce605a416a8b1510062aea177c5390ce6118457e407780d24e9417782f3248649ac0778077148a181451340778b660f0c2b380770a6a2892179c069274a0bbc2e382f314661f5c50f43c394321f5c50942f3973214d451c42ef80d2281c3398a3d0b664e9429e863b115622b4807909b080210aa034c92f00d10bb66068b6d11d90ba62d983ca840316cc046406980d20bb4100924324d603bc17484490f4a23c4479883d112604a4179929685d32b9c2778ae8840314e4174820124724884077843f0f4a23cc81282d30a7a26a42f4420185d207f460688ed11e223cc3fd883d11260bbc1cf80bf040203bc094853d05e60982100cb81027614c410042ef958225f458b42e9885207f456d8ab715ce23f419c853d116e23b447887fb0fca23041cf82e90e350bb60348a3b0a7a285c510826105a616cc8128253147901a600d8a07010a254c0828673131205a40c38181056e0c3406f811d066214c40348b0315362cd458b833907a2473a034c0691156080631d90ed278d01a68078897116e0bb458c401b8036184430980690402052c4f842018036007c49740698036183c81e892e803701a400d812f0a7a1cac091c14b0a7a04bc45588ad201e426c42a840113c1006e1a3806902de18dc00d87c3020a254c12f898902460cc40cc80df0bca08043d886d31fb1037e06f8549013e0472091c34700d205bc00d86370f86097c3d8875f0ec6048a176cb411051055e45b8b1280d3055c00d83470a72254c0c081870ce6041404282c308a2488431b806913120c340a88b81023a209429887b105da18dc2ef863b1aba379c455820d0ebe18dc2ef8fe718ce365c7d08a350a52265a034c15700d20bb61a3853908a248849c44069868e055c29c867308a2254c0c386490be2041431b82ed0786108403482ee884325c455d43c392e22c72177c97116290bb63d8843717861e643ef90b10e721cec2108b6b0659055e0ab82ef05da16c4246937885db0f0c17782ed109a43fc0ab8581085e01a452d858714d5160652e898314e10f0e0ab8a5285df0d1c1e182ef003615944c5857727310f0e00d8157078626242c0833d07ca18aa2c0c5810786006c0ab86370f62187c1f4863d041e1b4c53c463d8a9218dc3d8889b0a7a3ee230fc33126fa226c7a6458182ae187c1f285808c3f0f0c4c4801b02ae187c19e862b86624aa40a8938f0c6e1ec4315820f0da615146f58fc3023227fc1068d608c574aa42268989014a15240f881830632009c5c084750646146c1e28dbd0835187e0ab85818b6225c452c43c38036055c31b92f1262e226c1e145638f7a4f3c85580ec88c31d3c2308bf489df14f42b3446191de422c23041578036160400f84ef047e055c4e289e113d2278c097842f13ba022e397808a82af160427782ed0c6e1eb400d8225003e1c140ab87630ebe158c0638ac10dd62ce22b1c70508961d8c3af87a3018e23b480b888b0ac61bfc59e4581803608f431b822525e213bc520842f068e16042b284f10115160631b822500364bc411e84ef148210bca058869116e48f45dd8a31110e28f22b1c17705a913be00d823f03fe158c00f905f21fe04dc4f0812f13c64ddc4ee844b09dd158e00d823d127218dc11292f10f62112c11284370786187c98b450f8a7a0f521e1c6ed0a86160431d401b868e006c29c85650786158c4ae857726f2143c31f4563868e006c2b285bd068e179c1e18563217229222b1c01b0c550f0e1a3801b0aca14e42b183c305de179c87f8a151405158e2f390ff125e158a315c64305dd158e1a3801b05de15941e185e721fe15dc9cb86428a1f22ac807918305dd0f0e30b83470036159431e82ee8523111427e402d967a05dc58e401b803600b41488229939629a200dc01b04524e22176c3e5123108a600d85b10bce1234114401b80360f0c148856305d90f0e1e1801b8522179c9d4863f115622b480a901708962e84995874702d2006c28788a287870a441e145638c2a184456a43c38bce4ea422593cd110e2e82148c5e721fe08a601682910452294a179c5bd0ec908a614889a904510bb63528ac2845304841488a1b0c22179c2258ba105da08a43a3886b14390a4601682f313fe00b4179889b005a0bcc4c686a10d6218fc45588ad112e1fec5fb8a630bce00b422683e5067a10dc31b87b114c21e6c31586f112760a441e1856302d24ac453246b185e600b44c6927514b1))) (q (q (ReplayFast.packedGroup 6 0x28e412188130fa6012406b832f1442137c309822b035a1c3c60686050fae23c447980ef0f8e490c91c852b146228f42be8579090615ec19c8857146e0e8c052827700022d7a16ac545131d000e02480eb05aa13b402480eb00050dae1f2836a890b04bc42a44818c32210222dca2f0b5d11468e1891c824f0f7c09344438c3615c2215c61b242d033627b80cc8623110418844298c3a4822210c5b10d690f2e002870c873f14f45ab437d902e2d5a1b1c14b130d0626339818882df0d1c0b7414b835a052a175c207114d033e25e8484819b00c445d400380920cbc11280e5050a1e0417381ad0c6e1ebc387824310221f6c6b280cf00060332142c2850c2e0ae4024832f15ca30344798893136e4a5a15cc27b0a7a01241978aed0c6e1ebc3878c0d21d623cc2a48893165643b459c42859472012413d832f145614f45d2427ba7d60122115c32f0a71050e2a1814282134a8c084422989a6260426d42158c2e12a20a1c5bd127d04864d788eb03f1043e3de81f081d30f744064087847a048203bd37103ee015609581aa8093006c0248ab9158226a403b8abf01d21fb4563404980aa021c024807727124dec10a810f050a1f8a02ac04900ee006c31b93af042a050c383890d1d3e01542ed863f115a21ec393901724ba2cac29f82ea80ab050c024821500ee4ebc02a863f045222b480b925d0455050e10a8077275e021c024801b20be421409b80bf04f6043c31f88ad10f61c9c0a1839f1649050e0a18aff0dda150c399850484f7021c03b8215275e012402a801b0c7e22ac4569015201e210c393827b166a48f4531427ba0be04dc15c88cd0e6629941b1869506622a7210ac087009201dc00d8b01165a109c240827a809301dc00d863700921e0410a804900ee006c31b8b010e621e0438287b30dd61c1c800404980ee006c31b837d00920852175cb391612119c39987070ada17b4281850105d61eb47ca8bd71e1d01261be804900ee021c02a9085021e4dec05f820f073f184c29f863b115a21ec932437d80ee021c13dc27b16650bbe39983dd0f720d8a115cb3d04562ce215cca57160a08ae5db92068093006c02a808700ee012431b80e9042b1c143d986ed039b1c1c4869000809318dc5308b0116662cbc024905f210a4ebc596813707321ccc4668091111a225442587cb08860d8c58a8a990bee0f9c144852115c20b3c03f84b70bbd05260c89036821f417c842839901224af406880e7029e10742ed81490fe2121c26984d7021e141c15c894e8287184c29f84670b8a050c456863a828721ec393896c81d301dc13d808680ef021c00d92af275201dc0748ab9158e1f6456040e980ee021c957805501d2006410a8a6881d3021c03b92af039a2e442058665029e03a4071801b0c6e273c5c0822b0662050c29889af05de263c55082570f66394a03bc08701d219940a780e31722102c02a837d15824abc563801b157247744728893073e08ac4e7853d00ed0df62148421010e4abc00c842a80ef021c03b91dd11ca224c02a92af08a24ea43328137131e023410783cb066a0f3c1f3921706f911462988549041e263c177442ba7522bb43f18450885301540438b91081619940a780e9255e038c4e7822b0a6228a42988b390f520e7a210c087255e01544d143cb810e03a4332814f139e038c05292af0c5a015400d86370c7616c40fb8b5509ce14749ae90a90f663d0a1cfc5310a922202115c06317c204720e6cb3908b62b02043c53d079607341cf8617010e03bc11543cb80aa07341cf8617003614f432088ad0ff624c21e1c12b02c907361cf80550c6e4bc430b808701de0f0c98b80c50dda07348a5879287870154043839f047a03bc31b92f108aa295429e801b0796015429e820f0ba20f0a200c16503e10f467dd8f6f09fe35521cfc05505ab143c4ff42c5966623e457642159ed62bb20a1c45b165504ee91987f8810f04ec043892f00aa050c10a8a628287171c497801b07a2050c10ac90f15cd050e31f88ad0ff6050c9a08213921e25fa0a1c90f144104ee04382150276084c51d8ac102862cb2109c92f003624e4162821308410856043892f02760b5451d801b1606403429e88ad0ff608549bd80bf08010b562e3813b925e021c00d805525de0f42043c055003618dc97882d5085608f4531808714aa303421488ed11e64c5c3fd8893073e02fc09d8b810a622202043c055085608f4531801b05aa18dc978848d0c72171410783cb262e03143768f8d010e1ffa246c53d078510ae31b805525e227fc2158461a4f62882215c05513fe112c31b92f108561bbc98b442b9476015400d84610c721714215446180aa24bc4b5823088a3111c94b883f251910ae1e5820e88533e3485081d688434d0455c421397ee084c5968145160110062a4833108010f464978a5707a21fec45692968797152419883ca88032b0454d817584ae05d21e8c9ff2682298a1cfc9ff073e298a1e5c2d50c6e4bc49b293f1271d0f0e497887285df006c5818b0912b62ae216aca57047a28b2118d23113fd07062dd87cc810f21fc604407780322b02034cc0d150e23b202ac0690d06115c03b805527124ebc57387d71659015603480770d06115c02a808703821fbc30885c705dd07060348055010e16cc43b408780ee14e422b8683010e2bd49228afa810f) (ReplayFast.packedGroup 6 0x18948dd849308ee11e48e19041271a19b4005804500d6000459f8629148218945998ac7010e03146ac406b865e0ccc14c8ef9154101260008b3f0c9e2ce43128b3308ce3dfa016c89d167200b44f48171256100b60008b39167e227405285dd25622ce4225857702d200b40fb83e5079e24343a68048805f332c7238e55059e01ac730829f005e0b3c6658e471caa01ac730849d05e500be3598ccb00ba391c0178bc701121f443e784b10e2209fc839830b08820df473691ad1cd61a44880825d22be0ce45d1883a86fb149c179c2f31cc901ae24c837d00d62fca1bec29f09321a5c359805d005e2f1c1be8711220e09fc83991350882022435487d105a64254258847104ba154c2f784270672216a1bec4990f9e0682179d2cb1cd90ba63148c2284c3000459d800105d22c6c0328b07147e111413042e9800201945838a3f0ce62bac22482618002465c59f4241904a42d4771937103e508fe3128560804715342ee850b004508ae3128aaa81e7000407941c1800201947788c150e5a16c440641798e0a2ccc59c80871656119c73b416f82de3f547a9876b1fe905be7a28fd70eda3d520b1c6ed14c1052e41184211692128c7bc412f825e2acc3988a8a825f1cbc3998a8c824718c42ec92a481d700043ae408d96662ce4595808d0906119c7b140e192ee3b0c54b408d965616d459c4087958e1bb45994069a3661c22024c5b70ee5006e37586e9159900660008b2080071bac3748abe8003006400082f300060904105863701c2502a00cc00105e6000c120820b009200649a989c88033000c00082f30482006c070801880370bcc001824100020064091816f010e07f431b89e913921ec44f28449181a2e3c93588ed0456276200cc2f304162682001c0030002023417986372816269c0978a2d0032288412f8681147900660468003025e01a4516400382f2052c07580030032023430a8b9104be109400d89791585006e0bc814b01d6006c00c808d0c2a0e440b189951571058e0468179029603ac00c80030cca254c09581050b72006c000808d1582058c0e080df164905e600180190002038612f812313c9000e0bc8087003203ac29c808d0f0218dc3d780030a6217240704179803214e4000808d05d2272200cc08701d60004046861505e605e411f801914a505e64d8885d138903865608b7315cd02360468a41011a0bcc31b8001134e174ca05812f145a038451884f3147a097c510892d181a23b40bc8a1712fa17ac94b4179a7d6021a070c2f30c6e0004a0580870ba649ac2598a3d0a7a03844c48953020a066406f896f216a120c31b87b10bca3e82070ca21125e0982046c08d05e618dc3d78001010e2e4400f80e113d203ac2128b09158e14f40bc8b1d09e60ce459e825f15da1c3c64b88f482f3021c179800101c2199409b80eb158e007c5848b91084a27a431b926b02f24ea431d8261115622b4576900f10860cc43d28aa107fa0df2097c001025e05ba1cfc72d08510e462df812286fb0f6c9494363a662232a0bac29f02e90bce00085e685d330344768a8913c50b5e47991fc81c303844f442d58e8a26bc10e42c5a55e47cc5e242b99722502a142cbd1204e09c2129caa7122204f40a08a3a8487285c5168257141108f63de8926845727244e99363138908560c18814840317b429541438dfa3b1a091c001024614e44e9812f865e006a091c12f010e00040918665026e0ba44f1412f810e000409192af13d1048e10a8001134d038611f8a68811b4abc043404982de012411e89a4810f021c000814b13c2184c0a18484810f0384197801b010e00040a5820112a627ec4e9814b073e04bc091814b073e04bc4f189e50b6602344f44201829600044d84123840227ca070c00102960124043812f06fa03844da87a10fae26aa070c001024600040b7812f0296480c8f980e1114204dc4f089e50be208ac07786d7203a453c22781a68403052c4f8820113ed02360468ec9138d08ae11582e90c0a2732115c60513a1048e0a588b31391021e000812f0296279400083630296048c1cf8ba8809305bc29c89ac80071c3c875400180920cbc00180870001000e02480030456090c2b2422b8456295a001c001050a000c121825308920b12121c2150001000e14280010486000c129ca5526a629a2001c00100064934826400385722cf41298002858b2bb4574853d072249ac4328b16850b1e04000820b050a0b1421f894324420b542248ae885ab16f430b8a6e858b090c00080490c6e1ec45c7853d0c2e1e94479889324da18ec179889a84f70b5c91c4243800216f430b853d1265084e3a6876080072bb43028b3280030124000800301ae03844508bab065e10e48f9821b01d6183c09b824304260b5433e82c48487295c534867d14c1000e024832f144200043df8c0d147223cc13d889314924032000c0030002090c23581ff009247cc0708bab065e2284307843904360e8c09b82d5090e12349a588db21362f42246c54316721f9c5e844878a862bb457386e92696023446d88e310fe21b216ac63716662cb439a82e905aa2cbc59185db0f661c1c4db8fe488d7000c0008049048647cc4c88a6887472c0452b8b09160625fc37481ff0a86137c5e8846b1109090e00089ff00064c5c024891b065e2882000c04901ae089400181ad0a7a)) (q (ReplayFast.packedGroup 6 0x5844e48adb15b205cc574814107a60fb42e7874f1b8a165c6e540db9e4e1c3c06d8011206618cc13d86250a96115c39f92a1216a1d7c2878553020e2b74511875503fa18747e585231f5d143e3af8af10e02111629d8fca84f709ec7938ae484f740cc7938adb1e4e1c3c29b844501b63c9c287827b15d1143e26f86190a6619ac571854d18a9036e793850f20662b7c22280db15ee176491c823f01de13f4579450f80463c9c57745078a96194a05cc20518a2183418e86df01710fde3a784450e5e1ed485683f71195141619e85572451036e3a680da880345e441786ae812f009c04b818d0801140e28387b68a030dac5a344fba6ce43c2277d2fb03de207a273c66f0f7a1df2272cd9f0f0512fe13c8e6c890f3a44238cd0d036e38ba235c0131a56073c7ae4275854609d2221c3a301d706b423883df05de0cf423583cf000200b43d680eb088612fc100848711b6403c60684d7866205e225fc99b2275121e81a90430e5a2ffc16b4443800200b40e281d324d61094999888d088610e2075c42107be0bbc0d6846b08e2121c0be80ea890f00043d683df05de06b423581cf03a6121c00f8333090a1c147ef8bb11a5108661328218897b03749e84147841e051a25ac17904ef09dc22044a98da6032c25a8eaa845b078c116424d8ab64e12030c29f1d220fbc727869f049a19a472d82a51cda47446db81cb1d3a11bc73c868f0d263ab40308eb287df0a8c72d8bef095235b474e8599096e2ed2126c29f1d221a7c3348e5b054a0934736834723a231c497e826d1aee36dc0a3851b05f6050409e821b1485093634f81ad053e09341528e6d23a236dc0e581b11d3a38048938e850d6611bc73c83ef00e62d9a1f7cc711a7a47446db869f17b213e4884886110ce441c46392e10aee27b436691a90cf219dc00984bd1d660ddc5b283ef267a0bd41d686e6897b15ac39087370d8e1e043728ead05fe0b32254c1d5037e39b477b8e00807315a401c40658ef604cc9e0400180020192246c00116ad121e0009408890b00045684471800245f2235c001250911060008b1a8873000459b44298002292a212c0011675091e00082468843000453343a38002279a1c8c00112e90df60008b3e8673000459842f380022ca2177c001160d0b5e0008ac48563000453e425d80022a7a110c001156908060008a3e83b70004507417980022baa0bac6d520f5036e24185c10a76036a059c3f308be11745e78dae810f135432884d680d700045ab823b0a6e2982024c1cb1b75011e66a86891d4500b60008b3f005a2cac02480b3167a176459c89e900d605e40ba8a6904762904023854b0ca22ccc38280870d0e2eca0bac001167e01240598b3d0bb205d44f4417980022cfc02480b3167a17644f4806b23f6290411d8a6902eb49ac58e83d91e4e2bb42d8874f26ad01ae0008b3f009202cc59e8b3902ea47ec52085d913d204fc0168b2b02f21fcc0358333154105e60ba900f065e30345764175800200b459f80b3167a1eac318882102f2049e8208eaa820f120c29d8f988167000459f80b314d23c9c57680490b6200b4595874d0a5e460a059c02d165614ec24180490b62112c3a680da809300b45958049167a170402480b281b71e9c47788f121161f1c100858481672cf43d5874d1fc640ec7f3406b87c2076a024c001167e18c40168b2b16721eac32b80490b9601aa024c02d16562ce42e58001167e1eac32d802d0c62195c0248b2a811b175c31884be805b000459f8b53005a000459f854d0c661a2c0008b3f0a9a02cc52081fd1e4e2bb459e8b390c4a2ccc22492ac805b00b45344047811a00042498b3f23f6011c31480e3003e14ec06d921d2152146427282cd121a3efa06dc00101c62cfc00f8b0923f62b1c0ba8aa1016629a4314851d09ba0cc4576844705a638fa046c001167e47ec5638b330926011c23c8b3908ce150437687051ee100b659e844b005a0b5a023c001016629a459f8629001a003c0058047167a0234595830f013e0c1c46f8b09009e01340aa89e9072e05c4486870707be38c46998e251c36331c70884f907e623fc1588e14811b00040468493008e002c0078b3f061e237c0aa85e2811b00042498047167a002c0078b3f0c520c3c32a90b511be17f402785190119011e0008b3f0c5218c432a8001167e011c0ad82e8808f000459f8b390bae2cac2ec89e9161224343838141008e041c0008b3f01b62cac005804f0082049c6878cfb092a347c85f8d04824f06dc74984a31cf5041e6d58e31009e010471284a3198d011e0008b3f0bb227a459c8b090bae2cac0008141001a02cc59f81070082011c4008ac705de2a8408e833116a9041e00080db167d02ce0008b3f0166041c06dc0db11bd041e0008b3f0c5202cc006800b060e4314319804f008205540238707108e101c11a8169020e2ce459e89e91612049c46588972561041e0008b3f24d600f42ca83ed078224345958f3519ca3cfa059c001167e43142d8862901662cf4935810725422c7457689e907b211043a787730cea2432059c00101662cfc86285b10c6615dc59c8553044235f411a81e1036508860008b3f0c52101c2278221163a22c44f4814f00220c3a059c001167e18cc31488df05d2087c33d8b09080e08dc58e823501660adc14b89e909e62cf2035c001167e) (q (ReplayFast.packedGroup 6 0x66e114811c832b10ec37988c482af0d9c4fa4135876a2d42083c41f11ed03a6074819b0346189c0ab813502364a84052809b020e06540f582c2832b041c0cd81a30c4e055c21d811b02220454052809b01220ccc19783d304c217ec3008951141a1dfc15d938503060e0c22983ca820f066c0888115023607bc0ca826112a103a60cd81a30c4e055c19980a50da6046c088811504b20244197810701d20fac0f783d304c217ec4a88a0d068608b2083c0a525420a0404d8165025607ac38782410982041c53241578236055c1b340e9813602940d1843b00b20ccc0cd86d30236189c9508111022a03a40f2821d104a09843ce895124c228348df8183028f1d8c41840e9813602940d1843b00b2066c08d8627254204d412c81f50b6203a202cd21d08f2461c02c40e9850210ec08d811506660cbc0a180e90e5a0eac3718147165a1ccc5804147828e0b92140ca37164a083c593828115fd051e225854120fd03a636981470f1a03a418782b681d32b8c54b8b2701d22bfa187c5411f7d0b9652f8a550a823082161c3330876045408d84d1177e24845c68bb927821cb40a3c6d303b2051c59141d983b20ade5308b97165d068e0cd8111022a046c05283330da61eac32d81ef03d607941488951056210cc0d142b18e0e24347fb42918bea35ca13ec625104243342fe921e84c317d4888424d94c22b945978a831629088648292a0843b0c0c17c80a50086044408a809b065e08842fa85f912a2283415b821c84430c0c17c80a50086066c088811502360cbc1b386550bfa18044a88a0d043b060c09893c883b7189499b922e83b315041e841a381360244506877f049904d60cd811b0cb607940f58111022a189c21d8659212e1e642fd85fd0df20be405e8a0d026a4e141a287428337029419980110da6000408d80a50f663f0c755853b041d06565068ebf013602443bf811b014a0ccc11681ef0da617cc2fd865500021ecc1798ee31f863f6424d8fa882e71b8c1d541098b5a042209ec54d0bba0f4a042d2af0f5501b6959801f0919018e31388ae807f03cc000801102521ebc01f870f00c6007c03682d700020df40b9820080db1c3c00087af0a763f34199811b1a5a0e8c041825c80c7153c0ec403f807e00043d78129066219244a9825f0be220947d880631a5a045414d821d0335018e24f849d1fc63fcc89f8fcc807f0cbc4a986490bfa17c483b80010f5e0044094908100c601b419890670156011401f851f0a9e068a031c33112a619242d080010f5e00440949067080a2fa40318d110a62153c00f8325019608840ed90650561018e12f85e4802304a4008800100c604f40c482c3032a1c3c197808512a6061c0f387af0662419c360841b0442076c0b982b0832b04a400880010f5e065408981d98a763f320cdceb71f6237cc6b2820d090610a20cac0112472177c03141578122026c0f281eb022a044412a413d802203ca06bcd1d1f4a12647c14063825200440008063140e062c91c838d0f5e1c3c08080fd0ab23f8c50680271a5a249c2528f9280c704a400880010f5e018c13080d708ae1214382854f0a763f22031c01100021ebc0948189027a055c0ca811b03f207dc0958159030e209415b8547061a33f4031919b0ea5065600880010f5e04a40ca80851dc61c3c7e68fe309363ec20abc01100021ebc0c4813d0252153c0ab80a3032b344441281f682af04a4008853b0a9e00043d78fc30252004429d854f00021ebc8338fcc827b0fa43af80190da63fe2008c13d02ae00448198f2702521c3c85a875f0ec63fc47d786d32082028c7c884991a55055e8198f27025218942a592a10e1e1d7c29d87631f9504f62ec834a825310ac0b482f3016e11240ab844f1afa03bc1f682f3089e35f4077903313be02dc224823f0b62010c3d288ed11de23c442187f7107a04a455e91fb066628dc54b8315062e0b441fc8403159e2bfc1ed813d06b60a8c0ec415785e610ac7938b13088a277c387819502ae2c9c9828b24832b0bcc31386250521055e0cd819505e62c4c05b815716460fdc47682e5211e02fc13e830f157a28dc376842d24c50fde8148b1285cb0bcc05b863311da23c484787c7130a03bc47d8a3703ae0fda0abc2f3162602dc2a5823f280e165c0ab874f05ca23c47e58faf152e20f4293833302522af2222c42b03162c9c0b480db164910ae1798633046603bc11a844f016e2c4c814845507ef220c9068abc87db13f459143d38cb6456432a434ba4720e342f9811306cd0a4605b8b2b16461ba4552427b802218cc314839902aa151c47d41738a76419205bc0b71e4e2b9a0a0c6270bc60d9a05bc0b70c66113c11a926b1e4e2ba40b480db8e9a163495840b781b63c9c4e4863315b602dc11980ef052222dc57288ef047e1f142d883d90e9e1dda05bcf2715b6036c4e48169028202dc01688fd02e616c40bac3d907ed05ce79380db139205cc9828ae882e73c9c11f8ae5005a19d4510924d097502de0a08f2715b6036c4e48627086e173c05b874f06962ba40b986510bae165c571870f088905ce7938adb0e9e18cc32a870f0a9a3f840ba8fd2816f3c9c31380db139218cc4b490970f32195c32c8ae50dc61cb42a684df15c6178c2338481016e21f45878a208283036c79389c915b2050456d83d302e610ac016417393f6) (ReplayFast.packedGroup 6 0x11bc00c832f0bc6067411c80f48607039411a87ab0dfa0aea153c11119ae08ca146cedf054e33fa065c019091a032c199846f05ed032e00c8333137e0064246828d019603d600c833305ee0fc407a8ec30f56462477840cb851a0064246854b0c4a0394199832f060648bc41085b10f56032c4df843b1de236fc15d83090e5a462420c811d0e262d541e6874713622724223877286070064246854b01ca4334065c019091a1bf414682c306660bdc3d589bf2226032a146c019091a152c31280e506660cbc060830f0cb62eb414888210a3a180417c8303074a26fc1b98045098a0a32187c32f00321234072854b0c4a0bdc3d58ef10dfa46246df931302390bde2a58c1522c10bb62bd857d1c750b6e651820d196d0b0e00c848d0a96189407286fb1d8e147435382911de21eaa15dc407225d02ce0b080b28563032c5e742819cf22f0472741b19bfe06c46da41c1838208ec2258a39007628f41ea85d7163d07065308a55089207042eb8a630da6083c3ee89b284ef12340168277147628e427886190dd2139213bc23b08624c74531426983b208ec532880d14a9076651e87bb1441070601d8a64836b1d7c109801283371d7c3b183c1002633bc0e18dca83130fc41c140e9847628e203bc6d31d5501660e381d1196d008e517845b004606c40e58dfc804733340da8cbc8033070403b84330046062400c80590a9a0984074832f0c4e3054950870f03361fac17b83050d721b820cdcc150a9a04740cd839b08fe451c5a241c18032062402c854d22c1055e3748909097500de4ff8a211412245401b8a38827b2dc45324077804606248fd8059003203a41998b53027a0fac03b81f8827b0cbc074801900b206248fd8b530a9a04f48b0843b182a07040f9937124be1fac0278bf102ad070660a843b0a9a063441a815724be003416d91bb08fe1be4184413d80b206242f8813c804706240118058831303cc00c832f03820d740c441c1865e05e4210833301e62eac12e8001003203a407c820106fa10e421890e911b6405441c81c1062a0f9413b41c1979a09c202cc01901d20ccc197801100b200040798bab0f661b4c7558fd91a46083c252849f1f123ea48d390a709510166197833300b21b4c05dc70f0f563fca02cc32f01d20064008805901760ccc21d870f0da63f4c0b98f8308ee4e340bfc6a7075505ce2528d1c8177004400c80e9065e083c52f805915c6132c59140598a9603944e181db023a0e6c90e401980321774008817f0876189c19986d30bb203a41978281038202ec84b93c10ca21cb406687dd097a09040ec80d305fa01641b4836f0efe01ec0f840cd887603940a182bb0239016600c817f0c4e10ec05d90970ca2016414081c102e60cbc2ee801108a61dec19986d301d206b43ee8269234202c46158c4d019a2d62134c281038203a400c85dd02fe189c05d93c10e7210ec84b86470ca200443bd85d9065e0c2408e82db020e1b3c08540bb850207040b9832f0032177400884530bb21d7c0bf877b06661b4c07486fd0de60c1417f80bb0f1a0a1c387826918fa3512134c36906de07c49ad94070d9102ee21d86270bb21e6449e86510c8e0d0405d811c80b30a040e0817f0876006431383330bba1b4c2ec80e900b23bc43cc83ab0fba194418282b080b30a040e08173065e00642ee801108a605fc3bd83330da603a402c86fd0de60be417f83711a8a0dfc1b4935b1d85016614081c102fe10ec00c86270bba425c32882c304d2469c02c919b01ba2efa161c72d050207040bf843b0032189c19985dd0da603a4197837706d20b0c20f88750612429c07287eb09dd0b0e00c817f0c4e10ec84b8651050207040b9832f0bba0044229877b0bb203a419991a1023a07640a182bb873601620ecc6d30fba0762140c1730032177400885d90ebe083c3b1801282e700642ee801102fe0ccc36985d923f603a40b9820f152e2c9c140874d07ca0cf4009918b10e210ec93783aa82e705fc21d80190bba00442ec833305762a740b98a4c857700642ee817f087607041f2833d056e189c19986d301d20cbc13486510e1e425c17f8ec3214e035a134c0190666177436985d901d20cbc12090a71d860bf413441c18032177400885d90666070454d8a9d149a0c3c54241c1803217642ee801102fe0cbc15d8b3515ce298c58183dd03820f542a08b2c857700648fd85d90bba004419782bb14aa27fc53282ed14ad0aee00c85d902fe10ec15d83dd160a05ce5cb8b710e5a05ca15dc0190bb205fc2d891fb065e0b0c15d8a2d061f1ccc5cb42c3960a2ba460687331ffd0aee197888915b20f540e0854116010ade8d3932d00b105fe3d5817e85630904134c8c9023905fe00c85dd0bb203a4197825902fe00b45938b230dd213ea0bfc32f01d200642ee817f04b3152c0728969023a0e6c13e417f8032177419980e902fe1b4c3ee82b082ff177402186d30bb205fc202854b0c96191498d90b50cf219dc00a801709d6157463e860c848343bc12084a3092a33fa120ccf5093a3d9200cc333065e000400c85db0f661b4c933401981e600040748333065e1ecc00c825c845300dc19c421da6fe255a00cc70f1a5a00641f2833d1ebe0a947f982691e5500663af8018831300043d981890ebe1c3c00cc019201107d62a3917083472c8c571828514bd))))) (q (q (q (ReplayFast.packedGroup 6 0x396c9398079076e0eec86c83cb22ce02d202cce6d17b20ccc19782e700b2334425180891cb6429c9398079076e0eec86c8e850796459c02e80b59416393a044c03105ce016c152808914161f44727909505fa0bfc69e83b91d5900f6019832f0e1e032c00c8333007a3a4405a80598222016205ac32f0e1e0ccc00c80cb000a00cc01e8e9117b62f6473c8cd107e60fc44ea83a7075a396c1b291a100b6393c13a8d3c807b1c3c08d854d19a200f474e81cb1b6e0fcc1f886d306f204d2019c32f0e1e032c70080b5006639b205ac1bd19a2028608d81111d2201666b68ea506c22ed2019c32f0e1e032c019811b020200f63288eb680670cbc3878e0107a63adc197870f1d22001400c83330c9a0fc43d583f3028600cc01e86d31d4901168448bf880670d1c73c82e700660ddc0158e4f0502178c756881d0926430c974403388762f6c5ec82e71d660eac349830505f20bfc69e83a9074a393c0098e5b006602847428cd1006f12e4771400580b203041e98037009e01640608005019647ec00c8333065e17fc30086310e1e011405a832b02ba034c06681019d3a33440df8e00819b03345e740d3803206940d983ad0b2103360668cc50376345a066c1b703a238341518e131c661a7433040b5808a0cbc38780370182032c8fd80b5012602ca05ac019018502ce74e8e6d03aa3342049c0b30125011606082f7008902ce0e981b91c69024e7a481bb1c31011601b8b8300b203048b0843b07561a8c49b403780b2030400280cb23f60064199832f019a045402280b505ee0fcc3a08bdd006e18c48b0843b01261cb40698d4903b1024e54883aa806f2f741f98d77008a1954313865d016611e401b866d01260a6207ac5f31c1d039690e8ac881a71c3c752403792960a840358037005902d605a8433019a045402c80c104c204444a882f7129a0e241c38ef3067e0c4a05ac0cd0182006419982f707e246ec4a680b4819b001402c80c1019606a419783330032034c17b83f12376033405a811d0736451a069c3f30351030606591fb00320ccc06980c1098a03940b083f301e9039606084c500b200148fd8019065e0504080912d265e2e0c00e80e513e9040608080c1098a034c00280cb23f60064199832f08c60f845e78a4d004a2a020a0c1010866030426285d701a6016400280cb23f60064199814108c648a41f08bcf036905062198019065e44b4997801d025a042c1c282fd0239040621980c1098a16c402c800523f6006419783cf0202013c8968379265e0074085811d01ca0c1423f83ab22a609dc3d58eb682030ccc080825101820cbc0028059098a00641f880cd023a0e6c8a386a70e5a0f3c26185d70b62032c8fd870f03122e3c39e917302822f3c75b418981820cbc0028059098a006419983f1019a04741cd8101228e1a9c32e82510e5a0f3c21984c30bae16c406591fb21fa0c246df82d12626050452689991501050613489ba8203006419983f1019a10cc02c80b505fe46ec86683ab0f562082066c0e501ba0bf48a380b4818303040229189022a016423c8ef10f5609f2060c059000a0cbc0608259019a1eaa07ac74108c5034e02c800506660cbc66b80f501a6193406080e5023a0e6c5aa921d1b7d03d600c91fb01860ccc66b8059000a032c19785d7098606941cb80f501ca18d408e40f5a376451c23f80b50cda02cc1f9902d1d85034e1998cd700b200141978259018311e48e183c6816b10cc5ad405980b215342a586511de6046c00280cb23f60064199832f08ee11e43ee90410cda002c14c82b1137602ca02cc54b0a9a046c0658019066611e402781a90fba0fca002c0050226152c2a68d7d046e104c22840519376016477c400580a2034c1028019066603041f8844f07e610cc19e90a309d618cc11a8005072a013c1c5926b065e1c3c1e980b50bc604cc261864d1fe5030602880050c66032c8fd801901a60304180811501ba043433d8d7d046610440618297228e0e140cd40c181a601440028633019647ec00c83330182044407a81010c9a189c0c482bb046a030c617814083132dfc2888863009e05063a0899f1b9a070c67841018c66081432c87ab0ef60654275860d02020be4351938d005611fc2eb8863001e013c2ae87410e52118c11786e6820310ec3bd8633040a0aec1d582350b1e04ca07ac63307a50306319811d018208ca069c6330666003400e80d301fa07d408e80c199ae0f4a028c32f0e1e0394199863312d2001406591fb00320c0c3d5843b0dfa0c2420c80c300a2050407a819d07e2062422f845d1b9101468fd80050c6625a41818019047e1eac06180e50dfa10ec184841906660a9c08e80fd0196175c23a839507e206240cd40058c660ccc197800505fa0bfc17a82fb0d5601446bb865d047231441b38659018211bc387847d237612ac37a87ab0ebe1b2416c40cb80321234312854b0586032c17f8ec700a2040411cc03d08f90406199801923f612342a5862501ca032c17f851d05223b1c3058d7713ca1eac778872d06da0f2c21f89a703fa1a144f140cb803212342a580cb0c4a039428c829102861eaa065c019091a152c0728333065e032c319823f08de0a9c08e80fd020208e423a8395052a0fc476189be847300642468333019626fc07ac54b01ca0ccc319823f054e04744b48303045e) (ReplayFast.packedGroup 6 0x4f52080c9df162643d452f40e9946e2c9496b8b2a81bf1d7c8f7801281bb3c9c01f40d7941a156401040d387ca03ca014d1d705d50086048822c803300640108028819b19c4a0240cb8b62139205ac627000102868e592308127024c53f8aae81271bac3748a7a8113070c0db8dac80d732ec0d78cc880cf1d3c518406588ee4e3419b402f805e398a02cc64b0b1d00fe02d800505ae1bac217805902f200fc19a80a702cd016602c8061800a0b5a02cc10500b6097c4a9803f084a01841d180670882019410080590672262406f819880cf016c5bb88b709e60ce447682ef202e007c821820080c3490c0c3818108822ddc030833880cb266c0794061861a2e0202dc00106f9016631180c502ad00f65b88a62806728e451d89b3146d00c636686b90da500a668980190042126c67f4021894e201200ccd091f66127c7cb4005865e001400080190e1e008200cc00501e610cc000801906660cbc01482b904ba0e441be817904521082014c00500020064199832f0e1e1ebc2218f5f07e249ac1d1817926b21092002c00501960ccc197870f005217f43188633006600f402d805900623a442a68645020205a405a81a28063001401485fd00b60194019803d065e1c3c06586310c660164668803106660b9c29884a300ce393c17e811d1d4a3adc03089810c8e134c54b406789462d3c1f78ea480cb032c01486310c6600142fe805b00b200cc197870f00ca3a4427b84f91d5a0c1469e4065819600a43188633000a17f402d8059007a00cc30085ff065e1c3c00c81190c8a34f408080b309fe06941d38ead075a43ea02cd1fb00320174022805880bb03a4530405b8a9608aa02cc333003247ec5e7832f00b229545fe8a6480b308ec51e8a2102e23aba01ec033005218cc2fe832f0e1e001406591fb0032046c08a8111045602840228d571b2600f427f80590476089c7578a2080b3308452a403d807a08ec530404580d614dc51c403d944a03e45004033805218cc31885fd065e1c3c00280cb23f6006473c803319f2046c08a81111ee6362c4a8803d1dc6149c7b4403d862600f47be81c70376011201ec6471f2500ce0e181b71bae388c997915480530cbc3878005019647ec00c8333006600f402c8f3300523dcc08d81130a9a33e4060808903a23df489f848b01ad01660e281b9039e375c71185e119f100a601e8033065e1c3c00280cb23f6006419982e700b233e40e181b703a2375c7118f7d264a04ac78b805b179605840af8ed9068e00a415188190341016e249849d280e3da202cc531007a0cbc3878005066601643698f82808b375c0958e22807b00cc197870f019647ec00c8333007a046c022805b00ba030424a80651ea20d8479c4065838a06e4032829b1bd20d846ee40659c720d84714405d866600648fd80cb065e1c3c019803d0236011402d8111013e019c02e90f904662f3c1f0803d01960114197870f0066006404f91fb0222046c02d806700ba43e4032809280cf071c0e28f4900cb360c25c852c80bb37240e98de5099e37a202dcf3d038a06e40324045807a046c019832f0e1e032c8fd80190666016c0338fb7008a0172033c1c7037601966f185e11c5d01763698fbc80b700f4019832f0e1e032c199805b0182128424a805d06c23b8c0388fd30b3e16546f481af1c7101763698fa480b700f408d805980660f4c022c09f079e044408a811b23f6006419985b107e20114148865910422544313839504ed0116199801907e610cc1f883cf0222046ca0a804522e2064c44f8c50808b00143d58143019647ec199832f038100f6019832f0e1e00140658019066600f4298805900b603041e985d7008a0fcc1f881b700ba13547f9864d0f5650540a18e39067a10cc1d68beb08460be416e806480bb0064199832f0e1e00cc01e805923f6032c02d80c10a620f4c1f883f3067a01140db81c30bae0f3c25b80cd175a196441085f91be6390c7d8806723a24c9402e91a11e1a3cac13a8d64819b006419983f107e60cf41e78033065e1c3c00280cb23f619343d5941502861a6c8d491e10d9a19e40338901213e041c3738acf040e2ebc1cb815e80cf113c0e0404585ce0fcc1f88347067a01141d683af198a34ac0d78cb91a3a12dc681806710de47442588bc119b501161a38b6316c20b9c1b291a119b632940228bc080b7124c25186d31a390166065827900b2124c25084a3092a345ca038d0280b3032c13c8531000a47ec00c8333065e030402c90a700f2436426a405984f201640e181cf1b923c4c095815f02c203741338d4b1d9a13e447f405984f20b9c6708ced038a32e4095815f02c203741338ca519b613e4645403d80660cbc387800501960ccc01e805900b61534060405b84f2124c05a403d865e0ccc06580050e1e00cc01e82e7019a34342388f1b038607446f18fb700b6124c24c94071f31016e02d8bcb13fa023a066c033065e1c3c00280cb23f6006419981130a9a022405a80c18252083a05ac6d302e6035c2458fd2811308cc5e7820f010633140dd8d17227e347201ed0a7007a124c36980d6807b00f49928471022615349fd403d84f249cc1dd803d00b334340e78f3c807b044c2a68b9a80670cbc387800501960ccc1738e7917b200cc01e8e6d00b23a4408d81130a9a02cc6688d6d280e015c74284990112)) (q (ReplayFast.packedGroup 6 0x4038864f02363a8c0128cd480e301ac285800080d70004326864b00d6049c12f826700e242fc75542679d2e083c66a412780d600043268625024e39fa035c0010c9a192c935862503b6123412a805d04d2037c133848d237641048498d67275a01ac1f183b1056109a6531823b1475099e246805d026e3dda12fce9703023a2212ec05d0052097406f8a63047608e212ece1f03723cba0edc0010bb206441f281db03ed09667468e7503023a0a12ac629000105ae1f2833d03e21de4051840702d5094e0c38fa284a3173c4164249844a0f52120d3b91d1908fe2d88776847328ec06f8a38846708cc01282071b0a42fc6c442339b0e07d46ca90bf1b1908c63288d228397072c667421b9fae061c7c3420186f605920e5ce7503ea3a0a0dec0010c5218cc08c811311f506be169823b1911054e09b83d081f309e425f8cd1037a3802079d3cf0239022e30d808a81d70b4c1388717101101861f0874d1382170c1ff877705e220dc46a405b886e1dec312854b067a0f940d7836b03960d5c5f485190a361e34148403f81ba001401f80f914a500fe06e86ed0c1222f445f900f10f6162c1184001807e10e4079800500c2016c0008705090a00b419c861b085e1e24471883303ae498c10080bf1e8212340758435104e086c0a9872f0b9e1ecc8008fdf114a3d6a02dc4d7007e00040028705090a10e401687b30e5e40049918fee807f016c01f82330841032e0f881f3079e032a119c233000a0b5c94a82008467007c079422d826e1c7a115c431085e285a114c69d1af508867b7913d1ee107a651d80df148213c430d85b10aa615b44468891201e23848fe83f50f0d078e3828707012604bc7ed41db8be624141de86d081f314dc1ea40d39baa08346a7407783de078c06980f9014a01dc0bcc0050da63b8c0bc8089207604220ecc257160204dc837410982123e920bcc6d3147a2cbc5618137018a046c58641478ebe051a03bc1ef03c6029403b811b0c6203d41d981da826b17d409a4117939e0d5207cc07703de024404d80a503c607a491785fb01ca0c349c2881507d5039607281d881af088451d40d380ee00860f48629043e102446f81ef022e034407a802080ef034c00283eb01f20374048809b014a078c220842100ee03bc07f877f01ae1094403843880ef037421080010da61ecc6ce8077044e38f207cc091013609740f181e9079e020422082d702f212d4155882b10720c4407780f9022a0952012c4a50049089629d80248443172c012420f89460092105c5c10049081e24f802483f7127401241f5893200920c3c4970049060624a80248113061c0c0406b811201aa0edc5d9044107662a581da83a710dc15b41cb87ca14020e0c20b04a506fe05a8d42836b130c82041b3835a1d020d7c3e50a0906a60a7827a834b02d449d41a3816a0b62031c063000102de05b803e834302d49e0419d83fa0e820afc00b08b103ee14f80fa808318a446f80411151042e1cd810b02bd03e607c84208337001419a41998c4a141a0cac5cd004906262a680a503f6055423f8248830f0bb471985831fad06067138f9d0afe3e9a0bfc9e3134e27940fe868480fb19fc36c807c828b2a6c5048145150905f685a882503ee4cba0bac1f9035212320b9c0250b4a41ec4bb41258c0e180c092859b079902ae38787631fc1003e0078017015500c6018814a82af1b4c078410b803a005c085414b8296136c0124143804a1b4c0a541378a820092096c025028622d44ce4129a1ee05fc23d410989060092080c10107c20f5c4ec4101920e26fa041c0830049006626c8019004903c626a8241004903a64bb802481bf119c01240298baa0096094820f0052009406f4029805204a452f4029844a083c01282f302021764112820f05e618c40128b13005228dc3a78bbb11da48bc3fd8b2317ee055a012c95f05e600a451b8129041e297c0128b2b02122bfc0788b27164a03a447389df026e176425740f1825200945958a5f0052211451b402585e600944ef8129041e03c431392a1164e1d340098a5f236e40ec8098bb51d2100960948a5f0896083c0148a370f4a00944768ae30ff60cbc55e8b89164903c60948a5f041e0bcc0148a370a962c8c265891315c60cbc55e402980524abc595801f15fe03c452f8b25246a4772078c02905e64abc5958b91080e115c11f8aa913be16c459285e302d206740ba8b1281831e1439888ce80530bcc5918029165605cc8fd8abd24ba238c460805f8a6e1c7a014c0c1164600a457181290996297a014c629087a087c09b8b230d7a297c2258b250c3200a49598aff00be252459340298d7a297c314843d043e4af44238043040612340808b4b089a2c9c3188181122e03c41a6812d005103c60be8307152e1b4c14780f112e5060618f8ad682e72c8c37691fb157903c61ba80f082cf18c48428119098d057631885d907a5017e2ec8631044a083c0ae8b250c32017c31491ed0f56137c376908512ca02fc43c879280bf2c9457f895f0bb218c4112820f146e24a43fc87fd11224054993932b00be403c0a287330c32112c5e489650f46154427184e10e961d24491857308d21dac19d908682bb08941078abd23f604ec4944157800a2af20a1ccb71baa128c6ef4141a16a005400b8b7a826b17f432b410794ca08ec51e4105a34e) (ReplayFast.packedGroup 6 0x5e24680b9002e02946b3811b014a1b4c0488011216a051a00bc0b9000212340088005016a177407e86d3016203c4328864b002e002c3de81f102aa0564026807f00f21abc76180ad94122a7454c8a9b14ee200c542407f800a01a6382890d0e0e01447f54017816a000424685dd0da6004405c80fd016203c43258651002e01a403f8b6b0d8a087203fc005091a02e400080b50bba02c4369801101fa03c4328864b002e01a4382875f01f604ba034c6d3002203f407881130336001403c86af00d20914761875f04263e9c7c381f51a4101a684b8795080e102c21b8069065901e633c866d0fbe02b200bc0010bba1b4c00880fd01e2192c32880430336005c1908079063607c43af807f058a4dc421b8063212e0dfc1b8821318f101fe3af86d3000a1c1403f8373025f024c10980c680ff066c18d83210da600149ef8c7d06f5005e00085dd0da6004407e80f10c96194432281130086066c002807f002e01f620d810e802f005409787df002e105420f8944802f01f400b801509d6169a097d0970f2a103421b91b31685043e38280931fdd02c6000848d016a177436980430172001445c810f0c8a194432590b50912002c33c866d0cee1f7c13780ad02823b0c04980b0821f000424680b50bba02e4600848d000202e405a85dd021e22e43698001000a42d44648489002a047433680ed04de01b41a78ec30e4a04bc7fb410f891a02e405a80010bba010c00286470c9a043a093cf8b1a4a083c7e241219802043e85a88c90912005408e86790cee03b4101814081fb11e4849810e816b12340fb80b9002205d409581ab00f201ec07e875f016903f600080050c5201b416a80fd0da61a1c00c8ec3023242143828707012604bc0f182531f1503f6000854d09a6038620e9160816b00040fb801102ea04ac0d5807900f601cc0028563023a15343698175000a02d40708121070205ba05ac0b502e9038636980e08173000424680050bb202e405b854d023607dc0c785d902ea1b4c318909301ba03f4859926102dd03f62ec817521261b4c090816f24c2100407040dd8daa16742d18172817312340cd80010bb23afc05c8111022a046c506826106a902e675f819b000217643188011000a07dc0ba818f02b205444e780b70a62153408c86d306aa180c09a84e900de02e41a987ab037e0e0476180d187aa293205cc32912560abc38440b782ba000205acb8302dd01c60fb8175029604ac492406b904a03c2033c37903410046000863301ba01ac03380710a9a152c08d811300221c3c8b88237203a113c05b8825034e00043b1875f016a34ac7d7812903ea3e4205bc0010c6601c4089901d089e105c2a5854d0022123411b917101ba1c3c08c853100d6019c05b8205000a02d431380590ca202e437183ab0e5a00a40328d5b1efa13fc49a82511659016631390970f32195c3ef8fc7029a016205cc71b117a22fc807908f12c2075c8158b1480e301ac03380dd033602dc0008633000a1c3c1e98071014e14342ee81270f5602e4068844f01fa35f40c5819681a307f447e87630ebe06a47e580d113c62794292861d099103f6319844f1afa08d40c985748173000431983d301ba1c3c093864d0f5601c42ee850d0336029c0358067000a12340d4844f1afa08d407e818b017210dc0b081c1197236dc0e78de90592372205cc77b0c6608141d581330c0613ac05c91b2831700042278d7d0ef61e3c0c5879118a205840e08dc91972073c6db41a98ec61d7c0098d2b036e070c7208df1265e505a0c5c0010c66081422784b31afa25ec11a4127800218cc00289690cb2189c38280511ff901c60358067000218cc03889690cb2189c05ac02d00a22e12038c0dd033601ac033870f002201c405a82c9024e3ef468e81fb1f49049e06e819b00d6019c387801100e2000431983d3016e0014a03917101de03441128486816b1eac06e819b00d6019c387801100e2000431983d3016e00140938411089e02d4160818b280e45c407c819781de03420c5c08701e2074c1e0412781ba066c03580670e1e004403880010c660f4c05b80051afa08d40779407010e03441128e91039e343205ac005016a03bc11780f901a311544e240b5889e101c208800122e20474a03808707820e0c99a90f8810f33b479e81fb1e7101c6000863302220b1c15f809d22e208dc80e8411089e43e41c181c107823722035c001037a431414980dd03361eac82f92bd210a2b8495781a9022a19ec0689171091a0a5c09587630ebe4bfc2f1841d010e0b24387846a80cf001450b80b70002019c298854b155a28e2033c005142e0004033802d0dd602dc3d5844912d2234c02f8a3880cf001450b80b70002189c1b38067089e11b46be4067816e11240028a1705a600045188067205223bc47887c5107a0c5c077917102d201ac51e818b047e0f644d3406b816e40a4477908b256228ea028c005000600b2024c3f30da633aa023c00124d618940ed848d04aa02d403580470092410423b86ab2126359c9d6802307c60ec40288bce80931234002926b00ba09a406f819500920f8c5e7808319e6046c08a870506b10126246805d04d2037c0ca825d1e5e065c0e781c519e64bdc6e94047824e01ac000862503b6123412a80470c9e01c2023c65b0236011c73f8ea319aa030c024412780d6))) (q (q (ReplayFast.packedGroup 6 0x28c0f8806505160a240a881552132069436c86db0179019600282cf2416018c0aa405780021774051804d07ce22e4029848b111e0f22029c00500ed004e0068017000201b424680010a4205a405183e724b2025419e804d0026028c00092590a9a458492f843723764e42009d09302fa004c074404d8bb20522015c1e10bee237a00bc48d001a0f9c0518017012a213c0a4802b0002153432d80a302ea1eac2b7892524bd00ae05183e7002e05d40a485210056424c41280e88057005c290816901460f9c0a48095014605d4009c8b501460cc40088005002644f409a80b8802f0f9c00280010bba176400b82b5227a00ac02887ab039900ae02686b724c200aa026c6cb20620334015c3ab08124372012c07902c5005e1988005002200042ee85d9002616c400b844b03fe0094015873306a20d2456088f515cd00ae55c9369160100960108ac3165e1bb409e40218e9a1dbc8fe4017800a004400980010896005c0108b2e802f16c400b8021826e3d5c3288f3a802f2cb4580873324f1004e530812f05c90036000848d002e00342ee85d903de0084009833105921d7c3b1802508ee454c7f840258002189c00280250ca206140b040258002189c3bd800501e204840c24013891a005c00680210002189c0f785d903ce177400883eb0da610dc3af80650ec6004c0128f871c763484113820f1b36044c7e0402594c6298406f8f86804300842468017001a01440f681ef000217640f385dd0b6200940158a3d03d228e2015c005005a08ac01582c907d201fa015c02d0c4600ac0268b15165a4b3c3978c85113101360168623000a013458b81770e0a1b4c71b404d8aa6037c39784f48057188c59a872f0195009600085d90b620f3c0088a63002200140168a6513fe296411586230ea21cbc3ba8e0b0f150086006848d0002177400b81ed20be01b40f788df02321a1c093400d802e00042468005001a01b401080250a9a046446f908521261c141f582c9028500962468001002e003403683eb0002196c01082c9029610743d5400d801a00945a98000804b00040068017091a013431392a1023604640898025053e0cc416482bd0e1e00ac6af8d1d1dfe366440d87d10962096c1c98fe88057347407e8fd2804b0034000848d009a189c8f692a10232046c3188017000a066c1f586d31d7e10dc0328057004a068439d837906ee05cc0f989f900a6180c08b40258fbe00ac1fd80dd025600940338f850ece3de2033c18703ea344a02bc04d091a0034000801707d6189c21b806503364a8408981190236004400282a900ae07cc788837903421f7c97286210da6046c298801101a23be407e8cc31a4233d466f839d1269015e154848d07d610dc032830b0da614c40c781df1d8242cc35687df034205741bb805701a23be436980fd05b6035a02bcccf1a722564119881b00ae1f443e784b10e22096c13f8e44809b0004006863107a600040068017091a001408d8705009a0b24028815d018e019c037818f216619b423b406f8c6207cc2d486d50b55019e2cd909303e5013600080050e0a046c006848d0da60134028815d17d207243d5810e809b01342f98122809b18c4154806f0da1003600b848d000a0134006811b01e6019c38281470a26014436980c6828f0014006870501e6046c369814380a20572033c48d002e013407980010022019c1f58437047a04a2033c005091a005c026800d023603cc0338142804b3d947ce802519fd050e369875f0ec604ae10d8fa680cf209424481f30fbe019c1f540fd804a3e0a079c00d02360cc416480f321a246dc2898763015634840128f9081e70cc408d8146818f346c7e882071f450036002800d01460b2400c8077a16a2324079400d802201dc00684790285013600b8001091a00142a680a5009a031c33680fd00aa134a07ec0c70cda00042a680a5000a1a7402a8018818f0044000854d014a003423f86b90d9a052a006c00d00161ef40f9815107d50136000854d06620132039c66d00ab429448180f2809b00443af87630e1e093429b8fca802f00042468011000a005c051804d018e15342ee80a903ee015409587bd09a600640d5869d002a01cc0c48b94818f01342468017014603f40638054824f1c1c002870500a224340934055802207dc0ba807b00a9031e0c580050e0a01448db80c6831700040518043000a189c0c286510243191c090418580f2122207ec04d091a005c0518331002203f40b0416397a61b2a0b0c75f0e1e1d8c7d78f9103ea34aa063c763018d0556002870500a205366948fad03ea3e3a0a3c70f01cf1d7c3b180ab1a56081c7d7404d891a005c05183310002004400286310bb207dc0ba818f028e05340aa8627254247b4229854d02c206140c7909301ba169405c86070fbe00ac89e829d059e01349af820101ce0b8c10c41619dea464485982cf0cda1f7c026920b034209ca0aac48d002e0cc40518147000217640fb8175000a1c143d5865b0a9a424c05c919102aa34a20aecd1b02ab3e040128fd08173424c05c414d830a063c00086290ade048a0a3c0010bb207dc0b48011000a05060978135826a2b940758abe826b1bb41428ab6825f058c52940fb943e0a1451940b98172340468a818719ed02e605c8f7b040e3d9a05cc02503ea3e7a05ac14f11bd02c620590770659) (ReplayFast.packedGroup 6 0x66c05292a102be043400a81f703e60fac9b8801d0032275c4f790a50d86416200ed1a9237a237482c401586320fac1e181f880270c7419389cf0846251c09881f28017001c0058001001b152c042865a80170cc400080070e1e002405286250a964a8400581f70a420b243b1875f1fe1002e1988001000e1c3c14f86250a9600141308009014a4a840af935d0022002c00c89d700f6124416790a507ce077c93081ab0ec602ac08f8f0b1be200e4802400b85920f0c05440098002152c31292a100124fb4331800b06620b2438781f702d2003418c80e6801b00042a58011000a047407780a114aa1154529400b8da600260008009022a026c0724009800218942a592a1003242bc41288c903ee00240cd803707d5002600c882503ee43448db83e70ec608947e54007800a0004246800d002601340038009002a0074298854d0236044c0cd8027001600ac02590af006d012e07490f7018d00ae002826b03360044000805100960a3c46888b901d211ec35380cd02de03441d88fd3011200ac7808ac304ae2c12025c44d006e03a423d80b1025100de8db90d1104a4162005c44d001642d40748bd7124e013c0ba83b100a6031c01b804a80a71a8c97182e080972b0c53b820b1df100de03180371df2095c76f820719b100de3768a988057082c3b38ac303b23c0a013c19103e6009c005804f01d242bc8598ec10eb24162013c19103e6113484980e9215e05949b883430c5e42ca00ec0150012001401381150296012c076801d00560644900402b804e002400a81150296012c00c814b000a015a013c19b000209840048027023a0d540528a0d016e060c0bc4027802a0024000800501de0444191814b003201c41e7802703e6249c849847f0a1a01ca013c005002a052c5eb8019001200440b4819100aa02b493087df1df207240b6812f00564f8c40588f3099900560048015004e00149e78115021a00040cd844d0da600dc286925e806f1b4c256869d009625548de8c7501d9009e000801503361b4c052811d0206143492f891f004e0f3c00a819b00121b4c052811d020603bc008800524be249c0b4802b006e4f8c405865e806f299409784fa80570ff42258a6314ca27fc1af8a56804f00540cd80090da6029408e810301fe2fbc05b81750e16025c027925e802b235c0004009802a002484280178002235c8b040098012000408c810d0bee07cc1cc80990336140c8b040158012000400a854d01c2052a00ac0010c52080c343814b01d2046408990af108e066c20484070816103c1968ec121a2005431881250db900260008111022a046c04d8091108e02d41308027081602f2003c04d00260034000848d000a17742ec800902360464328864b03361b4c015800705aa421442388df0e0a10240f68017029a0dcc0494007891a004c0268009005600040cd830b0bba1b4c32586510226046408d85d9001a0e3c00280531b8206140e580ad00ce001c03281e103ce00dc7618a47170e08e46a4828d03ea3472033c0671b11001e1138007101e091a033cca703ea363a032ce211c4e07d466140378da606340f38ec30d7e234401b8109158500de01b80638dda2c0201bc3dd0b1100ae00085dd0da6192c32880cf00fd0026000848d0bba0134009800d006e00ac00481b508ee4e343538bed00fd00262468013009a00dc00085d90012177403580010bba1b4a015c0010bb200ac0f381e1031a00242ee80050da6018c078812d1172123c0a2866d04da3b0a031c0090002177423b91c3271a1a9c08e8053000219342ec879d019a1024203819b06460f12029c0010bba1b4c03f4037891a0034009804d001200042ee803700a6193436980f108ee470c9c686a7023a01fc00085d90f3a03340cd83230fd1014e246800d0026013401b8009000217740ab80010bb21774008847908ee470c9c686a7023a0e6c19180cd0fd21e5c4868051200100de00080370c5217742ec88b900a607b410f91b70fd1014e00085dd0bb222e48db83c8806f00042ee85d900a60026000811503d6237c2ec8111000a23ac00482430bba359c369803704b2090406981811aa208346ed404d80260034000848d000a0cf41f2804d0236029404880630bb207940f58d670ef205ac21b80170e0a1b4c0288fbb1f0206047d140638122046c08a81110002001407a826100c628340a8821480c70f9419e80bd06aa104c205930d03ba4b1a026c48d001a0f94009804d03ee05d40c8818d00c601944eb88d102a20564002801916ba1aec11181a300a202e448f925e80cb00042a693ad104a1b4c074406387ca07dc0c6817502a205640c18191033611344e782df21aa40ec196405780e611fa026c48d001a0f9400080130bba17649d6833d00021b4c0cd8043002e03c4328864b009a055421b90b7187a2d640fa8c2a809b066c226833d000a435403e81bf00f246fa00bc44d11724a2c8ab4013801a0004246800501460f9c026801700da0cf400985dd275a015c03180f1056a0b0489e80650f5610dc0d08383118607841e44065800242640aa406380ae0f9c00085dd275a028c002811902261944325806300ca00940aa40638002192c32886450232015c1f385dd275a028c026818d03c2060c03182630412009a031c043000a00040aa909900c601e40d286d9026501961f393ad0002)) (q (ReplayFast.packedGroup 6 0x3c33392f71b22023c1208ddf015e092c01a89ff0272032407b8210804700042eb83310da6008a013c007035a007c33280490f82214a011c2251d190076000811b0461006600085d706622a6c00e8225003100761988a9b002229340028a77000e06b45e78a0902762e2200cc6d3000a000400c854b02321944842810e8033003400381ad1e760fcc00f939f1532037c7b7401581063422009ce6505923a32006c007002200141ef800d0662004c52b8ab915b23dac0dc80ea80270034198800700120044002801314ca2b0c5748015003e06bc51e401580122ba40028ac3002229944c98b2e80270034198800707b2004400280010026296455d8adb002a00642a589931629006600383d915b6004452c80010c6200742eb808d003201d426380fa803b001455d80191462007c9cf8b15126a04dc37682208033001455d801114b206bc003401586622b6c0028abb002229640038001022a3b540d78a3080270004318800d000e0f3c0d68011000a0cf400a84070026045408d80a7057e0b2c04e82b31daa0f4c0238383277e4f5492990f921b60f2428d859304b2054c02e4013801a005420b8415080e0cf400086310662001c1e780050032175c08280130a96194438780f900b2501c0aa401386621c3c00085d7002a101c19e83cf020a0cc400381ad002203e40cf9407002603c4160838321f2042c5394019801a0004318833107a6001c1e780010a9a00a43878d17039e02ca00ac33d000e0f3c0d68001002a2b4c86a819f0b3a165c3ac85a3002600743d5802300324fe4013854d0a9645a40aa40278c62194c06184d3008d008e5858000803b165c00086310c4e007408d8654803b10dc2d185970b3a001c0d6800100320b049d5838320f6030c2a684d2803318c4167801904ca15342a58ef302e5005619e8331079e0a2c15982ad056a00540168437070a0a1c38780070002005401683cf067a10dc1c28383003a34740ea81cf1d3219442eb93d5004339d41078e8c803b1dec84c86db18fa0dfa00ac7810175004e3148b6e801b001c0d981ad0202066c0028a77002229341e7800d005a48d421790e91535003619e844d000a29dc0088a4d00122a7400380010ef6189c21b81bf15360c7c39d801311b21fe45c4800d1411004e19e844d000e06b40088001179e003610182e902b62dbc8eb89170eae1d6a004c00d000e0014009844b1696270411d8a0906620022009c74d0026003400385c30022001401689ff14a6410c46d900f2306008c52a40138002004c2a58011000e003401085c30e9a00744ff8a63004607f430e813f14aa112447484c908ca13744244013800e00540068011002627fa011c00700220cc452683e10045004e008800514a610b40978a61018a004a010c001023202fc313800d000e0044002801d13fe294c21680130dc604bc0108a6280470d8c3bb40218c3a04fc0ce821714ae1ff40d08891073d004e008800514a6004c003401d800e00560b88011001a06b4002844b1696270411d8bcf142e0cc400e400d801a005400383df089600ea006c007002a00840b8800d004606cc19880eb15b1008e011800d002a009c016808b1605009e006800700424abc8428063017e371c0308ad906622a12011c00707ea00ea010c00d000a2ae4003801507be170c002874d08961dcc3998ac0802b00443a6800d14ae001452980070b860054060812f255e00b200ac011000a294c21380070b861d34060802d210a02fc009cdc700c227ac52a400d8022007c006801314c21d343cf906b00bd004e006874d000e05c4008923d11de422c92b803c801b007c00386e3001a01445ea872d0b86112c010400d803e0044002812e80174cbc03d8022801308ec2308a16800f0004004800b0bba003400386250a964a84008822520de1d34532400d8002002400585dd0491002e00889b100120004003854b001a27a4957801508962dc437183d50016175c112400d800a271400889b10dd62dc2004c0010012003400340098012004c00ac005138a274c00889b10002001c2a5923111e220f40bd89c906624d944df825707e60f7476680991d95004e008800913620004003854b0c4a19540038b710dc60024000854b000a18c422589c500161bac016400b82fe1cb40d04009800e002400583310002152c00a80270c4a4a84002916100b60684396885102d2004c58b80db1631004e00980db0ee22a72009c7711535002e000854b0026035408680270c4a4a840cd870f24b2002c0a880950ebe1d8c6d08fcb0a4e3eba00ec0eb1441005600980d50002152c32d80270c4a4a840028515029631c486d869922c200c421b833107d2002c1c2870f09a60cf407340138002152c01386252542270c08e80150f22066c1f4801303ee0cf40cd80010a96196c91786010bfe001400e40278002152c1308625022a029404d824e803b458486d8437070a108c16083bf02dd0056000854b138604743c8922f0c0217fc31292a100222624081832702a207cc273843722c1004e008833107d20a0c0fb400ba4b20fa491b81508013000400386250a964a8400480a502be002c0cd80130cca038c0a789cf1701004e0cd80090002152c13091610026005423986f713b5004e05280010c4a152c950815f245e18042ff865b1702270c3c78012802b0004312854b0012) (q (ReplayFast.packedGroup 5 0x240008b35000a2b0c217801121d2000c46d40078022001c0048001020e28f4004800500022b0c59a800717121fe40088003a01e2a3a000c00f000e06b400880050002004c00580030c4a18a4327870500a2003402280151f6a07440dd81c71a1638b46f0809f21f1003600086290c4a183c00380051d1e00b4115878911ca1f2429b8abf12ce28e2001c0010c62003c32a811b0a9a0014005922f0e0a001c0168003001a0a7c04180171a35005600380111f6a3a3c0ca8268801b001c00680148017003c0008631003248bc0054019801e059c000400b800e004400c801b003a1864134800a80370064596861d14710066000800f0c6200440028019003604ba00ec005002204bc000800f0c62006e1e9853107a90066000800f0c62001c008800b00ba09a41e9854d01be2f7c43d88bf045900560148f471dde3f42005c001001e18c400381ad000a0f4c2a6811b002a4e3489e87df0396002c859401580523a6a009c00f000218c44de81990026189c01680010cb600143828007002200042a68015032a09a400d8eb0802b001438280511fbd004e007929f0001003e00085d7000e003c0cd829f001a005416582c90032004c00e9041044a339c79681b703ea385c2ca8f36803b00042eb800f03360a7c0068015059200641658007035a007400f80210b2a118c99790be8043066c16482cb053e00344b18086803f001400092af01c64fdc42486d9059900760cd82c905960a7c00682290d1a021a009c0010bae003c0cd829f001a0054164801905820ad4165802f0d1a004c665820f1cc1006600280010a961944325913d004a01447ad4015803e00042eb800f002a006404080430c62001c0d6801d004244b458880230ab214248494023800e06b4008810b023900860108e8d036207ec2ca8e828043070c0db8ddf1b5207ec2ca8dda803f00042eb800f002a00640408007035a004400e8687003e038c33280d90f8227d200ec08101e2165400e81b700410076715820f1c41006600280010a96046400c8ed5210a01a200cc0010a96001c008801d0032017200ec0010ca23aaa00cc0010a9614c40038011000a06dc134814101be186438c851717bd005600e80010bae003c0cd829f001a00541128f3a802b003c0cd82c70002175c015400f8032001c1f080010bae0cc436980070032020c00e8015004600ac00381ad00020454007804080470cc43698007010600742d880050046333c7468d67026e00cc55f87f51659008e0038011007e017200ac0010bae0cc43698019000e020c0138023002a0454015c2251a110056008800704d213b419881ad000a089400a8d550222) (ReplayFast.packedGroup 0 0x200240088005000e29945618003005a4abc9b48b2e8007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32995 : (runProg 6 (evenMask 217) (s32995,get4 s32995 0) p32995).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1.H1 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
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
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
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
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6013 := (m.poolC false [3, 54] [12] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 58] [12] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [12] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6393 := (m.poolC false [17, 58] [12] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 58] [12] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6613 := (m.poolC false [39, 54] [12] 0 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6697 := (m.poolC false [54, 63] [12] 0 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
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
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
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
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h32 h39 h52 h56 h60 h63 h64 h72 h80 h88 h96 h103 h106 h120 h124 h127
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u39 Z2396 39) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u55 := (R u63 (R u56 (R u39 Z2795 39) 56) 63)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s32995 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3456,(R Z7847 u64 64),(R u1 Z3 1)⟩,⟨(R u45 (R u29 Z637 29) 45),Z5064,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1475 29),(R Z6400 u64 64),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2321 109),(R (R Z7303 u55 55) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z141,Z3677,Z141,Z141⟩,⟨Z960,(R (R Z5329 u32 32) u96 96),Z960,Z960⟩,⟨Z1765,(R Z6674 u55 55),Z1765,Z1765⟩,⟨(R u113 Z2516 113),(R Z7453 u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u72 Z331 72),(R (R Z4080 u32 32) u96 96),(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R u88 Z1135 88),(R (R Z5599 u32 32) u96 96),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1945,Z6851,Z1945,Z1945⟩,⟨(R Z2782 u120 120),(R Z7554 u52 52),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z539,(R (R Z4548 u32 32) u96 96),Z539,Z539⟩,⟨Z1353,(R Z6080 u52 52),Z1353,Z1353⟩,⟨Z2203,Z7093,Z2203,Z2203⟩,⟨Z3158,(R Z7754 u52 52),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3498,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z721 u80 80),(R (R Z5104 u32 32) u96 96),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1497 93),Z6514,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2338 45),(R Z7356 u52 52),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z182,Z3735,Z182,Z182⟩,⟨Z991,(R (R Z5371 u32 32) u96 96),Z991,Z991⟩,⟨Z1829,(R Z6712 u64 64),Z1829,Z1829⟩,⟨(R u113 Z2553 113),(R Z7472 u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u1 Z408 1),Z4167,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u88 Z1179 88),Z5693,(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z1976,(R Z6872 u52 52),Z1976,Z1976⟩,⟨(R u49 Z2895 49),(R (R Z7619 u52 52) u55 55),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z559,Z4904,Z559,Z559⟩,⟨Z1383,Z6198,Z1383,Z1383⟩,⟨Z2233,(R Z7168 u55 55),Z2233,Z2233⟩,⟨(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64),(R Z7781 u64 64),(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3543,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z790,(R (R Z5146 u32 32) u96 96),Z790,Z790⟩,⟨(R u29 Z1564 29),Z6582,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R Z2459 u47 47) u64 64),(R Z7393 u55 55),(R (R Z2459 u47 47) u64 64),(R (R Z2459 u47 47) u64 64)⟩⟩,⟨⟨Z256,Z3829,Z256,Z256⟩,⟨(R u88 Z1028 88),(R (R (R Z5457 u32 32) u96 96) u106 106),(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z1857,Z6772,Z1857,Z1857⟩,⟨(R u113 Z2614 113),Z7493,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z475,Z4308,Z475,Z475⟩,⟨(R u93 Z1287 93),Z5755,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u56 Z2042 56),(R (R Z6945 u64 64) u80 80),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R (R Z2995 u106 106) u124 124),Z7710,(R (R Z2995 u106 106) u124 124),(R (R Z2995 u106 106) u124 124)⟩⟩,⟨⟨Z575,Z4942,Z575,Z575⟩,⟨Z1406,(R Z6292 u64 64),Z1406,Z1406⟩,⟨(R u60 Z2250 60),(R Z7209 u52 52),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨Z3328,(R Z7806 u52 52),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3632,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z920,(R (R Z5259 u32 32) u96 96),Z920,Z920⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6632 u52 52),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2493 49),(R Z7434 u80 80),(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R u72 Z287 72),Z3876,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R u93 Z1083 93),Z5526,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u45 Z1879 45),(R Z6814 u55 55),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2731,Z7534,Z2731,Z2731⟩⟩,⟨⟨(R Z508 u106 106),(R (R Z4515 u32 32) u96 96),(R Z508 u106 106),(R Z508 u106 106)⟩,⟨Z1331,(R Z6014 u55 55),Z1331,Z1331⟩,⟨Z2144,(R (R Z7026 u52 52) u64 64),Z2144,Z2144⟩,⟨(R Z3049 u124 124),(R Z7732 u64 64),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z595,(R (R Z5003 u32 32) u96 96),Z595,Z595⟩,⟨(R u60 Z1433 60),(R Z6342 u80 80),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R (R Z2291 u106 106) u124 124),Z7267,(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨Z3382,(R Z7828 u55 55),Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3464,(R (R Z7851 u55 55) u64 64),(R u1 Z18 1)⟩,⟨(R u109 (R u93 Z664 93) 109),(R (R Z5077 u32 32) u96 96),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1485 93),(R Z6426 u52 52),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2325 109),Z7311,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨(R Z164 u8 8),Z3686,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z970,Z5343,Z970,Z970⟩,⟨(R Z1812 u103 103),Z6681,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2521 113),(R (R Z7460 u64 64) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z343,Z4088,Z343,Z343⟩,⟨Z1146,(R (R Z5606 u32 32) u96 96),Z1146,Z1146⟩,⟨Z1957,(R Z6857 u52 52),Z1957,Z1957⟩,⟨(R (R (R Z2834 u103 103) u120 120) u127 127),(R Z7560 u64 64),(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R (R Z2834 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z544,Z4572,Z544,Z544⟩,⟨Z1357,Z6092,Z1357,Z1357⟩,⟨(R Z2212 u47 47),(R Z7131 u52 52),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R (R Z3182 u61 61) u64 64),(R (R Z7758 u52 52) u64 64),(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨Z35,Z3506,Z35,Z35⟩,⟨(R Z747 u47 47),Z5110,(R Z747 u47 47),(R Z747 u47 47)⟩,⟨(R u29 Z1506 29),(R Z6532 u64 64),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2359 109),(R Z7366 u55 55),(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z187,Z3756,Z187,Z187⟩,⟨(R Z1013 u52 52),Z5380,(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R Z1839 u52 52),Z6748,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u113 Z2557 113),(R (R Z7477 u52 52) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z429,(R (R Z4210 u32 32) u96 96),Z429,Z429⟩,⟨(R u88 Z1183 88),(R (R Z5712 u32 32) u96 96),(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨(R u39 Z1990 39),(R Z6877 u64 64),(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨(R u113 Z2939 113),(R Z7628 u55 55),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z563,Z4912,Z563,Z563⟩,⟨Z1390,(R Z6212 u52 52),Z1390,Z1390⟩,⟨Z2238,(R Z7182 u52 52),Z2238,Z2238⟩,⟨(R (R (R Z3311 u120 120) u124 124) u127 127),(R (R Z7786 u52 52) u64 64),(R (R (R Z3311 u120 120) u124 124) u127 127),(R (R (R Z3311 u120 120) u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3570,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z803 u8 8) u32 32),(R Z5176 u106 106),(R (R Z803 u8 8) u32 32),(R (R Z803 u8 8) u32 32)⟩,⟨(R u63 (R u29 Z1568 29) 63),(R Z6600 u64 64),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨Z2469,(R Z7402 u80 80),Z2469,Z2469⟩⟩,⟨⟨(R Z269 u8 8),Z3854,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R u88 Z1033 88),Z5464,(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨Z1861,(R Z6778 u64 64),Z1861,Z1861⟩,⟨Z2626,Z7514,Z2626,Z2626⟩⟩,⟨⟨Z482,(R Z4344 u106 106),Z482,Z482⟩,⟨Z1311,Z5805,Z1311,Z1311⟩,⟨(R u72 Z2069 72),(R Z6986 u52 52),(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨(R u63 (R u60 Z3000 60) 63),(R Z7714 u55 55),(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨Z579,(R (R Z4968 u32 32) u96 96),Z579,Z579⟩,⟨Z1410,(R Z6306 u80 80),Z1410,Z1410⟩,⟨Z2255,(R Z7244 u55 55),Z2255,Z2255⟩,⟨Z3337,(R Z7811 u64 64),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3639,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z927,(R (R Z5266 u32 32) u96 96),Z927,Z927⟩,⟨Z1729,(R Z6650 u64 64),Z1729,Z1729⟩,⟨(R u49 Z2498 49),(R (R Z7438 u52 52) u80 80),(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨Z291,Z3880,Z291,Z291⟩,⟨Z1105,(R (R Z5536 u32 32) u96 96),Z1105,Z1105⟩,⟨(R u109 Z1917 109),Z6832,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u56 Z2748 56),(R Z7538 u64 64),(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨Z512,(R (R Z4520 u32 32) u96 96),Z512,Z512⟩,⟨Z1337,Z6021,Z1337,Z1337⟩,⟨Z2152,(R Z7068 u80 80),Z2152,Z2152⟩,⟨(R u60 Z3056 60),(R Z7737 u55 55),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z605,(R (R Z5010 u32 32) u96 96),Z605,Z605⟩,⟨Z1453,Z6350,Z1453,Z1453⟩,⟨(R u45 Z2299 45),(R (R Z7279 u52 52) u55 55),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3413,(R (R Z7833 u52 52) u55 55),Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3470,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z692,Z5086,Z692,Z692⟩,⟨(R u93 Z1489 93),Z6438,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2330 45),Z7317,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R u72 Z172 72),Z3710,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨Z980,Z5353,Z980,Z980⟩,⟨(R Z1817 u103 103),(R Z6692 u55 55),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2529 49),(R (R Z7464 u55 55) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u88 (R u72 Z385 72) 88),Z4132,(R u88 (R u72 Z385 72) 88),(R u88 (R u72 Z385 72) 88)⟩,⟨(R Z1169 u24 24),(R Z5618 u106 106),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1967,(R Z6862 u64 64),Z1967,Z1967⟩,⟨(R (R (R Z2838 u103 103) u120 120) u127 127),(R Z7582 u52 52),(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R (R Z2838 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z548,Z4602,Z548,Z548⟩,⟨Z1362,(R Z6146 u52 52),Z1362,Z1362⟩,⟨Z2222,(R Z7146 u52 52),Z2222,Z2222⟩,⟨Z3202,(R Z7764 u55 55),Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3528,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z771 u80 80),(R (R Z5127 u32 32) u96 96),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1510 29),Z6552,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2409 109),Z7374,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R u1 Z206 1),Z3761,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u88 Z1020 88),(R Z5397 u106 106),(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨Z1849,Z6755,Z1849,Z1849⟩,⟨(R u49 Z2590 49),(R (R Z7482 u64 64) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4227 u106 106),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u88 (R u72 Z1233 72) 88),(R (R Z5720 u32 32) u96 96),(R u88 (R u72 Z1233 72) 88),(R u88 (R u72 Z1233 72) 88)⟩,⟨Z2030,(R Z6916 u64 64),Z2030,Z2030⟩,⟨(R u60 Z2959 60),(R Z7691 u52 52),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z567,(R (R Z4926 u32 32) u96 96),Z567,Z567⟩,⟨Z1394,(R Z6220 u55 55),Z1394,Z1394⟩,⟨Z2242,(R Z7194 u80 80),Z2242,Z2242⟩,⟨(R (R (R (R Z3315 u96 96) u120 120) u124 124) u127 127),(R (R Z7793 u55 55) u64 64),(R (R (R (R Z3315 u96 96) u120 120) u124 124) u127 127),(R (R (R (R Z3315 u96 96) u120 120) u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3578,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z5199,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1593 93),Z6610,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2478,(R Z7409 u80 80),Z2478,Z2478⟩⟩,⟨⟨(R u72 Z275 72),Z3861,(R u72 Z275 72),(R u72 Z275 72)⟩,⟨Z1042,Z5476,Z1042,Z1042⟩,⟨Z1865,(R (R Z6789 u55 55) u80 80),Z1865,Z1865⟩,⟨(R Z2678 u124 124),Z7522,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z488,(R (R Z4427 u32 32) u96 96),Z488,Z488⟩,⟨Z1320,Z5978,Z1320,Z1320⟩,⟨Z2083,(R Z7003 u52 52),Z2083,Z2083⟩,⟨(R u60 Z3009 60),(R (R Z7719 u52 52) u55 55),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z583,Z4977,Z583,Z583⟩,⟨Z1415,(R Z6320 u80 80),Z1415,Z1415⟩,⟨(R u60 Z2259 60),Z7249,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨Z3352,(R Z7818 u52 52),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3647,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z933,Z5283,Z933,Z933⟩,⟨Z1736,(R (R Z6658 u52 52) u55 55),Z1736,Z1736⟩,⟨(R u113 Z2508 113),(R (R Z7443 u64 64) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z314,Z3884,Z314,Z314⟩,⟨(R Z1119 u24 24),Z5545,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1928,(R Z6838 u64 64),Z1928,Z1928⟩,⟨Z2768,(R Z7542 u55 55),Z2768,Z2768⟩⟩,⟨⟨Z519,(R (R Z4531 u32 32) u96 96),Z519,Z519⟩,⟨Z1345,(R Z6028 u64 64),Z1345,Z1345⟩,⟨Z2159,(R (R Z7081 u64 64) u80 80),Z2159,Z2159⟩,⟨(R (R u60 (R Z3074 u52 52) 60) u64 64),Z7743,(R (R u60 (R Z3074 u52 52) 60) u64 64),(R (R u60 (R Z3074 u52 52) 60) u64 64)⟩⟩,⟨⟨(R Z612 u80 80),(R Z5022 u106 106),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R (R Z1464 u96 96) u124 124),Z6372,(R (R Z1464 u96 96) u124 124),(R (R Z1464 u96 96) u124 124)⟩,⟨(R u109 Z2313 109),(R Z7288 u55 55),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3427,(R (R Z7838 u52 52) u55 55),Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3489,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z714,Z5093,Z714,Z714⟩,⟨(R u93 Z1493 93),(R Z6448 u64 64),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2334 45),(R Z7349 u55 55),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z177,Z3718,Z177,Z177⟩,⟨Z985,(R (R Z5364 u32 32) u96 96),Z985,Z985⟩,⟨Z1822,(R (R Z6700 u55 55) u64 64),Z1822,Z1822⟩,⟨(R u113 Z2549 113),(R (R Z7468 u52 52) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u88 (R u72 Z395 72) 88),(R (R Z4147 u32 32) u96 96),(R u88 (R u72 Z395 72) 88),(R u88 (R u72 Z395 72) 88)⟩,⟨(R (R Z1173 u24 24) u55 55),(R (R Z5657 u32 32) u96 96),(R (R Z1173 u24 24) u55 55),(R (R Z1173 u24 24) u55 55)⟩,⟨Z1972,(R Z6868 u64 64),Z1972,Z1972⟩,⟨(R u56 (R (R (R Z2863 u24 24) u52 52) u55 55) 56),(R Z7606 u52 52),(R u56 (R (R (R Z2863 u24 24) u52 52) u55 55) 56),(R u56 (R (R (R Z2863 u24 24) u52 52) u55 55) 56)⟩⟩,⟨⟨Z555,(R Z4656 u106 106),Z555,Z555⟩,⟨Z1370,(R Z6156 u55 55),Z1370,Z1370⟩,⟨Z2229,(R (R Z7159 u52 52) u55 55),Z2229,Z2229⟩,⟨Z3207,(R Z7772 u55 55),Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3536,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z776,(R (R Z5139 u32 32) u96 96),Z776,Z776⟩,⟨(R u93 Z1534 93),(R Z6566 u64 64),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨Z2453,(R (R Z7384 u52 52) u55 55),Z2453,Z2453⟩⟩,⟨⟨(R u65 Z232 65),Z3773,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1024,(R (R Z5432 u32 32) u96 96),Z1024,Z1024⟩,⟨Z1853,(R Z6760 u55 55),Z1853,Z1853⟩,⟨(R u113 Z2604 113),(R Z7486 u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z463,Z4274,Z463,Z463⟩,⟨(R u29 Z1255 29),(R (R (R Z5736 u32 32) u96 96) u106 106),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u39 Z2035 39),(R (R Z6940 u52 52) u80 80),(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨Z2979,(R Z7701 u55 55),Z2979,Z2979⟩⟩,⟨⟨Z571,Z4931,Z571,Z571⟩,⟨Z1401,(R Z6234 u80 80),Z1401,Z1401⟩,⟨Z2246,(R Z7200 u80 80),Z2246,Z2246⟩,⟨Z3319,(R Z7802 u64 64),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3595,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z904,(R (R Z5247 u32 32) u96 96),Z904,Z904⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6620,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2485 u80 80),(R (R Z7417 u52 52) u80 80),(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨Z282,Z3868,Z282,Z282⟩,⟨(R u93 Z1070 93),(R (R Z5510 u32 32) u96 96),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1869,(R Z6800 u52 52),Z1869,Z1869⟩,⟨(R u113 Z2713 113),(R Z7527 u55 55),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z499,(R (R Z4470 u32 32) u96 96),Z499,Z499⟩,⟨Z1327,(R Z6006 u52 52),Z1327,Z1327⟩,⟨(R u109 Z2122 109),Z7017,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3045,Z7725,Z3045,Z3045⟩⟩,⟨⟨Z589,(R (R Z4991 u32 32) u96 96),Z589,Z589⟩,⟨(R u60 Z1423 60),(R (R Z6334 u55 55) u80 80),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2275,Z7257,Z2275,Z2275⟩,⟨Z3372,(R (R Z7822 u52 52) u64 64),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3671,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z942,Z5317,Z942,Z942⟩,⟨(R Z1760 u106 106),(R Z6666 u52 52),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2512 113),(R (R Z7449 u55 55) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u39 Z320 39),Z4063,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨(R u88 Z1125 88),(R Z5567 u106 106),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1937,(R Z6844 u55 55),Z1937,Z1937⟩,⟨Z2778,(R Z7546 u52 52),Z2778,Z2778⟩⟩,⟨⟨Z533,(R (R Z4535 u32 32) u96 96),Z533,Z533⟩,⟨Z1349,Z6062,Z1349,Z1349⟩,⟨Z2191,Z7088,Z2191,Z2191⟩,⟨(R (R u60 (R Z3078 u52 52) 60) u64 64),(R Z7748 u52 52),(R (R u60 (R Z3078 u52 52) 60) u64 64),(R (R u60 (R Z3078 u52 52) 60) u64 64)⟩⟩,⟨⟨(R Z617 u80 80),(R Z5036 u106 106),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u29 Z1470 29),Z6390,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2317 109),(R Z7298 u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3451,(R (R Z7842 u52 52) u64 64),Z3451,Z3451⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3458,(R Z7848 u64 64),(R u1 Z4 1)⟩,⟨(R u109 (R u93 Z654 93) 109),(R Z5066 u106 106),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1477 29),Z6406,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2322 109),(R Z7305 u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z161,Z3680,Z161,Z161⟩,⟨Z962,Z5340,Z962,Z962⟩,⟨(R u39 Z1770 39),(R Z6676 u55 55),(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2517 113),(R (R Z7455 u52 52) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u72 Z332 72),Z4081,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u88 Z1136 88),(R (R (R Z5601 u32 32) u96 96) u106 106),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z1946,(R Z6852 u55 55),Z1946,Z1946⟩,⟨(R Z2783 u120 120),(R Z7555 u52 52),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z541,Z4556,Z541,Z541⟩,⟨Z1354,Z6082,Z1354,Z1354⟩,⟨Z2209,(R Z7124 u55 55),Z2209,Z2209⟩,⟨(R (R Z3179 u61 61) u64 64),(R (R Z7755 u52 52) u55 55),(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3500,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z722,Z5105,Z722,Z722⟩,⟨(R u93 Z1499 93),(R Z6518 u55 55),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2339 45),(R Z7358 u55 55),(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨(R u72 Z184 72),Z3737,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨Z992,Z5373,Z992,Z992⟩,⟨Z1831,(R Z6725 u52 52),Z1831,Z1831⟩,⟨(R u113 Z2554 113),(R (R Z7473 u64 64) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u1 Z415 1),Z4172,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u88 Z1180 88),(R (R Z5708 u32 32) u96 96),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨(R u39 Z1978 39),(R (R Z6873 u52 52) u64 64),(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨(R u49 Z2901 49),(R Z7620 u52 52),(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨Z560,Z4905,Z560,Z560⟩,⟨Z1386,Z6202,Z1386,Z1386⟩,⟨Z2235,(R Z7173 u80 80),Z2235,Z2235⟩,⟨(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),(R Z7782 u52 52),(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3564,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z798 u8 8) u32 32),(R Z5158 u106 106),(R (R Z798 u8 8) u32 32),(R (R Z798 u8 8) u32 32)⟩,⟨(R u29 Z1565 29),(R Z6586 u55 55),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R (R Z2460 u47 47) u64 64),(R (R Z7394 u55 55) u64 64),(R (R Z2460 u47 47) u64 64),(R (R Z2460 u47 47) u64 64)⟩⟩,⟨⟨Z265,Z3830,Z265,Z265⟩,⟨Z1030,(R (R Z5458 u32 32) u96 96),Z1030,Z1030⟩,⟨Z1858,(R Z6773 u52 52),Z1858,Z1858⟩,⟨(R u113 Z2615 113),(R Z7495 u52 52),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z476,(R (R Z4326 u32 32) u96 96),Z476,Z476⟩,⟨(R u93 Z1292 93),Z5774,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u56 Z2044 56),Z6950,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R (R Z2996 u106 106) u124 124),(R Z7711 u64 64),(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨Z576,Z4946,Z576,Z576⟩,⟨Z1407,(R Z6294 u80 80),Z1407,Z1407⟩,⟨(R u60 Z2252 60),(R Z7214 u64 64),(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨Z3331,(R (R Z7807 u52 52) u64 64),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3633,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z923,(R (R (R Z5261 u32 32) u96 96) u106 106),Z923,Z923⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6634,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2494 49),(R Z7435 u80 80),(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R u72 Z288 72),Z3877,(R u72 Z288 72),(R u72 Z288 72)⟩,⟨(R u93 Z1088 93),(R (R Z5532 u32 32) u96 96),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u45 Z1880 45),(R Z6817 u64 64),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨Z2734,(R Z7535 u55 55),Z2734,Z2734⟩⟩,⟨⟨(R Z509 u106 106),(R (R Z4516 u32 32) u96 96),(R Z509 u106 106),(R Z509 u106 106)⟩,⟨Z1333,(R Z6016 u55 55),Z1333,Z1333⟩,⟨Z2145,Z7029,Z2145,Z2145⟩,⟨(R (R Z3050 u124 124) u127 127),Z7734,(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨Z599,(R (R (R Z5005 u32 32) u96 96) u106 106),Z599,Z599⟩,⟨Z1441,(R Z6344 u80 80),Z1441,Z1441⟩,⟨(R (R Z2292 u106 106) u124 124),(R Z7268 u55 55),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨Z3405,(R (R Z7829 u55 55) u64 64),Z3405,Z3405⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3465,(R Z7852 u64 64),(R u65 Z19 65)⟩,⟨Z671,Z5079,Z671,Z671⟩,⟨(R u93 Z1486 93),(R Z6428 u52 52),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2326 109),Z7312,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z165,Z3688,Z165,Z165⟩,⟨Z971,(R Z5345 u106 106),Z971,Z971⟩,⟨(R Z1813 u103 103),Z6682,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2522,(R Z7461 u80 80),Z2522,Z2522⟩⟩,⟨⟨(R Z352 u103 103),(R Z4096 u106 106),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1148,Z5608,Z1148,Z1148⟩,⟨Z1960,Z6858,Z1960,Z1960⟩,⟨(R (R Z2835 u120 120) u127 127),(R Z7562 u55 55),(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨Z545,(R Z4595 u106 106),Z545,Z545⟩,⟨Z1358,(R Z6100 u64 64),Z1358,Z1358⟩,⟨(R Z2214 u47 47),(R Z7133 u55 55),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R Z3183 u61 61),Z7760,(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3508,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z748 u47 47),Z5113,(R Z748 u47 47),(R Z748 u47 47)⟩,⟨(R u29 Z1507 29),(R Z6546 u52 52),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2363 109),(R Z7371 u52 52),(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨Z191,Z3758,Z191,Z191⟩,⟨(R (R Z1014 u24 24) u52 52),(R Z5383 u106 106),(R (R Z1014 u24 24) u52 52),(R (R Z1014 u24 24) u52 52)⟩,⟨Z1846,(R Z6749 u80 80),Z1846,Z1846⟩,⟨(R u113 Z2558 113),(R (R (R Z7478 u52 52) u64 64) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4211 u32 32) u96 96),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u88 Z1184 88),(R (R Z5715 u32 32) u96 96),(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨(R (R (R u39 Z1998 39) u47 47) u55 55),(R Z6879 u55 55),(R (R (R u39 Z1998 39) u47 47) u55 55),(R (R (R u39 Z1998 39) u47 47) u55 55)⟩,⟨Z2942,(R (R Z7629 u55 55) u64 64),Z2942,Z2942⟩⟩,⟨⟨Z564,Z4923,Z564,Z564⟩,⟨Z1391,Z6214,Z1391,Z1391⟩,⟨Z2239,Z7185,Z2239,Z2239⟩,⟨(R (R (R (R Z3312 u96 96) u120 120) u124 124) u127 127),Z7789,(R (R (R (R Z3312 u96 96) u120 120) u124 124) u127 127),(R (R (R (R Z3312 u96 96) u120 120) u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3572,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z5178,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u63 (R u29 Z1569 29) 63),Z6604,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨Z2472,(R Z7403 u80 80),Z2472,Z2472⟩⟩,⟨⟨(R Z270 u8 8),Z3858,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u88 Z1034 88),Z5467,(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨Z1862,(R Z6782 u80 80),Z1862,Z1862⟩,⟨(R (R Z2675 u120 120) u124 124),(R Z7516 u52 52),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z483,(R (R Z4378 u32 32) u96 96),Z483,Z483⟩,⟨Z1315,Z5809,Z1315,Z1315⟩,⟨(R u72 Z2071 72),(R Z6988 u55 55),(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨(R u63 (R u60 Z3004 60) 63),Z7716,(R u63 (R u60 Z3004 60) 63),(R u63 (R u60 Z3004 60) 63)⟩⟩,⟨⟨Z580,Z4969,Z580,Z580⟩,⟨Z1411,(R Z6310 u80 80),Z1411,Z1411⟩,⟨(R u60 Z2256 60),Z7246,(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨Z3339,(R Z7813 u55 55),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3641,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z930,(R Z5278 u106 106),Z930,Z930⟩,⟨Z1730,(R Z6652 u64 64),Z1730,Z1730⟩,⟨(R u49 Z2505 49),(R Z7439 u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z293,Z3881,Z293,Z293⟩,⟨Z1114,(R (R Z5537 u32 32) u96 96),Z1114,Z1114⟩,⟨(R Z1920 u103 103),(R Z6833 u52 52),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u56 Z2749 56),Z7539,(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨Z513,(R (R (R Z4527 u32 32) u96 96) u106 106),Z513,Z513⟩,⟨Z1341,Z6022,Z1341,Z1341⟩,⟨Z2156,(R (R Z7076 u52 52) u80 80),Z2156,Z2156⟩,⟨(R u60 Z3062 60),(R Z7740 u64 64),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z606,(R Z5014 u106 106),Z606,Z606⟩,⟨(R (R Z1461 u96 96) u124 124),Z6358,(R (R Z1461 u96 96) u124 124),(R (R Z1461 u96 96) u124 124)⟩,⟨(R u45 Z2301 45),(R (R Z7282 u52 52) u64 64),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3417,(R Z7834 u52 52),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3471,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z694,Z5088,Z694,Z694⟩,⟨(R u93 Z1490 93),Z6440,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2331 45),Z7325,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R u72 Z174 72),Z3713,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z982,Z5354,Z982,Z982⟩,⟨Z1818,(R Z6694 u55 55),Z1818,Z1818⟩,⟨(R u49 Z2530 49),(R Z7465 u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u88 (R u72 Z389 72) 88),Z4140,(R u88 (R u72 Z389 72) 88),(R u88 (R u72 Z389 72) 88)⟩,⟨(R (R Z1170 u24 24) u55 55),(R (R Z5653 u32 32) u96 96),(R (R Z1170 u24 24) u55 55),(R (R Z1170 u24 24) u55 55)⟩,⟨Z1968,(R Z6863 u52 52),Z1968,Z1968⟩,⟨(R (R Z2839 u103 103) u127 127),(R Z7584 u55 55),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z550,Z4604,Z550,Z550⟩,⟨Z1365,(R Z6148 u52 52),Z1365,Z1365⟩,⟨Z2223,(R Z7148 u55 55),Z2223,Z2223⟩,⟨Z3204,(R (R Z7765 u55 55) u64 64),Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3531,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z772 u80 80),Z5129,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1531 93),(R Z6556 u55 55),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2412 109),(R Z7377 u52 52),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3762,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u88 Z1021 88),(R Z5401 u106 106),(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨Z1850,Z6756,Z1850,Z1850⟩,⟨(R u49 Z2591 49),(R (R Z7483 u55 55) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4228 u106 106),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u88 (R u72 Z1239 72) 88),(R (R Z5723 u32 32) u96 96),(R u88 (R u72 Z1239 72) 88),(R u88 (R u72 Z1239 72) 88)⟩,⟨(R u39 Z2031 39),Z6929,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R u60 Z2962 60),(R Z7693 u55 55),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z568,Z4927,Z568,Z568⟩,⟨Z1395,Z6224,Z1395,Z1395⟩,⟨Z2243,(R Z7195 u80 80),Z2243,Z2243⟩,⟨(R (R (R Z3316 u96 96) u120 120) u124 124),(R Z7797 u52 52),(R (R (R Z3316 u96 96) u120 120) u124 124),(R (R (R Z3316 u96 96) u120 120) u124 124)⟩⟩⟩,⟨⟨⟨Z87,Z3589,Z87,Z87⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z5211 u32 32) u96 96),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1604 u96 96) u127 127),Z6612,(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨Z2482,(R (R Z7410 u64 64) u80 80),Z2482,Z2482⟩⟩,⟨⟨(R u72 Z276 72),Z3863,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R u29 Z1044 29),(R Z5488 u106 106),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1866,(R Z6791 u80 80),Z1866,Z1866⟩,⟨(R (R Z2679 u120 120) u124 124),Z7523,(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨Z491,(R (R Z4428 u32 32) u96 96),Z491,Z491⟩,⟨Z1321,Z5986,Z1321,Z1321⟩,⟨(R u45 Z2084 45),Z7009,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u63 Z3012 63),(R Z7720 u52 52),(R u63 Z3012 63),(R u63 Z3012 63)⟩⟩,⟨⟨Z584,(R (R Z4980 u32 32) u96 96),Z584,Z584⟩,⟨Z1416,(R (R Z6326 u52 52) u80 80),Z1416,Z1416⟩,⟨(R u60 Z2261 60),Z7250,(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨Z3353,(R (R Z7819 u52 52) u55 55),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3649,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z934,(R Z5292 u106 106),Z934,Z934⟩,⟨Z1750,(R (R Z6660 u52 52) u55 55),Z1750,Z1750⟩,⟨(R u113 Z2509 113),(R Z7445 u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u39 Z315 39),Z3885,(R u39 Z315 39),(R u39 Z315 39)⟩,⟨(R Z1121 u24 24),(R Z5552 u106 106),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1930,Z6841,Z1930,Z1930⟩,⟨Z2769,Z7543,Z2769,Z2769⟩⟩,⟨⟨Z522,(R (R Z4532 u32 32) u96 96),Z522,Z522⟩,⟨Z1346,Z6036,Z1346,Z1346⟩,⟨Z2161,Z7085,Z2161,Z2161⟩,⟨(R (R u60 Z3075 60) u64 64),(R Z7744 u55 55),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R Z613 u80 80),Z5023,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R (R Z1465 u96 96) u124 124),Z6374,(R (R Z1465 u96 96) u124 124),(R (R Z1465 u96 96) u124 124)⟩,⟨(R u109 Z2314 109),(R (R Z7289 u55 55) u64 64),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3432,(R (R (R Z7839 u52 52) u55 55) u64 64),Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3493,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z718 u80 80),(R Z5095 u106 106),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1494 93),Z6504,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2335 45),Z7350,(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨(R u72 Z178 72),Z3719,(R u72 Z178 72),(R u72 Z178 72)⟩,⟨Z986,(R (R (R Z5366 u32 32) u96 96) u106 106),Z986,Z986⟩,⟨Z1823,Z6704,Z1823,Z1823⟩,⟨(R u113 Z2550 113),(R Z7469 u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u88 (R u72 Z398 72) 88),(R (R Z4148 u32 32) u96 96),(R u88 (R u72 Z398 72) 88),(R u88 (R u72 Z398 72) 88)⟩,⟨(R u88 Z1175 88),(R (R Z5658 u32 32) u96 96),(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1973,(R Z6869 u52 52),Z1973,Z1973⟩,⟨(R (R u56 (R (R Z2864 u24 24) u55 55) 56) u64 64),(R Z7608 u55 55),(R (R u56 (R (R Z2864 u24 24) u55 55) 56) u64 64),(R (R u56 (R (R Z2864 u24 24) u55 55) 56) u64 64)⟩⟩,⟨⟨Z556,(R Z4668 u106 106),Z556,Z556⟩,⟨Z1375,Z6170,Z1375,Z1375⟩,⟨Z2230,(R Z7161 u52 52),Z2230,Z2230⟩,⟨Z3208,(R Z7775 u64 64),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3538,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z778,(R (R (R Z5141 u32 32) u96 96) u106 106),Z778,Z778⟩,⟨(R u93 Z1535 93),(R Z6568 u64 64),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R (R Z2456 u47 47) u64 64),(R Z7386 u52 52),(R (R Z2456 u47 47) u64 64),(R (R Z2456 u47 47) u64 64)⟩⟩,⟨⟨(R u65 Z233 65),Z3823,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1025,(R (R Z5443 u32 32) u96 96),Z1025,Z1025⟩,⟨Z1854,(R Z6763 u64 64),Z1854,Z1854⟩,⟨(R u113 Z2605 113),(R (R Z7487 u64 64) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z469,Z4277,Z469,Z469⟩,⟨(R u29 Z1260 29),(R (R Z5738 u32 32) u96 96),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u56 (R u39 Z2036 39) 56),(R Z6941 u80 80),(R u56 (R u39 Z2036 39) 56),(R u56 (R u39 Z2036 39) 56)⟩,⟨Z2990,(R Z7706 u52 52),Z2990,Z2990⟩⟩,⟨⟨Z572,Z4932,Z572,Z572⟩,⟨Z1403,(R Z6270 u52 52),Z1403,Z1403⟩,⟨Z2247,(R (R Z7201 u64 64) u80 80),Z2247,Z2247⟩,⟨Z3320,(R Z7803 u52 52),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3596,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z906,Z5249,Z906,Z906⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6624,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2486 u80 80),(R (R Z7419 u55 55) u80 80),(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨(R u72 Z284 72),Z3873,(R u72 Z284 72),(R u72 Z284 72)⟩,⟨(R u93 Z1076 93),(R (R Z5521 u32 32) u96 96),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1870,(R Z6802 u55 55),Z1870,Z1870⟩,⟨(R u113 Z2714 113),Z7531,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z502,(R (R Z4471 u32 32) u96 96),Z502,Z502⟩,⟨Z1328,(R Z6008 u52 52),Z1328,Z1328⟩,⟨(R u109 Z2128 109),(R Z7018 u55 55),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R (R Z3046 u124 124) u127 127),(R Z7726 u64 64),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z591,Z4992,Z591,Z591⟩,⟨Z1427,(R (R Z6336 u55 55) u80 80),Z1427,Z1427⟩,⟨Z2277,(R Z7259 u52 52),Z2277,Z2277⟩,⟨Z3373,Z7824,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3672,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z943,Z5318,Z943,Z943⟩,⟨Z1761,(R Z6668 u52 52),Z1761,Z1761⟩,⟨(R u113 Z2513 113),(R Z7450 u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R Z321 u8 8),Z4064,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u88 Z1132 88),Z5575,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1939,Z6845,Z1939,Z1939⟩,⟨Z2779,(R Z7548 u55 55),Z2779,Z2779⟩⟩,⟨⟨Z534,(R (R Z4536 u32 32) u96 96),Z534,Z534⟩,⟨Z1350,Z6070,Z1350,Z1350⟩,⟨Z2197,(R Z7089 u52 52),Z2197,Z2197⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7749,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z618,Z5042,Z618,Z618⟩,⟨(R u29 Z1471 29),Z6393,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2318 109),(R Z7299 u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3452,(R Z7844 u55 55),Z3452,Z3452⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3460,(R Z7849 u55 55),(R u1 Z5 1)⟩,⟨(R u109 (R u93 Z660 93) 109),Z5073,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R (R u29 Z1483 29) u61 61),Z6412,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 Z2323 109),(R (R Z7306 u64 64) u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨(R Z162 u8 8),Z3682,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z967,(R (R Z5341 u32 32) u96 96),Z967,Z967⟩,⟨Z1789,Z6678,Z1789,Z1789⟩,⟨(R u113 Z2518 113),(R (R Z7457 u55 55) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u72 Z334 72),Z4084,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u88 Z1137 88),(R (R Z5602 u32 32) u96 96),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1948,Z6853,Z1948,Z1948⟩,⟨(R Z2784 u120 120),(R (R Z7556 u52 52) u64 64),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z542,(R Z4564 u106 106),Z542,Z542⟩,⟨Z1355,Z6084,Z1355,Z1355⟩,⟨(R Z2210 u47 47),Z7128,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R (R Z3180 u61 61) u64 64),(R Z7756 u52 52),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3503,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z724,Z5106,Z724,Z724⟩,⟨Z1500,(R Z6520 u55 55),Z1500,Z1500⟩,⟨(R u109 Z2357 109),Z7359,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R u72 Z185 72),Z3739,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨Z997,(R Z5375 u106 106),Z997,Z997⟩,⟨Z1833,(R Z6727 u55 55),Z1833,Z1833⟩,⟨(R u113 Z2555 113),(R (R (R Z7475 u52 52) u55 55) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u1 Z420 1),Z4195,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u88 Z1181 88),(R (R (R Z5710 u32 32) u96 96) u106 106),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R u39 Z1981 39),Z6875,(R u39 Z1981 39),(R u39 Z1981 39)⟩,⟨(R u113 Z2921 113),(R (R Z7622 u52 52) u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z561,Z4908,Z561,Z561⟩,⟨Z1388,Z6204,Z1388,Z1388⟩,⟨Z2236,Z7177,Z2236,Z2236⟩,⟨(R (R u63 (R (R (R Z3235 u47 47) u55 55) u61 61) 63) u64 64),(R (R Z7783 u52 52) u55 55),(R (R u63 (R (R (R Z3235 u47 47) u55 55) u61 61) 63) u64 64),(R (R u63 (R (R (R Z3235 u47 47) u55 55) u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3566,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z799 u8 8),Z5159,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u63 (R u29 Z1566 29) 63),(R Z6588 u55 55),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨Z2466,(R Z7398 u80 80),Z2466,Z2466⟩⟩,⟨⟨Z267,Z3831,Z267,Z267⟩,⟨Z1031,(R (R Z5459 u32 32) u96 96),Z1031,Z1031⟩,⟨Z1859,(R Z6775 u55 55),Z1859,Z1859⟩,⟨(R u113 Z2616 113),(R Z7500 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z478,(R (R Z4327 u32 32) u96 96),Z478,Z478⟩,⟨(R u93 Z1299 93),(R Z5800 u106 106),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u56 Z2047 56),Z6951,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R (R Z2998 u106 106) u124 124),(R Z7712 u52 52),(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨Z577,(R (R Z4955 u32 32) u96 96),Z577,Z577⟩,⟨Z1408,(R Z6298 u80 80),Z1408,Z1408⟩,⟨Z2253,Z7241,Z2253,Z2253⟩,⟨Z3333,Z7809,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3635,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z924,(R (R Z5262 u32 32) u96 96),Z924,Z924⟩,⟨Z1712,(R Z6640 u55 55),Z1712,Z1712⟩,⟨(R u49 Z2496 49),(R Z7436 u80 80),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u72 Z289 72),Z3878,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1091,(R (R Z5533 u32 32) u96 96),Z1091,Z1091⟩,⟨(R u109 Z1905 109),Z6830,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u56 Z2736 56),Z7536,(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨(R Z510 u106 106),(R (R Z4518 u32 32) u96 96),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1335,Z6018,Z1335,Z1335⟩,⟨Z2150,(R (R Z7033 u55 55) u64 64),Z2150,Z2150⟩,⟨(R Z3051 u127 127),(R Z7735 u52 52),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z600,(R (R Z5006 u32 32) u96 96),Z600,Z600⟩,⟨Z1442,(R (R Z6346 u64 64) u80 80),Z1442,Z1442⟩,⟨(R Z2293 u124 124),(R Z7274 u55 55),(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3408,(R Z7831 u64 64),Z3408,Z3408⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3467,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z682,(R Z5081 u106 106),Z682,Z682⟩,⟨(R u93 Z1487 93),Z6430,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2328 109),Z7313,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨(R Z166 u8 8),Z3707,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z972,Z5350,Z972,Z972⟩,⟨(R Z1814 u103 103),Z6684,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2527 49),(R (R Z7462 u52 52) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u88 (R u72 Z382 72) 88),Z4099,(R u88 (R u72 Z382 72) 88),(R u88 (R u72 Z382 72) 88)⟩,⟨Z1160,(R Z5610 u106 106),Z1160,Z1160⟩,⟨Z1962,(R Z6859 u55 55),Z1962,Z1962⟩,⟨(R (R Z2836 u103 103) u120 120),(R (R Z7563 u55 55) u64 64),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z546,(R Z4596 u106 106),Z546,Z546⟩,⟨Z1359,Z6102,Z1359,Z1359⟩,⟨(R Z2215 u47 47),Z7138,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨Z3195,Z7761,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3512,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z750 u47 47),(R (R Z5116 u32 32) u96 96),(R Z750 u47 47),(R Z750 u47 47)⟩,⟨(R u29 Z1508 29),(R Z6548 u52 52),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2364 109),Z7372,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z194,Z3759,Z194,Z194⟩,⟨(R u88 Z1016 88),Z5384,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z1847,Z6753,Z1847,Z1847⟩,⟨Z2575,(R (R Z7479 u55 55) u80 80),Z2575,Z2575⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4212 u32 32) u96 96),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1200,(R (R (R Z5718 u32 32) u96 96) u106 106),Z1200,Z1200⟩,⟨(R (R (R u39 Z2001 39) u47 47) u55 55),(R (R Z6880 u55 55) u64 64),(R (R (R u39 Z2001 39) u47 47) u55 55),(R (R (R u39 Z2001 39) u47 47) u55 55)⟩,⟨Z2946,Z7689,Z2946,Z2946⟩⟩,⟨⟨Z565,Z4924,Z565,Z565⟩,⟨Z1392,Z6216,Z1392,Z1392⟩,⟨Z2240,(R Z7187 u64 64),Z2240,Z2240⟩,⟨(R (R (R Z3313 u96 96) u124 124) u127 127),(R Z7790 u64 64),(R (R (R Z3313 u96 96) u124 124) u127 127),(R (R (R Z3313 u96 96) u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3574,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z5197 u32 32) u96 96),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1590 93),(R Z6606 u52 52),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2473,(R (R Z7405 u52 52) u80 80),Z2473,Z2473⟩⟩,⟨⟨(R Z271 u8 8),Z3859,(R Z271 u8 8),(R Z271 u8 8)⟩,⟨Z1035,(R Z5474 u106 106),Z1035,Z1035⟩,⟨Z1863,(R Z6786 u80 80),Z1863,Z1863⟩,⟨(R (R Z2676 u120 120) u124 124),(R Z7518 u55 55),(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨Z485,(R (R Z4379 u32 32) u96 96),Z485,Z485⟩,⟨Z1316,(R Z5838 u106 106),Z1316,Z1316⟩,⟨(R u72 Z2074 72),Z6994,(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨(R u63 (R u60 Z3005 60) 63),(R Z7717 u64 64),(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨Z581,(R Z4972 u106 106),Z581,Z581⟩,⟨Z1412,(R Z6312 u80 80),Z1412,Z1412⟩,⟨Z2257,(R Z7247 u64 64),Z2257,Z2257⟩,⟨Z3341,(R (R Z7814 u55 55) u64 64),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3642,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z931,Z5279,Z931,Z931⟩,⟨Z1734,(R Z6654 u52 52),Z1734,Z1734⟩,⟨(R u113 Z2506 113),(R (R Z7440 u55 55) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z298,Z3882,Z298,Z298⟩,⟨(R Z1117 u24 24),(R (R Z5540 u32 32) u96 96),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1924,(R Z6835 u55 55),Z1924,Z1924⟩,⟨(R u56 Z2750 56),(R Z7540 u52 52),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z517,(R (R (R Z4528 u32 32) u96 96) u106 106),Z517,Z517⟩,⟨Z1342,Z6024,Z1342,Z1342⟩,⟨Z2157,(R (R Z7078 u55 55) u80 80),Z2157,Z2157⟩,⟨(R u60 Z3068 60),Z7741,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨Z607,Z5015,Z607,Z607⟩,⟨(R (R Z1462 u96 96) u124 124),Z6366,(R (R Z1462 u96 96) u124 124),(R (R Z1462 u96 96) u124 124)⟩,⟨(R u45 Z2306 45),Z7285,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3422,(R Z7835 u52 52),Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3472,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z695,Z5090,Z695,Z695⟩,⟨(R u93 Z1491 93),Z6442,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2332 45),Z7329,(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨Z175,Z3715,Z175,Z175⟩,⟨Z983,Z5357,Z983,Z983⟩,⟨Z1819,(R Z6696 u55 55),Z1819,Z1819⟩,⟨(R u49 Z2531 49),(R Z7466 u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u88 (R u72 Z391 72) 88),(R (R Z4145 u32 32) u96 96),(R u88 (R u72 Z391 72) 88),(R u88 (R u72 Z391 72) 88)⟩,⟨(R (R Z1171 u24 24) u55 55),(R (R Z5654 u32 32) u96 96),(R (R Z1171 u24 24) u55 55),(R (R Z1171 u24 24) u55 55)⟩,⟨Z1969,Z6864,Z1969,Z1969⟩,⟨(R (R u56 (R (R Z2861 u52 52) u55 55) 56) u64 64),(R Z7587 u64 64),(R (R u56 (R (R Z2861 u52 52) u55 55) 56) u64 64),(R (R u56 (R (R Z2861 u52 52) u55 55) 56) u64 64)⟩⟩,⟨⟨Z551,(R Z4651 u106 106),Z551,Z551⟩,⟨Z1368,Z6150,Z1368,Z1368⟩,⟨Z2224,(R Z7152 u52 52),Z2224,Z2224⟩,⟨Z3205,(R Z7767 u64 64),Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3533,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z773 u80 80),Z5132,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1532 93),Z6561,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2421 109),(R Z7379 u55 55),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R u65 Z226 65),Z3763,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u88 Z1022 88),Z5410,(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z1851,Z6757,Z1851,Z1851⟩,⟨(R u113 Z2602 113),(R (R Z7484 u55 55) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z455,Z4234,Z455,Z455⟩,⟨(R (R (R u88 Z1249 88) u96 96) u120 120),(R (R (R Z5732 u32 32) u96 96) u106 106),(R (R (R u88 Z1249 88) u96 96) u120 120),(R (R (R u88 Z1249 88) u96 96) u120 120)⟩,⟨(R u39 Z2032 39),(R Z6936 u80 80),(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨Z2965,Z7694,Z2965,Z2965⟩⟩,⟨⟨Z569,Z4928,Z569,Z569⟩,⟨Z1396,(R Z6230 u64 64),Z1396,Z1396⟩,⟨Z2244,(R (R Z7196 u52 52) u80 80),Z2244,Z2244⟩,⟨Z3317,Z7798,Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z88,Z3591,Z88,Z88⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z5224 u32 32) u96 96),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6613 u55 55),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2483 u80 80),(R Z7412 u80 80),(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨(R u72 Z277 72),Z3864,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R u29 Z1056 29),(R Z5492 u106 106),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1867,(R (R Z6792 u64 64) u80 80),Z1867,Z1867⟩,⟨(R (R Z2680 u120 120) u124 124),Z7524,(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨Z496,(R Z4444 u106 106),Z496,Z496⟩,⟨Z1322,Z6002,Z1322,Z1322⟩,⟨(R u45 Z2090 45),(R Z7010 u52 52),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u63 Z3018 63),(R Z7721 u52 52),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨Z585,Z4981,Z585,Z585⟩,⟨(R u60 Z1417 60),(R (R Z6328 u52 52) u80 80),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u60 Z2262 60),(R Z7251 u52 52),(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨Z3357,(R Z7820 u52 52),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3651,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z936,(R Z5296 u106 106),Z936,Z936⟩,⟨Z1751,(R Z6662 u52 52),Z1751,Z1751⟩,⟨(R u113 Z2510 113),(R (R Z7447 u52 52) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u39 Z316 39),Z3886,(R u39 Z316 39),(R u39 Z316 39)⟩,⟨(R u88 Z1122 88),Z5553,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1935,(R Z6842 u52 52),Z1935,Z1935⟩,⟨Z2770,Z7544,Z2770,Z2770⟩⟩,⟨⟨Z528,(R (R Z4533 u32 32) u96 96),Z528,Z528⟩,⟨Z1347,(R Z6042 u80 80),Z1347,Z1347⟩,⟨Z2162,Z7086,Z2162,Z2162⟩,⟨(R u60 (R Z3076 u52 52) 60),Z7745,(R u60 (R Z3076 u52 52) 60),(R u60 (R Z3076 u52 52) 60)⟩⟩,⟨⟨(R Z614 u80 80),Z5024,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u29 Z1468 29),(R Z6378 u52 52),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2315 109),(R Z7291 u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3433,(R Z7840 u52 52),Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3495,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z719 u80 80),Z5096,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1495 93),(R Z6510 u52 52),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2336 45),(R Z7352 u64 64),(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R u72 Z179 72),Z3722,(R u72 Z179 72),(R u72 Z179 72)⟩,⟨Z988,(R (R Z5367 u32 32) u96 96),Z988,Z988⟩,⟨Z1825,(R Z6706 u64 64),Z1825,Z1825⟩,⟨(R u113 Z2551 113),(R (R Z7470 u55 55) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R (R u72 Z401 72) u80 80),Z4156,(R (R u72 Z401 72) u80 80),(R (R u72 Z401 72) u80 80)⟩,⟨(R u88 Z1177 88),(R (R Z5661 u32 32) u96 96),(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z1974,(R (R Z6870 u52 52) u55 55),Z1974,Z1974⟩,⟨(R (R u56 (R (R (R Z2865 u24 24) u52 52) u55 55) 56) u64 64),(R Z7612 u52 52),(R (R u56 (R (R (R Z2865 u24 24) u52 52) u55 55) 56) u64 64),(R (R u56 (R (R (R Z2865 u24 24) u52 52) u55 55) 56) u64 64)⟩⟩,⟨⟨Z557,Z4676,Z557,Z557⟩,⟨Z1380,(R Z6174 u80 80),Z1380,Z1380⟩,⟨Z2231,(R (R Z7162 u52 52) u64 64),Z2231,Z2231⟩,⟨Z3209,(R Z7776 u52 52),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3540,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z781,(R (R Z5142 u32 32) u96 96),Z781,Z781⟩,⟨(R u93 Z1536 93),(R Z6578 u52 52),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R Z2457 u47 47),(R (R Z7387 u52 52) u64 64),(R Z2457 u47 47),(R Z2457 u47 47)⟩⟩,⟨⟨Z244,Z3826,Z244,Z244⟩,⟨(R u88 Z1026 88),(R (R Z5454 u32 32) u96 96),(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨Z1855,(R Z6764 u80 80),Z1855,Z1855⟩,⟨(R u113 Z2612 113),(R (R Z7488 u64 64) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z471,Z4280,Z471,Z471⟩,⟨(R u93 Z1281 93),(R (R Z5741 u32 32) u96 96),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u56 (R u39 Z2038 39) 56),(R (R Z6942 u55 55) u80 80),(R u56 (R u39 Z2038 39) 56),(R u56 (R u39 Z2038 39) 56)⟩,⟨(R (R Z2993 u106 106) u124 124),(R Z7708 u55 55),(R (R Z2993 u106 106) u124 124),(R (R Z2993 u106 106) u124 124)⟩⟩,⟨⟨Z573,Z4939,Z573,Z573⟩,⟨Z1404,Z6274,Z1404,Z1404⟩,⟨(R u60 Z2248 60),Z7206,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z3323,(R (R Z7804 u52 52) u55 55),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3613,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z907,Z5256,Z907,Z907⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6628 u64 64),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2487 u80 80),(R Z7421 u80 80),(R Z2487 u80 80),(R Z2487 u80 80)⟩⟩,⟨⟨(R u72 Z285 72),Z3874,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R u93 Z1077 93),Z5522,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1871,(R Z6805 u64 64),Z1871,Z1871⟩,⟨(R u113 Z2719 113),Z7532,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z506,Z4492,Z506,Z506⟩,⟨Z1329,Z6010,Z1329,Z1329⟩,⟨(R Z2133 u106 106),(R Z7021 u64 64),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R (R Z3047 u124 124) u127 127),(R Z7728 u55 55),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z593,Z4997,Z593,Z593⟩,⟨(R u60 Z1428 60),(R Z6338 u80 80),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨Z2286,(R Z7261 u55 55),Z2286,Z2286⟩,⟨Z3375,Z7825,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3674,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z957,Z5322,Z957,Z957⟩,⟨(R Z1762 u106 106),(R (R Z6670 u52 52) u64 64),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2514 113),(R Z7451 u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u72 Z328 72),(R (R Z4078 u32 32) u96 96),(R u72 Z328 72),(R u72 Z328 72)⟩,⟨(R u88 Z1133 88),(R (R Z5587 u32 32) u96 96),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1940,(R Z6847 u64 64),Z1940,Z1940⟩,⟨Z2780,(R Z7552 u52 52),Z2780,Z2780⟩⟩,⟨⟨Z536,(R (R Z4546 u32 32) u96 96),Z536,Z536⟩,⟨Z1351,Z6072,Z1351,Z1351⟩,⟨Z2198,(R Z7091 u55 55),Z2198,Z2198⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7750 u55 55),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5057,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1473 29),Z6394,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2319 109),(R Z7300 u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3454,(R (R Z7845 u55 55) u64 64),Z3454,Z3454⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3463,(R (R Z7850 u55 55) u64 64),(R u1 Z12 1)⟩,⟨(R u109 (R u93 Z663 93) 109),Z5075,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1484 93),Z6422,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2324 109),Z7310,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R Z163 u8 8),Z3684,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z968,Z5342,Z968,Z968⟩,⟨Z1800,Z6680,Z1800,Z1800⟩,⟨(R u113 Z2519 113),(R Z7459 u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z340,Z4087,Z340,Z340⟩,⟨Z1140,(R (R Z5603 u32 32) u96 96),Z1140,Z1140⟩,⟨Z1949,(R Z6855 u64 64),Z1949,Z1949⟩,⟨(R Z2786 u120 120),Z7559,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z543,Z4568,Z543,Z543⟩,⟨Z1356,(R Z6088 u55 55),Z1356,Z1356⟩,⟨(R Z2211 u47 47),Z7130,(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨(R (R Z3181 u61 61) u64 64),(R Z7757 u52 52),(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3505,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z729,Z5109,Z729,Z729⟩,⟨(R u29 Z1505 29),Z6524,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2358 109),(R Z7364 u52 52),(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨(R u72 Z186 72),Z3741,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨Z1003,Z5376,Z1003,Z1003⟩,⟨Z1836,(R Z6742 u52 52),Z1836,Z1836⟩,⟨(R u113 Z2556 113),(R (R Z7476 u52 52) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u1 Z421 1),Z4203,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u88 Z1182 88),(R (R Z5711 u32 32) u96 96),(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨(R u39 Z1984 39),Z6876,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u113 Z2927 113),Z7625,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z562,(R (R Z4910 u32 32) u96 96),Z562,Z562⟩,⟨Z1389,(R Z6210 u52 52),Z1389,Z1389⟩,⟨Z2237,Z7181,Z2237,Z2237⟩,⟨(R u63 (R (R (R Z3237 u47 47) u55 55) u61 61) 63),(R Z7785 u52 52),(R u63 (R (R (R Z3237 u47 47) u55 55) u61 61) 63),(R u63 (R (R (R Z3237 u47 47) u55 55) u61 61) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3568,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z802 u8 8) u32 32),Z5160,(R (R Z802 u8 8) u32 32),(R (R Z802 u8 8) u32 32)⟩,⟨(R u29 Z1567 29),(R Z6598 u64 64),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2467,(R Z7400 u80 80),Z2467,Z2467⟩⟩,⟨⟨(R Z268 u8 8),Z3847,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R u88 Z1032 88),(R (R Z5462 u32 32) u96 96),(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨Z1860,Z6776,Z1860,Z1860⟩,⟨(R u113 Z2617 113),Z7513,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z481,(R (R Z4328 u32 32) u96 96),Z481,Z481⟩,⟨Z1307,Z5802,Z1307,Z1307⟩,⟨Z2067,(R Z6953 u52 52),Z2067,Z2067⟩,⟨Z2999,Z7713,Z2999,Z2999⟩⟩,⟨⟨Z578,(R Z4959 u106 106),Z578,Z578⟩,⟨Z1409,(R Z6305 u80 80),Z1409,Z1409⟩,⟨(R u60 Z2254 60),(R Z7242 u52 52),(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨Z3335,Z7810,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3637,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z926,(R (R Z5263 u32 32) u96 96),Z926,Z926⟩,⟨Z1723,(R Z6649 u64 64),Z1723,Z1723⟩,⟨(R u49 Z2497 49),(R Z7437 u80 80),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z290,Z3879,Z290,Z290⟩,⟨Z1095,(R (R (R Z5535 u32 32) u96 96) u106 106),Z1095,Z1095⟩,⟨(R u109 Z1906 109),Z6831,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u56 Z2747 56),Z7537,(R u56 Z2747 56),(R u56 Z2747 56)⟩⟩,⟨⟨(R Z511 u106 106),(R (R Z4519 u32 32) u96 96),(R Z511 u106 106),(R Z511 u106 106)⟩,⟨Z1336,Z6020,Z1336,Z1336⟩,⟨Z2151,Z7054,Z2151,Z2151⟩,⟨(R u60 Z3055 60),Z7736,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z601,(R (R Z5007 u32 32) u96 96),Z601,Z601⟩,⟨Z1447,(R (R Z6348 u64 64) u80 80),Z1447,Z1447⟩,⟨(R (R Z2294 u106 106) u124 124),(R Z7277 u64 64),(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨Z3410,(R Z7832 u64 64),Z3410,Z3410⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3469,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z688,Z5083,Z688,Z688⟩,⟨(R u93 Z1488 93),(R Z6436 u55 55),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2329,(R Z7314 u52 52),Z2329,Z2329⟩⟩,⟨⟨(R Z167 u8 8),Z3708,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z979,(R (R Z5352 u32 32) u96 96),Z979,Z979⟩,⟨Z1815,(R Z6688 u64 64),Z1815,Z1815⟩,⟨(R u49 Z2528 49),(R Z7463 u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u72 Z383 72),Z4104,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨Z1165,Z5611,Z1165,Z1165⟩,⟨Z1963,Z6860,Z1963,Z1963⟩,⟨(R (R (R Z2837 u103 103) u120 120) u127 127),(R Z7565 u64 64),(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R (R Z2837 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z547,Z4599,Z547,Z547⟩,⟨Z1360,Z6138,Z1360,Z1360⟩,⟨Z2219,(R Z7139 u52 52),Z2219,Z2219⟩,⟨Z3199,(R Z7762 u64 64),Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3527,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z767,Z5117,Z767,Z767⟩,⟨(R u29 Z1509 29),Z6550,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2365 109),(R Z7373 u55 55),(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3760,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1019,Z5388,Z1019,Z1019⟩,⟨Z1848,Z6754,Z1848,Z1848⟩,⟨(R u49 Z2589 49),(R Z7481 u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u65 Z441 65),Z4219,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u88 (R u72 Z1230 72) 88),(R (R Z5719 u32 32) u96 96),(R u88 (R u72 Z1230 72) 88),(R u88 (R u72 Z1230 72) 88)⟩,⟨(R (R (R u39 Z2003 39) u47 47) u55 55),Z6887,(R (R (R u39 Z2003 39) u47 47) u55 55),(R (R (R u39 Z2003 39) u47 47) u55 55)⟩,⟨(R u60 Z2958 60),Z7690,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z566,Z4925,Z566,Z566⟩,⟨Z1393,(R Z6218 u55 55),Z1393,Z1393⟩,⟨Z2241,(R Z7191 u80 80),Z2241,Z2241⟩,⟨(R (R (R Z3314 u96 96) u120 120) u127 127),(R Z7792 u55 55),(R (R (R Z3314 u96 96) u120 120) u127 127),(R (R (R Z3314 u96 96) u120 120) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3575,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z5198,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1591 93),(R Z6608 u52 52),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2475,(R (R Z7407 u55 55) u80 80),Z2475,Z2475⟩⟩,⟨⟨(R Z273 u8 8),Z3860,(R Z273 u8 8),(R Z273 u8 8)⟩,⟨Z1039,Z5475,Z1039,Z1039⟩,⟨Z1864,(R (R Z6787 u52 52) u80 80),Z1864,Z1864⟩,⟨(R Z2677 u120 120),(R Z7521 u64 64),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z486,(R (R Z4426 u32 32) u96 96),Z486,Z486⟩,⟨Z1318,Z5974,Z1318,Z1318⟩,⟨(R (R Z2077 u103 103) u120 120),(R Z6995 u52 52),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R u63 (R u60 Z3006 60) 63),(R Z7718 u52 52),(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨Z582,Z4973,Z582,Z582⟩,⟨Z1413,(R Z6318 u80 80),Z1413,Z1413⟩,⟨(R u60 Z2258 60),Z7248,(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨Z3351,(R Z7816 u64 64),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3644,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z932,Z5280,Z932,Z932⟩,⟨Z1735,(R Z6656 u52 52),Z1735,Z1735⟩,⟨(R u113 Z2507 113),(R Z7442 u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z300,Z3883,Z300,Z300⟩,⟨(R Z1118 u24 24),(R Z5544 u106 106),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1925,Z6837,Z1925,Z1925⟩,⟨Z2754,Z7541,Z2754,Z2754⟩⟩,⟨⟨Z518,(R (R Z4530 u32 32) u96 96),Z518,Z518⟩,⟨Z1343,(R Z6026 u64 64),Z1343,Z1343⟩,⟨Z2158,(R Z7080 u80 80),Z2158,Z2158⟩,⟨(R (R u60 (R Z3073 u52 52) 60) u64 64),(R Z7742 u52 52),(R (R u60 (R Z3073 u52 52) 60) u64 64),(R (R u60 (R Z3073 u52 52) 60) u64 64)⟩⟩,⟨⟨Z611,Z5016,Z611,Z611⟩,⟨(R Z1463 u124 124),Z6370,(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R (R (R u45 Z2312 45) u47 47) u61 61),(R Z7286 u64 64),(R (R (R u45 Z2312 45) u47 47) u61 61),(R (R (R u45 Z2312 45) u47 47) u61 61)⟩,⟨Z3424,(R (R Z7836 u52 52) u64 64),Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3488,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z696,(R (R Z5091 u32 32) u96 96),Z696,Z696⟩,⟨(R u93 Z1492 93),(R Z6446 u64 64),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2333 45),Z7345,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z176,Z3716,Z176,Z176⟩,⟨Z984,(R (R Z5363 u32 32) u96 96),Z984,Z984⟩,⟨Z1820,(R (R Z6697 u55 55) u64 64),Z1820,Z1820⟩,⟨(R u49 Z2532 49),(R (R Z7467 u64 64) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u72 Z392 72),(R (R Z4146 u32 32) u96 96),(R u72 Z392 72),(R u72 Z392 72)⟩,⟨(R (R Z1172 u24 24) u55 55),(R (R (R Z5656 u32 32) u96 96) u106 106),(R (R Z1172 u24 24) u55 55),(R (R Z1172 u24 24) u55 55)⟩,⟨Z1971,(R Z6865 u55 55),Z1971,Z1971⟩,⟨(R (R u56 (R (R (R Z2862 u24 24) u52 52) u55 55) 56) u64 64),(R Z7593 u55 55),(R (R u56 (R (R (R Z2862 u24 24) u52 52) u55 55) 56) u64 64),(R (R u56 (R (R (R Z2862 u24 24) u52 52) u55 55) 56) u64 64)⟩⟩,⟨⟨Z554,(R Z4652 u106 106),Z554,Z554⟩,⟨Z1369,(R Z6154 u55 55),Z1369,Z1369⟩,⟨Z2225,(R Z7157 u64 64),Z2225,Z2225⟩,⟨Z3206,(R Z7770 u52 52),Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3534,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z774 u80 80),(R (R Z5138 u32 32) u96 96),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1533 93),Z6564,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2435,(R Z7383 u52 52),Z2435,Z2435⟩⟩,⟨⟨(R u65 Z227 65),Z3765,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1023,(R (R Z5420 u32 32) u96 96),Z1023,Z1023⟩,⟨Z1852,(R Z6758 u52 52),Z1852,Z1852⟩,⟨(R u113 Z2603 113),(R (R (R Z7485 u55 55) u64 64) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z459,(R (R Z4270 u32 32) u96 96),Z459,Z459⟩,⟨Z1254,(R (R (R Z5733 u32 32) u96 96) u106 106),Z1254,Z1254⟩,⟨(R u56 (R u39 Z2033 39) 56),(R Z6938 u80 80),(R u56 (R u39 Z2033 39) 56),(R u56 (R u39 Z2033 39) 56)⟩,⟨Z2971,Z7697,Z2971,Z2971⟩⟩,⟨⟨Z570,(R Z4930 u106 106),Z570,Z570⟩,⟨Z1400,(R Z6232 u64 64),Z1400,Z1400⟩,⟨(R u60 Z2245 60),(R (R Z7198 u55 55) u80 80),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨Z3318,(R Z7799 u55 55),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3593,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z894,(R (R Z5236 u32 32) u96 96),Z894,Z894⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6616 u55 55),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2484 u80 80),(R Z7415 u80 80),(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨Z281,Z3866,Z281,Z281⟩,⟨(R u29 Z1057 29),Z5501,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1868,Z6798,Z1868,Z1868⟩,⟨(R u113 Z2708 113),(R Z7525 u52 52),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z497,Z4448,Z497,Z497⟩,⟨Z1323,Z6004,Z1323,Z1323⟩,⟨(R u109 Z2121 109),(R Z7012 u55 55),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z3041,(R (R Z7722 u52 52) u64 64),Z3041,Z3041⟩⟩,⟨⟨Z588,Z4985,Z588,Z588⟩,⟨(R u60 Z1422 60),(R Z6330 u80 80),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨Z2273,(R Z7253 u55 55),Z2273,Z2273⟩,⟨Z3359,(R Z7821 u52 52),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3652,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z941,(R (R Z5316 u32 32) u96 96),Z941,Z941⟩,⟨(R Z1759 u106 106),(R Z6664 u52 52),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2511 113),(R Z7448 u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u39 Z318 39),Z4052,(R u39 Z318 39),(R u39 Z318 39)⟩,⟨(R u88 Z1124 88),(R Z5566 u106 106),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1936,Z6843,Z1936,Z1936⟩,⟨Z2777,(R Z7545 u64 64),Z2777,Z2777⟩⟩,⟨⟨Z531,(R (R Z4534 u32 32) u96 96),Z531,Z531⟩,⟨Z1348,Z6046,Z1348,Z1348⟩,⟨Z2189,Z7087,Z2189,Z2189⟩,⟨(R (R u60 (R Z3077 u52 52) 60) u64 64),(R Z7747 u64 64),(R (R u60 (R Z3077 u52 52) 60) u64 64),(R (R u60 (R Z3077 u52 52) 60) u64 64)⟩⟩,⟨⟨(R Z616 u80 80),Z5027,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u29 Z1469 29),Z6382,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2316 109),(R Z7296 u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3434,(R (R Z7841 u52 52) u64 64),Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3496,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z720 u80 80),Z5103,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1496 93),(R Z6512 u52 52),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2337 45),Z7355,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨(R u72 Z180 72),Z3733,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨Z989,(R (R Z5368 u32 32) u96 96),Z989,Z989⟩,⟨Z1827,(R Z6708 u64 64),Z1827,Z1827⟩,⟨(R u113 Z2552 113),(R Z7471 u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z406,(R Z4164 u106 106),Z406,Z406⟩,⟨(R u88 Z1178 88),Z5666,(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨Z1975,(R Z6871 u52 52),Z1975,Z1975⟩,⟨(R (R u56 (R (R Z2866 u24 24) u52 52) 56) u64 64),(R Z7618 u52 52),(R (R u56 (R (R Z2866 u24 24) u52 52) 56) u64 64),(R (R u56 (R (R Z2866 u24 24) u52 52) 56) u64 64)⟩⟩,⟨⟨Z558,Z4687,Z558,Z558⟩,⟨Z1382,Z6194,Z1382,Z1382⟩,⟨Z2232,Z7165,Z2232,Z2232⟩,⟨(R (R u63 (R (R (R Z3232 u47 47) u55 55) u61 61) 63) u64 64),Z7777,(R (R u63 (R (R (R Z3232 u47 47) u55 55) u61 61) 63) u64 64),(R (R u63 (R (R (R Z3232 u47 47) u55 55) u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3542,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z784,(R (R Z5143 u32 32) u96 96),Z784,Z784⟩,⟨Z1553,(R Z6580 u52 52),Z1553,Z1553⟩,⟨(R (R Z2458 u47 47) u64 64),Z7390,(R (R Z2458 u47 47) u64 64),(R (R Z2458 u47 47) u64 64)⟩⟩,⟨⟨Z247,Z3827,Z247,Z247⟩,⟨(R u88 Z1027 88),(R (R Z5455 u32 32) u96 96),(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨Z1856,Z6768,Z1856,Z1856⟩,⟨(R u113 Z2613 113),Z7492,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z472,(R Z4288 u106 106),Z472,Z472⟩,⟨(R u93 Z1286 93),(R (R Z5745 u32 32) u96 96),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2041,(R Z6944 u80 80),Z2041,Z2041⟩,⟨(R Z2994 u124 124),Z7709,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z574,(R (R Z4941 u32 32) u96 96),Z574,Z574⟩,⟨Z1405,(R Z6278 u55 55),Z1405,Z1405⟩,⟨Z2249,Z7207,Z2249,Z2249⟩,⟨Z3325,(R Z7805 u52 52),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3620,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z908,(R (R Z5258 u32 32) u96 96),Z908,Z908⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6630 u52 52),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2490 49),(R (R Z7422 u64 64) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u72 Z286 72),Z3875,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨(R u93 Z1082 93),(R Z5525 u106 106),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u45 (R u39 Z1873 39) 45),(R Z6812 u52 52),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u113 Z2726 113),(R Z7533 u52 52),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z507 u106 106),(R (R Z4513 u32 32) u96 96),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1330,(R Z6013 u55 55),Z1330,Z1330⟩,⟨Z2138,(R (R Z7023 u52 52) u55 55),Z2138,Z2138⟩,⟨(R (R Z3048 u124 124) u127 127),(R (R Z7729 u55 55) u64 64),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨Z594,(R (R Z5002 u32 32) u96 96),Z594,Z594⟩,⟨(R u60 Z1429 60),(R Z6341 u80 80),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R (R Z2289 u106 106) u124 124),(R Z7266 u52 52),(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨Z3376,(R Z7826 u64 64),Z3376,Z3376⟩⟩⟩,⟨⟨⟨Z139,Z3675,Z139,Z139⟩,⟨Z959,Z5325,Z959,Z959⟩,⟨(R Z1763 u106 106),(R (R Z6672 u52 52) u64 64),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2515 113),(R (R Z7452 u64 64) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u72 Z329 72),(R (R Z4079 u32 32) u96 96),(R u72 Z329 72),(R u72 Z329 72)⟩,⟨(R u88 Z1134 88),(R (R Z5598 u32 32) u96 96),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1943,(R Z6850 u52 52),Z1943,Z1943⟩,⟨(R Z2781 u120 120),(R (R Z7553 u52 52) u55 55),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z537,(R (R Z4547 u32 32) u96 96),Z537,Z537⟩,⟨Z1352,(R Z6078 u52 52),Z1352,Z1352⟩,⟨Z2199,Z7092,Z2199,Z2199⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7753 u64 64),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z5062 u32 32) u96 96),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1474 29),(R Z6398 u64 64),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2320 109),(R (R Z7301 u52 52) u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3455,Z7846,Z3455,Z3455⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32995 ok32995)
