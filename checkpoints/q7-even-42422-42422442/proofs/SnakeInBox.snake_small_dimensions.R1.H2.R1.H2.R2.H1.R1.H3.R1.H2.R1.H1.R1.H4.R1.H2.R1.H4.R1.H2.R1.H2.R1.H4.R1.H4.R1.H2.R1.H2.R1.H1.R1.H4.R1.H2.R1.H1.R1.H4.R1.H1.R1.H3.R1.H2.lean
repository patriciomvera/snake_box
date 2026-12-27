import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1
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
private def s33710 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3416479) (lf 17181376568) (lf 57349)) (node (lf 990895282651873428) (lf 954862087988478004) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 101717107974297) (lf 7822320306140008218676) (lf 101717107974297) (lf 101717107974297)) (node (lf 1761481) (lf 7305577260705321746440) (lf 1761481) (lf 1761481))) (node (node (lf 40134926082057) (lf 3277113) (lf 140753327390756) (lf 40134926082057)) (node (lf 57727112241161) (lf 7822104113566684741648) (lf 57727112241161) (lf 57727112241161)) (node (lf 1441187619047669808) (lf 1130494775062216712) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1892581) (lf 1062977064535916552) (lf 1892581) (lf 1892581))) (node (node (lf 122887) (lf 3375473) (lf 8560226106682844512324) (lf 122887)) (node (lf 91277957943850287122169870) (lf 7084360455804573614104) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 128106595147913) (lf 882790749182656534) (lf 128106595147913) (lf 128106595147913)) (node (lf 130307833233612) (lf 1153049057485979662) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 117108525670547) (lf 900803493190197272) (lf 117108525670547) (lf 117108525670547)) (node (lf 64325255864341) (lf 6715398561528040243240) (lf 64325255864341) (lf 64325255864341)) (node (lf 5436448841) (lf 882802294390292528) (lf 5436448841) (lf 5436448841)) (node (lf 17114783975) (lf 7674674279463350894614) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 7158066364012550996100) (lf 3178773) (lf 15839395920) (lf 7158066364012550996100)) (node (lf 1466531) (lf 1144014371850010678) (lf 1466531) (lf 1466531)) (node (lf 12953526425) (lf 8265042165009354391606) (lf 12953526425) (lf 12953526425)) (node (lf 190221686292554) (lf 107761266884616) (lf 190221686292554) (lf 190221686292554))) (node (node (lf 92919001391241) (lf 3227973) (lf 140753327407142) (lf 92919001391241)) (node (lf 97318121824393) (lf 7527055287578597376016) (lf 97318121824393) (lf 97318121824393)) (node (lf 614467) (lf 698136016963354636) (lf 614467) (lf 614467)) (node (lf 7852597349) (lf 15838838796) (lf 7852597349) (lf 7852597349))) (node (node (lf 44533509398543) (lf 3391869) (lf 9076843028238220197958) (lf 44533509398543)) (node (lf 8781505959783715618958) (lf 9371810764144247308312) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 614411) (lf 16845930564) (lf 614411) (lf 614411)) (node (lf 8523735087) (lf 135249863294996) (lf 8523735087) (lf 8523735087))) (node (node (lf 3691192343) (lf 819744752848519196) (lf 3691192343) (lf 3691192343)) (node (lf 9002857885867424759972) (lf 7896071247040891846696) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 5704933395) (lf 1044936279022436408) (lf 5704933395) (lf 5704933395)) (node (lf 2023657) (lf 8781587010278994346006) (lf 2023657) (lf 2023657)))) (node (node (node (lf 10000375941) (lf 3490079) (lf 17181868148) (lf 10000375941)) (node (lf 1026919682161262724) (lf 954873085252239432) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1466539) (lf 8265060184905422045248) (lf 1466539) (lf 1466539)) (node (lf 6510321741) (lf 6789149491433807593480) (lf 6510321741) (lf 6510321741))) (node (node (lf 7453250302387237781643) (lf 3490127) (lf 1062963873080541232) (lf 7453250302387237781643)) (node (lf 8560118005452542083208) (lf 7896071233846752313360) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 5839069255) (lf 10403037198) (lf 5839069255) (lf 5839069255)) (node (lf 9003074085041038983332) (lf 101164599672846) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 114910844559501) (lf 734172510832263184) (lf 114910844559501) (lf 114910844559501)) (node (lf 401425) (lf 7084306414808068325404) (lf 401425) (lf 401425)) (node (lf 121510062301381) (lf 2097403) (lf 121510062301381) (lf 121510062301381)) (node (lf 202317119488048) (lf 140753327259668) (lf 202317119488048) (lf 202317119488048))) (node (node (lf 963853893275631750) (lf 783718705078321192) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 93696104730988573316399126) (lf 8264952088618760306734) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 12544308438262509879316) (lf 140750642962500) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 2056427) (lf 15839035428) (lf 2056427) (lf 2056427)))) (node (node (node (lf 4765048839) (lf 3522861) (lf 7305739405685070168100) (lf 4765048839)) (node (lf 127005875364007) (lf 1144030864524427348) (lf 127005875364007) (lf 127005875364007)) (node (lf 516151) (lf 9371900864724097204300) (lf 516151) (lf 516151)) (node (lf 17114603743) (lf 8781478916191355863048) (lf 17114603743) (lf 17114603743))) (node (node (lf 112710479126669) (lf 3490139) (lf 1062958376059191352) (lf 112710479126669)) (node (lf 3288637453) (lf 7084252369413516525592) (lf 3288637453) (lf 3288637453)) (node (lf 57729259986953) (lf 1130493676355878932) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040911015) (lf 9002749776382260445198) (lf 16040911015) (lf 16040911015))) (node (node (lf 7748434236364146507923) (lf 1008885487811190800) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3557187603) (lf 7379562406379015110684) (lf 3557187603) (lf 3557187603)) (node (lf 5033746447) (lf 140748495478820) (lf 5033746447) (lf 5033746447)) (node (lf 13724904574675183108148) (lf 6493992586751244533782) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 12416393367) (lf 1008913530189774888) (lf 12416393367) (lf 12416393367)) (node (lf 1515577) (lf 8265096203806836424750) (lf 1515577) (lf 1515577)) (node (lf 14430134471) (lf 1098992668690514000) (lf 14430134471) (lf 14430134471)) (node (lf 9445881521099734106302) (lf 108863462883376) (lf 9445881521099734106302) (lf 9445881521099734106302))))) (node (node (node (node (lf 1204357) (lf 3547567) (lf 15839297604) (lf 1204357)) (node (lf 157234323701774) (lf 1008905279020490804) (lf 157234323701774) (lf 157234323701774)) (node (lf 12953526455) (lf 7896125296833490157620) (lf 12953526455) (lf 12953526455)) (node (lf 1843413) (lf 1153002877594271752) (lf 1843413) (lf 1843413))) (node (node (lf 79791760605869319544422404) (lf 3506491) (lf 8560081975002093977638) (lf 79791760605869319544422404)) (node (lf 31338833158153) (lf 6420169578360718196752) (lf 31338833158153) (lf 31338833158153)) (node (lf 106115557171377) (lf 1130504670667014152) (lf 106115557171377) (lf 106115557171377)) (node (lf 1876131) (lf 140753327161352) (lf 1876131) (lf 1876131))) (node (node (lf 783705509597364358) (lf 3539313) (lf 1062977068562448452) (lf 783705509597364358)) (node (lf 97318524510351) (lf 9371756720948718764056) (lf 97318524510351) (lf 97318524510351)) (node (lf 15638012101) (lf 1071941933532561430) (lf 15638012101) (lf 15638012101)) (node (lf 130307833233612) (lf 82473304375316) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 99516071190661) (lf 954852741401444376) (lf 99516071190661) (lf 99516071190661)) (node (lf 11363716797751741530132) (lf 8264925063722461151272) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 6510223377) (lf 1130517867491098672) (lf 6510223377) (lf 6510223377)) (node (lf 16577650871) (lf 7305793441184017317910) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 2483101701) (lf 3408153) (lf 17181573200) (lf 2483101701)) (node (lf 6778331173) (lf 954868685058244672) (lf 6778331173) (lf 6778331173)) (node (lf 516139) (lf 7896161326730020814902) (lf 516139) (lf 516139)) (node (lf 1810587) (lf 15838806024) (lf 1810587) (lf 1810587))) (node (node (lf 6198790635083801870468) (lf 3211591) (lf 1062950678940811312) (lf 6198790635083801870468)) (node (lf 128104447402121) (lf 9371729694952907980816) (lf 128104447402121) (lf 128104447402121)) (node (lf 1663171) (lf 738675560435449868) (lf 1663171) (lf 1663171)) (node (lf 7852564517) (lf 1062977064804352012) (lf 7852564517) (lf 7852564517))) (node (node (lf 44533509398537) (lf 3506557) (lf 1153055658313941062) (lf 44533509398537)) (node (lf 4362477615) (lf 9371846792941266337816) (lf 4362477615) (lf 4362477615)) (node (lf 1679437) (lf 16846028880) (lf 1679437) (lf 1679437)) (node (lf 1144045712696983726) (lf 7674674278363839266836) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 5838659603) (lf 900827138327379996) (lf 5838659603) (lf 5838659603)) (node (lf 9002857885867424645268) (lf 8265042157312772997160) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14430150867) (lf 1130534360702631992) (lf 14430150867) (lf 14430150867)) (node (lf 2105589) (lf 1153049058022850582) (lf 2105589) (lf 2105589)))) (node (node (node (lf 13221666949) (lf 3260709) (lf 7305658340891777351716) (lf 13221666949)) (node (lf 56628003282983) (lf 1144024267454660680) (lf 56628003282983) (lf 56628003282983)) (node (lf 2056363) (lf 8265105220901695832128) (lf 2056363) (lf 2056363)) (node (lf 761941) (lf 6789194527430081380360) (lf 761941) (lf 761941))) (node (node (lf 1946296333) (lf 3391829) (lf 1071986465498316848) (lf 1946296333)) (node (lf 385067) (lf 8265042144118633463824) (lf 385067) (lf 385067)) (node (lf 118210990497927) (lf 792718756098211854) (lf 118210990497927) (lf 118210990497927)) (node (lf 7047274567) (lf 127552879132686) (lf 7047274567) (lf 7047274567))) (node (node (lf 7674638247921714299016) (lf 783705504496336912) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 106114751783081) (lf 8264898035527627112476) (lf 106114751783081) (lf 106114751783081)) (node (lf 121509793800333) (lf 1130500274499485732) (lf 121509793800333) (lf 121509793800333)) (node (lf 7986896979) (lf 96767089967126) (lf 7986896979) (lf 7986896979))) (node (node (lf 963870385950048390) (lf 864783498371137576) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 135802505339063) (lf 8264961095818015064110) (lf 135802505339063) (lf 135802505339063)) (node (lf 16443416773) (lf 1130531063107223622) (lf 16443416773) (lf 16443416773)) (node (lf 3113052) (lf 96768163708966) (lf 3113052) (lf 3113052)))) (node (node (node (lf 13355786375) (lf 3506479) (lf 9076626836764408348708) (lf 13355786375)) (node (lf 8486322021408760414342) (lf 1008923977362178134) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1040447) (lf 8265105231896812109908) (lf 1040447) (lf 1040447)) (node (lf 23623114844) (lf 1062957273326321672) (lf 23623114844) (lf 23623114844))) (node (node (lf 918813498284261508) (lf 3490145) (lf 1062963873617412152) (lf 918813498284261508)) (node (lf 164929563033612) (lf 9371648634557661675544) (lf 164929563033612) (lf 164929563033612)) (node (lf 57729796874249) (lf 1130512368053829652) (lf 57729796874249) (lf 57729796874249)) (node (lf 1908841) (lf 7674593210272011567118) (lf 1908841) (lf 1908841))) (node (node (lf 29139004465171) (lf 734172511369134104) (lf 29139004465171) (lf 29139004465171)) (node (lf 12282405043) (lf 9371810766343270563868) (lf 12282405043) (lf 12282405043)) (node (lf 1504246260973486094) (lf 1130504672680280102) (lf 1504246260973486094) (lf 1504246260973486094)) (node (lf 16443547829) (lf 8560027923010472411158) (lf 16443547829) (lf 16443547829))) (node (node (lf 828746454143238280) (lf 864786796906020910) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 35737953558569) (lf 9371954891426951331886) (lf 35737953558569) (lf 35737953558569)) (node (lf 16577650887) (lf 1108013062084804712) (lf 16577650887) (lf 16577650887)) (node (lf 17249067233) (lf 130853695766576) (lf 17249067233) (lf 17249067233))))) (node (node (node (node (lf 1204359) (lf 3260681) (lf 114362497499206) (lf 1204359)) (node (lf 157234323701774) (lf 900819985864613942) (lf 157234323701774) (lf 157234323701774)) (node (lf 106115288703145) (lf 9371909858729212428340) (lf 106115288703145) (lf 106115288703145)) (node (lf 1745049) (lf 7674521149379438624776) (lf 1745049) (lf 1745049))) (node (node (lf 92918464454791) (lf 3408193) (lf 8560118003799113007142) (lf 92918464454791)) (node (lf 57728186064937) (lf 7895909104260166680592) (lf 57728186064937) (lf 57728186064937)) (node (lf 9445602264933595545776) (lf 936833943771676680) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1892515) (lf 81373255860236) (lf 1892515) (lf 1892515))) (node (node (lf 95667176464518) (lf 3162487) (lf 1153052359644790852) (lf 95667176464518)) (node (lf 131403519221927) (lf 7896026202248525037592) (lf 131403519221927) (lf 131403519221927)) (node (lf 14027399305) (lf 16845668388) (lf 14027399305) (lf 14027399305)) (node (lf 909419) (lf 96766955749396) (lf 909419) (lf 909419))) (node (node (lf 117110136348821) (lf 1008889885857701912) (lf 117110136348821) (lf 117110136348821)) (node (lf 99517816152213) (lf 7379508369780556333096) (lf 99517816152213) (lf 99517816152213)) (node (lf 123709085524113) (lf 1130534360165761072) (lf 123709085524113) (lf 123709085524113)) (node (lf 140204310192311) (lf 1153029266813255702) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 4630618117) (lf 3440925) (lf 17181769832) (lf 4630618117)) (node (lf 99517145063557) (lf 1008911876090232867) (lf 99517145063557) (lf 99517145063557)) (node (lf 1548467) (lf 9371954895824997842998) (lf 1548467) (lf 1548467)) (node (lf 1728715) (lf 17180983304) (lf 1728715) (lf 1728715))) (node (node (lf 7379454317793767399558) (lf 3375437) (lf 7305793455477668479024) (lf 7379454317793767399558)) (node (lf 128104447385737) (lf 7896017190651223769104) (lf 128104447385737) (lf 128104447385737)) (node (lf 97926681115941660810297348) (lf 891797947766325260) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638241477) (lf 6051207674188580175886) (lf 15638241477) (lf 15638241477))) (node (node (lf 79724190736521) (lf 3408255) (lf 1071986467645800528) (lf 79724190736521)) (node (lf 3288719401) (lf 9371864807339775852568) (lf 3288719401) (lf 3288719401)) (node (lf 12248998395249496195084) (lf 2056428) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 7449944145) (lf 8560172037099036901396) (lf 7449944145) (lf 7449944145))) (node (node (lf 84023517546404981246148614) (lf 963859940924637212) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 65424767508519) (lf 8265096200508301541416) (lf 65424767508519) (lf 65424767508519)) (node (lf 1744981) (lf 936856485035114564) (lf 1744981) (lf 1744981)) (node (lf 2007225) (lf 1153055655092715542) (lf 2007225) (lf 2007225)))) (node (node (node (lf 1543577607) (lf 3211559) (lf 1153012775078117412) (lf 1543577607)) (node (lf 88859811084653856798556166) (lf 954875284275494988) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12685058205) (lf 8265060189303468556360) (lf 12685058205) (lf 12685058205)) (node (lf 761885) (lf 1062946278209880072) (lf 761885) (lf 761885))) (node (node (lf 5167489029) (lf 3408215) (lf 1153056756349190192) (lf 5167489029)) (node (lf 7181033515) (lf 8265060158517142978576) (lf 7181033515) (lf 7181033515)) (node (lf 8486466154191170060422) (lf 936833944174329870) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7986798631) (lf 17181032462) (lf 7986798631) (lf 7986798631))) (node (node (lf 1204243) (lf 864780748316999696) (lf 1204243) (lf 1204243)) (node (lf 864788446912512144) (lf 7895990175650529263644) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 8707800064226900869260) (lf 891802896575283236) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16577880275) (lf 114359276273686) (lf 16577880275) (lf 16577880275))) (node (node (lf 31337759301641) (lf 918826693899681832) (lf 31337759301641) (lf 31337759301641)) (node (lf 105015642742935) (lf 9371810776238875213870) (lf 105015642742935) (lf 105015642742935)) (node (lf 9003002017000365523092) (lf 1107994370387132486) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 210015244697662) (lf 114360350015526) (lf 210015244697662) (lf 210015244697662)))) (node (node (node (lf 11208417415) (lf 3424565) (lf 8560181053094384680996) (lf 11208417415)) (node (lf 31338833174565) (lf 1144037461594194016) (lf 31338833174565) (lf 31338833174565)) (node (lf 12819292335) (lf 698134917183275016) (lf 12819292335) (lf 12819292335)) (node (lf 17248821471) (lf 8560181037701221892104) (lf 17248821471) (lf 17248821471))) (node (node (lf 1171471) (lf 3309923) (lf 140753327554616) (lf 1171471)) (node (lf 61026184060967) (lf 8264898033328603856920) (lf 61026184060967) (lf 61026184060967)) (node (lf 13490512069) (lf 1130534358286712852) (lf 13490512069) (lf 13490512069)) (node (lf 15638241449) (lf 1153018271159943182) (lf 15638241449) (lf 15638241449))) (node (node (lf 29138736029701) (lf 783715955561054232) (lf 29138736029701) (lf 29138736029701)) (node (lf 16308953267) (lf 9371846795140289593372) (lf 16308953267) (lf 16308953267)) (node (lf 5436448841) (lf 1044926383417786406) (lf 5436448841) (lf 5436448841)) (node (lf 69826975260759) (lf 6494001593950499291158) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 1286173) (lf 1008913530592428078) (lf 1286173) (lf 1286173)) (node (lf 35737953542169) (lf 8264961099116549947444) (lf 35737953542169) (lf 35737953542169)) (node (lf 135804116066455) (lf 140753461534830) (lf 135804116066455) (lf 135804116066455)) (node (lf 141304291655872) (lf 107764488110136) (lf 141304291655872) (lf 141304291655872))))) (node (node (node (node (lf 1335435) (lf 3244301) (lf 134153707094086) (lf 1335435)) (node (lf 417827) (lf 963870386754863158) (lf 417827) (lf 417827)) (node (lf 12416622761) (lf 7896071254737473241142) (lf 12416622761) (lf 12416622761)) (node (lf 1646745) (lf 90169080578056) (lf 1646745) (lf 1646745))) (node (node (lf 92918464454789) (lf 3522881) (lf 1062963872409452582) (lf 92918464454789)) (node (lf 101716168335525) (lf 7527028265980833103888) (lf 101716168335525) (lf 101716168335525)) (node (lf 1153027620096901296) (lf 1071941932593037320) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 1990851) (lf 101164465455116) (lf 1990851) (lf 1990851))) (node (node (lf 26939175854093) (lf 3449251) (lf 9076734941847163109446) (lf 26939175854093)) (node (lf 7010555477762724118670) (lf 7527136356769936703512) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1663051) (lf 16845766704) (lf 1663051) (lf 1663051)) (node (lf 7449927727) (lf 114359142055956) (lf 7449927727) (lf 7449927727))) (node (node (lf 7822230218758660702340) (lf 756694358065217564) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 103915996881045) (lf 7379517376979811090472) (lf 103915996881045) (lf 103915996881045)) (node (lf 123159329702032) (lf 140749300785200) (lf 123159329702032) (lf 123159329702032)) (node (lf 2023669) (lf 8781541974282720559126) (lf 2023669) (lf 2023669)))) (node (node (node (lf 9463472261) (lf 3359007) (lf 2097388) (lf 9463472261)) (node (lf 810740302977712260) (lf 1144019869408149568) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 1564851) (lf 8265042170506912530496) (lf 1564851) (lf 1564851)) (node (lf 1663131) (lf 8560027915313891016712) (lf 1663131) (lf 1663131))) (node (node (lf 9597722763) (lf 3539277) (lf 8560181059691454447664) (lf 9597722763)) (node (lf 128105521160329) (lf 7896026197850478526480) (lf 128105521160329) (lf 128105521160329)) (node (lf 8412634141899923931268) (lf 1107970729880502284) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15906676901) (lf 1153003977508569102) (lf 15906676901) (lf 15906676901))) (node (node (lf 114908697059465) (lf 3539327) (lf 1153052362060709992) (lf 114908697059465)) (node (lf 3288670225) (lf 9371909843336049639448) (lf 3288670225) (lf 3288670225)) (node (lf 114912724082885) (lf 16846323828) (lf 114912724082885) (lf 114912724082885)) (node (lf 202317522337840) (lf 8560226080294565445652) (lf 202317522337840) (lf 202317522337840))) (node (node (lf 118209782161559) (lf 1008892084880957468) (lf 118209782161559) (lf 118209782161559)) (node (lf 34638307581975) (lf 6715425586424339398702) (lf 34638307581975) (lf 34638307581975)) (node (lf 51132995510293) (lf 138004548583492) (lf 51132995510293) (lf 51132995510293)) (node (lf 1908921) (lf 107763145932836) (lf 1908921) (lf 1908921)))) (node (node (node (lf 2617368583) (lf 3375405) (lf 1062946280088928292) (lf 2617368583)) (node (lf 127005338443943) (lf 1008918479804039244) (lf 127005338443943) (lf 127005338443943)) (node (lf 4362592303) (lf 9371909869724328706120) (lf 4362592303) (lf 4362592303)) (node (lf 14832804045) (lf 7305739390291907379208) (lf 14832804045) (lf 14832804045))) (node (node (lf 112709673787531) (lf 3359067) (lf 1062957276547547192) (lf 112709673787531)) (node (lf 1053937981793255562) (lf 8265105194513416765456) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 57729259987013) (lf 1107970730014720014) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638257863) (lf 7231862345302922264590) (lf 15638257863) (lf 15638257863))) (node (node (lf 10134659219) (lf 918841536031588368) (lf 10134659219) (lf 10134659219)) (node (lf 864788446912512144) (lf 7379508363183486566428) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 5436432399) (lf 1071946881670430756) (lf 5436432399) (lf 5436432399)) (node (lf 7852679221) (lf 134150485868566) (lf 7852679221) (lf 7852679221))) (node (node (lf 1261038683667202056) (lf 963877533915988008) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 9076653869361651925142) (lf 7822338317239982850094) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 65426780905495) (lf 1130531063778312272) (lf 65426780905495) (lf 65426780905495)) (node (lf 141304358887647) (lf 135251071254566) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 1122313) (lf 3424567) (lf 1062977066414964772) (lf 1122313)) (node (lf 26940786663433) (lf 6641512492847125954576) (lf 26940786663433) (lf 26940786663433)) (node (lf 1441187619047669808) (lf 16845438984) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1153045214564942032) (lf 1062963870396186632) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 3154255887) (lf 3309929) (lf 8560181070686570725444) (lf 3154255887)) (node (lf 61026049777679) (lf 7895990173451506008088) (lf 61026049777679) (lf 61026049777679)) (node (lf 128107132035271) (lf 738675561106538518) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040960235) (lf 1153030365788028942) (lf 16040960235) (lf 16040960235))) (node (node (lf 83418980840614172431630340) (lf 819738699561877528) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 64325255864371) (lf 8265105201110486532124) (lf 64325255864371) (lf 64325255864371)) (node (lf 5436416017) (lf 140748629696550) (lf 5436416017) (lf 5436416017)) (node (lf 13798732086116386390070) (lf 1062946279149404182) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 103914386137229) (lf 864790095440904244) (lf 103914386137229) (lf 103914386137229)) (node (lf 11511025036863824265240) (lf 7822284277342989189172) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1761493) (lf 81372987424776) (lf 1761493) (lf 1761493)) (node (lf 3293443) (lf 15839199288) (lf 3293443) (lf 3293443)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3449251) (lf 108864805060676) (lf 77978150488493595035746308)) (node (lf 990895282651873420) (lf 963869287243235380) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12416639157) (lf 7896107282434980642868) (lf 12416639157) (lf 12416639157)) (node (lf 14430052505) (lf 7674512142180183867400) (lf 14430052505) (lf 14430052505))) (node (node (lf 79790579942186610048679940) (lf 3359035) (lf 1153052357497307172) (lf 79790579942186610048679940)) (node (lf 31339370061861) (lf 7895891089861657165840) (lf 31339370061861) (lf 31339370061861)) (node (lf 175926222979120) (lf 792718755695558664) (lf 175926222979120) (lf 175926222979120)) (node (lf 1925349) (lf 9076842994153359736840) (lf 1925349) (lf 1925349))) (node (node (lf 385039) (lf 3408241) (lf 1062963874422718532) (lf 385039)) (node (lf 91277957943850287122137102) (lf 7379508360984463310872) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14027399365) (lf 891797948437413910) (lf 14027399365) (lf 14027399365)) (node (lf 15906717924) (lf 1071986463216615438) (lf 15906717924) (lf 15906717924))) (node (node (lf 86321931657349) (lf 900827138058944536) (lf 86321931657349) (lf 86321931657349)) (node (lf 64324987297813) (lf 7379481348182792060968) (lf 64324987297813) (lf 64324987297813)) (node (lf 6510223437) (lf 891809493645049904) (lf 6510223437) (lf 6510223437)) (node (lf 17114783959) (lf 1062950677195980822) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 1089541) (lf 3277077) (lf 130855843250256) (lf 1089541)) (node (lf 1351717) (lf 1144014369366499382) (lf 1351717) (lf 1351717)) (node (lf 12416524441) (lf 9371846809433940754486) (lf 12416524441) (lf 12416524441)) (node (lf 1827037) (lf 108860778528776) (lf 1827037) (lf 1827037))) (node (node (lf 110511187435657) (lf 3293509) (lf 1153052357631524902) (lf 110511187435657)) (node (lf 128104984289447) (lf 7822203192758487072784) (lf 128104984289447) (lf 128104984289447)) (node (lf 680003) (lf 698139315498287116) (lf 680003) (lf 680003)) (node (lf 7047258181) (lf 135249326424076) (lf 7047258181) (lf 7047258181))) (node (node (lf 26939175837705) (lf 3416479) (lf 1153049061244076102) (lf 26939175837705)) (node (lf 8781505959233624260750) (lf 7822320290746845429784) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 15772262603) (lf 13288824902) (lf 15772262603) (lf 15772262603)) (node (lf 140203773485231) (lf 17181081620) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 5838675991) (lf 864780749122306076) (lf 5838675991) (lf 5838675991)) (node (lf 9002857885867424759956) (lf 8265006128515753967656) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 7718232147) (lf 1130531062167699512) (lf 7718232147) (lf 7718232147)) (node (lf 16577798329) (lf 1153035863883120662) (lf 16577798329) (lf 16577798329)))) (node (node (node (lf 11074117765) (lf 3522847) (lf 17181884534) (lf 11074117765)) (node (lf 1368103) (lf 963880277192015939) (lf 1368103) (lf 1368103)) (node (lf 1466523) (lf 7896161332227578953792) (lf 1466523) (lf 1466523)) (node (lf 794717) (lf 8560036922513145774088) (lf 794717) (lf 794717))) (node (node (lf 1155085) (lf 3539279) (lf 1062977067220271152) (lf 1155085)) (node (lf 8560118009301034123400) (lf 8265006115321614434320) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 6912925767) (lf 16845488142) (lf 6912925767) (lf 6912925767)) (node (lf 1892455) (lf 107761669537806) (lf 1892455) (lf 1892455))) (node (node (lf 114910844559497) (lf 756694357259911184) (lf 114910844559497) (lf 114910844559497)) (node (lf 4362477609) (lf 7379454319987958022172) (lf 4362477609) (lf 4362477609)) (node (lf 130306155323589) (lf 747687708499165220) (lf 130306155323589) (lf 130306155323589)) (node (lf 7986913395) (lf 1153055654958497812) (lf 7986913395) (lf 7986913395))) (node (node (lf 963870386017198226) (lf 810740302842593320) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 101717107957927) (lf 9371756733043346669614) (lf 101717107957927) (lf 101717107957927)) (node (lf 14295916741) (lf 936857584546742342) (lf 14295916741) (lf 14295916741)) (node (lf 25502318684) (lf 134151425392676) (lf 25502318684) (lf 25502318684)))) (node (node (node (lf 9597689991) (lf 3359023) (lf 8560118002699601379364) (lf 9597689991)) (node (lf 6715398561535624495238) (lf 1144030862041055299) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 8523341879) (lf 8265105227498765598796) (lf 8523341879) (lf 8523341879)) (node (lf 17114587351) (lf 9002839845076273135624) (lf 17114587351) (lf 17114587351))) (node (node (lf 112710479093893) (lf 3318163) (lf 9002902921859335503928) (lf 112710479093893)) (node (lf 1351106279309082636) (lf 7379400274593406222360) (lf 1351106279309082636) (lf 1351106279309082636)) (node (lf 57729796874309) (lf 1130504671472320532) (lf 57729796874309) (lf 57729796874309)) (node (lf 16577781959) (lf 9076536752677232869390) (lf 16577781959) (lf 16577781959))) (node (node (lf 1220629) (lf 1008913528579162128) (lf 1220629) (lf 1220629)) (node (lf 7717953587) (lf 7822284264148849655836) (lf 7717953587) (lf 7717953587)) (node (lf 7449698319) (lf 140754334023716) (lf 7449698319) (lf 7449698319)) (node (lf 16443662549) (lf 6789140491931134230550) (lf 16443662549) (lf 16443662549))) (node (node (lf 10268876937) (lf 1144006675268616232) (lf 10268876937) (lf 10268876937)) (node (lf 35737953558581) (lf 9371900848231422787630) (lf 35737953558581) (lf 35737953558581)) (node (lf 14430134423) (lf 1107999867945271376) (lf 14430134423) (lf 14430134423)) (node (lf 9445881521099733975230) (lf 114361021104176) (lf 9445881521099733975230) (lf 9445881521099733975230))))) (node (node (node (node (lf 1335429) (lf 3383707) (lf 134153572876356) (lf 1335429)) (node (lf 19193315342) (lf 1008913530995081268) (lf 19193315342) (lf 19193315342)) (node (lf 101717107875993) (lf 8265060178308352278580) (lf 101717107875993) (lf 101717107875993)) (node (lf 15101239449) (lf 82472499068936) (lf 15101239449) (lf 15101239449))) (node (node (lf 79791760605869320014209030) (lf 3522875) (lf 1062946280223146022) (lf 79791760605869320014209030)) (node (lf 57728185999397) (lf 6641530507245635469328) (lf 57728185999397) (lf 57728185999397)) (node (lf 141300197728433) (lf 882790748243132424) (lf 141300197728433) (lf 141300197728433)) (node (lf 1925351) (lf 1153052355618258952) (lf 1925351) (lf 1925351))) (node (node (lf 79174434898054) (lf 3195253) (lf 9076843027138708570180) (lf 79174434898054)) (node (lf 131403519221931) (lf 7084369463003828371480) (lf 131403519221931) (lf 131403519221931)) (node (lf 13490495625) (lf 1098963531296833558) (lf 13490495625) (lf 13490495625)) (node (lf 15906668748) (lf 7674521155976508391444) (lf 15906668748) (lf 15906668748))) (node (node (lf 117110136316053) (lf 954846689523949592) (lf 117110136316053) (lf 117110136316053)) (node (lf 11363716796102272647188) (lf 9371729708147047514152) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 123709085556937) (lf 1044931880975925296) (lf 123709085556937) (lf 123709085556937)) (node (lf 140204310421687) (lf 7674728322658879438870) (lf 140204310421687) (lf 140204310421687)))) (node (node (node (lf 4630585349) (lf 3424537) (lf 15839592552) (lf 4630585349)) (node (lf 3557072901) (lf 954868679756505152) (lf 3557072901) (lf 3557072901)) (node (lf 417835) (lf 8265096208204882935862) (lf 417835) (lf 417835)) (node (lf 1827027) (lf 130851011411976) (lf 1827027) (lf 1827027))) (node (node (lf 7379382255801213173892) (lf 3293511) (lf 9002839867066505691184) (lf 7379382255801213173892)) (node (lf 101716705222821) (lf 7379508356586416799760) (lf 101716705222821) (lf 101716705222821)) (node (lf 1728707) (lf 747682759690207244) (lf 1728707) (lf 1728707)) (node (lf 6778560549) (lf 140753327194124) (lf 6778560549) (lf 6778560549))) (node (node (lf 10035244958226898321416) (lf 3539325) (lf 1062977069367754832) (lf 10035244958226898321416)) (node (lf 3288719377) (lf 7822338305145354944536) (lf 3288719377) (lf 3288719377)) (node (lf 42336231399437) (lf 15570526312) (lf 42336231399437) (lf 42336231399437)) (node (lf 131407344877742) (lf 1153022669609173012) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 47832446984211) (lf 918820090991370268) (lf 47832446984211) (lf 47832446984211)) (node (lf 1499191) (lf 9371846801737359360040) (lf 1499191) (lf 1499191)) (node (lf 16309215443) (lf 1130537659237564472) (lf 16309215443) (lf 16309215443)) (node (lf 17248985273) (lf 1071986463753486358) (lf 17248985273) (lf 17248985273)))) (node (node (node (lf 13221798021) (lf 3309861) (lf 8560036937906308562980) (lf 13221798021)) (node (lf 30239321546759) (lf 1144024264971190339) (lf 30239321546759) (lf 30239321546759)) (node (lf 9224227824150015983770) (lf 9371909865326282195008) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6241820701) (lf 7231916385199915925512) (lf 6241820701) (lf 6241820701))) (node (node (lf 42333143965709) (lf 3424597) (lf 1099008063262588976) (lf 42333143965709)) (node (lf 352267) (lf 9371846788543219826704) (lf 352267) (lf 352267)) (node (lf 1035945575462789314) (lf 828747553117241358) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7047274535) (lf 15838855182) (lf 7047274535) (lf 7047274535))) (node (node (lf 936845489248256140) (lf 810737552788455440) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 97318524493969) (lf 6641611578635998052380) (lf 97318524493969) (lf 97318524493969)) (node (lf 130305886822541) (lf 828752501791981604) (lf 130305886822541) (lf 130305886822541)) (node (lf 7986896947) (lf 101165136543766) (lf 7986896947) (lf 7986896947))) (node (node (lf 1253401) (lf 900812295390167080) (lf 1253401) (lf 1253401)) (node (lf 101717107859607) (lf 7379562416274619760686) (lf 101717107859607) (lf 101717107859607)) (node (lf 14295802005) (lf 1071965573368102982) (lf 14295802005) (lf 14295802005)) (node (lf 25502318684) (lf 101166210285606) (lf 25502318684) (lf 25502318684)))) (node (node (node (lf 10134610055) (lf 3522863) (lf 1153022670682914852) (lf 10134610055)) (node (lf 8486322024707295297670) (lf 1144031964036055126) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12953575607) (lf 9371909876321398472788) (lf 12953575607) (lf 12953575607)) (node (lf 193520556802128) (lf 9076680864566774104072) (lf 193520556802128) (lf 193520556802128))) (node (node (lf 918820095555379338) (lf 3514795) (lf 1153035866164822072) (lf 918820095555379338)) (node (lf 164929965686796) (lf 6641584554839210524696) (lf 164929965686796) (lf 164929965686796)) (node (lf 12101424440460528091144) (lf 936833944576983060) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 7047028777) (lf 9076545759876487626766) (lf 7047028777) (lf 7047028777))) (node (node (lf 46732801122323) (lf 702645109250031640) (lf 46732801122323) (lf 46732801122323)) (node (lf 12148170899) (lf 7822320292945868685340) (lf 12148170899) (lf 12148170899)) (node (lf 1504262754050588686) (lf 882796796832153638) (lf 1504262754050588686) (lf 1504262754050588686)) (node (lf 16443416757) (lf 1062939682079539222) (lf 16443416757) (lf 16443416757))) (node (node (lf 1286299) (lf 1008901980485435427) (lf 1286299) (lf 1286299)) (node (lf 35737953558553) (lf 7084369478396991160372) (lf 35737953558553) (lf 35737953558553)) (node (lf 14430036119) (lf 138004683128942) (lf 14430036119) (lf 14430036119)) (node (lf 17249067201) (lf 134152230699056) (lf 17249067201) (lf 17249067201))))) (node (node (node (node (lf 1335431) (lf 3293449) (lf 127556637229126) (lf 1335431)) (node (lf 303139) (lf 918834390481076278) (lf 303139) (lf 303139)) (node (lf 106115288703129) (lf 9371954894725486215220) (lf 106115288703129) (lf 106115288703129)) (node (lf 1843401) (lf 8559964864919107715080) (lf 1843401) (lf 1843401))) (node (node (lf 110510650499207) (lf 3440961) (lf 1062950678269722662) (lf 110510650499207)) (node (lf 57727649128457) (lf 8264843985735028801552) (lf 57727649128457) (lf 57727649128457)) (node (lf 1153027620231151800) (lf 1130517864806744072) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1990891) (lf 82472767504396) (lf 1990891) (lf 1990891))) (node (node (lf 95667109314694) (lf 3211639) (lf 8560226107782356140102) (lf 95667109314694)) (node (lf 131403519221903) (lf 8264961083723387158552) (lf 131403519221903) (lf 131403519221903)) (node (lf 128107132035209) (lf 11141341222) (lf 128107132035209) (lf 128107132035209)) (node (lf 7449960495) (lf 101165002326036) (lf 7449960495) (lf 7449960495))) (node (node (lf 6641530511650192507012) (lf 1008913529116033048) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 103916265447589) (lf 7822230227550390878248) (lf 103916265447589) (lf 103916265447589)) (node (lf 123159329734856) (lf 1130537658700693552) (lf 123159329734856) (lf 123159329734856)) (node (lf 9372058511608756486326) (lf 7674737329858134196246) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 2483200005) (lf 3473693) (lf 15973843054) (lf 2483200005)) (node (lf 125906229469349) (lf 1008911880586788928) (lf 125906229469349) (lf 125906229469349)) (node (lf 1548459) (lf 7527172407557188288576) (lf 1548459) (lf 1548459)) (node (lf 2056403) (lf 6125057697579801018376) (lf 2056403) (lf 2056403))) (node (node (lf 7379454317793767399556) (lf 3391821) (lf 8560172052492199690288) (lf 7379454317793767399556)) (node (lf 101716705222793) (lf 8264952072126085890064) (lf 101716705222793) (lf 101716705222793)) (node (lf 117111747322053) (lf 936833944040112140) (lf 117111747322053) (lf 117111747322053)) (node (lf 15638241445) (lf 6124994650483552600078) (lf 15638241445) (lf 15638241445))) (node (node (lf 97316511015053) (lf 3441023) (lf 140753327751248) (lf 97316511015053)) (node (lf 4362477615) (lf 8265096191712208519192) (lf 4362477615) (lf 4362477615)) (node (lf 12249052440094493458444) (lf 15973179502) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 7449944113) (lf 1062957274131628052) (lf 7449944113) (lf 7449944113))) (node (node (lf 100615582834835) (lf 963856087936163868) (lf 100615582834835) (lf 100615582834835)) (node (lf 65424767508503) (lf 8265105207707556298792) (lf 65424767508503) (lf 65424767508503)) (node (lf 64327135158341) (lf 1130517868833275972) (lf 64327135158341) (lf 64327135158341)) (node (lf 2105577) (lf 91270471270436) (lf 2105577) (lf 2105577)))) (node (node (node (lf 2617319431) (lf 3260711) (lf 6789194542823244169252) (lf 2617319431)) (node (lf 88859811120682653817520134) (lf 963882476215304259) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 105565801316508) (lf 8265096218100487585864) (lf 105565801316508) (lf 105565801316508)) (node (lf 15101305045) (lf 9002803816279254106120) (lf 15101305045) (lf 15101305045))) (node (node (lf 5167620109) (lf 3424599) (lf 7305793459875714990136) (lf 5167620109)) (node (lf 11745452171) (lf 9371864802941729341456) (lf 11745452171) (lf 11745452171)) (node (lf 1035945575395639430) (lf 1044920335231418382) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 6912794663) (lf 6125057700878335901710) (lf 6912794663) (lf 6912794663))) (node (node (lf 1543675923) (lf 900809545336029200) (lf 1543675923) (lf 1543675923)) (node (lf 105564995961000) (lf 8264925057125391384604) (lf 105564995961000) (lf 105564995961000)) (node (lf 8707854109071898132620) (lf 1130512369127571492) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16577880243) (lf 127553416003606) (lf 16577880243) (lf 16577880243))) (node (node (lf 31337759285257) (lf 918841537642201128) (lf 31337759285257) (lf 31337759285257)) (node (lf 135801968320663) (lf 7896107279136445759534) (lf 135801968320663) (lf 135801968320663)) (node (lf 1761367) (lf 1130538759688732742) (lf 1761367) (lf 1761367)) (node (lf 210015244632126) (lf 127554489745446) (lf 210015244632126) (lf 210015244632126)))) (node (node (node (lf 13355901063) (lf 3473717) (lf 1062958374717014052) (lf 13355901063)) (node (lf 22542605918217) (lf 1144037459110920259) (lf 22542605918217) (lf 22542605918217)) (node (lf 17114325175) (lf 698136016694919176) (lf 17114325175) (lf 17114325175)) (node (lf 15101305041) (lf 1062958372837965832) (lf 15101305041) (lf 15101305041))) (node (node (lf 1140973575) (lf 3342691) (lf 9076870042139403075640) (lf 1140973575)) (node (lf 61026184060943) (lf 9371702677753190219800) (lf 61026184060943) (lf 61026184060943)) (node (lf 128106595147973) (lf 1130537656821645332) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638012073) (lf 7674674275065304383502) (lf 15638012073) (lf 15638012073))) (node (node (lf 46732801155093) (lf 810737553325326360) (lf 46732801155093) (lf 46732801155093)) (node (lf 8929043885775664726162) (lf 8265060165114212745244) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 663629) (lf 138004548337702) (lf 663629) (lf 663629)) (node (lf 69826975162455) (lf 1062940781591183382) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 156136825397268) (lf 1144009973803499566) (lf 156136825397268) (lf 156136825397268)) (node (lf 31339638497305) (lf 9371765743541136310324) (lf 31339638497305) (lf 31339638497305)) (node (lf 9076798001593970114710) (lf 1130538762775740532) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3162371) (lf 108863999754296) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1597579) (lf 3408145) (lf 135253218738246) (lf 1597579)) (node (lf 1351843) (lf 1008906383028650038) (lf 1351843) (lf 1351843)) (node (lf 12416622745) (lf 8265006136212335362102) (lf 12416622745) (lf 12416622745)) (node (lf 1008923978503880856) (lf 91268592222216) (lf 1008923978503880856) (lf 1008923978503880856))) (node (node (lf 110510650499205) (lf 3547567) (lf 1062977066549182502) (lf 110510650499205)) (node (lf 92919941079177) (lf 7895963147455695224848) (lf 92919941079177) (lf 92919941079177)) (node (lf 1597507) (lf 1130534357481406472) (lf 1597507) (lf 1597507)) (node (lf 1990819) (lf 107761535320076) (lf 1990819) (lf 1990819))) (node (node (lf 44531361898509) (lf 3187075) (lf 1153035867104346182) (lf 44531361898509)) (node (lf 8781505959783715651750) (lf 7822284261949826400280) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 630859) (lf 12349300792) (lf 630859) (lf 630859)) (node (lf 1040495) (lf 127553281785876) (lf 1040495) (lf 1040495))) (node (node (lf 7822230220957683957892) (lf 878294296783290396) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 134702859460773) (lf 7896026211044618059816) (lf 134702859460773) (lf 134702859460773)) (node (lf 1008921229187940496) (lf 891813891691561016) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 17249001705) (lf 1153030366324899862) (lf 17249001705) (lf 17249001705)))) (node (node (node (lf 10000343173) (lf 3408159) (lf 135255903092846) (lf 10000343173)) (node (lf 1026919682362613922) (lf 918844288233209928) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 1564843) (lf 9371846814931498893376) (lf 1564843) (lf 1564843)) (node (lf 9224371956932425629850) (lf 1062939681140015112) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 11476770955) (lf 3359055) (lf 1062958375522320432) (lf 11476770955)) (node (lf 6789194545579406164104) (lf 8264961079325340647440) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 8412670170696942895236) (lf 140747891376140) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16443547845) (lf 90169483231246) (lf 16443547845) (lf 16443547845))) (node (node (lf 114910844559503) (lf 123158389325859) (lf 140753462198382) (lf 114910844559503)) (node (lf 401449) (lf 9371954879332323426328) (lf 401449) (lf 401449)) (node (lf 130306155323595) (lf 16510050422) (lf 130306155323595) (lf 130306155323595)) (node (lf 1657385142991847472) (lf 1062963871201493012) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 118209782145171) (lf 1008913529384468508) (lf 118209782145171) (lf 118209782145171)) (node (lf 65424633159703) (lf 7379508373079091216430) (lf 65424633159703) (lf 65424633159703)) (node (lf 64327135043605) (lf 1071964473856475204) (lf 64327135043605) (lf 64327135043605)) (node (lf 1153056760913526968) (lf 108862657576996) (lf 1153056760913526968) (lf 1153056760913526968)))) (node (node (node (lf 4764852231) (lf 3391789) (lf 9002803831672416895012) (lf 4764852231)) (node (lf 100616656707719) (lf 963886874261880899) (lf 100616656707719) (lf 100616656707719)) (node (lf 532543) (lf 9371954905720602493000) (lf 532543) (lf 532543)) (node (lf 14832803997) (lf 7674674271766769500168) (lf 14832803997) (lf 14832803997))) (node (node (lf 112710479093899) (lf 3391835) (lf 1153029269094957112) (lf 112710479093899)) (node (lf 3288686629) (lf 9371909838938003128336) (lf 3288686629) (lf 3288686629)) (node (lf 40136939708425) (lf 1130538755930636302) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638257831) (lf 7305649321597894688782) (lf 15638257831) (lf 15638257831))) (node (node (lf 14161191059) (lf 954852740864573456) (lf 14161191059) (lf 14161191059)) (node (lf 105564995911824) (lf 8264952078723155656732) (lf 105564995911824) (lf 105564995911824)) (node (lf 7449747527) (lf 1130534359360454692) (lf 7449747527) (lf 7449747527)) (node (lf 7852564565) (lf 135249997512726) (lf 7852564565) (lf 7852564565))) (node (node (lf 84122774184073) (lf 1008898681950502947) (lf 84122774184073) (lf 84122774184073)) (node (lf 9076626847213796245654) (lf 7896125293534955274286) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1540295949585891398) (lf 138004548681808) (lf 1540295949585891398) (lf 1540295949585891398)) (node (lf 141304358887615) (lf 17181229094) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 22541666230281) (lf 3506487) (lf 8781695104366632828964) (lf 22541666230281)) (node (lf 57727649128487) (lf 6715299469142098378768) (lf 57727649128487) (lf 57727649128487)) (node (lf 1441187619047669808) (lf 738675560167014408) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 843877) (lf 8781587002582412951560) (lf 843877) (lf 843877))) (node (node (lf 3154239499) (lf 3359083) (lf 1062958376864497732) (lf 3154239499)) (node (lf 91276186993368266130636814) (lf 8264925054926368129048) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 114912455614601) (lf 747682760361295894) (lf 114912455614601) (lf 114912455614601)) (node (lf 15906726059) (lf 8781587005880947834894) (lf 15906726059) (lf 15906726059))) (node (node (lf 86321931657363) (lf 864780748853870616) (lf 86321931657363) (lf 86321931657363)) (node (lf 64324987412517) (lf 9371909845535072895004) (lf 64324987412517) (lf 64324987412517)) (node (lf 794705) (lf 140754334040102) (lf 794705) (lf 794705)) (node (lf 17114783987) (lf 9076590800270807924758) (lf 17114783987) (lf 17114783987))) (node (node (lf 121506572181645) (lf 864790088998453300) (lf 121506572181645) (lf 121506572181645)) (node (lf 11511056563710483300376) (lf 7896071253637961613364) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 14430150809) (lf 6051198663690790535176) (lf 14430150809) (lf 14430150809)) (node (lf 3318163) (lf 130854232637496) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 1106053) (lf 3482023) (lf 114362363281476) (lf 1106053)) (node (lf 8117414155484147122316) (lf 963869282075697204) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 106115288719529) (lf 8265042163909842763828) (lf 106115288719529) (lf 106115288719529)) (node (lf 1761433) (lf 8559955857719852957704) (lf 1761433) (lf 1761433))) (node (node (lf 79791760533807327459983364) (lf 3391803) (lf 1153056755543883812) (lf 79791760533807327459983364)) (node (lf 26940786647049) (lf 8264825971336519286800) (lf 26940786647049) (lf 26940786647049)) (node (lf 106115691389105) (lf 1130500272620437512) (lf 106115691389105) (lf 106115691389105)) (node (lf 1990885) (lf 1153049057083326472) (lf 1990885) (lf 1990885))) (node (node (lf 96216999387275) (lf 3457393) (lf 9076734940747651481668) (lf 96216999387275)) (node (lf 91277957943849737030778894) (lf 7896017195049270280216) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 128107132035269) (lf 936833944711200790) (lf 128107132035269) (lf 128107132035269)) (node (lf 130307833233612) (lf 140753327210510) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 99516339658901) (lf 918823944382414872) (lf 99516339658901) (lf 99516339658901)) (node (lf 11363446580124630417428) (lf 7822203205952626606120) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 5436448785) (lf 1130512369932877872) (lf 5436448785) (lf 5436448785)) (node (lf 17114783927) (lf 8781478923887937257494) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 872488965) (lf 3162391) (lf 134154378182736) (lf 872488965)) (node (lf 3557105701) (lf 900827140743299136) (lf 3557105701) (lf 3557105701)) (node (lf 7084382990303170461848) (lf 7896125297933001785398) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 1810635) (lf 114358336749576) (lf 1810635) (lf 1810635))) (node (node (lf 110512261177481) (lf 3342661) (lf 7305739412282139934768) (lf 110512261177481)) (node (lf 101716168335497) (lf 7895990169053459496976) (lf 101716168335497) (lf 101716168335497)) (node (lf 1614019) (lf 698140415009931276) (lf 1614019) (lf 1614019)) (node (lf 7047258149) (lf 17181016076) (lf 7047258149) (lf 7047258149))) (node (node (lf 44531361882121) (lf 3441021) (lf 140753327669318) (lf 44531361882121)) (node (lf 1450033) (lf 7896107267041817853976) (lf 1450033) (lf 1450033)) (node (lf 13758980235) (lf 16845946950) (lf 13758980235) (lf 13758980235)) (node (lf 140203773452463) (lf 7305649324896429572116) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 47832447000599) (lf 864776894858919964) (lf 47832447000599) (lf 47832447000599)) (node (lf 9002839869819446395028) (lf 7822320299542938452008) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 5839151123) (lf 138004548485176) (lf 5839151123) (lf 5839151123)) (node (lf 2023609) (lf 1062977065475440662) (lf 2023609) (lf 2023609)))) (node (node (node (lf 13221601413) (lf 3178789) (lf 6494001601647080685604) (lf 13221601413)) (node (lf 30239724216359) (lf 963880284506996808) (lf 30239724216359) (lf 30239724216359)) (node (lf 2056371) (lf 8265096213702441074752) (lf 2056371) (lf 2056371)) (node (lf 6510321693) (lf 1062940780651659272) (lf 6510321693) (lf 6510321693))) (node (node (lf 1140957195) (lf 3342675) (lf 9003056039848619868208) (lf 1140957195)) (node (lf 8560118009301034107016) (lf 7822320286348798918672) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 5839052807) (lf 738675560569667598) (lf 5839052807) (lf 5839052807)) (node (lf 7449944167) (lf 108861181181966) (lf 7449944167) (lf 7449944167))) (node (node (lf 792713258540826760) (lf 878294295977984016) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 3288670225) (lf 7822176177757792567324) (lf 3288670225) (lf 3288670225)) (node (lf 114912724033677) (lf 1130494776941264932) (lf 114912724033677) (lf 114912724033677)) (node (lf 7852679251) (lf 90170020102166) (lf 7852679251) (lf 7852679251))) (node (node (lf 7896026202252887867526) (lf 819747494782369827) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 135802102669491) (lf 7379517380278345973806) (lf 135802102669491) (lf 135802102669491)) (node (lf 14295916693) (lf 1130517868967493702) (lf 14295916693) (lf 14295916693)) (node (lf 3113076) (lf 135250937036836) (lf 3113076) (lf 3113076)))) (node (node (node (lf 10134560903) (lf 3408175) (lf 1062950678135504932) (lf 10134560903)) (node (lf 8486322024707362447522) (lf 1008923975214694486) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 516143) (lf 9371909871923351961676) (lf 516143) (lf 516143)) (node (lf 1843297) (lf 1153022668803866632) (lf 1843297) (lf 1843297))) (node (node (lf 702640716170477700) (lf 3375457) (lf 1153030368606601272) (lf 702640716170477700)) (node (lf 164929965735972) (lf 7895909108658213191704) (lf 164929965735972) (lf 164929965735972)) (node (lf 44535120437257) (lf 882790749048438804) (lf 44535120437257) (lf 44535120437257)) (node (lf 16577781927) (lf 1153011674090078222) (lf 16577781927) (lf 16577781927))) (node (node (lf 15944596496403) (lf 1144003925214478352) (lf 15944596496403) (lf 15944596496403)) (node (lf 3691405331) (lf 7896071240443822080028) (lf 3691405331) (lf 3691405331)) (node (lf 7449665551) (lf 792724804284579878) (lf 7449665551) (lf 7449665551)) (node (lf 16443662517) (lf 7231862349700968775702) (lf 16443662517) (lf 16443662517))) (node (node (lf 12416393365) (lf 810743601377476654) (lf 12416393365) (lf 12416393365)) (node (lf 31339772813353) (lf 8265105211006091182126) (lf 31339772813353) (lf 31339772813353)) (node (lf 14967038151) (lf 138004548878440) (lf 14967038151) (lf 14967038151)) (node (lf 9445881521099197104318) (lf 127555160834096) (lf 9445881521099197104318) (lf 9445881521099197104318))))) (node (node (node (node (lf 1597573) (lf 3178761) (lf 135253084520516) (lf 1597573)) (node (lf 19193643030) (lf 1144013272338382900) (lf 19193643030) (lf 19193643030)) (node (lf 12416639145) (lf 8265096207105371308084) (lf 12416639145) (lf 12416639145)) (node (lf 1745097) (lf 7231799291609604079624) (lf 1745097) (lf 1745097))) (node (node (lf 79791760605869320014209028) (lf 3350935) (lf 9076590809066900946982) (lf 79791760605869320014209028)) (node (lf 57727112224777) (lf 7526974222785304559632) (lf 57727112224777) (lf 57727112224777)) (node (lf 141300197695665) (lf 891797947497889800) (lf 141300197695665) (lf 141300197695665)) (node (lf 1990887) (lf 78074720927756) (lf 1990887) (lf 1990887))) (node (node (lf 783705509597364358) (lf 3277173) (lf 1153049061109858372) (lf 783705509597364358)) (node (lf 105015240155303) (lf 7379517368183718068248) (lf 105015240155303) (lf 105015240155303)) (node (lf 128106595131529) (lf 1107970730551590934) (lf 128106595131529) (lf 128106595131529)) (node (lf 1957999) (lf 1153003977911222292) (lf 1957999) (lf 1957999))) (node (node (lf 99516339626117) (lf 963859940656201752) (lf 99516339626117) (lf 99516339626117)) (node (lf 11363716797751741415444) (lf 6715425583125804515368) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 114912724066449) (lf 1130531061630828592) (lf 114912724066449) (lf 114912724066449)) (node (lf 135805995245751) (lf 8560172038198548529174) (lf 135805995245751) (lf 135805995245751)))) (node (node (node (lf 1409392645) (lf 3375389) (lf 134155988795496) (lf 1409392645)) (node (lf 6778429477) (lf 963875884313002048) (lf 6778429477) (lf 6778429477)) (node (lf 172627486720042) (lf 8265105215404137693238) (lf 172627486720042) (lf 172627486720042)) (node (lf 1827019) (lf 134149546344456) (lf 1827019) (lf 1827019))) (node (node (lf 7379454313395251101828) (lf 3375433) (lf 9076626843361478115376) (lf 7379454313395251101828)) (node (lf 97318121808009) (lf 7527082309176361648144) (lf 97318121808009) (lf 97318121808009)) (node (lf 46734412161093) (lf 792718755963994124) (lf 46734412161093) (lf 46734412161093)) (node (lf 15906709733) (lf 6051198666989325418510) (lf 15906709733) (lf 15906709733))) (node (node (lf 10035389090457605750796) (lf 3359103) (lf 9076843033735778336848) (lf 10035389090457605750796)) (node (lf 401455) (lf 7896125281440327368728) (lf 401455) (lf 401455)) (node (lf 44535388872717) (lf 16846225512) (lf 44535388872717) (lf 44535388872717)) (node (lf 139654017663150) (lf 7305793440084505690132) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 5838659591) (lf 954852741669879836) (lf 5838659591) (lf 5838659591)) (node (lf 31339772796967) (lf 7896125290236420390952) (lf 31339772796967) (lf 31339772796967)) (node (lf 14430134419) (lf 891820488761327684) (lf 14430134419) (lf 14430134419)) (node (lf 2007273) (lf 140753327276054) (lf 2007273) (lf 2007273)))) (node (node (node (lf 1105927) (lf 3326245) (lf 1062940782530707492) (lf 1105927)) (node (lf 88858040197222780681601030) (lf 1144024269602144328) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12953559221) (lf 9371954901322555981888) (lf 12953559221) (lf 12953559221)) (node (lf 761933) (lf 7305703361494888349704) (lf 761933) (lf 761933))) (node (node (lf 5167521805) (lf 3539285) (lf 140753327489072) (lf 5167521805)) (node (lf 876587) (lf 7822338300747308433424) (lf 876587) (lf 876587)) (node (lf 963880284776317062) (lf 882790748645785614) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7449927719) (lf 130851414065166) (lf 7449927719) (lf 7449927719))) (node (node (lf 936845489248256136) (lf 819744752043212816) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 106114751783057) (lf 7527055294175667142684) (lf 106114751783057) (lf 106114751783057)) (node (lf 8707854109071898132676) (lf 1130504672546062372) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16577896691) (lf 107762206408726) (lf 16577896691) (lf 16577896691))) (node (node (lf 13745439023113) (lf 900812289283219496) (lf 13745439023113) (lf 13745439023113)) (node (lf 135802102669479) (lf 7896071250339426730030) (lf 135802102669479) (lf 135802102669479)) (node (lf 16443416725) (lf 1098987171132375110) (lf 16443416725) (lf 16443416725)) (node (lf 2089087) (lf 107763280150566) (lf 2089087) (lf 2089087)))) (node (node (node (lf 11208351879) (lf 3375413) (lf 7305793448880598712356) (lf 11208351879)) (node (lf 1384489) (lf 1144031961552699459) (lf 1384489) (lf 1384489)) (node (lf 12953575599) (lf 9371954912317672259668) (lf 12953575599) (lf 12953575599)) (node (lf 23623114832) (lf 1153029265873731592) (lf 23623114832) (lf 23623114832))) (node (node (lf 918820095354028164) (lf 3539297) (lf 1062977067757142072) (lf 918820095354028164)) (node (lf 1433647) (lf 7379454317788934766616) (lf 1433647) (lf 1433647)) (node (lf 12101532530700077023240) (lf 1044920335634071572) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 13282128667113555558440) (lf 6789194530728616263694) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 29139004497941) (lf 756694357796782104) (lf 29139004497941) (lf 29139004497941)) (node (lf 16308936883) (lf 7896107269240841109532) (lf 16308936883) (lf 16308936883)) (node (lf 1504262754050555918) (lf 891803996086911014) (lf 1504262754050555918) (lf 1504262754050555918)) (node (lf 1103514964915290292) (lf 9076536757075279380502) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 1269907) (lf 1008901984982138926) (lf 1269907) (lf 1269907)) (node (lf 31339772715033) (lf 7379517383576880857140) (lf 31339772715033) (lf 31339772715033)) (node (lf 16577650839) (lf 1130537662861443182) (lf 16577650839) (lf 16577650839)) (node (lf 141304358772929) (lf 135251742343216) (lf 141304358772929) (lf 141304358772929))))) (node (node (node (node (lf 1597575) (lf 3457291) (lf 15839313990) (lf 1597575)) (node (lf 319523) (lf 954863187500105782) (lf 319523) (lf 319523)) (node (lf 12953526453) (lf 7379562420672666271798) (lf 12953526453) (lf 12953526453)) (node (lf 15101141145) (lf 1062931984558505992) (lf 15101141145) (lf 15101141145))) (node (node (lf 110512261111943) (lf 3473729) (lf 8781478932684030279718) (lf 110512261111943)) (node (lf 57728185999369) (lf 6420223621556246741008) (lf 57728185999369) (lf 57728185999369)) (node (lf 1153027620231151792) (lf 1044920334828765192) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1925315) (lf 7305586270103599759372) (lf 1925315) (lf 1925315))) (node (node (lf 1187857) (lf 3252619) (lf 1062963874556936262) (lf 1187857)) (node (lf 131403384971431) (lf 9371765728147973521432) (lf 131403384971431) (lf 131403384971431)) (node (lf 15638012041) (lf 16845684774) (lf 15638012041) (lf 15638012041)) (node (lf 8523735143) (lf 107762072190996) (lf 8523735143) (lf 8523735143))) (node (node (lf 7822122132367603810436) (lf 1144003925751349272) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 101716973625493) (lf 7896017203845363302440) (lf 101716973625493) (lf 101716973625493)) (node (lf 114912656949392) (lf 1107982275759226928) (lf 114912656949392) (lf 114912656949392)) (node (lf 17249001717) (lf 8560181045397803286550) (lf 17249001717) (lf 17249001717)))) (node (node (node (lf 4630683653) (lf 3490077) (lf 16376496244) (lf 4630683653)) (node (lf 125905424130181) (lf 1008911876090257472) (lf 125905424130181) (lf 125905424130181)) (node (lf 1548443) (lf 7822320312737077985344) (lf 1548443) (lf 1548443)) (node (lf 1728667) (lf 6493992579054663139336) (lf 1728667) (lf 1728667))) (node (node (lf 1006739467) (lf 3457357) (lf 1062957276010676272) (lf 1006739467)) (node (lf 128105521225897) (lf 7379517363785671557136) (lf 128105521225897) (lf 128105521225897)) (node (lf 8412670172896167502018) (lf 1044920335097200652) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16443613413) (lf 6789077437138304417806) (lf 16443613413) (lf 16443613413))) (node (node (lf 114908697059469) (lf 3473791) (lf 1071986469256413288) (lf 114908697059469)) (node (lf 3288719377) (lf 9371900836136794882072) (lf 3288719377) (lf 3288719377)) (node (lf 12249052438445024641036) (lf 16846274670) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 7449747505) (lf 7674737328758622568468) (lf 7449747505) (lf 7449747505))) (node (node (lf 118207768879251) (lf 1008892084880695324) (lf 118207768879251) (lf 118207768879251)) (node (lf 30239992635415) (lf 9371909852132142661672) (lf 30239992635415) (lf 30239992635415)) (node (lf 46734814781461) (lf 1044942876092203076) (lf 46734814781461) (lf 46734814781461)) (node (lf 17248886969) (lf 96768029491236) (lf 17248886969) (lf 17248886969)))) (node (node (node (lf 4764803079) (lf 3309863) (lf 7305703376888051138596) (lf 4764803079)) (node (lf 100617059377319) (lf 1008918477656555596) (lf 100617059377319) (lf 100617059377319)) (node (lf 1564735) (lf 9371900862525073948744) (lf 1564735) (lf 1564735)) (node (lf 15101305037) (lf 1153018270757289992) (lf 15101305037) (lf 15101305037))) (node (node (lf 81000833945388945089052676) (lf 3490135) (lf 7674728341350577111096) (lf 81000833945388945089052676)) (node (lf 15772016811) (lf 7896161305839299887120) (lf 15772016811) (lf 15772016811)) (node (lf 1646665) (lf 1071941932995690510) (lf 1646665) (lf 1646665)) (node (lf 16040927463) (lf 6493992582353198022670) (lf 16040927463) (lf 16040927463))) (node (node (lf 5570224147) (lf 900799095143686160) (lf 5570224147) (lf 5570224147)) (node (lf 97318457376912) (lf 9371729701549977747484) (lf 97318457376912) (lf 97318457376912)) (node (lf 8707854107422429315212) (lf 1044925283906158628) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9224480056519836713138) (lf 15838920726) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10330428896601853558792) (lf 954855490918711336) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 7010591510958326464662) (lf 8265042160611307880494) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 47834326425623) (lf 140750777180230) (lf 47834326425623) (lf 47834326425623)) (node (lf 1720444884563640382) (lf 15839051814) (lf 1720444884563640382) (lf 1720444884563640382)))) (node (node (node (lf 13356032135) (lf 3522869) (lf 8781541981979301953572) (lf 13356032135)) (node (lf 57727112241189) (lf 1144037463741677664) (lf 57727112241189) (lf 57727112241189)) (node (lf 17114325167) (lf 1130484879457419272) (lf 17114325167) (lf 17114325167)) (node (lf 17248821469) (lf 1153030365385375752) (lf 17248821469) (lf 17248821469))) (node (node (lf 3154255887) (lf 3178857) (lf 1153052358839484472) (lf 3154255887)) (node (lf 25841409253391) (lf 7084333434206809341976) (lf 25841409253391) (lf 25841409253391)) (node (lf 110514274869385) (lf 10403102742) (lf 110514274869385) (lf 110514274869385)) (node (lf 1049465172316979368) (lf 9076626824669780443150) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 46732801187861) (lf 810731500307120152) (lf 46732801187861) (lf 46732801187861)) (node (lf 1482805) (lf 7896161312436369653788) (lf 1482805) (lf 1482805)) (node (lf 5436448785) (lf 1071947981182058534) (lf 5436448785) (lf 5436448785)) (node (lf 69826975031351) (lf 6789194535126662774806) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 156136825397260) (lf 819754099167117364) (lf 156136825397260) (lf 156136825397260)) (node (lf 35737953443865) (lf 7379562419573154644020) (lf 35737953443865) (lf 35737953443865)) (node (lf 15101255893) (lf 76974940848136) (lf 15101255893) (lf 15101255893)) (node (lf 3195139) (lf 114361557975096) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1335443) (lf 3457297) (lf 17181491270) (lf 1335443)) (node (lf 1368227) (lf 1008906378532118582) (lf 1368227) (lf 1368227)) (node (lf 106115288604825) (lf 7527172402059630149686) (lf 106115288604825) (lf 106115288604825)) (node (lf 761931) (lf 96766150443016) (lf 761931) (lf 761931))) (node (node (lf 92919001325701) (lf 3178821) (lf 1153049059096592422) (lf 92919001325701)) (node (lf 128104447402149) (lf 8264898028930557345808) (lf 128104447402149) (lf 128104447402149)) (node (lf 565315) (lf 1130538755527983112) (lf 565315) (lf 565315)) (node (lf 8929278100447367282850) (lf 108861046964236) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 26939175854089) (lf 3219847) (lf 1062977068696666182) (lf 26939175854089)) (node (lf 8781442908838841073806) (lf 7896071238244798824472) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 7181279307) (lf 16845832248) (lf 7181279307) (lf 7181279307)) (node (lf 8523735087) (lf 15838904340) (lf 8523735087) (lf 8523735087))) (node (node (lf 7822230220957885309060) (lf 783715955829489692) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 134702322458773) (lf 8264961092519480180776) (lf 134702322458773) (lf 134702322458773)) (node (lf 1728595) (lf 1130512370469748792) (lf 1728595) (lf 1728595)) (node (lf 2105591) (lf 8560226081394077073430) (lf 2105591) (lf 2105591)))) (node (node (node (lf 11074084997) (lf 3440927) (lf 17181818990) (lf 11074084997)) (node (lf 1026913085091496068) (lf 954873083104755784) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1564827) (lf 7822338327135587500096) (lf 1564827) (lf 1564827)) (node (lf 1810525) (lf 1153011673687425032) (lf 1810525) (lf 1810525))) (node (node (lf 13624254603) (lf 3408207) (lf 8781541988576371720240) (lf 13624254603)) (node (lf 8560118009301034123428) (lf 7379562399781945344016) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 8412670172895966150788) (lf 698139315632504846) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16443547813) (lf 91268994875406) (lf 16443547813) (lf 16443547813))) (node (node (lf 97316510998665) (lf 734170311808974864) (lf 140753864851572) (lf 97316510998665)) (node (lf 4362477585) (lf 6420223628153316507676) (lf 4362477585) (lf 4362477585)) (node (lf 114912724082829) (lf 16846340214) (lf 114912724082829) (lf 114912724082829)) (node (lf 202317522141232) (lf 1153035863748902932) (lf 202317522141232) (lf 202317522141232))) (node (node (lf 118209782145159) (lf 1144003926019784732) (lf 118209782145159) (lf 118209782145159)) (node (lf 93694038668630720082395158) (lf 7822230230848925761582) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 12544308438262509879364) (lf 1098986071620747332) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 2089211) (lf 114360215797796) (lf 2089211) (lf 2089211)))) (node (node (node (lf 2617434119) (lf 3440941) (lf 1153018272636338212) (lf 2617434119)) (node (lf 127004935774343) (lf 1008922871206674499) (lf 127004935774343) (lf 127004935774343)) (node (lf 8523358271) (lf 7896161338824648720460) (lf 8523358271) (lf 8523358271)) (node (lf 14832738461) (lf 8560117987306438590472) (lf 14832738461) (lf 14832738461))) (node (node (lf 86321394720901) (lf 3440987) (lf 7674737348549831868472) (lf 86321394720901)) (node (lf 3288686605) (lf 9371954874934276915216) (lf 3288686605) (lf 3288686605)) (node (lf 57729796874311) (lf 10403086356) (lf 57729796874311) (lf 57729796874311)) (node (lf 16577847527) (lf 8560027918612425900046) (lf 16577847527) (lf 16577847527))) (node (node (lf 12013723795) (lf 963859940119330832) (lf 12013723795) (lf 12013723795)) (node (lf 1466419) (lf 7379517370382741323804) (lf 1466419) (lf 1466419)) (node (lf 5436399631) (lf 1130537657895387172) (lf 5436399631) (lf 5436399631)) (node (lf 7852564533) (lf 17181098006) (lf 7852564533) (lf 7852564533))) (node (node (lf 10268893333) (lf 1008898686447255592) (lf 10268893333) (lf 10268893333)) (node (lf 9076653869361651826838) (lf 8265060175009817395246) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1540278906820018198) (lf 1071971070926241872) (lf 1540278906820018198) (lf 1540278906820018198)) (node (lf 140204310388927) (lf 101166881374256) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 40133852274697) (lf 3178809) (lf 1153049058962374692) (lf 40133852274697)) (node (lf 31338833174537) (lf 7084234350616960499728) (lf 31338833174537) (lf 31338833174537)) (node (lf 175926223028280) (lf 1130493675550572552) (lf 175926223028280) (lf 175926223028280)) (node (lf 843843) (lf 9076734907762302648328) (lf 843843) (lf 843843))) (node (node (lf 122891) (lf 3457387) (lf 9076689904751377694788) (lf 122891)) (node (lf 91277957943850287122169894) (lf 9371729699350954491928) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 15638012103) (lf 792718756635082774) (lf 15638012103) (lf 15638012103)) (node (lf 16040943819) (lf 9076734911060837531662) (lf 16040943819) (lf 16040943819))) (node (node (lf 99516071190675) (lf 864774695835664408) (lf 99516071190675) (lf 99516071190675)) (node (lf 31339638464533) (lf 9371954881531346681884) (lf 31339638464533) (lf 31339638464533)) (node (lf 6510223377) (lf 828759098861748272) (lf 6510223377) (lf 6510223377)) (node (lf 16577880279) (lf 1153018271696814102) (lf 16577880279) (lf 16577880279))) (node (node (lf 846763051944411276) (lf 900818892459933748) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 106115288719541) (lf 8265006135112823734324) (lf 106115288719541) (lf 106115288719541)) (node (lf 1843415) (lf 6789068426640514777096) (lf 1843415) (lf 1843415)) (node (lf 3326211) (lf 134152767569976) (lf 3326211) (lf 3326211)))))) (node (node (node (node (node (lf 1138821) (lf 3514795) (lf 127556503011396) (lf 1138821)) (node (lf 4228046863) (lf 1008905283517022260) (lf 4228046863) (lf 4228046863)) (node (lf 106115288719513) (lf 9371846808334429126708) (lf 106115288719513) (lf 106115288719513)) (node (lf 15101239497) (lf 9002677715489687502856) (lf 15101239497) (lf 15101239497))) (node (node (lf 79791760605864921497911300) (lf 3473723) (lf 6789194543922755797030) (lf 79791760605864921497911300)) (node (lf 57727649128485) (lf 9371630615761105649680) (lf 57727649128485) (lf 57727649128485)) (node (lf 141300197744817) (lf 828747552714588168) (lf 141300197744817) (lf 141300197744817)) (node (lf 1876163) (lf 1071986462813962248) (lf 1876163) (lf 1876163))) (node (node (lf 96216999387271) (lf 3482023) (lf 1153035866970128452) (lf 96216999387271)) (node (lf 97318524510375) (lf 8264952076524132401176) (lf 97318524510375) (lf 97318524510375)) (node (lf 114912455598217) (lf 1044920335768289302) (lf 114912455598217) (lf 114912455598217)) (node (lf 15906717900) (lf 1153052356020912142) (lf 15906717900) (lf 15906717900))) (node (node (lf 117108525703317) (lf 918817891968114712) (lf 117108525703317) (lf 117108525703317)) (node (lf 11363716797751741530148) (lf 7895990182247599030312) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 5436416017) (lf 936845489918836784) (lf 5436416017) (lf 5436416017)) (node (lf 16577781943) (lf 1153022669743390742) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 1409359877) (lf 3277079) (lf 135253889826896) (lf 1409359877)) (node (lf 2751766533) (lf 918839888039215168) (lf 2751766533) (lf 2751766533)) (node (lf 516147) (lf 8265060179407863906358) (lf 516147) (lf 516147)) (node (lf 2056413) (lf 127552476479496) (lf 2056413) (lf 2056413))) (node (node (lf 110512261243017) (lf 3162439) (lf 8560118009296671146032) (lf 110512261243017)) (node (lf 128105521160359) (lf 8264925050528321617936) (lf 128105521160359) (lf 128105521160359)) (node (lf 1630403) (lf 10403020812) (lf 1630403) (lf 1630403)) (node (lf 7852564549) (lf 7305649320498383061004) (lf 7852564549) (lf 7852564549))) (node (node (lf 44533509398541) (lf 3473789) (lf 1153052359779008582) (lf 44533509398541)) (node (lf 3288719401) (lf 8265042148516679974936) (lf 3288719401) (lf 3288719401)) (node (lf 1053954476615417994) (lf 13959913552) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 139654017663206) (lf 1062946279015186452) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 3691175955) (lf 900805692213452828) (lf 3691175955) (lf 3691175955)) (node (lf 9002857884217955877012) (lf 7896107275837910876200) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 102158438002440724053245970) (lf 1071957876786708536) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 17248985321) (lf 8781695096670051434518) (lf 17248985321) (lf 17248985321)))) (node (node (node (lf 11074183301) (lf 3195173) (lf 6789149506826970382372) (lf 11074183301)) (node (lf 25841275035655) (lf 1008916280780783688) (lf 25841275035655) (lf 25841275035655)) (node (lf 1400987) (lf 9371900858127027437632) (lf 1400987) (lf 1400987)) (node (lf 6241820749) (lf 1153012773199069192) (lf 6241820749) (lf 6241820749))) (node (node (lf 5167489035) (lf 3375445) (lf 1153049059767681072) (lf 5167489035)) (node (lf 1400875) (lf 7896107262643771342864) (lf 1400875) (lf 1400875)) (node (lf 98531217821732469624815622) (lf 747682759824424974) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7986815079) (lf 114358739402766) (lf 7986815079) (lf 7986815079))) (node (node (lf 936828446616682632) (lf 783715955024183312) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 4362477585) (lf 7895963154052764991516) (lf 4362477585) (lf 4362477585)) (node (lf 130306155323533) (lf 792723704772952100) (lf 130306155323533) (lf 130306155323533)) (node (lf 7852679219) (lf 91269531746326) (lf 7852679219) (lf 7852679219))) (node (node (lf 963870386017198214) (lf 819747502097350696) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 105015777091751) (lf 7822239238048180518958) (lf 105015777091751) (lf 105015777091751)) (node (lf 14832803989) (lf 1044943975603830854) (lf 14832803989) (lf 14832803989)) (node (lf 25502318684) (lf 17181212708) (lf 25502318684) (lf 25502318684)))) (node (node (node (lf 11208302727) (lf 3457327) (lf 8781478931584518651940) (lf 11208302727)) (node (lf 8486285992611741450374) (lf 1008923970718318659) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8523341871) (lf 9371954907919625748556) (lf 8523341871) (lf 8523341871)) (node (lf 193520556802128) (lf 7674728314962298044424) (lf 193520556802128) (lf 193520556802128))) (node (node (lf 7526974222789667537028) (lf 3408225) (lf 8560226100085774745656) (lf 7526974222789667537028)) (node (lf 164929965735948) (lf 8264843990133075312664) (lf 164929965735948) (lf 164929965735948)) (node (lf 57729259970569) (lf 891797948303196180) (lf 57729259970569) (lf 57729259970569)) (node (lf 15503777959) (lf 6789149494732342476814) (lf 15503777959) (lf 15503777959))) (node (node (lf 29138736029715) (lf 1143993478645571600) (lf 29138736029715) (lf 29138736029715)) (node (lf 7717969971) (lf 8265006121918684200988) (lf 7717969971) (lf 7717969971)) (node (lf 1504262754050588742) (lf 828753601303609382) (lf 1504262754050588742) (lf 1504262754050588742)) (node (lf 16443547861) (lf 7305649325995941199894) (lf 16443547861) (lf 16443547861))) (node (node (lf 12416393353) (lf 819750800632234030) (lf 12416393353) (lf 12416393353)) (node (lf 31339772813337) (lf 9371909855430677545006) (lf 31339772813337) (lf 31339772813337)) (node (lf 14967038103) (lf 1071984265065775208) (lf 14967038103) (lf 14967038103)) (node (lf 9408965512754617893054) (lf 15839133744) (lf 9408965512754617893054) (lf 9408965512754617893054))))) (node (node (node (node (lf 1138823) (lf 3211529) (lf 17181474884) (lf 1138823)) (node (lf 19193643022) (lf 864791194952532022) (lf 19193643022) (lf 19193643022)) (node (lf 12416639129) (lf 8265105214304626065460) (lf 12416639129) (lf 12416639129)) (node (lf 14295834777) (lf 7305586267904576503816) (lf 14295834777) (lf 14295834777))) (node (node (lf 84122371432583) (lf 3375425) (lf 1153018272770555942) (lf 84122371432583)) (node (lf 31339370061833) (lf 7822122127965194256400) (lf 31339370061833) (lf 31339370061833)) (node (lf 869299194305118384) (lf 1130512367248523272) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1892547) (lf 6051171644292049518604) (lf 1892547) (lf 1892547))) (node (node (lf 95667176464522) (lf 3309941) (lf 140753327652932) (lf 95667176464522)) (node (lf 97318524477583) (lf 7527091320773662916632) (lf 97318524477583) (lf 97318524477583)) (node (lf 15638077641) (lf 11007123492) (lf 15638077641) (lf 15638077641)) (node (lf 8523735147) (lf 90169885884436) (lf 8523735147) (lf 8523735147))) (node (node (lf 117108525670533) (lf 1008895936929988632) (lf 117108525670533) (lf 117108525670533)) (node (lf 101716973740197) (lf 7084360464600666636328) (lf 101716973740197) (lf 101716973740197)) (node (lf 123709085556881) (lf 1071953478740197424) (lf 123709085556881) (lf 123709085556881)) (node (lf 140204310323415) (lf 1062957274265845782) (lf 140204310323415) (lf 140204310323415)))) (node (node (node (lf 2483134469) (lf 3391773) (lf 135255500439656) (lf 2483134469)) (node (lf 88255274414891845003001860) (lf 963875879145463872) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1564861) (lf 9371909859828724056118) (lf 1564861) (lf 1564861)) (node (lf 1826971) (lf 135249057988616) (lf 1826971) (lf 1826971))) (node (node (lf 7379454317793297612932) (lf 3457353) (lf 1153022671488221232) (lf 7379454317793297612932)) (node (lf 128104984289445) (lf 7822230214356251344912) (lf 128104984289445) (lf 128104984289445)) (node (lf 97926681079912863791333380) (lf 882790748511567884) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443580645) (lf 82472901722126) (lf 16443580645) (lf 16443580645))) (node (node (lf 10035389090457605750792) (lf 3383707) (lf 1153049061915164752) (lf 10035389090457605750792)) (node (lf 35737416622121) (lf 8265060162915189489688) (lf 35737416622121) (lf 35737416622121)) (node (lf 12249052440094493458500) (lf 1933467) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 139654017630382) (lf 7674728321559367811092) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 5838921751) (lf 954848888547205148) (lf 5838921751) (lf 5838921751)) (node (lf 31339772698647) (lf 8265060171711282511912) (lf 31339772698647) (lf 31339772698647)) (node (lf 8929188018558074372242) (lf 1130512371275055172) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16443580601) (lf 1153052356557783062) (lf 16443580601) (lf 16443580601)))) (node (node (node (lf 1006706695) (lf 3162407) (lf 8781397866791225835556) (lf 1006706695)) (node (lf 88859811120685952419553314) (lf 954875276826345539) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 12953559197) (lf 7896125307828606435400) (lf 12953559197) (lf 12953559197)) (node (lf 6241755165) (lf 8560081958509419560968) (lf 6241755165) (lf 6241755165))) (node (node (lf 1946263557) (lf 3359063) (lf 1153052358302613552) (lf 1946263557)) (node (lf 3154468875) (lf 7896125277042280857616) (lf 3154468875) (lf 3154468875)) (node (lf 1035937878814244998) (lf 891797947900542990) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7986798663) (lf 135249460641806) (lf 7986798663) (lf 7986798663))) (node (node (lf 936845489248239752) (lf 819734301515366416) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 106114751733905) (lf 7822203199355556839452) (lf 106114751733905) (lf 106114751733905)) (node (lf 8117504253868195217548) (lf 882795697320525860) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16443662547) (lf 108861718052886) (lf 16443662547) (lf 16443662547))) (node (node (lf 31337759301653) (lf 900827139132686376) (lf 31337759301653) (lf 31337759301653)) (node (lf 100617327796375) (lf 8265006131814288850990) (lf 100617327796375) (lf 100617327796375)) (node (lf 134704470204565) (lf 1130537660177088582) (lf 134704470204565) (lf 134704470204565)) (node (lf 210015244697710) (lf 108862791794726) (lf 210015244697710) (lf 210015244697710)))) (node (node (node (lf 13355835527) (lf 3391797) (lf 1153029267752779812) (lf 13355835527)) (node (lf 26940786663461) (lf 1144037459110920227) (lf 26940786663461) (lf 26940786663461)) (node (lf 17114341567) (lf 9371954913417183887446) (lf 17114341567) (lf 17114341567)) (node (lf 15101321425) (lf 7674737322161552801800) (lf 15101321425) (lf 15101321425))) (node (node (lf 918820095555379332) (lf 3195235) (lf 1153049060304551992) (lf 918820095555379332)) (node (lf 26941189316623) (lf 7895963151853741735960) (lf 26941189316623) (lf 26941189316623)) (node (lf 114912455614661) (lf 1071941933398343700) (lf 114912455614661) (lf 114912455614661)) (node (lf 15638257833) (lf 8781442890692871716878) (lf 15638257833) (lf 15638257833))) (node (node (lf 46731190542357) (lf 878294296514854936) (lf 46731190542357) (lf 46731190542357)) (node (lf 12282388627) (lf 8265042150715703230492) (lf 12282388627) (lf 12282388627)) (node (lf 1712209) (lf 936839992360697894) (lf 1712209) (lf 1712209)) (node (lf 2023543) (lf 1153011674626949142) (lf 2023543) (lf 2023543))) (node (node (lf 1269899) (lf 1008901980485607470) (lf 1269899) (lf 1269899)) (node (lf 35737953542185) (lf 7896026217641687826484) (lf 35737953542185) (lf 35737953542185)) (node (lf 135804116164759) (lf 1108016360619688046) (lf 135804116164759) (lf 135804116164759)) (node (lf 17248821441) (lf 17181311024) (lf 17248821441) (lf 17248821441))))) (node (node (node (node (lf 1204363) (lf 3178765) (lf 130855172161606) (lf 1204363)) (node (lf 352291) (lf 954863182198366262) (lf 352291) (lf 352291)) (node (lf 101716973658265) (lf 7822284278442500816950) (lf 101716973658265) (lf 101716973658265)) (node (lf 1843353) (lf 1153003977105915912) (lf 1843353) (lf 1843353))) (node (node (lf 84122371432581) (lf 3506497) (lf 1153022670817132582) (lf 84122371432581)) (node (lf 97318121824421) (lf 7379454313390888255504) (lf 97318121824421) (lf 97318121824421)) (node (lf 1153027620231119024) (lf 1130531058946473992) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1925283) (lf 96766418878476) (lf 1925283) (lf 1925283))) (node (node (lf 9346855575561) (lf 3342711) (lf 8781587036667273412678) (lf 9346855575561)) (node (lf 131403384938639) (lf 7379562404179991855128) (lf 131403384938639) (lf 131403384938639)) (node (lf 8560226109437932765320) (lf 11812429872) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 909415) (lf 108861583835156) (lf 909415) (lf 909415))) (node (node (lf 7822230220957885309074) (lf 1143997876692082712) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 134702591025317) (lf 8264952085320225423400) (lf 134702591025317) (lf 134702591025317)) (node (lf 123159329734800) (lf 1130538758212337712) (lf 123159329734800) (lf 123159329734800)) (node (lf 16577896681) (lf 1062958373777489942) (lf 16577896681) (lf 16577896681)))) (node (node (node (lf 4630814725) (lf 3522845) (lf 16510713974) (lf 4630814725)) (node (lf 125906229436549) (lf 1008913531800387648) (lf 125906229436549) (lf 125906229436549)) (node (lf 2056381) (lf 7896107289032050409536) (lf 2056381) (lf 2056381)) (node (lf 2056395) (lf 6789140484234552836104) (lf 2056395) (lf 2056395))) (node (node (lf 9814001136676590682123) (lf 3490125) (lf 1153029268558086192) (lf 9814001136676590682123)) (node (lf 128104984289417) (lf 7527091316375616405520) (lf 128104984289417) (lf 128104984289417)) (node (lf 7822338331541218279556) (lf 1071941932861472780) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15906676933) (lf 9076473702282449567758) (lf 15906676933) (lf 15906676933))) (node (node (lf 97316511015049) (lf 3506559) (lf 140753327947880) (lf 97316511015049)) (node (lf 4362477609) (lf 8265105198911463276568) (lf 4362477609) (lf 4362477609)) (node (lf 12249052440094493409292) (lf 16375832692) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 7047094321) (lf 8560181044298291658772) (lf 7047094321) (lf 7047094321))) (node (node (lf 100615582834823) (lf 1008895937198424092) (lf 100615582834823) (lf 100615582834823)) (node (lf 65424633258007) (lf 9371954888128416448552) (lf 65424633258007) (lf 65424633258007)) (node (lf 64327135158293) (lf 1130531062973005892) (lf 64327135158293) (lf 64327135158293)) (node (lf 2105529) (lf 101166076067876) (lf 2105529) (lf 2105529)))) (node (node (node (lf 1543626759) (lf 3326247) (lf 8560081973902582349860) (lf 1543626759)) (node (lf 96218610196615) (lf 1008918473160097859) (lf 96218610196615) (lf 96218610196615)) (node (lf 4362592311) (lf 8265105225299742343240) (lf 4362592311) (lf 4362592311)) (node (lf 15101304989) (lf 7231952413996934955016) (lf 15101304989) (lf 15101304989))) (node (node (lf 86321394720907) (lf 3539287) (lf 8560172056890246201400) (lf 86321394720907)) (node (lf 15771984011) (lf 8265096187314162008080) (lf 15771984011) (lf 15771984011)) (node (lf 44535120453701) (lf 1130534357884059662) (lf 44535120453701) (lf 44535120453701)) (node (lf 16577798375) (lf 6789140487533087719438) (lf 16577798375) (lf 16577798375))) (node (node (lf 10109185075051545919507) (lf 900827137522073616) (lf 10109185075051545919507) (lf 10109185075051545919507)) (node (lf 105564995960976) (lf 7084360458003596869660) (lf 105564995960976) (lf 105564995960976)) (node (lf 8707854109071898083468) (lf 138004548321316) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2007157) (lf 130851950936086) (lf 2007157) (lf 2007157))) (node (node (lf 1261038683667218452) (lf 954870334661230632) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 9076653869361651925158) (lf 9371846805035894243374) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 65426781003799) (lf 1044949473161969744) (lf 65426781003799) (lf 65426781003799)) (node (lf 141304358953199) (lf 130853024677926) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 7305658333200028598407) (lf 3359031) (lf 1153030367264423972) (lf 7305658333200028598407)) (node (lf 31339370061863) (lf 5756068777307456864272) (lf 31339370061863) (lf 31339370061863)) (node (lf 1581121) (lf 10402988040) (lf 1581121) (lf 1581121)) (node (lf 17248821457) (lf 8560226073697495678984) (lf 17248821457) (lf 17248821457))) (node (node (lf 139279) (lf 3211625) (lf 7674737355146901635140) (lf 139279)) (node (lf 34637770711055) (lf 7379481339386699038744) (lf 34637770711055) (lf 34637770711055)) (node (lf 14027399367) (lf 16845553686) (lf 14027399367) (lf 14027399367)) (node (lf 1630363545428901930) (lf 7674737325460087685134) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 83418980732527781374738436) (lf 819744752580083736) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 31339638579237) (lf 8265096193911231774748) (lf 31339638579237) (lf 31339638579237)) (node (lf 663625) (lf 1107976778201088038) (lf 663625) (lf 663625)) (node (lf 13798732086116386390102) (lf 7305703369191469744150) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 1279072873654419468) (lf 819754092724666420) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 11511056563710617616424) (lf 7527136372163099492404) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 14430150857) (lf 78074452492296) (lf 14430150857) (lf 14430150857)) (node (lf 3219847) (lf 127555697705016) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1597587) (lf 3358995) (lf 127557308317776) (lf 1597587)) (node (lf 1400995) (lf 1008913531129298998) (lf 1400995) (lf 1400995)) (node (lf 12953526441) (lf 7896107283534492270646) (lf 12953526441) (lf 12953526441)) (node (lf 680011) (lf 101164197019656) (lf 680011) (lf 680011))) (node (node (lf 110512261111941) (lf 3195205) (lf 1071986464827228198) (lf 110512261111941)) (node (lf 101716705222823) (lf 7379481334988652527632) (lf 101716705222823) (lf 101716705222823)) (node (lf 581699) (lf 140754333794312) (lf 581699) (lf 581699)) (node (lf 1876069) (lf 114358605185036) (lf 1876069) (lf 1876069))) (node (node (lf 44531361898505) (lf 3375485) (lf 9003056051943247773766) (lf 44531361898505)) (node (lf 8781505959783715651726) (lf 8265006119719660945432) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 876619) (lf 13154607172) (lf 876619) (lf 876619)) (node (lf 909359) (lf 134150351650836) (lf 909359) (lf 909359))) (node (node (lf 1237015) (lf 810737553593761820) (lf 1237015) (lf 1237015)) (node (lf 6936804533563976614036) (lf 7822284270745919422504) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 5839167571) (lf 936849887965347896) (lf 5839167571) (lf 5839167571)) (node (lf 17249001657) (lf 1062963871335710742) (lf 17249001657) (lf 17249001657)))) (node (node (node (lf 13221568645) (lf 3473695) (lf 135256305746036) (lf 13221568645)) (node (lf 8412526037914533249156) (lf 954873077803057219) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 2056383) (lf 7896125303430559924288) (lf 2056383) (lf 2056383)) (node (lf 6510321749) (lf 6494001586253917896712) (lf 6510321749) (lf 6510321749))) (node (node (lf 13624270987) (lf 3457359) (lf 1153030368069730352) (lf 13624270987)) (node (lf 8560081976655523119240) (lf 7527136352371890192400) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1630279) (lf 698140415144149006) (lf 1630279) (lf 1630279)) (node (lf 15369543845) (lf 96766553096206) (lf 15369543845) (lf 15369543845))) (node (node (lf 114908697043081) (lf 684626312694005776) (lf 114908697043081) (lf 114908697043081)) (node (lf 532529) (lf 6641584557038233780252) (lf 532529) (lf 532529)) (node (lf 112713566560397) (lf 2097307) (lf 112713566560397) (lf 112713566560397)) (node (lf 1657385142991847472) (lf 1062977065341222932) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 819738705199775878) (lf 1144000075715338268) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 93696104730989123407855638) (lf 7896017207143898185774) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12544200348022960848916) (lf 1107993270875504708) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 2056435) (lf 127554355527716) (lf 2056435) (lf 2056435)))) (node (node (node (lf 4764917767) (lf 3457325) (lf 7231952429390097743908) (lf 4764917767)) (node (lf 100617059360903) (lf 1008922877850550356) (lf 100617059360903) (lf 100617059360903)) (node (lf 4228309039) (lf 8265096220299510841420) (lf 4228309039) (lf 4228309039)) (node (lf 15101321431) (lf 1062950676256456712) (lf 15101321431) (lf 15101321431))) (node (node (lf 112709673787525) (lf 3473755) (lf 8560181064089500958776) (lf 112709673787525)) (node (lf 2885984269) (lf 6420169582758764707864) (lf 2885984269) (lf 2885984269)) (node (lf 44535120453641) (lf 16845537300) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040911047) (lf 8781388847497343172622) (lf 16040911047) (lf 16040911047))) (node (node (lf 14161207443) (lf 1008895936393117712) (lf 14161207443) (lf 14161207443)) (node (lf 3691421747) (lf 8264961085922410414108) (lf 3691421747) (lf 3691421747)) (node (lf 7449747471) (lf 1130538757407031332) (lf 7449747471) (lf 7449747471)) (node (lf 7852433461) (lf 6125057705276382412822) (lf 7852433461) (lf 7852433461))) (node (node (lf 10268893321) (lf 1008898681950724136) (lf 10268893321) (lf 10268893321)) (node (lf 9076653868811560468630) (lf 9371864819434403758126) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1540295949585891350) (lf 1130534362313244752) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 9445881521099734106334) (lf 107763951239216) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 40134926016521) (lf 3211577) (lf 1099008062457282596) (lf 40134926016521)) (node (lf 57728185999399) (lf 7379382255796850196496) (lf 57728185999399) (lf 57728185999399)) (node (lf 175926223028272) (lf 747682759421771784) (lf 175926223028272) (lf 175926223028272)) (node (lf 106994141370981130044981282) (lf 1153035862943596552) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 3154239495) (lf 3285391) (lf 1153030369411907652) (lf 3154239495)) (node (lf 91277957880799342247591950) (lf 6715425574329711493144) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 13490512009) (lf 828747553654112278) (lf 13490512009) (lf 13490512009)) (node (lf 16040943787) (lf 1062977064938569742) (lf 16040943787) (lf 16040943787))) (node (node (lf 99516339626131) (lf 900809545872900120) (lf 99516339626131) (lf 99516339626131)) (node (lf 64325255864357) (lf 6641611585233067819048) (lf 64325255864357) (lf 64325255864357)) (node (lf 663569) (lf 1130504673351368752) (lf 663569) (lf 663569)) (node (lf 16577880247) (lf 7305739397988488773654) (lf 16577880247) (lf 16577880247))) (node (node (lf 990878240020267148) (lf 900818886352986164) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 101717107974313) (lf 9371810779537410097204) (lf 101717107974313) (lf 101717107974313)) (node (lf 15101255833) (lf 7231790284410349322248) (lf 15101255833) (lf 15101255833)) (node (lf 3350935) (lf 135252279214136) (lf 3350935) (lf 3350935)))))))
set_option maxRecDepth 524288 in
private def p33710 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x48e28bdc4a522f54ab61dd929e8d9f1b3c2ec84c6a5574a0c02a88f90112204e4718812a553077c03280ae87bb1b8c03484d087b70f6c21c83dca54f00e4098926ea443084c910529f842a4a7a952c5eb09a14a8e0048005037d4a8600281c0a53f1b2c02e82528997129c26548ff8362214c413c8ff104d4a7615c851501614a6e03784ce87531e0c3c281c2874b0ea421883a4a5331f4494bd1590419470e03a91c2a52b17a426552938cfe1ddc477891d12254a46313862308e61f8a0e3c00f01d1070e0e38011038547f63c291fca51f4a3c9488fbf05123fda948c28d052a3eda947ce271c3e0a2c70c528da0823f1c1c18f22a51737e471683831c314a2610d804304711c2e0ac81928e0f1c2c3418706a50f193406687c905ce4a16493885f920e217a430c89b10c14a0e36486eca5030b24180527f8d7e0902490c57f10030d0440043c9860224844918864878b0f241e2844aa4fb11c41ea527b82b2070293cc6810d061ca2935c6b70a961c2a8b8d1710601216e935885aa4ef1adc8d7527582b20662939c191074549c605c8108a4df02e4074526d8e36433a3a9d19708961d4c1b95233885a48cc48f526b924624c2934c18124c1499e20f80b2a4cb24e4445c42d1136222a931c93310f3246443c52618cb6451292fc7bd232d080e0f58202a4bb1f6c92dc46d0e5149660f781eb01cd242e48e890aa4af1f5c39352558762094a929c46d091d4946009869ca49f1b84395524d893e0184263524b9092243647f890ca4930da4225524780920652922c21d0dc21a72921c72f101949060af85e30b5d211e423923f923a203a91ec72f11e948ee0438dab914e246c4064c8f89d213746474cf39b560df467948cb9232232a91cc4a50a1648de01f84baa46b000c422891b0fe548ce4978882a463116423d522f91ce19a2916c49d095d48ae48d88a697330ec45cc5229950606bc53d522784ae1caa911c7bf2445489624e86a309c612ba911c74f0c7548861be86a5006608ba90fc3f9109f213c48d887c81df05640ca40eb81d6001c0775213a42619a290ec7bd0cc61e443f1521b88c20684106521988ca040c107521788b211fa90ac66b242711fc29bc8e911d6225a24cc661093114c6298861d0a6d4846326916a89331ef43f6846f0fc9125e2ef819d900620f20cbc19700120672059c499085e125a058c0b3000a02c2907c0650161483602484b68fef005c008810a8feb000c3fb87f4a4171bf42935209817a14f407452078f7a1dec3f1862b0ea9481633587d311cb455c472482b923220aa901c4750fcd480635884b4a3ff1acc14e86f4909b129c42651fd88e61f828fdc36907ad47e60248198a3ef47a443f51f5802e07023f3c7bd0fcd220647f8880899b129c26651f3894a086c0258020a3e316a431d490fa3de1bb23fdc7fb121d335e66b8cd50c7547be8f488f6a3db1afc02584b8a3d7238c45151e9923a211a266c5eb09ee13328f3c4f923cb1b648f0484d8bd613dc26847ff8ffe2132060c1ef01810c3618683070895478e25384cca3c3129c26751df8dbe4766373831aa3a7129c8ec4839a3a620e28eec70d063d15a62b49173900a20fa45fd173117d476e37c8726a38f471c48f426b8f7a09ac37086e50fcd476637384cea3af087413551d582b206fa45dc66b1176474e49788e4831f063c0c080208403196c10051d18dc6134e25384d2a39f46fc33551cd894e1b9c26951bd83d646f28e5c21d0dce09aa48ac44f0929206648a8818a3931a8c3a051bb83d646ea8e3c92f1175208e47f882290eb19542a74809901221d28e2c91d113d470e3738268919f24bc4674805900a22fa8e0c92310b546fe8b388e691ab23ac46a48039006234a8dec65d2377113c10147e18f7a1f828dcc6ed113e247447b51b783de042a8dac34706662a7a8d9c22520ad46c68d491af8df21c0a8cfc349233d24b6496873ca35b21c448c8924a3571a343498726a3531a043418726a34f201c494492d925a24bc48051a5a306249c39e8905900a24128d1d157123d468638d87cea33f1074247519d882645328cdc3df08820c8a8ccc0e30405465e10f82210895465623e88350fa5452e38d914aa32709d47e25191901611f28c7c805103a04b28c6c891105f248c417518b901611ea437c92310dd255e25484ab0c75254e4ab8953004146262cf85c0a30f167c2ef5169a2d21d028c2c34708fd460e32887c8a2a319440f9480ba2ce2242400c73d1202240c4058801117624848a8518188a206148a2517f840607fc2288198a2fb19443e3517b8d7612ea8bcc8450e5f246c427472d8e5a1a2c39751778e3e3b32088c0f722b9043e087800f022145d649c847b1133202444c486b901221aa8b8d1710fa545ce4838934a2e324d4433c90710cd218e4978862a2df0564010516d84620b028b5c73d0f9245a64819167924624828b2c34708b611fc8b1c20f22c3223c8afc92f1071457638d915b88d21f4c1079159926e21064758840a2af24bc496515588620f5a8a9c92d126a202c402891f117e45463e4861d0ad5453e208914d889a123a8a5c45d0fa611fc41ac92d125e223a403c8071069452606481f5025a206e41789231035451e2bd866a840307ac0c38200a28b07ac100514388b608328a0c3330e3e1cfa89fc5230a9912061f584570901) (ReplayFast.packedGroup 6 0x15749b6849d20d94dce47a9282a6db02d402c935b0aba41b4018936ca6e313fc75d507b8abe134c36f907aa6df1a8c129536da66e22743978003261a05449b5c3ab03894da635086eca66f00c499b53678aba3ef29b2c6a7261d307e0d181a1183d4d8e0d284c6a68309fc9a08ed69dc71e9477153618b9612ea9afc2ef04a141262ae9048a6bb18b433c535b8d961b4c8385359889e451299ac7b301654aae30884ba9edb4aac831904704f6414a7b4c65d03fd3a9e2ae8ea69ecf0a8403391989ecb15747b34f5f9ed23d8c7b28f6d1ebe1a8c02c88f09d774cd475d5357867e452a99ad351266a3ef29aac153005a02d43fa50758abe157483a53538b9e45ea9a8c06923c54d3e0348906a69b1574838534b8a4a03029a4cd511aa618ea8cdc47123354d1e35686f4a68b01940e053438e6e3b529a0c7b71dc94cfe3db9076a67b016417786cb04a14cee39b873520f522ae45592c0a673455424853378a5a489299ac55d1f754cce35b84b8a65711c41eb53278daa1bd43f491a8a6331cdc76e40d781ae0082984d16723054bd63f780b2a5d3195c2288202a57f01940ef80aaa56f195c0ff4edf8aba156c76f52aba556415c13b904aa55709fc1489044a3330c448bfc6e104cd24be35192829247415439b907092371e9c05949198dce1342483c6d909a123f607d87f484d30a7c13448fb89c24aaa479c1eb22fd23c6365931884d7087413548eb894a4caa474c06d264d238e027930891c31b5497a48df80a64afa3a6c4a50e99237603092b68d9f127c36748db80c24ba244dc65d233108be109822e849b085412644c7893e131a128c21504a1093e10a824e9087226c4214837913620da442c8eb1109230647588e8916f23ac460488d91d622da3fec88d0ff91fe647187f891b3241c46c40b7920e02da45ac907116922be48388ae903b241c40e4871923221c240fc923103d1fce49187f29167248c45946f7925e1bda443c92f110d055e497815690ef24bc43b40039236000a37bc8fb0ded236647e86f68cff23cc33f48c591e219fa310c8dd0c41222646f8620910f2364310488591c2188240fc8db0c41169e46285a6885b22242164815910e10b23f9c8850859055e40f8156816f205405b40038fe6000a3fcc7f900051ff63fe8002a6631a4c38152db83d64b6a997c6df09954a760f3929ca583018496043dd894e0f7294dc4a7253549fe10d927ea48312ac920520b8952482a910c28b24414836252920c899b01cc2665201894a4802426c073109947fe36d91fe82c307b40b047558f7e1d5216cc21f05b11f7e3de87de8fc71ef43f147e58f7a1f92133c21d04cd099610e82648a4f12a429341fd83d607f20ffc1eb03fd08160f582048483086c120423f843608fa11dc21b047508f610d823c84c7087413144b7894a12da25ec4a50979134625384d086e708841b945af895616ba11cc21b047112e625284b8896b129425a45f18dc617c290ec4732439472e03a91caa3db12948f6532d80b60184769532b8a8a12e2994c44108760f5a907c2a1026e483a993c2a1026e02b2992c13d0151094e3658215247a094a991c4f523c14c8609b92bca63f005c072531d80d24c6e36f91e0a5ab1b1c91e92ac8a931adc2a4521f86ea066242bc88d10ad247613f92d4914f14942a943c38786112a44fc03f0a164aa22dcc663240512c613f921e895f4a0c01a849f11ee23d448e891b113e229c25784b1098e16e42da851b11a7188446985dea63309fc046923da47a1bb298bc00702194c563ce80b2879b08741e686e504c909a610e826904ce0f0c18652cd843a4b3294ac6e32529232649188c8a6270a7c8e1531180ea4732987c49d09614c3610a8252a5ab085436592d4a617045c04351c3843a470a959c2152565234e469891911b9470e1e591c2a6131b2c95f530780de134a982c123010d4c0e3509282a59b1b9496652578df2495a980d24301054bfe42b867f111a23ca952c07325494bf62e2863a8be3129c03985f109a14bee36c84cf894e01a426752f988d60f6297bc6d50de94bd615b86f4a5e71a9c2dd876091ff01540e681530776176447f92c0a5e3078c01d80ae8a131ac428452ef8cc219e2284c5cb0a11220e497888308594afe10a8279257d4bb6356808aa5d71a4c39552e9875e4b02973c1e3007602aa972c4a70db2140426752e3843a470a970c78907b54b7e0ed80aea5bb00ec05444bb894a12ea96dc65b03fd4b66341872aa5af10cc18c48259236209296ac3af04a5152625280450a91023610a808ca5a7054c0d852a58db2129c27e92a4a5a31a3c3488020a59f0bb408652b7893e0eec36792c111574adc45545498a9612e229fc5490a7e18ea92ac6f90e4e1dec34e48ef923a23bc33f48a3843a09a23fdc7fb1145244648d8910811b1b4492a408b8df21c12000c08b00020232966c3cd04d14b2e24e802b09614b2637c872a8a13129428452c7905e20ea962c2d5089548fe91f889ea587085436883bb04a514260248508a583085436982528a13142425d52bf85de094295ec1e7056602c295dc313021d4a7e47c86eca43f0ebc1c0921f253d4ae62e58194a56f238c42a52b58c5a15322f3c54b01d1178e2f385e30c750d4620c8350a5670bc41285237894e13d491b52b180ea474a3a6c74d0d761a72957c6bb0b92)) (q (ReplayFast.packedGroup 6 0x1f0e8b487c2a80f06141d154058eae0e8aa01c51b0ad550060b183a4a7ff1c7449653fd884202ca9fdc5852421454e8a987d2a7f3040c10843898ebe0e243e453f788de1fac24a53f58f4a124a496c92d0fa53c9636e8f24a7e711ac204848ea7e3460c9f7d28505c94fb6235840909251b8e37184ca917f22fc2b353eb8e421f4a9f4c16d03e50e268d68388a7cf1f4c45f856aa7c71fbc9f153e5832245129f1c41501654f868d187c6a7bf232c2de53dd869a11b424a53db88da0c7a9ecc65726b14f5e3ba87d0a7ab0dec44153d382ea07da9e8c34f016513b626084eca4cf0d3c3f79266a79f46a497b53cd8db609929e5c86b1185235646a8936911b223449453c98d7a08ea9e3c5270c754f1649388b50a6520a64178828a29b11ac1fe914ca787102405953c1808e08e29dfc46904221f449dec19f0ede0f629ddc25506314ee6359823aa76f195c8dd53b5847608e4340800504cd4ece32b8202a76301cc8f153af88d6101c24953ad903a20fa9a7c1db24f5487e359803d0479208e280934e902b4cfc1bf88228773013c08e808285b7074c90f8847000102de109849f101e2034397922b2582131c16d83b9076a06ac40a87f50a4202da8b7c06b22dd3b760368edca7531a94014880f101a47a4397822f0aae0b249d453ab862e044a9d4c6cb00a6155c986835f08be0c044338814a74f19843f153a580de4c6a9b2c5bb26c94e8e8e28053042a00ac35187f5261e48b429088898c8e15ac40288889d7701b475d53a1902623e49cfc6cb0dd90bde35280290d96013c407880d23d21cbc11788e30aae4c341af82f505ee4e76441885905cd4bae34692eaa737010c11e5399911e11fa9bdc6bf26f54e5e40980869ebf1aac7af5395800a08fa9c9c14d01d54e4635f804b04794e3e33b8596a71b011c35e839d047d4e2e46885daa713011425b536189e24d829c3c6a1004e074c47d53858d7e012c25e538388d646729c0c02b01114dfe31d815b0b5d4c2e012804f2615470e14c91c2a6fb17ac2788918a6f7012c25d53798bca178431d417982f208ba94fc813253d4dde27788eaa6a7140c9a953718d464daa9b7c5cb241949be355922d0a5249ba282c6b10a0a23aa9b6c04926a523ae02288eaa6d74c3c91686470b3e4d9e29988b511114ace36692b2a6b70e5411f534d8d9a237a99fc37f267d4d0e03991e4a6831aac91652fd8db24bf2992c6cd004a045c992533f8d5208ba8fbc36907b1208e8fb83f882f3208c0bc532d8d9a014c08f932585f24c66043924304a14bf627c929aa5ab04ec0864dab8dce099a042cdab01094b3e03380ae9dc7018c09880b91dc5487e01a837d045d474628a803d05624aa28e6c05d075e4c328bfc5eb26a141ee4658620914b00dc26c88a5045d417e82f88f69d4f3a9c05641b586d211c41ec4161836a058283ac27b05de2e0a452d1e911ee4a0a3ffc8a50ffe08ba839c6b3047941c693287d4a0db1afc11e5069807a08e2830d2210d4a243a82fd1e9045d415603492e49047208c424504f8a2a02b2824c18508a219748a24f658d4a1bb27afc037261e08bc2d8921e8aaf1b2c14082508aa3154431285569dcb1cbc77192c1002e4daa771c6d300c21cbc96782509dbb0c5c76dc6e123ad3aee18b917e924723dc8e285752449171e2e392fc814f248c0538ebb1f7a145476e8edb1ece4d0a76dc9231f7a4dc476f8eda9dc3101c2474ed988d6124276bc669103e239a76ac369073d3b4e372826685ab0b5434e491d83c62472491d36712453a9e30c80a88b9f173c25e4e8f8d161c02491cebb1d1e3ef439b89229d1f13fc28a90709247029c03389231f7a029c747806723324dc483a4e8f80ce0a84491d1cd20a9029e4918fbd1d76029c76a85152631248e7de855d014e3aec7de851509fe248a48ec5b10329029e75d8515014e3aec7de93711d4e3b4c76e8edb26b64cb42858ed90d46135430c891d027a3a3c7af93369d6311cc225491d8d463d7c99b8e8f1dc223d4397922b098e3ab40328eb1123a17647718ed69dc34a0c13f8ee51dc23b5a7afd1c511ee4d049414ea7a6e2029c75d8fbd0a1641242ae935b09aa41c48368ea7267e4182770c48d06b53a9e351827f0dda23dc47a91c51dc24cdc03281df1d5a3a9a792d1ab0f253b8602c872f123a3d92756c039264923f62368492814f3aec3798ebb1f7a23f40538ebb1f7a13fc9a187370aba4152053cebb1f7a029c47ecedd0aba41c476e809520f512be0d487f4814f029c159826d1d7613542578ed31dae01741d782530d421a8c77092af1db112be0538ebb1f7a12bc8248095209d12be28584af0566417c351809504da135496a90690aba474483044af80ae09b426a83af0aba13fc9b7906c814f0acc75d8095014e09b426a88fd1d623b4c76e8ed70d9613fc76d932d0a163b6435188f104a60eac0e28159095e3ab247ecebb1f7a23f47b282b3012a135427a91d11ebd23f675d8095014e13547de937120e64d347de904926b601641368fbd11fa07141d5936d261923f602c826d1f7a05440ac936d04a2016410a8fbd0aba09b48368f25093a1a8c01a86ed11fa23da9b6c72f11ea1574836926b8d461bb2839d37126da3ef4935855d20e54dd632a854ca09f157c26986df209d4db675d8095014e09b47de9371269a142c7539049042a) (ReplayFast.packedGroup 6 0x1ccc6994a978d8631dc68b95470526111c21e81ef09ee2a5c8f086e70636044c0a24cef99aa33bc68488e302a607346ba81b10756475a6eac04f00a2213465f4dc18e66372a361d54703de07b4aa691f31b8253cc63b8d172476048c0128d2f05263754a8c953d0d861b846b680532a02021c667880d0e5e238aa9ec6a30df21cac92b8dd10d8e4a7c012930b010e333c02983171ad93756a8c8dd4a9e754646d64dc198ee345caa3954d2476048c01281ef03da47cc1498055010e204c47c94f325061a846de87a91b8153ce63b8d172a8e553491d812305260094a795513902623e4935523b83de07b48f98d17052632bc015953b196e5464a9e951319621b2402a923b2a6d544e015856f2a3254f4a898cb0aa9b551c2b78d1718ee0a4c69787332a9a32a465b80292a3232c436480552a7a021c406922b2a6e544caa7ccaf2a731adca9c551380aa0a4c043880f2a264714650856126e1553668b954b85c2343a8e9d1d3057d552628185430b9212d2a9ec115236e54f2aa3cd172a8b1cdc69355418e6e5502aa1d52f1a0155063998ddcaa7f0b849a44a97a36e13dc68b8447087a110c18f953d152e2a7ca8186e723ae246442685e907b210141948abcaa7b04740918ca0aa771ccc68b55398a86022a6f7cdef0dc21b746bb4def9bde1b946ba553780aa131aa9ac1ed03d6011c0ca553384ea351aa98c6b72a4d021604286ceaa5f07b42f581c0aa5b1a8c3528d810096351aa95c6c70dd954a635b85032a4f150c25c52d183da07bc9685525999215946c75521aa42360aa91cd830ab6361aa90cd870aba3322a8fc37d07622e32a8ec7b91af9546e4238082aa3313dc98d551780a2073404155159a461364695551380aa07bc0898317195609e43699500aa23135427493a51b8d35863da8d60a47f48b491f8086a75707bc9d5550f87964a8aa86c1ed0396074c0e68d4b19f20f2c0df550b8ba60eac969c051039a4b4aa7ac1ef29e954260b287f8aa0f044c66b55058db6099aa81d50305e60bbc6ba55038c7218bc3148635198e0bc466b54fd83da07bca7e550183de044c8db82ed022a4c62a7fd243010d53f611e821b0d0e0082a7dc45b08f953e6a7c828704f6350aa7ccd5504de35c2a7bc139236d53d609c8108a9e7015436486a3253e021aa78c1a304150e5e1cb823aa9df034c0fa54ed84aa102c16154eb8f821bf431d54e9843e087418c46458c8a4fa2a6ac39d29a945c616480f90656119c8b84839841e20e43365113907219a2880c0c903e939de8808e7709b6444aa73c4e509c63a12a72d1071cda13a488654e381e2052aa70c6091869537e04894dd86960532a6dc32d0e3a4322a6cc64d278a50f2a3ac46928e9535e3f487e484b706dc12d879d07b5532619494c8a35b38ec83c828120990e368d6838c8d271ad438186930ed9535635e8240a9a710ac1c554cb88ea160e3c186630fc50c862c194ca863b0c8421d831ca9a3061c96d548988a25222a67c6e90589533605082c4a99719048e7d1cf0f91532616482e6a98f146c44385b50a6953160618146a987167c44354c184aa0f6aa0ed41d0f9152463c89490a97f067ca5ec0f1042152ee3239366a9730954a5bd329063552d619f9412a9671acc12054b18ae6504aa57c4750fc952b632b9180906b20d43e854ab81c207faa54c835284d42ae85593c920a5529e23787ed293552963728264a50f0b241959286a2e31c748b854a388da0d528cfc46d233d518e23282c901ea50fc42c886328c55286a149182a93f1084a26549d88d245c2a3bc4690eea51daa4dc44d0826124aa4cc06d04c5525e19682c901a60b9aa4ac2c9048a0bf2180c2c902060c022f8c5f112320f5aa1bd4371249524e38e948ea92306e41ec548f88d21f4aa46c377110546ce19d91b2a2a71c6c8a9548b88da0d342475489830a07f2a43c6b904795216328944b0f91520e23282c90e3e146c08193cb86024f2c2b5540582c65012a20c46d28815206164939ca8ff056ca3ec7510b5d51ee19693fea8f311342495477835e1f54a3ad15904214bbe3f692eea3bb03c48ee545b8186516aa39c88310b20b92a38c469284951bea308300a8db1054249546b80e2098a9e8c41f27a121761af83e5044a0e1442e82eaa0bb417486694698d7208eaa33c22505924fc2a32c22508ca0b24172885910c6040ca31c71f060151864208868a8bf091417d545d889a4eba930c44f24c1516e0b181fca8b3095418d5457a306515648f915728a7118ca0454518fd602caa27c433085e10c412a831b0fae0f5aa26c44f0925512e164891f124e218c42f890505fa0b94a24c2750e71511e2149408a88b03848de5443869212522e0c1630b8151061a6919ca87f0b2419682e6a87b19343e5543b8c9a1f2242ec87110b950e628d8532a8271174a0954258f92509448f543791961702a1ac2430ede0f6aa19c25f24f950c622e87d0a85f0fbc9184ee188d63b82a16c58f278d23563af87c68bbf23542ef542b880a123aa14c91f22ae509e2349408a8370fbca0d5425a2ae5022a11c369074550863168552a83f1adc25d541d910a24a2a0dc34308f550661af8388a82f11eca0ac80b0f91504e38d892ca8231dd41df9263a4c61f42a07c51b0a5d50363708264a817195c8a248cd84e64222404c8cd10120e32a04c71b0fa5))) (q (q (ReplayFast.packedGroup 6 0x359c1398d4aab0b343c1468d2a9b4336841468d4aa9ab0a54a6a5583ab0635c41398d54ab070a041468d42ab0331fc13a8c7aa9f30a2c14a8c7aa9ab32541448d54813f53e4136809f0db614549a3409f9a26027c68d826d04e25352a7cc09f04da346c695828b29ab32dc687409f83ce027a92cc54724b14b468db8131026e1b0a04fc26d196e027c0f68cf500ca06fc1e592d0996f00f4a43409f813e09b431c803f0c5200e400286c3196e4ae62a78706996f050c65b409f84da18e431492b9013e53540578ead29f2142c2a789d10e0955760ca83a693a307b40f789d0a9f307b40f786950d2e0082a6ac0672b024b463dc8d0f1a2609d4695409fab02027c03387b929f1027eac092b904da02bc054809f02624b4428a94f8a5a34b440cf826d088e07b4317843d0c6a07bc10e92cd04ce008418f84a70d2a17cc0539521050e5574a6a55338aba334aa7cd4f91b1654cc6b2558184da521aabfc6dd0e5555f6361806300d2548295cd57d027e050c36180670f724ae2abec26d196d55e61769578aaf701540158087101e20342b091c524564daca9b41798d520e0c0bc55798e5e0942abbc025261602d4abac1a71019093613c82ef03a20ebc1dc9243049955ce35982af0de9211e4239220aae307b40f7821d00ea0082ab5c30f2ad519f61398086834f08543978251049a19f40d380028c2b18542ff84caaadf4b448f0551189be5442ab6c005022555ae0f7956980da044aab0cd9904f235e2aafcd8f04f235d2aa5d16108f954d66c584e11b05549e0818b829b5701d46d55515912211e2a7bc85f112953d66ac828d1bcd5356669956b1bad4ae668b8d2b04f6344a8e9c1ed03d64ae2512c639088e18bc21e86290c6a0c7c54a81031992334466b95030ab601d46674953851e359a3d7c013002a1b543d749458dbe4b22295c52b110d04663618d17194e04640918cc100c631da361c09f0d86144469786c3013e25bc4a28d1703da10f40f791d304361ae401e829b0562090401084a712a6453c4ec833d1449254e253896f03da07bca6a89d912a55356223843d0272330418c914f13b2344c17794d4a3a7552c68b49d18d0e1a2401049cf9ab21594662496f8d6e00fc2839526928b25bc4a2809f0d86345c4e7821b043a53e44ac89d105c253dc10e8cab087a53a465082ef138127460f589990d22086c65480d3019227444a1858d23c2474c4e54cb78a2202c24e7c6c3139e345c65b82e1194d32de01e8d0e939f25bc68b81ef03da00844e78687013e1b0c288827b050e0a4465b80aea3a713646a84cb7a5a2343c6898d1b047e100445149cf894e251404f86c30a22273c4ecd5151a3d266e01d81e30a2202ba4b7cd2b128b027c3618d171a5e111c317843d0d5a144c37a86d50db61b5c968831b0fce00f4a7a950306762e2c38d8127996e0b846ac409f8d8634bc31c8629024e0874ab0854f013e557c4a292ed1bad25163618127043a5584aaf8db11966027c3708d171a5e07b40f795691d76228c668811923a61ae401e823f0042129c6e184d9128a0a442018d9e928b07b40f5899b128a273c051896f2a6a275c2fb81c113b2068c68255358b6205bca9a8ceaa3a7557c8e98d16aad31b0c093955f1a2e0a6c8e9555f8d86049c68b95692ada0aa414d87372abd55b668b87371a5e049c31c86290d860874ab0854f013e4bb475d8d172ad207b40f7956d094e008401e955eaadb334cab5c55d1b8d55a6093809f1a5e1be431c86290d860874ab0854f2aca32d43568700aacb1cdc68b409f9a2e559404f8cb513a71ccc65b409f9a2e1b0c093956513a60a6cab5809f2ad254fa04fc21d03da07bc25386e70042027c8f0556b9bba1ccc6eb49d39a2e1b0cab2956b13a6474aab5c03d29f94ceeaaf8cb493a7274c170933aaad30b842ad8d5892b3256465755678db64d1aab2c6c30a2a049c36d86c305524d1c69741279a2e049caa5d54b194d54fe31c862f0c5218d4a9f8cb0aac7334c1778d70aac307b40f784a5007e0082aafc2e11aa9274e39b8cb492b30b846a741279a4e07bc0f691f30c7218a42a7821b0d8600f4010955f1a2e329c0f781ed043600f401091f31a3e049c29684d712b228ec05289d31a2609ec28a8d2aaabf129c691555d8e4e1ed43f1555b83da07bc69991f32a8d556635691aeaa0f18e4223862f087a18a431a81ef0636541aaabc7b9190d1ebe35684430c6a1be434e87af0f461d52aaac08724864aca980c05326024acaaa9c14515291b0e3619551aa7a34aa0f2c1ed03d6011c1ca81e5032555366ba8d6d0aca331a29bc537228d551e012802b195d54f63d98d3ea9ab0cfc5e5538f850a0a3c6a5523b886a110c9dc94fd008e0e8a8ecc403074534ce0148025195131c602394d48d8734bc3618d3318e254e4645c4d52636322c27384e129e5322e64684d9191531c63618d1703da07bc6f891f323b231c41708c7aa3b307bc0f686c31be247cc68b84e923a732cc1708fbc9be337c427384e91b6137c664884e3191534ce6998d16967b474c59e4a978e6636ea444c447087a07bc08991d925351b0e68b81ed03de31dc14995472a9a47cc91d802502461b0c54b8dc10d920154043880f101a4714915953711121ccc0a28dbb0d4648b4294938f1be122262b780f10e6636ec351930f245a167c29588889a67) (ReplayFast.packedGroup 6 0x1de21e8447063201e436180770d9213840268119013e34bc31c862f0c5218d4043880d0e5e48ac26385d311be332466392b32582335c1d586f903862714abf8cd8938b021c406872f011a078466548df89c21b24361804d0232027c043880d2456131c2e9872f101e471421e8447063201e403b80051a5e159446f8d8f1aca1be496083ab2afe070c6ca808d03c235f246fc09f09c21574697933d2a9a35bc37c95290e0235ac29487a38d4648b212ec6c3009a001408c809f1a5e362c65a8cd3004a1e8c043880d0e5e097468380711ae212be36988de84bb334c36181a7024e01e40cf80771a5e00142b28de70dc21be435c8213a44e08f20d3c1270d8634bc223843d12b209740d3831904be0c7c0388257144a127c08c86c3009a027c6998087101a48ac36484c7042633146548cf9016a06a40d789c50005084e08c86c3009a027c043880d24561b24263849f101e084c4e78cc9195a33f405a84ae939f1a9404f86c91a5e0b8439b8ca12af6553c659425daa7e360a0d3c6c3034e01e415f825d024e289463989cf09fa0b844e94c73a59234ba512d33b1b15256636180052a6a256427087a38f46137c6eb49599b8e13a42738dc31b5a54e46e047a389c2136ca948db4834f027c08c8127034e01e4aa9832d09fb54946c141a780f2049c0d38d330d86013408c809f1a5e1be4a9c84fd2a6a362c6c080870d46203c8e2922d0e5614a4340808a89fb01e408c809f065a554a0d3c119013e052454a81031992334c39b8cd0824f04643618079013e111c21e807500de0c640d382bf024e052427e832d1529049e3618075034e10f403784470632001404f8d2f128a0a140938d431aca0b84655428589de54c2093c285024e363a142cd330d86013408c828510aa204c04386cd12b2139c99d46cd9b16139c6c042858d9a4acc12881e585f233220d3c43d0d8601bc2238075063201cc026811900f2027c69782850586069c4a287a303ca363c6c08d651992362c65684e72649079604f81e5144a33543998cd2944b1b5c406872f12a6238c9a68de692a735c43d7c7331ae91e8e277839683cb027c69784d5072e551c3d187af09ce35ac68081e511c6339442a88132a2d1ebe3d19547196a341c6b895630f5d1e8e66984e71999069e03c86c300ea0a14161806f00e60134002811909fa1e8c0d38cd309d233420d3c4d500f2027c697895309d237c46828cb31ade507c01280b505de172c0d38ceb101a545a4a9ccb51a0e35c4ab180250f5f02d40d3880d03ca545c67647a380de01cc03a804d013e1e8c65a8d0719a635c4ab195768f47027c026807500e601bc39b8cd11a0a32cc6b786d7004a02d417795748daf4c2c65344fd887a1b0c037844700ea0c64039809f1a5e35946648d8b195a33f46c3802509d24cb49858d8f101a1be436f872f255a365439487d71b310a16361806f023201e404f84fd1b161b5c0a4828514491b5e65686c300de332403a8d65009a027c69786d7264a0a146c746d789aa139c1cb8d8089fb1b0c21e806f088e01d418c811900f2027c14295032aa50e5e2a191ec850b10f4361806f088e01d418c89451a5d027e697839704da027cac482850d72143c361800504790a161428d8b051a351a142c293050a355204fc26d0d5a13f410d850f0d8600543d786d724aa027c63b87a312a6363c1478da692a7027c13684fd0a1e31dc3d186c312a601d463f806d0aca31ca63fcd83051e366a639cccb051e33223d1c7a30f5f31cc04f826d09fa143c63b86c300e201cc03589530f5e557c63f85651b0609e46b64c7f999209e46634c7b8806106c0e14c7398e6027c63b86db12a61ed4ab04c7389fa09b428786c3000a1ab411f809f18ee31cc3da87af08065584223843d00da0c7c1324c7384da1ab427e850f0d86001411f8015013e31dc10d8447087a110c31a83d912a601b4132831f0df21a743b2875492a731cc4a98d6498e709e413e8d7c8a1f010ca4344fd813e13f46418c7b013e0a0caab44fd89fa351c6b0938e89fb0a24142951c872f34bc31c83970c5213f41368c9889fb143c1cb809f04da31fcab58d4b192231cc64394f9192a559c27e855d1919352e1cb826d013e143c63f956b1a9636846658d9f2ace13f42ae8d9a9a970e5c136809f0a1e31fcab586390c5e18a431a828929aa3ef4ab384fd2692563476f4c7f9a9631ec63f8271190d143e1cb809f23e61ee428751f384da18e43148c99a90e010c02592b88a1f09b4287956b2476466464c94f52b1e157c8f9523b8a1e01d491d8c91191a1574639523bab1e562c2ae91f39f7a0a346eb4d678226051a69bc04923a532666488c730abe3262287d5832b0232521efc79107bd0e5eac383970b1a1c1a1cbc50f2b12561c0a0826d1ace1ae4a438047072e1ee43d6923a872f09b411d837503de07b48f9955b1a3e34ac66e8281052a139c6898d1b259a0e5c69d8d370e864d943fdc7fb25e5359eac495852b1209b46b3450fab1209b400294870a1e56146b3c7b91acd143eac4958704da0014a43813b0a1e13dcac1958b2b1a53d42b2958f99a60a34662558d8dc20c44964558b9b8e0a346a85589813e31daac3c09f18ee09b4ac386b9290e011c11d835b082a10d422183a30f5a346c14a8d2aab0f09b4ac287b90a1e359eab38d4b9a960a2413e8d429a97)) (q (ReplayFast.packedGroup 6 0x1ccc6c3425d9b0235ac31780531b02333408e825d010d18e635b937684bb3604a81863883cb34bc27e81eb03de069e00280ec824f55940008077013e34bc0f581ef024e0794002804d00de069c6c386d71add07960939565000201dc69781e50427084c6b7805304b9084e223843d128a084c18c425d8d96097236bccd1023a53fc471425d813e34bc223843d128a540418c41e5824e5594000807700f2027c223843d063609746b28d871b1e1b5c02182bf09ee22240f28b828daf34bc2a3839684bb18bca81825d009e18e4367c11d010d18e6406872f0aae254a317c0f104bb1ccc12e4127aaca000403b81271a2e18e403a811d0c5d18e603a93ab2a32361c08e8cd0824f01dc00084a72ae20104ab28d2f024e33ac17bc5470e0d049e04f800100ee1a8c03a956500f234bc0f58639101e20348e291e90e5e2094367930f024e4eaca8c9392824f01d4253957100861a8c093804100f2111c0f5843d0dae0c7c6d591cb058a102c1e582f71a8e361c11784f702ea2b8a17bc6e705ee01d43998ddd19de13dc2e989188daf03c412e87330426361a31cc6e700ea021c02782f7275618bea9d825c85ef013c6ea8cd084bb18e431786290c6a335c1098ddc824f54340b9822e800301dc697812704ba0004011802b072e152c68f400183d607bc00082f7022a039217bc7370002027c69782f700aa021c40791c5072e1b3e29487a309f90e5e0f581ef01d90bde69781eb03de069c6e140019a5e1be404f80050082000429480df05ee47143d1873709f90bde17b81ed101e22a40438089023a072c69186c9098e174c8db81c1197a073465f42f783de0154029804f1ada333c16dc317021100060218041008a030c04f81eb01d6045417b880f010e000402a805300a2072c6d68ce71aa235b468186a305b6543c6cd42f7813e34bc8f482f719ca353c352822f0e0a0e0c35a8dbc85ef471404f86a305ee339c6a882db26ca366c3d88dcc85ef027c02a86c9010e203491586cf098d097604f8d2f03d607bc6c1805504ba0bdc043880f1026471447c839701da54b494143978a52151c2a58d87244a360217bc1eb03de0bda12ec11503d603ac69785470afe361a093c077024e045412e8d831b1e34bc0f5855b1b0e151c075425d822a34bc31c862f0c5218d408e81290e66335c6ee9259000a46da093c077024e0e5c6e080c3013e34bc02a86c9010e203c40691c52456131c39986d704ba1b3e35187370d9e48b236bc0c3008a010c6dd8d590d464d0439b86cf8a364daa27ec5470a9636c21cbcd2f004600ac399825d83d607bc12e8dba824f049c03b8d8f072e13f217bc02305ed0e5e0369523042704d48db412780ee111c21e831b024e360c6c785650426332217bc02b1b0209762a580ec8427548c0d5c135021d049e093805300ee030c04f8733035600140118043010e356417b9506835734bc0f581ef2a82069e2a380ec824f1ebc6b240778d8601dc03681a7024e254c6b24127813e1b0c03b806d034e34bc0938959042606ac01289d3195906ae361804d0232027c043880d0e5e155c38f86c3009a027c3658119010e2034397930d2456203c223843d00da0c6c03580f1000a01e46978dcb1a12127c26385d50356043c0a7856f2a524e8c6dd42138d86013408c8d8b196a35c46f380252aa9069e0938d2f12b201dc69786f90d8601ac0368127009a046404f825d034e32c46b68d03004a021c406872f0aae4ab4176957f1ba1069e04f81190d860134093807700da01ac69786f9042609740028397034e1b7492b8cba872f34bc37c80f1013e0094043880f101a204c397922b11f20e5c67d855705da55fc6869303011a342c3d88cfe872f1b24263849f0ade34bc37c870d013e1b3c2ea83970aae4b0417681ab2afe4e8ca948dbe872f1c346978def1aee495c6bc425d9b8e32d46b88d07004a1b4c46e80871bd22034abc957e842734bc37c86c300ee01ac0368127013e084c12e83971b8e35c468388dd2afe37a21cbc12700ee084c361804d000a046404f839710aa204c04380012a8e009401381cb23a6328a1cbc09f024e01dc109825d1a5e1be4361806b00da55fc1cb8d6d1a064ab46e843978d8601dc035806d009a046404f81a7004a021c406922b072e1cdc6b78d0511ba378a1cbccfd0d9e365212ec6c300da0134176825d1b8e35b41cb855684bb1b0c026811904ba32d46b880250da64c6212ec6c3009a046412e83970aae1cdc6b243978d86013408c88551026021c0128ca684bb32cc6b7802529fe155a109d5111bae13846e141a7996a32946558cb909c2237203bc127034e01dc6e38ccf1b06027c6588d2f04ba4c2c406872f267a35b435c86c3000a084c6e0425d89d2370c26a84e7072e36b203bcd2f034e1ae409386c3009a001408c809f04ba138403b86d7004a021c4068813245623e43bd8cc90e9a1ccc66a474d80e232fc664870d0e6e1d323bdc6c300e234bc35c80050aba15943a68d0904271be437082128e9b013469786b900261b3c46f877b048637bc04f8d2f1b6237746f186f90e9a4c0c6f0477b848637bc00280151a5e54a46dd8dbf0df21c9c3bd924491bf027c49746d78d92138404f8d2f19421b5c407880d238a48ac26385610aba32cca94954726e232ba03bc6c3000a34bc03b9547004a32842ae95291965) (q (ReplayFast.packedGroup 6 0x32474b4dbfa58e32b26dec25507ad36ee3c38b5e9b6b457c8ab91a1277a08326d8c22119fd36b6a4791dd041d36ae447915f19d9369e8d385189b43188ca104d878592361a6cfc78716a5366e16482e49b3303d45a94d959ab245426c7d18f107d362e8b0820c9b0f0d744414d83907636063248d7da2ce1f226bcc6511ae207ca65cd43b111a32e26bbc3ed048a3bb4a4c90869aeb0d74111839e9ae3469c8be4d6f90be20ca6b6cca316bd35ae3a187fa9acb01c41334d6182fe06340104d59a31a11fa6aac45124e532e63268cb89aa3485c6a7c88f1a97457c90c44478d024b6216ac4410866111c16a4d47835e2cda6a1c44108660e82699cb13034630b2689c7570f8934360d28f4a86db0db43aa47fb8ff600d247dc02703a60a5447d4d0b87420e8c023823c9a130db43b292069a0f1d5c3b587c722fa19245bb4d058c9a19445b945b98f0616e2681c45b08fe3406447915f195933fe1b5802099fb1da43dd4cb1997a32c267dd21908ca51ba67cc31b19d60c7a677d01f1f7a09d47e842d5a32e0b542254ce788b2339a676c45b195933ae03688a299cf115c5e44ce582d21a7400d810c99b30db42254cd781ea083a66ac10f01ee3afa669d54b243533468b08478999f011425e4cbd997a3344383841906b6333a668c34108320d6c7f34cbb903a32ea667c41917460d142bf8ccf16ce03247f185471d2d333e228865d0406151c7f14ccd9ca2422c665c06704c5332638687e699830d6c7f74cbd868e0f84241889122ce330444a881d0832183465e8bb1198f19243e44cc583220812660c41b0f9219243068b32997f1c9434e4cbd80f632ee2bf80f7025d32e60668575287132d622d820e996715fc39e4cb197fa32be07b9164995b03dc1074cab8f0e2df2512c451144932a60d7820c994f16148b4943a994b08cc1624ca38ca244023c3d1830ca2469c88042618d3a1e1c13083d6994324ac44c8c9988b611fa3c3c77f0f0e1a7264ac45122893246233947a991b09e4980424d80a60932452c6ab1149322e14e907291bf1dac46f4c878d4254aa129c6a904a5320e239949098ff041ca6f4c73804e545a5e5c451280d179e02285e6970701649af45a78946169a258c1cf09612cf623193d6952f00dc9a04a958546559a545c0732a5d235632488d4806b00d49b24a7980ca4d3a512c65b27c92766024935293a701249b049cf80e64df24e2c27b26792566253929492a7462c3e2489b83d6226a497c44f040118e635c863889fb1aec27e49198562487a47fc07512312396025927e91c7509c47291468c9f193ca7748df86d206448ec48dd8ca220bc8b381f3280a45f2444c64902de07ca426c25524f91ffe33084730fc51f7619e84788fb7192c88047afa2be455c10683b30fa1032e32780ca8ef70384a6847058f0a0f6224bc49704191b7610793ad025d199622882008c3b068c10645e3868245222b5c4712775146632881f486b311bc23a8bcb157a199461c9219107620bc1ac863d0cae1954382435988de11d40878bcb157a03d41ac87db22ed0d6623786651872198433c856f08ea2f2c90c883f100a219c40e883b105e043c55e80f508e6305422a843d085e1ef436e812d1d7e04bc38f80c306b215ac766856d0606080c13685190c3a1f745b08ecf03e60ec447f8ec11d5e07842f181c28e9b1974101466588de11d45e58abd01ea1994087857d0b323b1a382cb611866032e06581f48dbb1b74199833515791b768da8bca85f70eb417d46d780ce0a8405646cd807a0ab4a43463980860902317c0290d4a23ea2abc0530aad173e8e291e91ebd13f602485ce89f3143497d4397806e1aac987425d80ca05640ed81c484a70e0c11742138d6e55220f2c3af04a5049e035811282331aac01b83968003084c000806909fe049cab74095815602b40f382bc8003000463b81e5012a348c693855d25a2330204ac1e52aa2097404a87371b8502560318cc1013e0254aa881e504ba10f4033844700c60c64032804d024e07ac0f784fd2a4e13e404880e5023113f624f809f1a5e136426e8db11ade341435b92390a92085499e85cb196621449aa8cea89f3549c0488103153d0976031952083cb049caa880952a7a34bc223843d12de09740f286c300ce018c18c84fd09f2345a27ec063198113e603389d91a2641d41778091153d0256a9e82130a22049c04a8dc71bae13e42ae92d119a513e60319532824f001401c86c2812b027c223843d024e1b0c08c957d0126019c04a8063065a0c6454a4127824e04c4aa29520872f4d941c187fe84bb04fc92c4213800231da0f2c11524b20462000d53d000105a600a9250824f07ac0f780e481db03b453c816f151503b60ba817314ed01de27c93470f720aea011c845104a06c2000c079013e34bc22381eb087a01dc00084d50a921b3469584e109d2139c6f884fd1b5a0e5c00280230082010c6458ce51a9e36ec444831f0d4a3334027811d05e62cf407680832602203c4068d6b23d220943738919239608bc42685d3075605a40d88d0081db072c0e69542800334ac03b8d2f03d607bcab28001004600ac27e80ec8003559400080771a5e049c0f2825d0426079425384bf2ae20114a798db084bb01dc0008127094e0974ab88045152e360212ec0770002559409381e5013e34bc12e86391bba) (ReplayFast.packedGroup 6 0x4d346638c449bc332ac23087af105a328c6f08b66a9bf378c0e381151c6a37c41ad8fdc9be337c460d8b1f07da2e8aa12c6492849378e6f181111861378e0e382fb089a11b4247834902222edc59d81a107da01ec7a58e1f1ff21b346f1482987da3d2a0e3c8292092071ca10c7f126331c1c81c41c7905252240619049030a114417d846d091e467c1928707038e2edc633943b194e3fe4493828b2631071e08a81c7033e11a4106883b1082459c49b860528422cf4a1d8c26a84350ec63141c783d2186401c81c7015920a641494df233a0c94a1054df85f611b4414ccaf183620a45b3535f86824d7aa6ad3d726f9341e17d84711a0d524618891fc9a271064192845d269a223c448915722ce344c3e486490fa230ac3b781910f760abc1d2547b85a6036c9a554018eae5002a37c78716915086a028dbaa80f1acc35783a4a80b044499d8d8ea7ff1bac2c38740a7cb386448f53d78d6a1c0a11bc18d046e0e929dec34105ce4eee94287c4a757198c3f353a3821653a29cdc39f0d7a08f29c9c6b90e054b163ba87d4a44f0da43b4876504c135c63e092c49a0f0da43ab8d071ae2247c6da8b7c925b1c6c2bf892c9b1f03dc2bf8d8f1b8d20a64148ca2a3e3457c6e34eed8d161c0a70cd1571c321c34a474e1988c2457c8ab820f076e03c470c88829c37455ca474e19858e0c7a6f7cd9f00e20c626e3c46119590ede23191a1076e083266cc7bf19b1367e18f83190dc2228a6c1c65923e10d467138e1b04ea386217dc1151b8e360c1a882fa9b070bec6cf8d82996304546588def1dda2bc2822d2270072003c0724dc7882a0bea6cfd04508220caa66acdc708fd0bee08a82fb06ae367c19a8cd4a71f20f49a7c82b03ad367e17d8caf179d0bee6cf87eb05f54be638e8dea94ab295452c80208bbf1dd459e859f034a177a83ac1eb12ae197452c4dc38d7a4e6c1cf4d9fa40e367c232845120ea370c42c891f287e1f240618649198a31b2938c867126a524a903c11117d136d62348db4a40750ec942937085f70bec195811520e30d5c6c1c11519a91af61cf86bd074535de228818d074a010c0fe433da50a1f2a195c33d06562f3a6aac2c9269d0bee6cf8451231e0bea5e5c3a10896088c16382e485f7367c22890711796355423282fb240d35566cf845120e22f2c57d8be91aee35542488d831792480c90d883b22ce1f2432485f917c1360e1b49299052e0e826aac43908d635545e48be11b06486a838cd9f08a2463c9c78d9f08a21d5c83882fb892611942358cd701ea0b2419581cb022a47740d082fb1d823d2c035927123aa07f2838cbe908d21f1448f915f22ae486c10691a11792067c3b792f89aef04548228355092211ac6bb8b8917920fb48574d7781ea41c46bb91dca71f02cc9c78afb08ca481a9c7c11506aa367c2288185275e4124a44949b08720e7c11882ad01d2003c00b9056885b2104216537d87421ae46855377818646f29b8c0cd05d5075641e882b03a92f2e5e5843929354dae15e82c500ce475a9a4c03b0329367e9a48d9f195e2d9a9b2c6b9235d4d266579348a69b117423f53499b3e4d22171c2c905c5367e6cf844d269a11bc40d5349a6922f3a9b0c80b08fd4d7e3f88feea6ab202c8be534981920b2419a9348a6a7117c2338c30a69f1c7c67d52f986d24be29a6c335269a45c45be534d859203249a4cca3268320cc42f82e69ae335c465142fb907620fc3f9886705f54cf61459088a48b20dc922412b819204aa99dc0c916f938ce7208e330516390a996c0c9264b20cc98cc85f05d547668ec8e1f1f960a047fb505783d218140e4504586560ce45c44dbfa31a11f22c2c585066a119c9ff482988c236fa0ecc82903b138d61a383451745233671a9057119a393a71ace3505020a34822530384ea3f2a980c06300ce0c6297dc60518914b660db9432a40f481c57d4e359c6a09d471f52d182de4622966c00d003e0652956c6e10e514a66234836907ae492c94bc76f033e4a62773c28f052609e48484eb39dce0ecc759477d8b561df494ac76506d949fe2cf8496a4e732bc92cc111189932ee2308cbb1959495e2349297291d32ee65d883ea4ab3f6c1d89000a4a303dc0954e6f89b239ba925c36907a9491649587caa477247c8ab8b3c9f933f2475f82f91fd1489e01c80a8992f48946448291192d48966428d7f052a36326f1cde3075b01940df42f5875a0bd290fc03901553b7e76f8e46a3bb47745e45207a0ea2cea40dc7eb092504ae28c881b0255480e5e48be517d247ce2348b3d035e4a5a8eed171186147668ec827f04fa389a8eccfd3052a386a838cb89173a2edc22f907487230e4422542f588be0ec417a9070a3a7425c723828920a146de1458fb2a36b0da43c283d6a31f11bc2495177a81a52943f05149863e0c64370910180ce228a76dc2c5057a019c76d50758e3a335c8ac948e9fa3264c1fa89e09ebf02c470e43bf83420efa662c65b19893bb603d807d17513b7e71e82751d093a5e22b83eb08f937c66f883f507d62e726f8cb1307d22bc26f7c07b00fe2c9a6f4d24b0ec136ae6d584829bcf0c441eb4de386d605641cf4de195ce0fac5af4ddd86d60e826ebc7910fcd37560cf820c9ba31dbc8d0418b8ed6062c1d24dcd8e4a480a6e5c76904660e926e3d4f72991370e8af8cd69b83))))) (q (q (q (ReplayFast.packedGroup 6 0x3302655ccab038e206c1a28cbb16b62c1c064807b24a132ee40d91f100f6556c40d8345081232ec6b6555b903647c41f981c72aaf09b411295539ff251a47db51f1903647c457354fd844a2e8a9e9c64b27a5332e1318ccb00e207a2a7cc3e91691060e32e81832aa5537e0d994dea0bb089482e533b901648c2650d23b23051f760e38ca10222304c5db83452676313422d83ef0fb953d60d094f4a3e30d1411291f0a677328499d81c70222304ca7e8bb6a67704446508bb7038e304c112933b29f1549e0d08f5ca58b118c9624cd788ce335aa8ec16d2a4d0c0e2388302911b4f24a34928911ca4f044465507844a3f1aa51d4a3092553f665081c7044a53e406191bd2631222e16f837f06ee222aa7ccea525123f1a439c873058e217c17241d583aa083297fc2251f693666235951c994309b465040c5859603141734ca19b324bfca7c8477038e304ca7e83471942541aaaac4310405541e46a9506a9f3071c97f8c1329f230c46cc8347090622448b388d518da223c8af921b19522cec2fd8c6eaaa7038c0ff52ff9b320d1c8a5424f842a4bfc1275551911e455c6c7554f82e64622aa6c83d10f20efaaa4c46108d230c29bbc2c90fe50efe1af83e7077d4a5e206884ca4b3001c00b81989b33366492c51dda2ce50ea6f0c47104aa11a4426929707ad366640d844f2886206c1a095491b3247746f0892d17d137866f0835f06820b249bb9318aa93206c227954788d610142494de1838e3782a88d1670f8a0dee8e087f306f60b929ced1af0df254429bbd3772739551616491c10fe60ddc6cd5543883e124aaa0c3e319a14e8e00c8013274554fe8b09302aa7b54e45fe553b8a4655fa084c01900260422a9cc0f522c954d63c287e6a08b05b482293e8a6a711bc3f59352aa6711a4669553186e20f5a1c3c35f070d465622e9194aa5f1a4434b87269b5b457c8ab8dac8f9f1c343e7552d87ce0e12a15c46b285537866f08bc0aa571c74a3b552782e62ddaa92d325234e23526dfc3f11b7e4fa2a91c21b043a0af2a90c767112154762048490a82310ac1ae9410aa2f1c6c38f8be8aa231a04394537d834a4df2a87c36f07b154368a58bb6aa0f18446365503881a0f5a748c1751d2154061a08feea9ff03dca7854fd989a0fc459d544388da510a6ebc4731bad51be36c869ca8a310c41ec5405a2ae524a6b7d43f1ade193a9a9c41f092136669a98bc908c62fa2658d1611951206e3c3946f068236646588b5f280a340c40d5405a8de1e1c6cc940506925142a77c6f3058550166cc8cb116be0d04a024cb1868232c46818b66996332c45be82550692101499c4cb1868211a4a5b8cb122be455c10691a1081a067c3b794c0a96f11c412a8349080a53bc42089372342523c3b7870d296d53be202834908d2320c10680f1033e53bc2b54d9986822d4c6cc8d54a8a3107ca2854f9881a400299cc46b0fd61e1499c54f588c2082643b915f077a0824a79c24301e20c62a77c44110994d3e9a78830a9d3184462254df86de2132a6ac405016550461eb824305f94df623194109117222c49587c4a6bf11a4656532d860e4ca2181d15f22ae36d42208dac85ff0c0c21482fe8ecf20bc8b39151070245f23b1c7670ec632fa675c6db19d54c96325817503e50e26328817507114c0e22b847c9b5b11a46d65299a8d242a2065c0cb234e50ea654c46119514916a52940d0fcd47c60649325194535b60e38bf116be35b4112932ca08b20c443883849ebf3d7c5f883ef18353d7e1f283e917f938d6494880727d1378e0048011015137860e391711825371e32892450a31370e9818ff69b83010c020839e9b7705bc6fc4d8f88ba502265fc723197d360600281949a2f0e8c02383a09a27003c00280e89a0f11a410647af88d21eba65ec0390dad320e234820e911b19642aa86310ba1166e228859a8fbb340423c42fba73600f41cf41c7822a071c3ee82fb08020ffc65e888c85f70bec0e384711a0e320c12a91b499571e1c5b34c8399061f7417d81c7068211c41b4811506b632ac68b82fb08a235c4a6a8fe69957340c58f8cab1745320e3ee82fb038e341c1a0847106d204546578c830c32312461c85870b323f8c07b84c106b63b1c808884d00d617c2683c7dd05f6071c238811526be0d6c12a8caf25323132658c82d111e328c9a68b66995701ec71a81151fba38741fa90451b822d9a3eec2fb038e11c422683fd09261fac22681c707fa0bec2388493229a0d241b487dd03d635c4a6a8cab0f3a0f5a655c1eb1a620c323eec44d038e0ff417d8471229a0d241b48cab1a0e4a649be83a30742097c183804729fa34c4225459b830a370ca4441c7822a166c0e38cbd0fba1064446c34106ea04541ad8cb11ebd1f7620d81c68b3710540e3c1c70682166c60d845b1b7611fc51288911b0230aa2cdc7dd144a071c1a0859b08c2223423f888f1122457c8b387c90c92486c599488d988a19243e491f1123d1f760e3859b0fb9206e40d8b668fbb11846e3883b22be20bc4478ca315ce2d9c1f587dc8b37071c08a8caf0c32306c61c83410b0e206c5b390490e0e166c810481b8192363a298c531111a50ea0e3c2fb038e11d4226881a838f378c0e394df0fe24d7c8008de1186236ec6898c1a9bc30d046f08a2529d231341f58b3aa9d311843d7888f123e) (ReplayFast.packedGroup 6 0x323e6478c9309c237126dbc4e118f132166e48db709ae3762640cc9b1902112421f831b190a09ec1788b80a70301440e893808ff71d0c3fd46e58f7a1c9a2f6c5ed0dc9364639b87311b211b963df87bd0dca0f4c3c9546f8a3652ea9c3c6a309ce4b2a455c8ab249937b63e087bf094e51ba678cded270e33c2adcc025024a021aadbc71b17ad56d6365805311ea23e4397922b10264b0426381a5270156ce69887c127254e062739380ab6319dcad7c48f0fe1377e2d8861a9b6736243998dde9b5f36cc26e84e31b5d36ce6e284d91b6556b62f593b0a2ff13fc8bf55ab80ce00f414d80acab53482c31d55a78d46136494155a5889e07f23fdc3810ff53ece1a8828d05023eca9a7c16f269e222241cc58901ea20e290ac45b242935560818d54a5bf068490d83e7271d010e0218297047a1a046b2406580ca00ec96f55a3822a16528e9d1d304fa09c471e55a1938e27241f189c2ab3f04ec2cc5305804a09e4982467d805219f2acec05304f2021aacdc46d28f1566609b92baa49b1b4c92655978756440241ac45d106a4d32acac34d01653bce2278ef2ab2704f42a85591ab2238ec72f82711c895646ac8828904fa4132ac8d06504e6424aac7c06704cd562e0a180b29b0300446c051bf889a498c2494953867e254a333c6510cce46fc8be5589a612239a963d151258e0832ac3d3e9258e18729bec35f26f9561619f847eab070cfcac0d41508fd55f619f847aaaf70f8c23d557988ea1f82abbc6d9099549961649265292550de46a875f286d54160369504a16711a410850b1a166139c27090b0a72b09941318681272955d611c823b000a1a0445151b5880646d2317c28d0c5d537623094dca9bf102ca6f4cbd827a32f2682c6431a09237e22888de84a700cc129557180523ef205bc061016d4ea614093a8a98f191ca63544b8662512a772c06b1dc949be01b926eaadf190c8e745f180e617c2ab0c5eb2ac155ae1d0936d073d559e21783d88317106c0c541a7801e069a0b0c17d02c1559622d861caac701c493d556180e61342aafc00f000a0392667c54b199d42ce85984db2171393e86b84db21bd39363e4916708ba5452725ce4f1c96136472655578d021342931c439085e0e82929c017001203a2912c76b0ba139060ad8194992f325c9124da3889a494a662c4511989325e64b828f0526368a71fce411c7d05862d68160a2c747b425a920d0d760e92889c6af0d660e82844d557157d390e72184b6a0c71ac425d504b88c6498c1e0504788ba4d82773c7a90749390e228818d008a07f2720cee71c8609ec1488e409c873b9c72182771cb936c62288db107460e8410d8d609d63067c7584ec7843608741604df7843637da74fc0df004105861b581609b87370c7db4df7843a0aea6fac6b70969333e35b8cce8f1711cc3c59530823737dc08d8e9f022e389208dc11b023e37d2746c069007a02b26fbcec71d1a04946fb4eb1a226083271cc45b22c538de3de83691d6138ce71c90471c6e09d41468e32a08f38e414a827f1c6538de71b8281208d38e671c904b04e20a24719504ba12209cc72e4e39a0c6412c13e8e389c7f557c8439089052a38faaafd55f1c9e09fc724555f850209f4853555b8d1a16baaabc3291541553622881eb19ff465c67f844a9faf01a40a642f385e60bbc7eb55439016120a9b0d3610f8d5406070874c83370044002819aa9bb06bc1084d599ab2193aa4ad43f10b7216ca4954858142537249cc459067e0b24a498931127247049bb889905ca0ddc23d5435a2be455c431820d0faa0bf40cf9434a52310bc3f14d6f81a635ba928c4650c3947c619d871d2929463e38e9484a2cb034c1754f5fa926468ca1d4e358e3a0d7c231832d26ee0b24498883b10ca1f5410683bb05f932ae8d187c89037194471a91828fbb08947b04309836e097c1ed4169861205a408a8caa8613206c3ee844f08de51b43ee846f1036113c18484949dd33de4a348f60861304543ee881b03d6113c2378f5f06123ba42108583038634cc07b8eae8ea74a249e081fc86131ef408792bb06121fdc3a987e09ebf102477446b58d5a1ad43dd4169868205a26a3c1a11d7134ce6a38d329dfb1184aa64ef38cb6080a774c7dd1036113c8c74ce5821233926f3c40d04aa4ca42b5476380d607020b4c1691fdd1b7635c824082d31f747af84750b0605a46f386dd0fc20c441898ee901ee3bcc2118619022a16642bf87629de7070c6a38eae8dbb379c0b487dd1ebe11d42c187811dd23bcc3d080f70c321b72307c60f0d251b7608a84cb0b3215fc88d912f08c2459436e84e118713bce0e18d471eb93ba607b8ee88ec73bf43b18ef29dd3459460d476387623ba20b4c7dd0f0a10347af94c123fa206c90e929108e60c448da950302ba0884218837102d207748a241698e4a1c8c0e09145002a00140b481990de21d8c3dd4f5f822a0d5c6f3c81b0fba113c23795429a8f06846a34dcb9ebe2e745cb83e3174535b620c8dca9983001c002810a90670dcc225481b9066045440d8cab86b6540240dc26d1035027620b8231013a0aea419c1c710360d146558b5b19460324416883322be217c1738cbb885232b2655c81b068a09b40e387dd08de045465584930166555c218835507ca35b48fe87851bcd32ae2108115195611dc1a3881b04da)) (q (ReplayFast.packedGroup 6 0x247652384c114d1234e46981df2ba6184452f8619148e181453486870d320dd43b6875f121b129c2528f592016406426c85d9205a1e8481f48d38c0a29a43088a5f0b3e1864523896311a628dc0b186870d3212940f4819f08b6574c0e3820d107a200c2ee876d0ebe38b4485c4db2015234e46988e780b626ea469c163089e4514311862720ea5694061892f14be186452384ad0b0214c2427c927287516d62da852e9093462c46a41f3a31a07ca41cc36907fa0e8a158c4a7203a0ac426c90308f2f297c0b789928ec3095416c466988e646d2333c72925f117362b28f0487ef02341d8884f07ed16ce3cb87e08a33129c252883883f71ea434a86870cba14640fd85a18e0240d228cc7b30b42197428c863d0a5648bc523452b8d2a1a1c25284ad0a55168632e85190c7a007c00a800d003628ec52a95d5239d07ee2d9865d0d2a1a1c0fd87010b4116ce32e86950d0e16cc2dd87011e3916ce32e86950d0e129429541fb8cba1a5434384a503f614ae380900883f707ec32e863d0b6614ac48f943a8a571a5434387010a55168630c85b10a3218f43138623094a40242dd8f1d259a41d4296cd7d0cd114ae2958ea08a33016c24d85190cce184c24d86950d1e26a432b88d3149a168429687270e36408a2d0c8d3149a1a5434784a70e4e1c6c80b452d8936234c526855d0ab6456a28cc1eb0c2626a224dc4a70935016e253852d00b6126e24d85a10a32348c26b8d268b43129c69284d9056234b228cc6712b12349a24dc4a51a42403c68f867080b7576cae585190b42129425390030a5a576c158900709c2388480284d509360054006893b0ec2574c0a181391fbe3b0c02d80b50fea02bc4c988490b9a3c5401695088b9b14b425285a1094e400caed82b1200e138471087612ba640140a18fdf0fea07c496685cd242d212642a89c505c23f3414d8fb88feb12940f380a11fe20a444f047618b42129425390030a5a0ac480384e11c4207c41ba952514be1fd43b08f148feb007c00681e303251d860b68611132514662d084a5094e400c29695db0562401c2708e21200a135400a800d0a323a6c4178837027e239c49592e7015619b48be8f1503ce574c1c08ff08b4314b415885a109b21a5434387032055168629684d5094e576c80882b1202640742738e23094e0054006879d0f6e1ea480d8ff32032168405680af25e2050c3088f171fc216ec14889d68b431d0c36386a303e2129c00f800d04da21247dd82ad05363f847e783b10ec202842d083750702064c78b4761894e005400692e7257e3c5c2588f4e8b4308543518651094e126c09f81391d3a3b1401880b500b20bbc5c1824f10a2147c48587f50ec21684a0e4849894e007c006803706fe4cfc424890d25e61d8448e8f168563129c15887b320390ac6aee84d50d1e1a1c26d87b31c621e843d687b92086410437a900104da0ac41548fc71fb6495401b92c122f24cfaaeec4a50f66403aaedc52d2b121eccaeac4a7094a575480184dd200d575626b84e32025562625384a5201e135c80e4e6f89ce39ba90bc01f002a003400d92171482295290bc4a5095619642e8816321cb469c8a84839a1ca436c26c90ee8ceb085c10c87f28cd7119441c46298666485a296d5890cd6576c296862903e219d4aea8f190c324b32aeaca5f02de18644c946758cd6576cac48a5f2a4a574c33a86290ca2007c00a800d0036163452a851b2baa50eaaedc52d1a4f199c6938d290ce240a2aeac91f1252201c8a885b5110d57461a6914cab131834314466bab1214b4328866a8ceb14b432886752b1219aa33ac6290ca219d2296c6290ca214b4ae686758c02184c30c860d14d2264c52f859f2b9119c633a867112ad5726444816f1062232c2df522fa3ba48ba528c44d092914b6314852d0ade574452895c92b9b1944ae64a518ade181caea8a50ab93297c52c86592b91574631486512ba2239c30986190cd2264caecd1a71111575e22e847cabab1954ae455d392c6071c505452d8a5a369a8d3d1a723055746417916722a216ec8be55cf8eae058c6bc46298c5228ec520d43b1252201c32748d38f7a19844ab46678cee34fcae946298ca2573c2b788d30c52574c52386690cce57444738659105e29042dd9150aba719dc33786731a82255a314c56f0c52574452386771a7d574632884a5095619a433388e70eae20bc8a881630b76174452048d391a6573e32895c90caa291cae6d5890cd1234eae68a470cee234aae6c56f2b97562433655c9895212942a780c31b4f369c8c148d3894a403a1e3c4e70d46234a1e1c3c70785571e37c86fb063d2d160b9816d16892bae5c98b3f02de2baaae2c04f023e13a404353638e5e48ac9b1930c810b01440424e4ba162392aae1c6430f9157062ae8ecea46b054c91a55bfab7e3f941458fdcab7f0a1c1418ff69dcb174c08a8ee4a32346448c14c9d89ea4d42640cc9d07623202adec1e7015d4e5e17885569d1b13ec0a18e8c8dcb1f0436a86e4a59723e4491939684bb0eac2e9825c91a723dc47a88f9238a48ac40988d29afb35f447348d38d9200ac96593812a6e48b42cf851b0c8e234aaddc055004e074c044535b822a184c29485969c3700f428892a89bb3011c9ad4dc9886e10fc2474dc5828602c239fc73f1c3624026dbcd350aca330a649cdb71a49) (q (ReplayFast.packedGroup 6 0x249504a45801a1e2c65f4a1fa01216ec81a4983a926456490c4671880206d224dc3691b690036006852d1999007e22e8992802b0fc423e400d943e126c00f80150a5a003430985fd130629140e081a319ea33dc3388f5c9edb19843ef42f38ab6409a097c0f105e501ee1a2807b025d3b162358ec49e9b0ff48fd4ed99fb240ec17c8ece85e70bcc7e44ec587fa47da761c349146d3a76234861c9d373b7c139828d213933ee7b68cfb05060a1c137909099f733ec138933c9ce3528c0594e6788ce4992731d1d32001393e23787e09b6f113c7704d9fa26244ac39990c09b3336dc6924d7d8c120662693c6490b3e05cca1b4cfba10e09d48534cd1826e029a666c617001929d6668956494d3439c86a84d921b92476226891c949b39b45268e7494bf32aca474a598fd219e252ac45b2b09293626c8e84948f539ca724a3b889e522c3da93dc946f113c2474a1f8a5a0032505d53f195127c6ab289e1a2c253ea4ebc1a31eb926ee20694c093530c944c9c643242520ce16c883292c706bc7ae49578c86485249dd1dd1121239e1b4939a8a5b190c296476188de1d823cbc4e11ccd1d863f5949e8e0303dc77b469987d63d2a0ecc88902de076234ac70d0acd1a3e0b992de8d0f11cc204878528a236622d0c6590ba114ae2329586895315cc28d93c483f7089419b905280ff1d7c78f405b8592040c67d401b8ebe3f0a006c05b13761a543478687003e0054006801b0ec201fca228a550e0250ec81c891f0fd629d40fd834d13e21ca438e9032894b15cca1c41fba2ae016c4dd844f14ea4fcca298a1e80ff28dc3b0805b13761a5434384a9094a01fc295865b0c22264c1f894fb1122459ca1d81fb14b114ae1ba805b13761a54343869914be1db43af85a10d2a1a1c25484a50cba07ee07087030aa901fe3b0805b1376282c03f943b14b203846628cc714bd01fe5058797132628dc02d89bb1256226474b8a1f00fe237c52f407f941624ac44c8a370f2e264c74b8a1f06d2100c48f915700b626ec03f81fb0a551fd63f8903883f7100c00a823f24f61ef40f58663243a07ec4ab407f88a201fc34a8687121a0e8c38087a91e811e5e02d89bb00fe1a5434381850e063c723b0c6870d2a1c0c4b180150036042c07b8eca8a57363c53a451983423c22255d1832346523a253c2c9065a4fc203fc8e700fe264c253865b14be05cc50595d30c4e188c83a865d0d2a1a1c25284ab146e10543848ff92012074c2568e290a32291a255c07f1326129c32d8a5f02e6282c22886270c4641d40f5807f1326058ca1d891f1256455c44c8e97143e100c1b484ab073d146605289d689571a1c34a800d0036363c53a86691c6e1d8411e44a780fe264c0b187f502c64d6451b84a70dd201fc4c984a509561744306893b0f621ea45238a0b07e21462253c07f132614ac0b984a714bd14ae29595d2894f14ac006807f002a129c30680aa8a57129c03f8015001a14ac05789a9137601fc30687969353129c29589a913af058c03f899314be05cc5058451121a296403c86950d0e005400681fd01863ab4098823d0e12275c3ab943d123e249c45a94c693af278400a83a5074e10542018439088228dc50f8d9f066e27c41228ccc9353003400a84a700fe14ac30680ae8a5701fc4c981630a56282c0b681731376297c32d9359146e0fc425584a50cb6174434a868705621c243d887ad21d914ae25380a5148e058c02d89bb08a2243452c8a250a56297a49dc4a50956196c91244a7894e239a41cc34f082202ca253c1631352258c03f89931072297c0b98a0b08a2243425386950d0e1c2471447f594be05cc3fa490d8cba0384102483982c612ac252865b0ba224ec253c07f1326058c25284ab03a620e452f865b0ba2183452387ad094e12943d88e4e907301fc4c98173141620e44f081d313ae28ec03f899302e6282c2d881d3094e129452384191c9e1ecc48690da947701fc4c981731416074c25384a513ae291c3d684191c9d275e37984191fed26a608a807f132626a452f81732ba526a603f899302c6129c25284ab0cb618342fc85d1148e29a43d6807d098239c249dc7ad1c4d24761fe8ed8921b297c2dd8ffc907320e4136807f1326058c343800d12761eb43dc890d123a0204523860d14be05cc505823d07492436136807f1326058c486491d8f721eb42528e63123a395a49dc93b1c4d24762dd8a5f0c1a17e448e493b80fe264c0e981cd0102291c306860114be05cc5058ff7003e00543db8403038a3ea241cc07f1326129c252883921f239c40e9808121be291c3d8860d223e16ec52f483984da01fc4c98163094e1eb43dc88391cb224367e883f307da28dc5058705143d20e63dc87ad00fe264c25384a503a6020487190d3148e16ec3068a5e8feb32545054705889a20e2158c65d295508fe1b484730e0901fe03f86050c3218445348a4714be08fc0ef893b2baa1fd42dd82b112191fd62529007200a1fd40a18fde9277129c25287ad0f4224342dd8f4d20061764806423f8c32291c3028a69094e129411f84c1200508fe30c8a470c22297c2dd823f05631ea4158490b9fe6387c2708ff691a7136c713423f894e1294716890b203101fe4b188d312760dd40f3868f0d0e00540068619081e1edc3dc8423148e278411f88a300fe3b7a49dc41b1415) (ReplayFast.packedGroup 6 0xd6a69cc471064534d606489689a5b15cca014d2984aa47ea692cd251c223e040e98f0a9a4b349470181d11e5134960e781cd1cb534860e38ac89a3b1e246f34d19aa96083268ac369286534461b48401074533fe324881e99ef1e04392957894b3198452c4cf188da0d248a74ce99ad2235224bc76f092d338e0818f0299c3107c7614cdf86f61f2a649d1891926187266dc6610fda11bc3f141f383e6575a661c163105e454265fc45d193719446df4c97a71e0832649c8cb1079323e330872c99130ecc1d7908c990f3dec1d88f70990b0adc009800b209d2bfe1be8afe990309e495942db80da0b6a020c02b09ca014c91f400d8172010400642618d16100c1b4868d0d0209823ffc7850ffd1b3e02786ce98fb01bc8f143b9938a490c1dc4c79a04e3b3c08f8e2e98eb19542c7867897e706cc0db8e9e801b00348b74bbb801a36c25ccc00d19fd2e46006954c96ff00346b04aed801a489a555c00d197d0b5600682d484c30034130418f801a063a34ec00d0d390086006802093ef1b2c02986a5051200a44fb930d155602241f3905f273d2aae352929e93ef1b2c35282892479021601584db0109229602993a90cf918de33187830fbd18be03493228bdb100c8fd443f852e4e421fbc2ad1d19096691694bb261d04ae3048196811b35043ce808d0256408c69682591a8a1ba46a095b3086e10fc22283d707ee0af42f68d150c5e018c978839f19be344468e951f1a7918be64793a50c5e13a46d9462fab661ba415e8445087e0f5c6408c888bdb350433b902304b234b4095808d07ee10fc21b87bd2b5d0fde1fb86772b3d0fde68a87a91a3a34e431b8d2900de13a463c813722fe4b9c67b84b119bd02368118d2d04b235143748d412b66112421f84450f3a1ea41eb808d057a0c6468a8d1d2b66111421b83a107ee2e345c08ce305de330a1fbd5b30762365c6af8df319b60dfc1778b7e811b1ea43ce8d452b66023423b8d151a2234746618d3d1a9201641fb408d864a1ea46ad95b3088a10dc1d0843f0f3a0f5c6a287bd1a2a344468e8cc31a7a34e410a86cb1a9201641d88743011a2fac4fb8bf310a24d348f488ef11224cfc16691c1005e0b9a095c2591a5a408c6a0812b2b6634546888d1d19861a9402c88f10bd904ae8118d2d04b2351437495b302560b046a08d151a3a2e642f6c79d1a7904ae8118d2d04b235143748d412b6610dc222806302560af497885ec8257018c03c80f1204604dc97395b3088a10dc1cf83250c4e344468e914519be0df45ac812b155517b61cf8b910f52338212cc5ed1a5a1ba412c8d351a31096612c8c968bdb096481192b1087e11142f6806705423d9c6bf8d9903be483a2f6d0230c5e2bb412c8d411a5a4ac43d495b3088a10dc1cf8ce117761ef46038c750bda01c4452826d23321c8464d4c75ab66111421b839f03d233dc5818c79039a337a452d5b3114a36746a98dcf1ba633a46ae8c86914b356cad9928311ee47a44528c7d1912488463a48a58e42325c6788da88c5f350481195b3086e11147e8862f0f520e82317cd41204634b412c862f0f524ac437495b3251e34946888d211a922292317d2b1087e111402485cb09761a0431791f9002205648eb879d07b118bead981cb1a4a34443178c7895db09648118d2d25621ba45768c93087e111403382a11afe077c44f8dc519092bb657682591a8234b495886e90f821ef46c886770c12361464292ad24721adc6ed4d91886e408c21f848f21b5325e3e087bd25592bb66a090231a5a4ac43de8c8f0cee37243f846379a4a1374694425984b20c44958830f1b3109666a090231a5a4ac43748437087e1ef412c848f0c6e325c3f895b3088a10dc8118d410f520e8469686770c2e17f43048c8f15da2e9c5d28d2717212fb62cf87bf8c9250da31bc43f204610dc24782591a82019c3de87f10cee185c057803f007240b469842599a82408c696825704b2364c224843f063e427437495b3058a095422284370f520e84313848f0c6e078c97381310406065c30490da8c6f003421f9023086e123c07887bf0f82087434e95b3088a35043d483a11a5a4ac431b862719c2436c30b860917da1adc01f80ab208212da5f6c6e90f7a32146038bed08c636448a950db9a821ef43f8509d886e10fc3de95b09b2700343df87c1043a09646c9869ca12300fc25b4ed386921fc26c9c7bd235135fe76983d904c535a6a02891e8b9f05640ed803b0b9d35768f792209a9b468c8d04d45ab6635146ae8d4c9a8b56cc145827f1a89357614582751ad1352668e837f1a7134b669687b31a8133ce1f5953299c756cc6bf8d4906fe364a670d5b319c635346ae838119c1338e679837f0706338a83ac6ad0e05414e36d82a922012bfe0e78aff035e2c127edc0491fb536be15092ce8cfb014c33e4d8d815600ec1024d89827a4af26add5b30d4a1a846ae4c9bab66356c1468c9a990b36bc6424d859b1a362426e8d849a6b34d43998d2ca08304c42a94ddb864a36446ed502d8c6e189c95c50238f6e350280cc71f0e362f9a805c71f2b6d3f8609f921e9fb7172c0cc4fd180ce0a849784b99887e11143b783d717313f3e1f889f09f9b11bc9d54fbb844a0baa74fc00d01b23a7a06bc00d01ba035a7dccf4b1c3e07347894aeb968a2baa787cb451e1e3c7c1bf8f12999b)))) (q (q (ReplayFast.packedGroup 6 0x24f638187de923740e43da8ff8921735243efc33f1fcd1ca610e822108e6540a322d35508f914660d0934e86ff0cfc1a0895083b736444fa8a0f07e225da08dc32d067e27a2000c22104360004217837f082a0e840ed891b0235076e1bf84150166076c000842f06fe088410d8415074211b410e87a719f60cb44e041db800211ac1bf842f0442086c20a83a1073e076c28c821d0c8a1e5405941db82c61d5c20a8013003a06fc0ed818527fa1e9c6bc8d928c8b19143948c871ee91ca61dd8c89210d19168568c891ef5076e009801d03b606fa28cc00108d611b44f3846f14421a5c34886890e521c0ca6d44118e42040ca3b437f800211b4235846f08aa14641bf8a0d144227cc164835f0fe620ec9fe921b13290dfe28c800106fe4ff4235846d13ce004c00e81bf2a4e25c21bfd4930a321044000846b126e2104322837f13e9191649b884119ae24c48b3882f000211ac3ef894d28764ff45098977288a19144d047df9262000422a835f26ed146634b86890e061a44000925d082211b42378519141a536c4f24519800211b4235846f08aa146451089f306be570c384c2c92465146634b86890e061a44000925d08da11ac28c94db13cd1466a2a95c28823006c000846d08d611bc5388a1b13da38d4503437fa7fa486c4b9400180021a5c34487031a61046e208952280ff105424740018002465c03f80e58d2e1a24072811b0d2e1a2410e826f0e063f52072c21b0d2e1a243818fc080ff113c226870901ca270c4cc800b002600741bf8193015e25b4306807e86ff1a5c344821b08421c0c7fc8fc11aa63582072c44f089a107c34b821d0016087c10d80192a4602cc28c87a720ea03940988fe71ff23f047ea903506323b2c1bf82ef13c91c2610e821b0e12107c15d4709889e26642a6d1a70ca21a5c344821b1abe07d228cc69720ea086c6a98ea082371c0c7f3410b884202a200dc0e70c2e002c00e801b0cae35f49ac401b81ce042c30987ef27a2185c344869b043618243b6811b12e6262400d896c8237007400581930d121a6c3b6807f02361a24005801309aa020405784bb0a9901fe344869b0eda27544e18b4500fd042e07386170d12002c009801d0d36042c22781930c12184c3b680ab023612ec2a6851900fa242a28cc00b0032039400e819312e624f44b48d351d222622085c61700160074304810b0332502a085c01d0c2e002c0c980e70fde1a24009869b043618242fe86130eda046c25d80ab0a9a042c03e928d12e5042e07387ef0c2e252c4ae893c81cf185c073860912f627e4344800b003a1a6c3b68199021628a2073c6170d2e1a24005801d0d36086c28c87df0c121db40cc80e705621c2478e8fc1070640d2073c6170c121f7c073893d1b92256a3efc51901ce185c4a586090d2e1a24005801d0d361db40cc8a01056212f43848a1f1e39146630b86890016007434d81930c121db43ef8519133e28040b78a028a3314640b9816d13591466009801d1e3e1d7c53087e90ffe06fc28c8a149217252c4a0895b02da01fa2ddc71b1419162e009801d0381153610d8e211bf24a2c71685bb1401046e005801d03321a2434d876d12fe27f451e810b82e601fa073c0e7022a185c348821d0016004c00e821b0f6e17f4309879d0f66070405584d107b60d4476389cb2b42242a073c609022a039c0858657003218b430b86970d12002c00e88f30e0603a4337854d0c2612ea085c6570bfa07ac30b800b003a1a6c3048679033223cc2d79145086e482431d40e781ce045400e86170016064c348868900261a6c30485fd0c261db43ef84d1015612ec0858db11b3a3c7c3af89fc821728a45308a0081cf185c08a800b00260064330858b0cf2184c32a80ab01ce042c08d47df8c2e36cc4c4458b8c2e371c3ff86610c121a2434d876d1bb6045400580131bee162c05587df0f4a1e8476347df8d2e1a443ef4df7822a37ce30985949bb700740058193043625b44e184251e1d371e348868904da371c30986f49b8f045430b800b002609b4054821d04360d423efc7e31b8e1f7a1a8cfb306a23f4c1398fbe9b333f1c800837d1b31375610e82212655374e21180a11bed25764ae89410ca2561c234846112ca1ffc4a64a61935a32fc5304dcf88ea4e8a1c4c35f0711202e22e880a9b93116c4054dc788ea1caa405c8d5101600526ccc37f1af1280e10e8db31b321fa46e3864b2a4a27e4506845b03e64b1c1f08d91033e068c4fa92e11405371e4d18dbf88b636ee32495829b3336cc344869b0b621db400e800b032636644cf875f1e8536666dd89f9111220b4417915f112255945018d99243627d26ccc45b0ffe366450683e12bad36ee3af86890d3616c43b68f429b6725cca9289689b6305bc0b9899e9b531a5c00c866f2859367610d8d9d02e636a478b84db1e2936a67008dff1bf6136470287b90f5a37f41bf8e069b3b252c4cf807d1b75366610e8dd525c1365e28d93669b27087410d8e33058226626c8cd9107ce0f8c4bd4d9192e60fac4fc4d8b80160074110821b07420e7c3b58194938f283c1a489c69b0b116c6c58a549aff3b2480f855d202535861bf8dc69abf1c0c6a94117822e38c26aec0f7022a3524009801902163b2a6adce390905354e7e082e11fcd352634b86890e05351621783d48037089400d4d4184da) (ReplayFast.packedGroup 6 0x38bc1708ea305de03c4030901b00d20c9412184fb141a3f8409f831d153e40dc2a38aa1095a2a8c2fd93508083018480d8095201a02dc817804109ca409c97e8ecf00ee0972020c0b7205e025480686ab00c2406c13782e11d4601dc76792fd204e04a46868041207614a4976903680ef047403b40b7812a4034030901b016e1ccc81b82ed128a40ea04ac05300c2406c1378095205e046495989c520763b3c9d2824d89de05e639b902682331cbc69482e109aa22a4751409580c2406c27986b10db2014c13780951d9e4bf49d29027207604a4959885513a655844098f2118e63d6a04ac061203613cc36c80292ac23d6c12687b91ffd01de177826f0d5640dc04a80b7205e4bb403b903b204e139450940b780a609bc27385570e5e34a203bc07900c2406c192822304861b6403b40958a52151c020902680c3088c04a80b709aa0184717802909be136c813900d0a0a1ac42848ea31e42048c3dc8e2f064a090c7ff82bb03a64bdc646903a80c302dc26a80950da601841378119201a00dc26b90270baa4a747ff817910a247a499f85ce82f309445c191cd05da3b3c7ad8063262e4afa08cc0950da609bc08c92af0a1240fc7908253108a1cbc5c18ecf0262097208cc0950d6202dc26a803f097616c413792bf253a4abc2848f5b1ffe40fc790803302a6073c0bc40b7816e38bc286902702324034257c96f206d046604a80b71c5e143481385130baa12fc13781190ae902de2579027016e0972257c0950da60184137855b025240ec33e86d5101a1cbc128903705da4b2205bc09504de141480680b7113a2a5c0d5d0370a521c1a05bc6d300c21cbc1288b8305da06ac7674095a05e025439b82e1016e409a04ad02f09ba409c170902f064a088c1218ea3016e135427084d91c5e40342ea80390a8a344c04a40b79d461b4c030826f11b638bc0148d290e5e12bc2ab8ecf05da04d405c810d00d63d6c9b180b7011134a6014880d0682021a46dc6a504de4dcc3978ee3138a3b3a286c50d11571cdc817450d84de157476782e11d4600e47718131113a49bc806850d1153152481b45d5827e09761708ea28233097479081190b9f1eb481f425d8da601842e7885111524c3412e924c8aeb406c94e8f5b04de090c7ff83db11b60ebc42888ab156a47142ea8397152e0b842ba946e9a1b04a4509c67d2486284a670c2951c5d335666a8ffe99af13fc28882f3203533561458fc519a71b3481b4ccf85163f12661cf210b9e23da644c00d1e41321e00291e2990302f429e920a8a8312e425d85410a72170c31d4b458b96333a576c03d259d29c636a9572933b0cfc4ce44a989521f22471c64311c5279e23389e683cb01740f249e5880627924eac32913a929ae2368ce08d0f1fac3434a61852a4e0251ec4e31cdd28a61968d54943f014c9824a1987ce4df250ac32d1b351ca63c287289427014c640443b88d63d3211fc403047d0b5621d82d48fff1fa43ff4a0d89f64c72501d5b31aad2806ad98d62816f09bc05b49fd88ce50d217ac2f905e927e602993a893eb109ca0849e9865a55124f3c32d231d079613f81e493cb11c457649d588b233524e1c45f23e11d565128e42877f11841df444988124ce216ac44905a90dc61b88754937b11bc3f58582936f087c11087bd08de112a4d8c21b08a20f2424149ad8d2e1a44237925a85e31a5c3448703207104be0978fc91d9a0bc475e49a188b65504654499f9a7e465a4ccd1931fb11f9633087e4931b16bc9e34989843a087c69c492d925a28e24abc57b12ad1d76081871f0ae63bea3acc71d24ad19fe3ae87590cfd039e2fe80e68c8b460c19f95428793194423f864526c10716164871f0792460a073c1c508ee039c3f486610c2e2624948898c9313002c00e821b0c2e18240ca8988931b362c005801d0442086c30487b12ab90e9e1d387b1073d26263d28799074925a61ff8d2883e7457cab241c583e611dc07381c507c2185c6c5842f0906086c4b48977843a087c192811b2a5e0c6a4b4c651208e4d34322c7571122330c1d241f388ee039c0e283e10c2e362c217821d00260074110899507d607cc51043d58442086c1d095cf073d071630b847701ce1a4410e8013003a1a6c11081c50f26100c6c5842f03e707041ea41c588ee039c0e2841912d207cc22d8977132a19144f1497788fa223c8ab8b3d13e225da322c33714e907ce23b80e712d2286453595331319071600e801308ee039c4b481c50906086c4c48a1914d6194422b8645280207ca4c4c989144234344ca498988ba46424b4c21d0806162c1ed453787d6334a241c98908ee14dc07389c31332120c44891670f92192430489ac8a6f270c4db8643131225a44d0899f07e214dc24149a1936e190c4c48999133b5054241499992d2087411083e107ea0fac6c58999134210bca8186690ede20d44de4989931226844ce821b0316267c1f184571a3206bc2fc89b09397039c3f8499d935a19244c489a108ae560a4c4c477043626744db80e7031626244d6499d881e116c3218eb1043a08841ea927d07b611cc4ce876f137a0ca441a498988b619244c489b72426270e192890a93130874207847701ce19a44de87c9123e455c8d0876f1baa524c4ce47ab8f4e1eaca91497f9aa63a924b9c6972a4641d47fc496d8f9224ac4aec89914a9)) (q (ReplayFast.packedGroup 6 0x38ba006c023001a1424817400d8082409c0068fd900960492020c503006500360198503001a008c0208fc5072a2392020d02702460254406872f0aae0bb40068079008201847f69043206e12342a5814706ad048e04a881311f20a0401984d5004613f481f86a1273d025601984d500f202547e2867d0a06409c0308c78812b003401984d500461afc6ec82ab1fda287c7518023001a0e5431c9036801b0a0401984d500463ffc04a89f71fda3f1410d813502463a8c4728c71207e1a840f28f5b001a05e42a28141270a289407541799d9e409c2ae84f1203504d6365803309aa084c011412380a61354adc8178812b00cc26a8fff052a1ba403c8023064a025475181231fb20b0c36589f7143e3f14409938d0269048e17081231f89025601984d5049a025410a424d864a1ba403c8fff1fb20b0c4fb8fc50a1e40da10ac12320361ccc81d832500661ba403c82c51d763b3c2ae81798a06409a091c04b1fda0a4c04a901b00aa1b2401984d5004605e475180250246021c109c81311f24da4638903e82f3008c5a29036826b23e49b4903e809704d4025903a826b025480d80330a060bca04ac03309de409c04a810c824b1cdc7f64095806613bc81387371fda012eac690368067008c2e58049283e40da013c7b72085008e031902f00963ffc011826d052a0a2c7178fc5007e41b2011c0332036008c0928f5b012a012c7ff80271fda018c8178f21026a40fc47d84b11c5e3f6401f8f670dae40ec0a182f2826b008c019901b00963ffc031902f1e424abc2e48e2f26f61384add88471f89008e019901b0046012c7ff8063205e3c8426a850b1c5e0a54add881311f24da4094d03f0f52410a092c04b1ffe018c8178095024a333c094409580c640bc35286a11f8a025481f41298066406c0258fff00c640bc79081251f8a48844258813025240fc9578e2f09c256ea094c04b1ffe018c8178f21024a3f1491091e911ee00cc80d8023004e3fb447d93691c5e137401f92bf0286409a092c0332036012c7ff80271fda018c8178f2111f638bc156889e8067012c7ff80271fda018c8178f2109e200cc7e2843f26f63f642e4903f096201d6ad68f5a806713c40258fff004e3fb4031902f1e4200cc14580751c5e00fc957903f024a3d6c25881cf1fb2205437382a12b2d049695f956102861b7c813810d8e6240ea03ac02300963ffc031902f00ea3f6409489f680eb13c4958402380963ffc0138fed00c640bc79086c90d961b1480d8fd9207613c421f89cf11fe3d9c1888fc51eb6174c71791cb244201440e681530756008a025c0271fda018c817804b009b1b2403a901a8097009c7f6804b1fb20a7c02693911f8901360138fed00963f6414f810d1c5e018c817828d0099043601f850b03ce4b3a026c04d0f6240fa026c0271fda012c7ec829f00c640bc7908253108a2094026810d1c5e00fc092410d89aa0a7c270901b26264b8c47f950b1eb50136790825323d223dc0318f65205d012e031902f1e4208540258fc504ea04d40268e2f00a605e40038005008a3a8c3d8903f04a62114425872f1026094433e930b05da04540868ece82f308540258fc500c640bc13a8135009a38bc029802702f23a8c109903f0d76172425d84f10a06406c813855b0aba27e4adc421380c640bc13a86a504263c820bcc04b1f8a018c8178275026a1a947908179207e084e487825282f3018c81786bb0b9212f425d854509e2409c80d80612b8101367908033004e3fb401f850b255e0acc99081e7113e02bc6c489cd207e3b3c7ad804d1d46094c05a9234826b012c7e280271fda018c81781291c5e00fc15981248253018c81782750486009c7f6805309c213a480d90270252001c0029519026a2114397825105da4b5476c41359e42094c81f8213206d04a614290368097009c7f6804b0d7e0aac11e412589aa079c0578dc500d2409c26e901a80eb1b2c3628fd9207601d414f919882435704813411d8516418205bd2b11fb101de136829100ed009e031902f02f2009c7e29037009654a204ac5c926f5009e0138ecf00c601047ec902f0e6e409c17087331d4640ec05c813505b5009e0138fc500c640bc1708ea3206e1adc2a5808b0129009e79086bf016e00b40138ea31c5e047480d855d204e141c47540b7816e38bc08e901b0aba12bc813411d80c640bc31786df012902de35f804b00c640bc7908d3b1a7a0474149812103a607347ff8f5b016e3f644e2885510265714ace902709aa13842a0901b0bca4ec205bc3cb0532470c03888a320361b8405b412182420494126901a824b012c2ae90372a52409a090c29307723f648f692b12036157481b8543204d02de2b2903a80ef56f47ff40638f66410a030c0411fda018475180b90266179c81b406181e201040308e2f09d2049439888a480c301047f68063026e142c01f80411fda02b41598fff255e4afc973903f1eb612c4790404180c2406c0208e2f00ee403427c902f02f201047178061203601dc80684f9016d0466506809480ef01dc08c902680ef01dc76780411c5e018480d873520764e9428088aa823301dc76780411c5e018480d92fd016f283481780958e6640ea03bc06120360104717806900ee04848138a0d2076479c399902e80ef01047178061203601a403b90270e6e4b9481740778082) (q (ReplayFast.packedGroup 6 0x4c6bd8a0104e6042c64f4041806e0f84192845b08f6224444b91671182010424180e70ca2451c4af4041ab861f244af864912b6289400d4037864a012c4a8804d1286015c01b822104360e7c1d083d50eae25040f5819112b61924020904708aa497c4b24057843e10dc00c842f0026002c192804b009a250c02b8b9112a200de22d803680af1a2434b870312a2086c24180e708a60f2481c87f108ae1ca44a6404d9a82012e025848b090e01344a5805312861a5c3448703044a34bc501919680a71a5c34886890692251c3818d2f136e465c3338964809b121c24586970d221a2410e800b043e004c00c87031a5e26dc5cc8965140636946b9827112860d24333894680971a5c3488689043a1a6c025844d092626b4235846f08da25344b28ce5128e1c748518f0705ea43d2025c6970d12086c4a5804b12860d244a387030592006c4af95c321e2420448f837708ca220a025c94b043a086c025909720d609d413990ef190a3992025c26d043a002c009821b23a60f94054894d275e113c6cc8940808311fc44891670442086c32488d526c2252c3ab841913620e8201ecd4f08fd00de00d899312bd00d676881171d4900ce22e9409068645d2015c2c3007a0af2013d36923de4cfa011c3d1079e112a001c15300ae000a006c00d201a018c817802309aa136427184e72036409c717802700663fb495883f71331009e031902f001a403401184e71c5e138c81384d92036283481d80271f8a0fdc0154027804e3ffc01184d5001a4034031902f09c6409c26c901b009a139c717806900663fb495881431fb24b9c7909221108a1cbc8e680748067018c817800d201a008c2738e2f09c6409c26c8119203500ae3998fec804700348068063205e017c717802b00460104407402380c6003402f802300ee145c813900d1c5e00ac01a902f2b8a3b3c037803300a63f6437380608067018c011800d00be01dc28b8e2f00663ffc806902f14c23d6c2f5802b006a409cae28ecf011256e40e581d31d46162c644403380c6008c006805f00ee145c81380331fda4034717802b006a40bc02592cb00c600340198fed006e403401a926b205d01de006900d006a018c81786a300ee406c36491b900be38bc03b901b00aa00d4006900d005602540438063205e008c9ad87a2812b018c817807720361b24006900d006a544a03bc4f7004500ce0198fd900c640bc399903b0dc240dc37c8077062e1caa03bc063205e008c39b902709ee406c36490430cee0c94006900d00be38bc01580351d9e1b3c407880d238a48ac2b093870f4654dc29486470b3e165c9b380c30289018602884d30bd63d6a019c063205e1cdc8138023006613dc80d403380be38bc0298063205e1b2c006900d005600d401988f511f256d41e3872f2456204c7ad8fff138a54dc04381e11dca3b3a019c063205e00d4019405f80be3fb4031902f0e6e409c288802280bf008c030805f2076008c27f901b0aba5664767405f80c640bc011873100c100d681b805f006a38ba02fc0771fb209b4031902f1a7634f41498295051a3fb47ff805f1f8900d681b8023006a335c81d407780c640bc140827504f638bc7e286cd1fd900d6031902f00ee3fb401a8fd9050209d471786cd1f8900d603b8fed04da018c8178d3b1a7a00d402f8f671f8a0a34717407784da018c8178293050e38bc65b8fc480c31444813403580c640bc7ff8cd519c1008e01a8e2f004634f469d826d00c640bc1498fed052a3ffc1408fd9051a3f1481b805f8d72521c11d8007000a0e4c1c78269061a1a2c16c83c304c5008e02f80232036003480680351c5e00ac031902f11f2204c03b8061204d01de03b8ea300c640bc006900d006a38bc01588f7238a1e8c29480951fda05042ca409591f2204c47a872f0046406c006900d006a38bc0158063205e1b3c76793a5253640ec37393971fb101de031902f001a403401a8e2f005623dc8e287a30a5223e4409802320364cdc98590271d9e4a6c3738fd900a6568c0434023801a403401a8e2f0056018c81780552b4e23dc47c91c510261e8c0438529022a248c0114061ab8a3b3c9d2810c80bf00348068063205e1a8c94186ed20360136031902f0d9602da025c05300a23f649898f5a806f018c026902e806b012c7ec8067006e4bc4790807700c2406c031902f001a4034ad388f7238a00d40944037812a3fb403b8063205e018480d86c900963f64006900d05360a947e28fff006e569c8308cc2806f0a6c7e28f5b00be018c81786c9001a403401b86a32b4e23dc47a91c524562a5c1cb82e1098e14a428d859f1d464a9cae08258812b018c817804b1fb2018480d80951f8a0a84364806725e23c84090811d1ffd04860258fd905420184090901a80ef018480d8063205e09b403b8fc5050e0a2c7f68fff0243079c9908dc5024101de030901b00963f640338063205e00f404a80771fd90256ad5803d11d20252030c0b70097018c817804b1f8a018413d8cd31fd902560a1812080c3012c7e2800d201a018c81790370d9a3fb40308ecf0d46271439788f5273d018681b804b1f8a1b347f68061204e04e42cc86772085018603188aa8097018c8178275009623dc019404b801a403401b8063205e01068e281ab0f4500ce006900d0d464e7a011c595204d0036019800d0a16) (ReplayFast.packedGroup 6 0xbcc33087e918ea17f41a8c19d14a50bbe022917a85b7185c309826112aa24fc2bb825d12ce1ffc4a784570c2625542bb849f09420bbc12e921b12ce20fc33087e905b5097624f84a104b909862bf8260861b132c8f18681000a12e2177c2ef1291098622d80f704c10bd60df938a85e715cc10d419d83f20674ab24253893e12842b9825328110bc664384b685df040c13042db900a1a54a5742a586660a662b99482850b1274251864b2b9109ee2b993e684d306fc46885dc84c3127c2508569041d087e234821f0c3909761298d8e84b3509c129c71b117d09360d182218e36495a10fc83d100607e210ec64d2b01086e24e84a30942193444388b10a5d08564988dd084274f7c31041f98946127c0d185dc83cf113492441e584aa10342388de7265a0c8a0f0c1e1221a136c89141e189ce138487f41db8f9219343248c60837f1284251881e835711c4a5c418f9fe23fdc26c8ff282f301bc48341358a8637d2098c47106921014a5c412988d60d2442694c104aa11043b787cf0635049672a827d211d048e6908c0482430d0c857411d85a6030208dc64907ca506208cc7eb1c9d045e3f48f6c821b043408b8ae302ea2c8a08bc16d02e62daa086cb59160605bc600410b870635aa084cde9045d039e14d8aec800300045f940e58002098206bc00101ad02a60008e9e80ef0004522405f800237b202ec00116fd008600089e4803b0004555401b8002063a00cc0010d39004e00080208017017496140018002006c07240018d2e1a24381801b1fce01dc02f801d0036087c10d80e70d2e1a2410e8001057e1c0c08d84750632354c0988ea0800302a403b8001003a042415c82f10036017c005801300321e9c4b987291776076a084c0770036086c10e82bb07c21a5c34487031235039e02f837f0036039c0848ebf01ee040c4a340e78036373a054c07700be006c6e9890b1aba254200ec0770002017c00d8221043600744e5845108321eac1d0401d8d121a5c00d870300ee017c009801d1216433408d837f12ee374c238897b037e283c0d08fac812b0384043c58d029d000600d8001010e268c00d854c810f006c485407780361a5c344805f127a272202fc01b0001015e8d6804d809a426c1398e80809b0a3413a8e44806f1144a80401b8d2e1a24026805700361c0c03b401b809a1a5c348803700360d34395834f0d12270438f87032275015e02686970d2200dc00d834d0e561a240a181370e0644cc89d855f1e09013634b8691006e006c1a6872b069e1a24246848b090e1c0c02b804d013e465a026c6890d2e1c0c10e804c80af270438f8d2f1bd6465a00dc01b00ae1a5c3448703007a14b4519403d8fd240e200dc057012a00f422d89a90036263a01ec09500ae017c192845b010e02a401e89ec816f486c8b084808153116c01b821d04420d2c23a89dd07ea27c468c8a65033e06841ef8a1a812b015c04a8037064a1a5c344821d043e086c043845b08fe223c44a915f120a486410789ed01e20d2c23a832313ba1c0c3868fd528923f02043c32512ad017e07387e90cae07ac33087bd006e002c00e8679028236a495b85c511e5006e3de80370d2e1a44005821f0026007400c80e703d6195c00d8a2508a22e64479950108ea050409989850e561d744b8405780be015c03ac3252295017e02b8037064a1c6ca138931126a459c482805f146615ec39e405f8036460c4d184512a0250ec5134057806e017c02b8075010e278a04ac01b295a039a043c037043a086c1a88143014633bc2bb8a4880eb02840434057947254bc4ca832508b6015c01e89f280c3457c9cc405788b600dc192834b13c60fd468c8d5b0342015a02fca392a5e00dc19286910d12087402f89f30696278c37a845b00ea1ecc030899507ea1e8468c8d5b033e0684078919b1441018601b8325043a086c0518e6300c20f8420d840f08f616ec510888f044a457c8a190510776421203ac6890d2200dc02f89f306961bd44f1952f14720874009801d012a1e6c3da8dd514420fa403a909521e6028c1dd81bf1f090256a97903c80bf0bb402f835280eb087410d80750f6a419c73082732129017e51c84590dd21bcc52485772282017c4844089a9ca291c89784e71cfd021e2118ec680c3086c10e87a100c101de10e821b214242041398e8880eb087410d90a3210609cc7454063a7de50ea030ce9b1dbe4144140907c80af2884078898880a7490431d404188ea1f9201bc2f100a601041ad826d06ae1a2434b8703006e0c9410e821f00ae3b4c23a872900c228cc4e386430b12570c8b5891f0e1a457c2dc8323145a03c4a6e40618e5200dc03084570096286a030c7bd03d611d48cb821f0032004c0058b91064a086c7e0847f2b0222443219167140e1f141bd838305be3c740fc8ea080af015c029804106b600dc00580130032006c20c845117764ecc3ab80c30f8a4ef4495842900bf2264ac2405780a601041ad8037064a002c00980190fd2006c20c845117764ecc3ab80c3277a10a44964053808200dc02987871345014e3c384828083010424582f0809b280c6b982711b49010602086970d121c0c6978d31232d012e2c4956e80831a6c34486970d2211b4672846f090e00dc3818041022227ca020c0f51e0900de01b804112a21214244848d00a6250c4cf821d0016)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7c17b852d15b10bde32b93b70fda4bbc17b903886072a441818ac106a319444b64303952219441818ab12a4a2b548c18929100e4fa454195cd0c162b62181ca91003e0c0c8c18929100e573456c8499294e1c3454191a5111215dc56a83218c0e2b1a181c44d003e0c9419d93531535007e56d801f13062a920c8c46922be455c1db8882803f2b6c00f8191064a0cfc19d8ac11536113c23694b71572386448f94432b861fbc56c42f386d20ffc6f0419183220cfc5604191952211b4192825d1c322ae42048302803f2b6c00f914b158102de3a98fb4803f0d4400f80b715b24f643f78ab11fde0d2454d93c12a0d02de4718ada803f2b6c1a8801f15b252b4541819115824d34679888f157211c41b480b71b690646a568a8327b2064456a86490f92247c8b3915f05e6486c55c401f86a22b6c190801f15810c86ae18321123e459c567915f05e6197455c918124362a0a1a8cadb29422a4205bc403082a106c55c8ac1016e2a0a180c42f1b690bce41d89312342341c3b7819f1d890a163f793ec84d30ccc908425384a60062130c76b0e0901e603c8651072e097648f918284b30d2ca7642538b560db210dc3332b01084e38f8465060107e63f5816881c7036c0718012833b0b24a4e407984b201e432181f880f3086c12c819d00f2299c13083e1093a127c12989910bf629741098a09038e05844b0825d29121c1c06b9009202a13248b1425380f209841298a0907e20f9c1f98a35143a277c4c194b713dd094e130807908a2071c2fc896114ba19241298a3508ba560a129c3e100f25114a458a5713de119c129426180f2098451a94a929f5098603c82610c0a2642130c079093a128c2508269050a297413081731412071c4b094452b4a295c1a880c3071d0a16930826980f2058c13085f914b9098625184a10c9241ec24e84a30729096610d819d00f20964130826914ce26f451a426180f209841348a6712c20a141798a56850b01e412e89911b0a01e40cf81a10bf2287452e823f0509097603c877b04b90bd61998d5085b750ec194933a84b301e41348a728437086c234821b00f226e424f84a10e361f4c49a88050af6159a10dc19d136626fc10d89bd1349086e03c89b90af619b44ae88ec833b096403c89b90436096403c89b90c7e26bc308819c84b309640ce82db29a20bd403c86430c9a295a17ac0c300f2127425184a105e90e3e44388b10a6906de0d981b701ad0d4603c835114ba191c52b42db84b20b6c0ce43518c7e190452742db80f2127425184a105b64604a44863d01860bd644388b1043614d452b42db84d201e416d4259833a01e432e82590ef6460413482db94ba0a161098a0884b3067412c82698942128c3218ed684b301e44b0825904bb297410990491411096603c892f195e28d2109c49d09461284324875f0425067603c819d1322190c03c89910437128c2508ed683f3127c250871b0af622ec2b3419d834606743218268833b01e44dc819d034607e451a88d71086086c4b080f70415086e22780792a020d4452b401b80364b6a0dfc0692aae48da03cc25d0bfa0f2403c81bf043629b44d98cdb08de087a10dc1bf0435087e3d2944c837f06fc2fe825d00f229b424c870d078e087c251849f094233fc45e8566837f01e40df8259050a068c4cb428584ba01e40df8259035e288c235819f043e192c1e48407275e10c414283d884b3087c3258268837f087c32583ce80f3096410f838f0c9606fc41d8397105a0f2412e861308d2187403c898119524c94508945d13fd01e61c7846904b2087c32581bf107618741cb88c7115a07c41e3825d093a128c24f84eb04d20bd42df8079033e06bc3b7816305b610840f4438f84b2086e1ea821b0c2e0e3a10dc25d043619549ac816307aa0ee410f421b87aa086c4d586570725086e1e3821a87ab192410f43c98fde09721e3c21f0c9209743f785fd0c2615dc52183d514960f242fe86131486195c4d38617078d0f562fe86130aee290c1e7c25d050a336a1c9c25d043e127425183928793097410f849d0946185c1e3838f07274d640b18392871f0e3c4b543c784ba087c1e382f504d211ac20493ed0ede067ca2843c7893a128c250862105ea232c3ba85bf02de25e216dc25d043e25ac4bc81751d8a25d2142c76f05e9097612e82850c2e25f2142c25d05b62694142821e8773127425183938b7e0e4c463439789460e4e250888685b7087c24e84a305b60e4c46888c9072b19242df43938bfa09740fc8a2e85b7195c10f825d02c605cc64a89fa843f097416d8609043d0e3e0d1826885eb128c24f82f4843f185c4c585fd043e298c1c789af0ca2296c3ff8a17034a09a21c7c21f089e18245318cdb0fda11bc9fa437f8cde195c9ac93b703d61ef424c8c810b8d0d46326826884b317f430982591485087e30b85fd0c12296c10f898a85b718245154259893e12842bb825884d3128c24f826884bb185c16d835104ba0dfc1c786550b1e17f452c819d14d90e3e17989ab0c120e3a1bfc5fd06fd0e3e1428a4e86ff0674309838f1485097616d82f3130e163c32a86131302296412e435185e6128c1a88987056254040b1845112ea18243df898a84bb15dc12e899686a318241bf861306a228fc531838f8aee09721a8c5fd05e60d442fe950108a206746e48a0486ff) (ReplayFast.packedGroup 6 0x5f60be818900251c4e68295828def0d0c1998b888a3b147438982d10ded1e8e0698b668f3f2de45af87979962295210cc2170432220a2eacd6f0baa2f3a3c6c0f729b91db607a94768ebb193452f42bfaad20afa3a8d23b28751cbea46891e84f7146c38d827a8e531fa486647058e3a297a376c92723050ed61da90b28dcf070c7be466d8cda32a236bcd171c810c7618e84ca8da7114464a817f01ae080a367c9a1160d1b361a5856a8d97478494d8fd6863b31f418e46c995c22c6c0ba8b00863b1b7c958831c8d3b1a743648b2f26321c1c520943b15ce249c42f87eb16761b347f386cf150a071c0669287160e08dc36546cf869a0d3c57d8af10d2f119c34b46cd865a0cec57d8a6b15e11b2e57d834915e11b2634e87070fde40e235ed3d1268d1aee0e189628d3b1af434e86bb165d1a7635e869d0d921ffc58784572b06361432481af165617e459646c98d761af235fc7e929951af634e8b1f007b1c1c01e469d8d3a2c8459886bb88b61aae32695828d43044453e469da6ae18fc58c469b8f6e3d2a262d285046d130e26184c506fd1a5e38e944a876f100c1db4695889e4f72349d1fd0cd2171c11f4691889a4fb217cc2f91ead0816237878527da1024a28405d80ba0812344c1a50eea461a33fc75f2a9d19b64208937258910eeabf872b0dc210ea11ac235003913ae22f84ea8c5f0b4c317466b866e0894172842b070913ae1f684ea8ccf113c9f9423786763eea0a4c093029103963c4847103d6114420180e506d21df425081bd1ae200640dd80210d7a08dc00983a105a60e42327c33b25fd190e11282e48bab0cfc2ea423184620b12094c405025117566ac84290ba9190619d822520b118fea14943a8c730954160462f88e24922310c105020e004a303c40d0696095405294ee8bcf0cec7f345e5834211842c545e3844a51ca2eac64f01a64d022e7d2b10bd64b8221bd1eb086d17261a794d48b8f1b846b245c5819a034c54444f58e361c7c57e427981ee09e2258c3410961009e145802687230e641c844bf88e212fa0f3c46b03cd06fe27a81be877311341dc45bf88e225a2072c47101c9071619681c48b77116c68c45ab83962baa2cbc45908ba2f7a2c5c16d258d16260b78bf88b0f11440c681fc8af71df43b480188a5f1edc3d982bc851f198c6eb87910af509e60818aa8824b0494857909704f23992092c125051e14ba278c4f10f75131e2638f868afb1074161457b862e0f6a2bac623256915a63318dd68abf16ac3c683708ab704445aa45579b86155c13f91b68aaf3efc1388fd28217401478c8fbd021640922a6c1d11bf1152e311862d0aa914d63408e8e8a5f09dc72341bd84be06f49704513a3b24e5494745078a0e40c20dcc3690f1211c420181b923ee0e8c68b80ee8a1b4a8c07742698e3e09a2283c4d92039140601f933289fb13f428084d911a5140680984e71c4513f6801900709c23882076c0ed151e2a040b68aae89f71bf405f852689f31ea43db83a289ef1e543cf83a2872356cc1c844f39cee28f43cb90f683c3078452644f18d021db20dcc1b90ce113be61e88d517ed13ae12283bc89935034a528fcc833300440028198898f073479544bf84aa102ca9844b984be466a115c22b045a0dfa258c0cd05cd12be38f928089471d440af85ae8943100c0da449f88e251621e7c01f068200521cbc685266100561cb861700290e5e00f8d03072d0f2607191bc872f0e5c1e78015003e0f240e38c0f0f0e2de4497844f18d229ac3af8bb30ea608947e186931f810dfe1bf8436879f0f246244397879e007c24f839708d2128432190190afa4812250d17117c9127e00f849d8fd6012e0258168879f31241e7801e872f0e5c63744878342361203cc43f0909005600a8caf003d000e03c8002890b01e433f424f80f2093a21fc0790ff910de03c88c487bf01e4477437f80f21fe20cec0792525005600a801f07be2c740ce837f0f0e2b921bfc7ef08da113c9db93d9289a29ac9f684950186058c20a8aef16220c9442e8b04833b0f7c00a8b1d003e2be40ce8ae50ca203d43098b250b0e178a0cec37f01ea2ce419a819c87bf10fc21b83de89034c7c0e04437890210da241c44d288512063c3801e886f005400f811101ee15fc5bd84370931115623081a108a705bc963443f87be005400f837f089e1fbc9f681c31eba06840888c2e87bf00541ef801f0222312c330857f01ee1fa4a5784378e1a20021fbd389241a4ada1efc01f179a45c462580f50ffe1fa40e18c19021e351a07cc71f01f224821eac65127d10dee22c847911220b241bd895283f30fd41f88b94802b007c0fc83c9166e31240e3845b181e340400a43cf8cd62f320fcc01f079207e459b81c7181e05a43c3834116f2113c5358bb30ea60fcc1128fb5091a3eda0fcc01f17ca45c40fc8c6e8793012c00f43c7889e4fda1dcc46f0fd651b21dbc36911b90e5e3358be6872b51ec009437fa7b24edc32b81eb0f7a198424c8cdb25de32041bf947f0c750e4e762956308750676390819c871f040c75c436d8fd64ff2190c75f12a50c0e38f8103243245cc69640419dfa486a00fc36d1582116c181801f0a5a2b6419f95852b06224444a864922ce241456a87c5071e2a943f480410e1a1cf42bb8320871f0b244ea837b01863314558436d8606)) (q (ReplayFast.packedGroup 6 0x16c1a6834f0546001c834813702860a94026427f84fe0a2c138909a84ff41e413f904c800f016c1a782ab2772001c383834d2b221b6c1328d650fd60812155c05b0fd60ad213ec2b304fa09fc14a8e4484fb426c13e8e8085130aac16c828905163a0216cce5f051a43b215ac00700b61c1c1a7834d05460a94155823b0d021a0c3958e4f0f0a144a155d06520f20a5471d40078f72001a026c9bd014d001e02d834d069e123415282a309121c1c0039069026e050c053921d09920132152c2a3044a1ec4605404d884226f40e18d33014e3dcc13a8fa4800f34bc23787bd009a0a9402b823b04721a0434180070e560b641e28e4e854b1ef41e683c31c9e1bfc927404d9a5e1ef48bb804d235a08ec11c86850d06001c004883285472ebc1818b88853f04dc0a180a680b7016c0688707064a17541a582b505461bcc15b82ab0f0a0f6c2c982a526860a7c72f90e909be4382155c0d105563fe22eac0d10e0e15c47fc87b900b516de03591f5024d0ace8768e5f0502424a02dc7070566034402d834b1ff215c63a586cf17450ace38387b72071016e02d80d10e0e0c9414f8ff885571c842db8bfc853f1de41f885d480e701cc0e0405b86a61c1c14f82ab0566016c136840d01a204542c981cb09aa180469981c31ee63dac70a8fa50cfa1a949d0405b8f6e0d4c20682b3053e03440e58707064a1f4c38687e5054a1fd43c190370e26016c2b890991cf244ac1dd84e11f3e17ac88a47f59a66070c7cf8fa509d238523f2c40d0c0234cc0e18fac8fa718dc69981c31f3e3e943988faa8f9f2f3c16480628f57001c0028d6680b7016c5ee409b800e55b2049c09b0126004a3bccbc11aa22ff23a5c3f307ea2ff2152cbd518a20a9461c474582b2491a39ec343176d1bde37b8bcf06622e8a39cc4612b0d1c4e3898bc8832700140c9472187d60fc45f847138606309a1dac681235233e2182c46905921c8408187f3076a0c1217dc1e901420bea1bfc4311a8903fe8348cd081f703fc07d837e8d9f0fc45cb46c582062e22355d28920d20512353d271138519ee164832d293a03c464894950ade5312332c32d290117565148bce8b6f0f9c60d45b593e22de22cdc9f1181d14de47294690aa9102e23d923108ba2fa21fcd35716f90e0e081871f29ba518494042df966e1b3c58942cf902e0352123c24914aa3f3c447915f048d092622d853717e1091e90d8c2c830f08945ce40d18d3a0344620845b0e0e0cfc1c182cf18ce1fc48668247184e09245ee81870696302c5d7918107d218f4a0b424798820cfc8668383048e0d2c5d782df18160f7e200845885bf0fbc20790f0848f31045ee87ab12720284205824718150b3e620838308b61c1c1678c2704920b7c5ee438388b61c4a16fc1871816106c19f9181144a52240c2863d01ba505c1f48baf01420d2c81c8d6d0c3207a472884bd18a256b43d990b0830f0cfc1f1919112a6212423d8b7318be2244a6881872382030c175823707062ebc1a58f268493310422d824885a30f8ca889514859f310438382cf046a103c168823f05b7067c6c242d1975e302c1fc85770c323142167cc4108b62f74124d58313aa341432480c329a2317a068c63f01a1091ea448185036e07a2019c3e90065085e17587410446533a068c69d01a2085a0aac10306621c7c2b9851b0c9a119469693cb117a230c16782d11166459c40f884310d61294a0787c504220bfc01886a70e8a0554123824906fd085e626864d042e0b6c16f8b670f46146c2b98d97094a536445c883703ee16dca7442df983619342b982df17fa1994a448c450186365c2cf92fa85bf15cc28d846106be0b7ca6c875f29d10b7e32680c329a231143af87c5123e24944938887110621c445a82df0b6a0e2a16dc64d0a3615cc11a840f17460cec16d8b670f461294a6c88b90eae20dc43081f705d608dc0b18223074a2ff216dc40f08b22ff4a74851b0c9a1d7c3e2891f29864bea10bc303179d0676239953481a31c1c3fa845b0d3a034419f819d042e0f7c52091dd112255f46e5864d0f92249c45a84a501860b6ca4494f8897f023c00943df86ea372c3e742178e0e0d2c7f3419d867e116c34e80d10e0e0eac3c29037148219343e4891f124e24ac45a8905113255f411a819d0a3615cca07888724221d048e487490d8a1c44145877900c6244c10b83de88b30da42cd419d8c9a2d244ed851b0ae6503c252888724221d048e480c30e921b14388819d29a2530c5d84235881e1e1418480a10696379c12a94df057612fc0d58105046a004a1fcc3ef21d20bf630c859281a3034467386aa85b72fc4a448b5e81a303448fe870d067e19342b9916a81a31754383869d081e03441a986f721520b6c152867a85b70fbc1528b8881a31e1481b83ab0d3a09b417e864d0f92247c493885f0cf6116416d83f910fe21f48f4891101a119ee5a98bc1030a11441b484f881a30b24a648a1511060344117874b0cf61de217ec69d0fa60bf45a9833f0c9a1f2448f8927116a1ce4386856917ca146c25294c3018653445f047398c9a45ac2c0861917a90bf634e8785206e11cc38f840f0666116c16487e510ca240c94082fd13ea1cf439c80ff28e6160435288f08fcb47043f9837705c91f4e22d87cf927655f23d8c30317811eae1a986f721990626050834b0289) (ReplayFast.packedGroup 6 0x177235ad4910cd118be0f7862e8d2f522482492531a26072233ec10701b1199628885988b7f17742b094f08a4b1e142df41f5aaca458452a4149a68207d206cc58d0291030616981050a4a036406046458b1a024c0a6814f020e02a231ed301015d175689f87268b9f1fdc3b145b58a2a40c21cac30f04be0e52241d5b307410f163f58482846335c40104099813208c21c6c3c5071916a68898d0a8a9b073c2a6459b8e36311a2cbcf2303a638c22b8cfa321d6073c79e4537829a151c0a245138d0a1a043c944c988de294225fd445079d025e04b84be898f0b24193945e860b524c4988935126e219c4208304895f058c64b40878146021a17dc36908a20614a4481b705f5102e2b18886879b18141e740bb9b8202ec07443cb865a12ba1e2c4c703a6074478643c399f641a471f438d9c2e39940e78e0886f302640a742e386520b8a1bbc23326d50cf62ec901c85bf1ad48d742d9859211949ea8a14859f119406841ab88b629d20aec25508e210343c2878b1bce53040d59503003a0414083815d0de2004c04c82c282a7060c158950102f610c496c8152856706bc3ba904a854b11949fc40ff85aa0c6a00dc44f0ea5001e19e82e48007001c0019445069a0d3c07f801b16b62f045cb89e7182505de9448536803703fc0018007288a0d3c1a683252a2e006c8c1891f22ae0a9423294670d8a05da152d42717d1006e00d8b52840b23543af8175071903fe07f8003069a2f04003944516b6460c48f8863064a084a07fc0ff01e2000c1a7834d000e511416783250006001ca22834d01fe03c4102834f054908165a982252306247c49387eb137a457c42f8be505ca53742148bc9040a084207fc003069e0d34003944501fe163415986c5059f2d241678b88856715bc19282a516a62f548c186eb22d103fe07f8003069e0d340039445064a006c15986c5059f11940e242b3864a000c0039445069e03fc152d467003503fe001834f069a001ca22832517122d4c8c18225124e26f442f80ff298a0baa0bbc65102ed091e38f8176840b067c102420fa5921a048d7417785924a0402dc17710c9006ea328b488007000c5fe8007064a0b3c1a58ba3044a0a9412380f1020a041c10782b10036058c62288d50ebe249402d887129a5083e5b39183123e249c8af885f05ca10a410742a5818603841598236848f000c5fe82cf06962e8c1128007064a091c2b7858d18721bac3a08903238221bc8b382e511aa460c2158c4516ce1dec1588b1f02c61d2c1c242478006001c16782a500062ff41a58ba3044a091c0a390691f7a15dc3008c38859f000c1928bcf08ca2ff415ac2c9005b544401642b396ce217c37642a5818603846d38b66854711cc3c2840f050306cca87424781fe051a016c865005905de8b38cde8007091c001800706a22d6c0bb8c1305020d2c2b88b070ef6303414fc64928e105de001835116b6091c1f0800705020d2c23a8dcb0ae21e1458381770612060c0d981528503000c192877884931944ac14247864a000c22d847b111e455c0039191282e2d6c3248c0d0ef62c1ca13859b0492304c6c286630f2248742d485f7033e1edc2e785f2805b040c2574003800e0c94001834b00590346164828106ee222c332402d88b611fc448916711aa00b406883f113d22f843bd8afa81a3116c23f889122ce23541bd8be10ef62bec2fc8fcf17c900b622d847f112200b43b389e916a500b622d919106f62d4a001c45b064a11fc448916711aa000c22d8007064a0342001c007005a091c0f8845b064a14a408a847f112219d4447915f041a083ca86886f2382000ca88424788b646441fc415380260414a3d402d88b600b2001c2cb000500b60038247064a11fc448916711aa00b4068c57107de0a7c0688bb0805b0c94003815303e211fc448867522ce235443791c1111e457c3c284730a5204546c2819f2a22083c165817700062ec457885f91f9e2eca001c66b046e00b400182ce82ef103c1ec84312a01054e23f889122ce2354322815316ee17e42da415388fe224433a916711aa21bc8e0888f22be19146c28b492a2219ac11b820f059600b40018153104205da123cdcb064a116c4248007232226746c2863d048e30ac5af85f90ef634ca123c32508b611ec448886f2382001c12385f917622ddc33580e102c607fa123c79f000e0c9412389a105be1dec634429f9692548423f4281a8e60de402d40d18ef62bc202dd3bb05c9001e003828100b60d341a78baf17123d7c5db405b800e0c9402d8c0b17fa52c4609405b800e0344140832500b60d2c5d18baf176e15c4152405b800e0344192829f07e231045e78c4d00b650ec16484670e5d0a7e14f8c4117ba165c20582c92a22224214fc64d0f92247c49591571132102c5e7949318990a0600383250e0e0a041a682a3053e302c5e08c130d2e50ea14fc34d0e0e0c941129081055612341f9869d053e1e9c83f837905662f747338c668567018c3af943b05922f84493892f10be45945a9429f8512181414f42a384da08ec93c951705450aae840848d20c90a06383826d01a21fc40e5857121e210941409081044a302c5fe8c13054b1934726428184da4f049dc90691e8244dc74481cd05023eb41e590a0854709b49dc9069276a44d47438281213d016e3e78c40809b002400281c8800f))) (q (q (ReplayFast.packedGroup 6 0xaac29686170006103c12e82b5046a14b41a88b4903f60cfc1f79298856b185c296835104322d4a12ec61704b90aae1a88b5a84bb14b41a883f883f714b40fd8b4884b71bac3e1422b8ca209748af91571a0e320c8d0948f0bae102a10cc45b067e0ad2100c0390bfe0f3a0d6c52d24e506a62968c1311aa31b2071c65d01c6004c3df820282d714b4a7e8bfc815b02b4296832a815b14b45618329154d018601c83cc808714b40b58ab28073010c03080ad0a5a0184a5681a9008607ac01c9272835314b40308043080252b455d81a915ba1d448248ad08353018402181eb0071018630b806082af115c19040dba87613ba062c77f06e1018629680c501b62fc40308bfd125e1d846068c130c9232ac59e40618a5a2acc1a3806081b714b40628043156611c420780db146e113c497919f0ec20c946068b97182619243e4891f124e455c42f91a10ede0c2414083c918161c1c9b88ca705163fe2030c45700c232a206dc0c50a5a2ff46578ab2818b03140218157089e467c236892f0ea610843b08a37064a06a40d6865d237a4d64061816301b621740f2c52d1856131446a40db8a5a2e745d880db176d06b629683250e0e03cc112920305560f9461340f38a5a2e745db8751175d036e3af8649030d03160218157089e467c4978db7275e1d4c19281a90ec2031406d852d044a480c3838c5f044a1d7c3d4907e818b14b42278db7064a101c8cf846d125e2ec45db89db0c922354234891f124e297c8af915710be1c5438787d10ede1dc4184828107922ebc06281ad01e642ca06dd1bd0306036c3ce8458835314b42278ad7153a08943af864911aa001c4928927085621c442f838b28b60baa0abc157195e06a40ab852d1576115c1f1833f109207920e3d4dd29e60ef20d4c157035232bc2968043038e1d7c0f2c61115ad071e296845b0f8a254c48f83ef22ae2a740e38d8f15b9071e0c1865d0c8a1b3ca3d80b92aa906a60ab8caf0a5a010c568864d2876116c48f892b22be455c44c941b153a06a456e948f28621c343b781e5297e26ea0d4c52d00861b3c218851b0402530c56b417789961b6427841578a5a2b0c0bb8c1b02ae247c46a94e882ef14b456192730086103c1518785061232e462080e302ee1d7ca688c4482ef14b4561927301ee2484386819d0c5a0a8c2078785061232e462080e30cba15fc1a087c5124e24143a086e903520d6c5d181770ec61904112905b0c1e30e20d4d5550d9d055e8af878c8087185c29681570086150455380bb8a5a071a021c157008602ec29687610352412410c822b0b0a1c743b68c26845714b46188c6701ea53748ee883a843314b455d91f315b906a62968ab317e2304c07a952a830f48ec3e340bb8a5a055c0c381c70a5a055c02181870ba62b0c55d81af06520d5c82486970e0e3de2021c157081e02ec227876127da11ac6db81a9030a0da476a94890fea0f7c27b80432a0506a6296892f182630343248704817714b40ab818708a2061446f8d110eae02ec0e3852d15ba096c56b40bb88a2103c1b481eb1c6e522482480ba830f14b4a9e8ab282d7235456b41578c22055c65786170a5a05ac56b87d3154d05ae29681570c2e2b5c553852d0c2e116c46a891f1256457c44c832f153a108c08182a529ba067c55d84730f0a1c820b4c52d030d055e30b852d0fca05a43fb8bcf13d624bc3b0842117c22fa446a8469123e249c8af915710be2cf48d0948f17921dbc3b987710e1e11ac6db8281064a0d5410c83c917ba03140d680f304210316062859f09624dc4215822b035205ac0ab47f781f21f923facdb7084256940f486190f3a32f41ed47e58a5a2b0c553892f0ec22b5c3e9cce915b9096e32493e129250866207825a81fb455c8af84691906341ca4791a1043203f23e7cfe9091a3fea3dfc43326951ec61a48405289e50aa3cfca2916a1082eaaf921e825b03dc09693ad04151d26237840923fa1e149e193ed06224552278c4cb0dc61a3427841ffa5124f040ff42078346167c0b78889258e20b48af88cf2986081ca78438388c20e0a364c4312acd162636485890c3f05b40b98b628b4f4d448f1806f80de0512080c61f0acd03f62b1810101fa221c21f85d70e92169a197c32f285d0f0e13683c28f17116c23c46cf881a1b3a0aec34b02b9131e22f84c68c97192c968467f8c9219fa366c45b0d991de6227948a8a8314b45e041b981ca06e2084c6a90211140e28185408ec71bac8d9474b82724522397d1a904811cae19694668e4f50a446a47219b0e0f6233dc71d0cf51c4ea138c46870f08941c3466b87de19aa376c4572af51b3e23a87851b790e1e1f283868d9b11a42328bd084b3028412c442d86be10b465446c58ab2221a322c78508b107ee1f781fa89070f8c50544419bc211042b54213865a084a22cc40f061211c4140801285a71fc493640e982c61efa01cd0492912344c92991810c460614228841b08ea100482b803901d23a9c1698d6d19b20074a57879d0fcd105e0608644876f120c5e540ad94d602b21c1c32d07050c0618083b685c718a4a7b82e284f7118c13d409d8696105c1b4825529be4b6404e8013020a0b4c3664401830a11440f5836908e208c468840ad88360614ad290491a26494c22c90570072186405642fb88020bea2eec6f11949081e10385618ac2) (ReplayFast.packedGroup 6 0x118ca124077869a183c13e802308da01dca3c84d110420894840871b127a476c84140a788da11341b48231074101de1a681e70c1e09f4011846d069a029c03b9479104101de11283f307ca175c469861123fa22a4188875f04fe01dc357907e814f0d34acd8821044a0d341f288d3137a029c8fe41e7869a183c13e802303ce20841128289091641aa053c311062655647198665014d0a2613e8023069a183c0f38821044a419449e82890fd613448ed871b20cd079e011827d089a079c22287c11b4a4f5c1d041e7889a0d34307809f04fa008c16b87eb09a20bac469836903ce0e843ca932c85d70d3417594570e410bae1a68a25053e22a216bc44d051323f413ec34d091a012c30784151042102421088d31226175c1128721121621c4492918280470d341928023091a1224025846d082a183c04f95b3044608e411d8753104200243428721081210841b988d30bae112c439890a80470b5c025828928d2122c9e0832520d2243c3a99069277251a4011827d0f0e1a5a011d4691a5e1d4c83493c12b6655d418380230f0e07a43fc42d785120d34410860f279241a49e093b928d256cc13e9575060e0b5c8788f41070244f216bcd2f064a122c487802303d2175a144c223069a11b41928289017634bc16b8721144a22a432487c9124e217c17582e501860b1c1c895a485af0d3405d8289272256cc11183251a5e460c48f892722ae217c17582e522ca030c16388c303ce15442a588d30ade4694386945309a21faca57428981761ae41a69365290e0014ad9860f013e330414442b58fd61e32144c46d072e24f416a832303ce228a12dd3b528d24ee4834827c81270ad4049858500060ee432884c501bb239452f4093856a000c20a80eb0fa60ad400180370e0e0374464844d07be07f42c3817f012622fc1f681a11f060eb4a35859c81270ad4001844d07be07f40bf81630406189c07587d3006e1c1c2cb864d144a222c04f83250d22079c163943b00c6247c492822322ae232c6a1875704b646241fc84f70512024c16b843b284e15a426242898f660a221efc2b5000600dc2cb81858c9a030c25440dda912104c0c283df027a0374665859dab2241cc13e40eb86920d3c07582b591a2012c3f582b48ab7185c34e42798bfa007a075c7ef069e0d241928609021e03ac17b8ed104f204442e240eb821e03ac32a855b093211bc9d386610e1a083cabf8d2f1e0a53ac2ce80f715462a243249183234a1b1448f455b821e156c13c8ed08ab7156c2e2c29f154503ae38380eb1d56171455087871699156e3c3855a927b1a04776493b90420fcc30749399f72382c0e98f08809f013c02a8ef88bab476c2ea492d85525412491ccdd18ee073467a491ba2d2460a489c91300c2175a489c8d310421a3c454865b0342118448984d1281224c449b91c110820a948dd88d1018629ac11b860e92271fac410846f11a61a3c454865b07ce06840e5835f137a0f3c0e189131f0e21b420f860f26b2058c11283849227113c34788a90cb60f9c0d0835f08c2457c44182a5058e23440e3944323764d64192860f0186058c42e491187ce5062487c90d091a3f9a486cff91c52074c78e40f381e61f92485c35f02da54b2484c1031191240e228890c91f70cfc3df46f78dee42ba129c23304a5086e2c28d05043523e680e8e3109b6403a12dc58104b523de6cf87350e6e44d2102c3e5040923d652f848291e3023c050826691df184444a48eda43213ca474c84d195222c2229c1a308a514b6296951c91cb14b4a8b46f78a5a1bda39ec52d0e79000e29680028d3b14b434e47a38a5a1e8a091c52d0245238e2968d3291bb14b4aa448db8a5a37c2469c52d157523462968aa6919314b457d48c78a5a29ba462c52d1585230e2968ad0918314b463448bf8a5a2f2245ec52d16bd22ee2968bf0917314b461348b38a5a3082458c52d183522b62968c30915714b462948a98a5a2b5a452c52d18bd22762968b32912f14b461548958a5a3112445c52d17c121fe2968c6c90fb14b462b486b8a5a2de2430c52d18c521362968c48909714b463748478a5a2c7a422c52d146120de2968c40906714b461c48258a5a302a410c52d1565207e2968b06902f14b460648158a5a303a407c52d17f920362968c12900b14b459b48018a5a2c4a3fec52d16751fe62968ae68fef14b459347f58a5a2bc23f2c52d17651f562968b968fa714b45c447c38a5a2e723dfc52d17451e3e2968b668f1b14b45be47738a5a2dba3b8c52d13691db62968b728ec714b45ad47618a5a2dda390c52d15251c562968bb68db314b45d846978a5a2d22322c52d175d183e2968a9c8bb714b45d445d78a5a2a122cbc52d17b916162968b5289ef14b45f244f38a5a2f3a278c52d189913be2968c6689a314b456e44c58a5a2fa2241c52d18b511662968c50881714b456444018a5a30121fcc52d17a90f2e2cb900087173cbc79c84d91e690dc67a895ad202104063ea8933126a200c40281010bb50d6e3c78dcc824f053c0a3834b024d0cbe2bb84f2865711d49d3430980d2134215ac52d240d066e308819a85570454030425d8cae325202dc52d03f62ff45b38bcf059211943288103065a016c1e542358b0248420fdc52d0c2e0aac0fd861706a214b45bc848316bd071e0d7915f10ee071a0fdc52d0c2e)) (q (ReplayFast.packedGroup 6 0x21aa1dfc78f07ea0efa104c78f07ea082443583bf868606aa104c37504da072c212878f06ea0fd4136845b039611f4104888f0f6a457c1a183bf0ee602043758e271fca000c05843bf83960efc6768720877f0d0c0018f110bee065a104c3f5243a1e3411b919480f30fcc0e5822504da0dd403c84252aa501e6164822506ea019c03c826d0e420ce47f394691f6901e6164858508da019c45e81a1085610a416383f3041221b4164858508da019c45e81a105960b342158429058e0fcc3b8822504da0dd41c3838500f221ec42094bd0d5637bc7a2407982ce05c41af83f303420efc1de86d1049601e21efc7a3106d0ed63c78a41106d0de645e82450b0905a60b488ba857b0eec75a429388c2220c16394f481ff11d400e80fe84a711440f5836908e638dc3c8856926520f6437088250dfe01c4133857b04a60e82065c623118a0af4065865b0cba0de442380bb106e23140d686bd08e60d041494379918a0184065c0bb01950af6462884d057a02ec40742bd918a0dd415e806101971e3c06586270cb220da15ec8471a4e225432d86590f1e032c41b4293918a06b43c18cc927f50a1e3f781e08153030463f80a906f2004a0f0c34d27fa00ae236834d092a10cc05984050c26107c01581e1050e163c3d2860919b60ed425a42918c1212da143c46d069a125421980b3083e184c20287a50c12336c0a78045076a12ea0f0c03f0c7904c620984e309ba3e22015c34d0166107c23684950866101401586550b1e31d42ba8a59127a175467c402b88da0d34383869d0166107c309802b092a10cc5288915080a17f43dc860903860c7409581e10e9604c437583df082606840d18c2482631c1c2d58f331e76138c79f412b8386043460f8f08805711b41a68a51122a04aa000c34d0cce0af401580010ede0a1c34b81310e290a1e1a695d1052200ac20480010f421e7485790ef05260a1c732906920d510160008409069a4c5215ec785000100ae15e87b100550af620295948057101412a80012ba211b41a6848f086651643cd82bd00561cba148c34d07c202cc3ce8000826335348c1400188120d342388a37000202cca45843108660f649ed819f01e204c43f7864102321e32098c34d0002522c21993db01e211c421883d9033e19041a680b30fde0d34ae880010262522c238843107b210cc9ed8291033e03c451b9183123e249c8af885f042210a4301880b06da1c52320d475284d0a461a680b30fde0d34000948b08664f6c0788471086257448c1891f22be455c9df8119101900061a6800101650a06320881e80030d342388a372ba2522c21883d707b2095418b86ab052203043f7800110160cec4398fb52ab256fa000c0010502025c0a242918fde11c41a6948b08620f5c12a8a3710b20d34a4587072ba211c421883d7062e095435587b3051721c41459059052241e2145c28b0506430a439cfc11fce0a0c7fc4871a15243b4143906490b31a5c5208644904b0c54994480b8fea1a5c40d87d48c3f1f4c2a083ef09e516262c4861f16ad1f0689d91330e6244da3d5c7ab0f8244b426b910a8f83137426c91048f57446487e84e322411e5679781cf1f151b161f583f111751af640788950d1e22c235cc7f708020fc441946af880220cc455880b09051996a9287f90d1e22f2321c16f102d189e407878f2a4a2252312c173122109fe3f888e50e5a09fa301c33b0c850f7e37583de8b8b1e3c2ced5d91129161e33487f08a9713cc24388be88f3116c23c889122ce50ec17a859682ab1efc422815509e513fe223861325ed12a627f93508917172c3a244898c12184c91c87ab0975112e66692a888773d5421d8e28888b2a2c491443b839a3c72209cf9d1f2a135c7c643e58ff2365442343df8b0244aa1e4c959265e3db21cac45b08ca13ca0aac155106d0e063df82f50fa50dce38d871f17a10c8e312935c861f130480b411789961b8c36f8116860f52b401b869c850b113c1424301867623ea175c32d11910b5e49e86bc8513203c40d884680ff113403f427fa19e09f6196833f09e508de38d878c8107015404142158e0e164c2bb91328317163c52c40cd88ae0cfc1f59416814f1fbc348409388060da44478301112101deab283eb13c1019e075809300ee029c011c067069a0c9405d8023103e1e1c3b1892f0072062c1e78927120a4ffc30181228047019c13e80bb0046012c1128fb707ca08dc066878703cf1fac0f2c1110f19033602580cd042a2002066c92f03ce03340f242378e0e3f0208dc6110ff1033606180cd237a569441288a51172058c08d4215891611b434e881f237a226c06182370fd6216442f87fd22be455c493821508d21f44a4788d50ede1c3444e827f24d20e5210ac469064a0b1c99695110429079e1a680390cba0f3c9ac817b037a0f22085c7c9230619243b04067869a008c13e804b0396019c3d9860101624a3a033c1cb00960f3c0d1879d0f521ecc0068557251e0c4418780b11bc6019c26a85110a1613fc96e81c1021635fc3988f568317331c40b40a781d601dc0258111013f1fac38a407781d6024c1a6802303ce01dc0c5860f013e09f419280a70fd6208449d84d1044a175c144891f124e455c42f944705c90a260219183125e1c8213fc323297e0f6a0c5c60f11a60f941f688210bae0ee40c584d11152) (q (ReplayFast.packedGroup 6 0x32425f8775001a19b4805846d043d052600a8149049a30d20a4c015106600f40a4858f0cba29642fe81d508d230dc1588163006e2fd43af81d6849b0054419803d0292163c32e8a590bfa075461b877b049a2c5a0ebc0151066182430b8c35162e19246494149802a052461d81111579052600a88330cc20d64a6b8149002a2af438689208293005407b8abc807b00f422c81d7007a0054419814906ea048c1a68cf10e0e179c2ed4149807a005441984590292102c02587eb090650ec8b8891f124e0fe4033885f08da36b416384b08293000c0a481d786060fe20a4c0151066113c9f980c90d2a11b43f5943b27ca120a01ed3190fde4c6400a8c33002a50ec48f9157284e1fa461d4015802a075c01e8148802b052400a858f0caa29640eb401585ea0f3419f83ed03ae05241ee8d850d7e00521f6c1d708ea052433086bf0ffe1fa430b87e318ea1e941f6869c83af05249ab81d6855f3f3c15743ed839603240e18c1f0d31052623b8149081602ec1ee80610d720d1e1a38daa87bb116c12482468293116c0a495830c92184445541498292120c3fb83dd08b6128443e89f10c3a0fd48af85db111e05741f644a19b7e10962fc88aa87bb1fdc24380c8829311743fb8cf301920f740a4887d0bb63f3c30e840122be0bcc44783ed8c520fe21eec7f719e6032423b898307f20f7435c83f505e6176a1eec98307f233cc06487890f9a11dc2dd819f094217e435742af8bea0f3a0f9c6610fda31d20ebc5fd03a905261fa89f110fa072c2438149019107560f9824703ae07545128c0683ab0f745948c5903aa3f3c61d41d587ba2ca462c81a3090607cc123865726b20a140b180c9038611841f3835f19523d2c0ea883b107a107c437887917560e1413983bc83af0f745948c5918aa075c6938c0683af31641ee8b2903e6091c62a82af1876120c0a484510906195c06481a507d645140b181d71056224c98142af98b20f7459481f3048e192424186570fde4d6414281630192307c23092df24fe325c6498c070ede0f841f6875727c61eec5d582af237d07ce1ee8b2918b2120c0f98c3b0fde10946038415034612cc5d585298d2203240e188288967120c3f7878727a22b2a212c4830fde19441ea882d22be14ac5eb81e129fe2b2a0f9c3dd165231648c181f3123d0f7630b8482801f132c346868b23c6003c008898c831f3ee42a689388257065c0e183dd031e04aa1c5c1a303422e6a0c7c1310716073c0c7438b884a0e2a24ac49507ea0fcc40744958f7e0fc43ea442988521fe440f8175113910a629686430ec510962128f3709ae3cc2212c4dd084904c60988f9d1f1613647c9442589c63cb21e6ccaf153d091e3b98617048e2d843b9842516da0f3406491f316e21fb435d43cd884a2db41238b610ee61ffc3f7840916e211a41e68ae31d3a068c42089370fa21dbc571824716c211ac2128691092602cc8008f5d16b210c41f98ccd0e160f5c5a182a107950f3630b8772848f10941e682470ee510962fe8772879b2954447915f19522db422b87732b0619242fa8b6a802b005401c8015029206bc06442478192185c0a440a9869602a20a4c3510292091c52a845b111e22448af91c110de459cab2943b16da313ca8082b1006e10c40b18d85067e300c0cf95110cd60b245d3929717a5091e52a888f0ffe455ca138b2882930f3c0fa8caf14fd0436304810c8193032460a8425161a091c60f8d848193052460e80c911661fbc0f08428829322cc06486550b1e185c58692ef0fde00ac2fe8c750386307c647900b1ead032624a8c15116603245ae82f7079a308a064c651156a328c0648341105a05248af8cba892b116c55a918508b6340455a442986062f12212c61711650f360888ab4848f17f445941f18bea12da086c1f1021a4542115c00300ce289427983510b0908a611488c904561844445422b8456165c32682291192103c22d847706ea549446a875f0b0a247c492892b00c2457c465889908fa187c050860509ee167c106819f0b8207a2115c45b08ee08ac44586490ebe09f49b0422b86ea08a446482470b0a116c115847d0ece20ec67688d10c0a07ea123c77b00c108ae447915f19da23443bd85f903f508a67e784f71b9217e444542279226024a104c0bb012504de030809282172364261409382161c8404987eb026d024e39081370216024c390846f27fa526c1928067104211940818651048d001e114875b000d042e049872109a208ac1e640938e42175c085820909a2089c4628cbf19e620844698093269a575c1fa860f05e602b2113c227104210541df841391a2019c6d143bf8ca21c12113c6510b160f54ac3819f034220b41e788d322ae11ac204878907b210c49f993eb00cd0826328810b0bae04dc4de83b9003e561c410413782160924462410b88ca118422d846911a2234c46284d10fd61d2206ac59f284e1904498893319fe200c2b040b584121d8c3c783f5077e104c05a83371fb902d61fa8fb701761c84192813d026e050c3c58e991d823fd44488229044e3fe48b38707016a14a406a88191142042c2bb8772821714a426a922d1fe212cc08544138f1e0fd41368cb71ff10efe3c783370f1e0fd40d5886b1c3e020430087728413072c10483750f1e0fd42098f13077e065a104c209082714b41dfc3bf0bf2) (ReplayFast.packedGroup 6 0x6741b4858708e617c4315807124f60784187857703ad07863d38c8b0749075e0eb8ff71e36074c3d48e2701ce0e920ebc0010e66075c1b88fe309c236bc71241d78f52186c1d285d127220a6ca94890c83ab00047ab87b31ea61ccc3988f491eaa3d442a18143127a132c27e41278fe206e40ea8127047e3d5c7a5873111b61bcc7a94127817600542c687f10ba6070c666819d0b0e18b46d080710a9e49ec0e080170f52142c1d28127290d075605d80150b1a1fc42e98f511fea070c0ce85870c5a01c42a7927b1e32074c2858e248373174c63d81a58f6e3d72062c9f10769009e0d1870d24ae174c05d8015004e3d7463d81c3018a01c41e8927b079606e47b38fef034a342400e827c818b19a40d240278ba6068c0b6800d0fe21edc01387250dc2161c0e1854b1e963d1c1d882f51161009e0d1816d0f52068c05d80150ba61fc43ec80c5047e3d2c46d81d504da3a4c00683751eb21d0c0eb86f104663d4c7a286c7005e009c08484d51bbd075e0d180190df23d520eac3971ea903160e1866900e249ec0e081ed02be53ac0dc80190eca03120dcc0711ada1da475d9199074a051470d814a82db05b4386925703721f5c3f841b99eba0ea40d2c4f106a21e320b6c0bb002a05b41d487f1207a50843d090310e6240e4814858d0a8613340c8c0010a0e403a0b6c79d1eb905260e188e31f4904de0e188e31ef1048e9889307063104360d7884c8193130400040798096005413684c9137a0db403c881f019202dc47181c32aea0cec3ee40b7880a02da064c36d00f2207c4de826d0892238c0e1833b044a3ba203cc36d137a11bc48a80790ec6032422481c31176486c22a883f102e22bc40a81a304da0cec7b88f7928d218347b0800104e609d42bb84ec8193012c00a8079137a20540d1846f122a1d8c1b69311067628a42a08405038622ec7bb84550982205c306800080f3012c00a836d137a032420288e308de24541f9826d021a22f4230835f067601e42f1410d8ca217942c5842702d24112064c36d137a09b42378915016e238c0e19177019222fc2f2858481930cc47b8837908ca162a05bd1fd0892171c34340ad83961622049c0e1029d0206040800080ef20041f1881e80bb145c1978000808702ec00a401f895a000200ac0150126010c201813700ee08fc334825300e249ec0218093002a237c45481370bae100c03b8253003e192422894230eae1f1c02e891e80ef13440218093002a237c454836908a207ac32480770eae1f1c48f915729262344238823080ef134403b88c508ba010c00a840306d2024c2288d770742088c05b88d1015a0b24064806301861d3446140c980ee0b8c46240b780860054201809308a20da41d095b311be22a431781b908e22eec00f8d1504be167c0cf84970bd901de02180770772134203bc043002a0ff44c180b680bb19242cf81a322be233c2df8886802b010c02e80150772231200ac0c9003e01dc46b8843002a55942eb40c9819218142eb40c991a601744de8487118901de46980930ba600e42eb81a501921dbc03b805d0126010c228846f082a1fac08c81c30922019c95d838e80ef01dc46240c991a6024c01c85d7034a03248c388a88193024c512804280bb1344021809300ba105451288a90c921c1405bc4130085017626888c52aa2231446981371d2e175a021c05d118a208404980610bae0fc47e794fb079e22448b385f9008501760498227089e4fcc9f680670fd6134402e94931de624c406191c1287d01760498227089e4fcc0338d69008500f6228805c802b024c01c801e8003000400a803d019230da01ec0b7002a000401e824710662c5c086883b105e2224a70410d802a000458b80150002174c0b68832819317f441940b7802a000430b88328003032405b8001029200f40868246819303241dc812303a9032610f8001089a05243f7802b27da17f40eb8af7019210440c841d78002087c34880c9243620f440181a1107207840eb8149082a048c0c885290d122e9210fc1d7007a091c05b8149043e2c8c3ed8a7e843f075c01e8247016e22246518ac483af182400040b7905a457c00081230fde02dc0b683cf03c248645e9416d99523a740eb40b780021fbc0a48b25016e32a406487ff02d9075e06487ff03a905b6594935f14fd048e2fe8000816f00040a481e124322bda000c0b7000203240a487f7007a091c3f5848323e61154212887c816f0004064846102921fdc0d0803d048e02dc24183bf07f2019c2c5846d14a2100205bc12308160004064846102921fdc0d0803d048e1944237858310fa561c6548453080220f496388ab089a294420a887902c61dac033834f0746176c1ae84ea800300f41238123081619440a487f700020fe423283bf090602dc90e887d2b0e1a44200412382921fdc01e8247022a012c091816d22a220b43f59157284e120a0a4c6170291064601e8247077e2f4a0a4c191081605240254191829200f4123865127fa019c00187050772120a0a4c7eb0fde00f41239183123e369c3288149019223d424184210e3a06443d7806705ba3f720a4c7ef016f00f412387eb0906460c48f915729260fe40008787012500f60eb8149007a511420580bb0246113c02583410fd6120c8b883f900ce29ac05b82250bb5075e0a482f7050a00f43f785fd03aa))))) (q (q (q (ReplayFast.packedGroup 6 0x10a030d0710029010e0218065195e0052021c065002a010c4de812f00c2211c2fc86bd112a15a4324870d068215fc8b5412f937a010c0de4065808626f4032812f037b17e4313412f88b6010c0978065037a05740fe89bd042a506c47d847e842b22448b388d506a217e43b041fd86a21d8a0dec9bd008601940978475000618140de845b00ee11f4447915f03fa22ec90d881e83fb116c23e81fd1002326c45e41fd86be223c14983510ff106f640788b1108e17943c74157906e15cc28d943b238e159a06bc80f116222541c4878e80cb010c4de80650bf218140ab408988b60224495889901ae11ea0abc1bb00ee055c0de8487117506f622d84870642225a0abc077103e22740ab880080ef1b1403b41bb8d7a211a032c12f29961edc03240d7868623ea032c12f02ba16e4391866306b611d4a65804300061e0c0de8215037a06ec06b80030f6618043d4855f003207f421883d7062e05140a580651ed2164a0fed5010ea607f4383936f0d81085623a83d9051e10c41b780d7028a052c4cd81fc825f181409741958c9219443b0412f832a010c4de812f05ea0652097c8c9025e152a0cac043137a203c2fc889511aa247c8af88ec82ab0b3c1bd412f8452150202cd4610549010e02c8403083617f402185f908b60f84ac186490b7622740d08896811350ec66388a4808717f402c89bd008609343c7404380b2106c2fe89bd108e010c20188b1034211841f08089095e240a044c0890bfa26f402c841908ea0552044c0590f6e160a021c5fd008501662fe804300b206542fe89bd04f901660ca812f0bfa181402c808908b611fc4489167042902261298088842b460c057408988b6240c0444195825e18142fe80590efa26f430085b9000217e4386801d1ada0c0411a8195113a229436c8351120602d20cac6490aee45aa097c5fd00b21df44de812f0c0216e400085f90e1a00742bb88951ada1924180916a825f17f44de84f300b21194097878f08a2240c41b827d031b50ec164891f00c635d4441412f937a17f430288470bf2167208ec709230502be17a858480b3180402c40898d3a087423c83eb117101662fe804301121ecc30280af0b72016418a8317062226f42fe92b10cc61e0c2fc8001023a06f42b581b504a64bc418087451c950476097809904ae47542f986310b5a390400980d70239016605785fd0cc60d6c2dc87230af61df400e8783137a022423a80010f9a19a402c86050f6604bc119852e825f0c0446d90a70dd61fd43df84870f85016617685d306960c2c189860511b63b0468d800d1f963ff41c886d100b21d0c3bb891710ae09442ab95591ff102be2fe8163137a1e0c30280af008606342fc8d8104364ac48f2931b23c219a4340850d04d2065410a812f246e050c09e893d0aa1065604d8113032909a62a588c8842b0e548ec838105860c941f2854b042a040c139421b8bf20224302818d000209a410d836b0f66491c9a484fc84d3063430287830bf20224000847323ee06ec3a293490f6613f210dcd81137a17f433187830436143421783990be609ac3d985ad1c82155c9a4916d0701086e28685f30f521b5a0c6c5fd015e00dc0214131a6f60172057c6050d3a17f404485930002058c33189bd0f0609d42fc920d0436094c0bf818d0a961ea4057805d075a04c2057c593000215dc0578707220644ac2738e78826315dc3d58a6902620ecc4588269117102be26780690a6a1b7c05787e703720ab493142758f66022210dc69d0b8a116c10d9151105e224413e847e842b22c46ca88bc811317f43be8663137a1e0c3de86372996160c21c842f087a085404482750daa00642c986fd04fa360c30285990b2600047f7803714e223846c0956b263623e213ac6370f060224a65921d0bfa26f43dd860513b20e742cc82751db600040a184fd25620b0213ac8db06a61bda10ad11319f902262c1842f0872532c31b85fd137a1e0c13a87bb19fa4db40258015000202248d7821504fa564c86642758f5a0e84538827d1fdd09ce13982751d6e0ebc77a427587620af2139ceb31dd50936201841b07c226f42fc85fd108e22c428c8894848f185c00a423180960052113c6090ce619bc9bf41d78bfa0a140e141d58e361c5203ec07d000104062fe81d503ae118c9db869d01c20f3c3ba8613000215dc38d84c10201087e2bc800083af0bdc0eb8af3276e29ac34e80e1150e0d04061946315f9075e34e82f7276e038454381d501864f640b1833903ae217458441d784da4edc34e80e1089e1fbc20a8e7083ab0bdc0ea8285162907569db869d01c2113c3f793ed022229ea0dcc8f72186367c39890c8833b1c6c38f8aa882db002400880ae818b03145b4412783464062089c0170022044a073c581000103160b78c46804f02ec00a84030fe208fc2e98ccd0b0e01c493d81e1034605b400680e7024e46640ce8623262203140138ead028201743d493910749031606283b507ea2162093cf111fba074c70e80af0a161ea426a8fdf0ff63faa073c1271e223f740e98e1d014a039c7734127852e3b9a013c0270ba6068c0b680bb002a06e40938f5d207a33340ea858d0c1a40a407787310b6a0f2a0eac0010c361dac3dd92a503aa29e424588f883ab0f2c8e883a4824f02ec00a81a3004e06e42e987f1024e00040ea81c3199a) (ReplayFast.packedGroup 6 0x9cc14d9002827714f4293412b8c0a0bc2084c0050975037e814900f04ea09440d29030805f0b2438e948f1262459c8e084670e0a544450a82e70fe61f14324802f0e8e042202cc0590425034e7fd8e2b03a23d5a040c0030c261fbc1a680810b1e07cc63a85fd06461cb4304812b027a037c069857509761ac43e040d3927a0b5ca0f80d2825719542c788750aa61adc24440818276000c24c870d069a0d3c3ff866108de49141dc860905ee010c66d821b0c26020419284ff088e08ec25a81d90286185c34e87a502550766383805703b22e3209dc7070006184c040834d04561cb414b91310276338a115c71f0101086e00185fd0006184c04083250e3e0a5c081821b0002091417f886312021cea10dc0810006184c14b845f07060204081834f0006454c1818bb503e62eb20ecc29702061194164821327962194434851f0a42470433a87f3116e50fc30182e506c60d842b6802f173608b426140d389960172040c081019b17f400140818006184c1a7834d064a03345c38001010207cc5f39019052e1cfa040c34d069e03345c380030c26076457c80810e0e2f6c07380d316a2113c9d982f7027a050439690191cf5034e0698ea1027a38a20ecc6170005033600186170006184c1a68325019a1a7408081f315be2bf40dac6510e360a5c8b540cd80060d3c1a680cd036a086c0ec86091709086e0f987ff05ee18245ec8bc7169e2ef4326873883b3000c1a681d90c122f8a0ecc0030c2600043f7834d0e5a1c6c89d82d7227106d61a680031a4e0b045e187ff05ee2ee422a8b4a819b000c30987ef069e0d342268691082a0ee40da81c3092610e40ec87570ed6086c0668b8b0bbe2e0210dcb850002068c7d440cd8006184c0408001069e06d406681430b1e1c1c74041d983b21eea066c0030fde0c8c2cf8649089a105424984390c260d3c1a687cb124a232c32591890b7a058c00f825d074e03345a64173844a0fcc0b9875f101219fa0ecc5131a1506d6001844d0fde105424984390f5a16a20cdc6090c26507a0c6cccd2abe120207dc1c3199a49ec47340cda7224dd428788748113098c0cd8cca80fb01f4705406381020762013c56f0b2208aa010c619124e241414c4003804e19244b680af0006018c01386490f92249c42f802105f60224176943f07be0d3c382830b09de525c3c640898006018c01082fb015e009c32487c9124e22d4033883707be086a010c0af004e19243e48929100e249c42f87071a5e000c0318369064a0c3c03384f3036a11c42288d71080600841db4063864a000c01380af0626022403184651b75018e38382c908ca20dc32487050f92018c278891f124a249c11188831196217c1ae9497287e1e3c061845129121a7406683e1031a0e8402181630eae462442640cd91620684021832081130c4c0578027000602241a584f30b2e22fc3248351019a161407d88c8811302bc1898027064a022441b87bf0c921f2449389050632236c30c80e704550c660138313015e1c1c04486490f92247c8ab88b1106e0c6434e81a10642010ca2984f08643070c7c187b71f59022618980af004e02240014319815e1c1c01385b10006106c30c9163003e4362044c5b106a2022446d831907d222e407d88bc8633047432280fba912186406180e7003e14c2003c2c908ca191c18a87052876018c1738715118e22b4003891f289600bc431851d11061c6407d431590be213a189c30f00cd03ee263836506ce03ea057c0af061f009c324826184c21f22057c0270c9225b403384f3004e02bc3c791831252201c0da8927120a0d2c08e83250c320a62171c5630ab2469214cc297045700043a041b58f1e222442340af806e000a013c003004e0d3c0da80af112a00dc18740af804e0d2c115834f00062894057878f230609866a5891e815f009c1a5845b0006289412480ae836b009c1a7834b00060c940da8a25045634143e4892710be50fc4b683de836b222c14c88a4834b55dc80e411d8f7e0d4434b4027804e010c08e80670bf20c4208ec02700060c942fc86050086225436c887f113a11741fa847b111e457c8ab921b2342341c44b876f033e100c0da82f51115009e08e8027000606943088895112e1b6418783e9209202220d2c11d004e238c0e188db034a3d2a08ec0030772019c0018415089a009c2328311144a1dac30882e304460e841ae8261023a1e32130c8e30eb1009e0018027080a019c1858311144a0982188c87f1ebe1c14452944503290c2e3f5869284c311341b484030ed6184413083a10726088c3c282e3894e1e3442d8a14804f000c1b48403064a0d4c1718471016a2254426878f2306184448f88471b6a009c35a84f0816b100c1878611016a116c185430f86a21d82185c6512b0102d63fc80b50d2d0b8e0018325144a0bec44a86d9113a0fd444a81ab11810b4604d84ba8583068c06a42bd89aa4c3a000c6eb00010a6e2738000852f15dc000428f89ca000213ac4e3000109ce270800084d7137c000426989ba000212dc4db0001094e26c800084a3135c000424d89d2000211ac4610859048e8ef8122816f1fac05b423384da096a114c4190bb900ae3f7802a8437193425241178086045a10ac5ef094507f61ba905c837b115c16841938cae4adc01d88f2825f31ac9ab8c4280cb00440c940438bfa)) (q (ReplayFast.packedGroup 6 0x5d68af888f193105c6064912482db08ac7124167a71242440a7416181024e0a07dc1f301f6401c128901281f709d4134900280f33fcc7f882531fed008603c809d023603ec0b3802102c213ca010c15d0f7e460c19d802082cf010c08d884d013a203c0b3889502ea2fb20b3c61100f103ee08d820900f2184431340b5816a027203cc09d00f202d63c3801480f3059c05a87cd02aa010c03c809d02ba125407d416780f20a2404e40fba9f6224441789f107aa205203cc0b50412000c021809d0a4a100c03c8669047e047412f8ccd038249ec07d815f02ce078418095bf1fba3c447da83f502de0e6c9c883b50b4222520b3c78508e61f8c8fe83cb26320b7c0b6850b0a2215d205ac7cd02aa027402183510169046e1a8809c81f3194410340b589e621341879250813b008c04e80b5035a005205ac003004602743c787f1067e3fba04ec0230f1e010c435809d03ea1fe204ec0230f1e046c3b180f9117a08240b38585013a1a5c19b804310d6000c15180b50c92167c3e4941d124e146c482876d082e0a620b3c11b0ec603e445e8161847e067c02c411b82c2046c00a416180461e3c19f800302ce010c0b0416786ea008c3c7886b03f63f3c3fc416180461fc411b90cd2362433a08dc023195e1e3a07cc0230f1e03e41f187630412008c3c780f907c61d8c1f4869707d61fe41f0833f0756000c0508611032a1f2448f892722be217c482811b0b0a04ec0788107020a53740be886b02c2415a09dc0a1290a05142b780c3042d046e308819504c103e6011878f067e115ca0b819500461e3c22b957d111e457c90d811a8083183414b402381f2005409d8585004622f4020876328821fe40d0846d000629443f5878d046e495a020c0f9002a000c01188bd00821fe41b6878d23e61c6c4358a5f0bf60652020c023117a0d7c07c801502761614230846d00061dc40e583e70342010490d8293107620f4420886d0fe621e449b82c7059a0b2c1de82430da20c6c0b3870d0d2e523c20f878d0fd6010c0e18f8682cf0f9c1af8225070e092c1c2848502e2059c21f413b81f20054001813b27a20c4c7f7413b82761d8c01188bd0fd638d43c6413b81f20054001844d082a123c237878d00460c1445e40f983ce012a068d0e721aa094c86e402da4461eea011c023005a16140338405041200543b1804b0fd6102409d834507e63f72016c02d009645c415a402d802a000c18c82c9065a119401640238ff2101c0118003080a4e0c2c2876308ca0cb40688fdc8047008c00a804b01f216143d881e480471a5c1198015054a008c1aa42a58d2e08cc19d840704121d8c11282a50ebe18443b04233880e000c20293830466193c3b14319a29a1d8a189c3270d2d01de03b823b108d04b60d1857f02590c2e18581cb11c60684189816f0bf2225a189d0e50617068445e42ff85fe1fe444e9525103d0bfe21482ff061622ec22a8762861710a433282ffa1ca1d82109d0b7217e096c72a41f3a0224014129901e815f39fc12d911a805700ac0578101038a1c6c08884ab14ed00ae05781010d3a07cc054871b291e24c449a916710ce084c015918315bd02be05788010d3a04a400a94450ff2515c0e2412982220712057c0af229a07140948935120a0bfc4648405002a1c6c1a08cb285ff24c48b3869d22e20054a2291830ff102be34e80af00ce03e607c80148253207c204869d292623240338405002a04a43fa8339044a3ed4446889d0ebe0a967da93b920d24f248558e53052a4312094d493119204a417f82a502021a741e781f3038602a42028af9077e2b92152c2a50fde0bfe17f8015033e03dc32081c485ff067c17f81c2854b067c0e1846b0616012c00a8081122a10143fc88c9054a0c3e984883a8617184c18780c927620a5c0cf81c3062610142db830b0d3a163c3f6872d09ea445a185c2970616242477b4313861e03249d882970b9e1fbc2cc870100290c3e06493b120390c2e2cc82ff82aa1014484864085f7195433c83231b4221d4024819a85e30cb419f8af485cb1ab402e41c78f9a07160548155022f19843f4869d18ea010c1e78613022e1fa410c41bd81923e6a0aac0a900f223240aa82e5002905564648465000605543f5846f122a1fe448481c482ab23244238329037a055440f41bd8d3a0d4401b87f880f31a741788079108e0d443fc80370d3a0cfc22d800308ea010c402881f037a20040ae87f50c9e0fbc4468849113906f622d835f07c606f437682c7038e223a03cc2f100061fac03c93d10fe90bc600a849d002a32bc42342e5809654e43f588468433032480e4181819242fa054c2e5164202a46578a8681530b94590845b015206041a88ae883030b945908af30d3a1ff407083071ed22c240b1941b11224704437866a81530b94590845b015236ec59a40a985ca2c841a88ae90ffa1a746578a870b1e03841838f691612060410c80a915f90b961728afd020611943fe8101038a2ba2172c7fd05ca00ac54342e58ffa04043c38ae885af4d5c57042c1885e4b5a122c001218d08ee03b88b107ce203a116c33f068229f209dc697296e1e3201cc039079d04c620e81310af902f605e813a8457407c14d900483b30b0c16288ff26f606960d281d884370b0c098c2c511fe04c20ecce211c4e094c71141a5834a401c12d9012834b) (q (ReplayFast.packedGroup 6 0x2adc22d8477111e53ec23f83f515320bcc844418b8316091c34e418b802a06ac56987ff156e1794546818b05ee2afa0d5c01503562afc6e482af159906ae00a827908d200540d18a190b162adc1428a8c83172a3401cc0430072121c34e4185808a053a0b9cd8125cd051e0818aa0828742fc12990b68283000c059413d85da0cd4472872d0f9d04ce90f8d8c822f045c054412f912a349c407411787e22032089c0430359029e0538014807700ec81040f9a14a392413990a681df1c54112880c81d31e1c04e40db856e0aa418d40cd84ee0a0c82640bf8daa1bd49e793270f42010200bc5fd0cde19cc9a2801702be56a2057c0af01731ecc81c40af941a1444804902b04a6405204dc0af220d0206014951b267d01d605f80b90aa901ce66692be80c7239486740419eda0cac223403b807609441358e68807743ec1478e72804f19dc07d401b800600ec9f180270076010403a80730036499c0314075850e00ea013c03b0082009c6328303050e2f9a00dc00304da006c327407398123d7c5df4063975a3d7c5c3403b804e00ec6258041187e1c6c3ae8c4a808300eca2280e10006163c0a580f1006e2fec0138c4b08d21c9c8a98041188500ee01d858f067e000c3838fe680771824013800300e6540407082b1006e081c0a7803b0c26185c3ce87b724ea1b2403a806308ee37240974075838a0a5ca5a40738c26000c1fb807300ea0cfc01381b518c901d6073801f0e0e440a039cc5d067e039c38390c080c730446798bee804f195c0c582f700c6009c61f40638e0e000c03140278c9a009c17b8617022e18243ff8c430c4a3062013c70705ee000c0138bfb00c70cfc39440278e0e0bdc00180270fbe30fa013c18525d1000e0748027019a02040398c4300c601d400180db1896026c3ff8bfb0d1e306206dc027019a0204039829f188501ce001806301f24ba4099814100e600dc22d80750cae03340138081064a044c1a98a5908fe223c448915f22ae459c0ed8d072436523c8d0819f0e1a1dbc25c80ef01b630a2089c00300c603e49748141006e01d406683250696116c32b8a5908fe223c448915f22ae459c0ed8d07024e523a07cc0cd004e03e4089813d069628a45df413d819a009c03a81f901b5044e03a8dc901f30c9422d80cd004e000c03186570102087462e858f14b204ba031c06308b60924066802701f20d2c3cf40f980c6009c0668b7500ea2d1c1fa80da80c7009c066808116ca009c0668081188601d4444882d22be000c30980f91896486c60c8113069611c45d0806307c20fcc24d8bfa82270c941a98bcd081a0b2438e89fc81f3000c01380cd0102310c03a8889105a457c3ff921b183103be1fa83eb1735036e324899c81ab388413a8e26818b38141348e00815b0314056828f04ea3972062d0d51cb60a6c87340ad9cae093486b40a59f3a0a3c7c640738cae1b4a013c0ad0006184c3048027014a1c1c03a81a30ba601cc0e58f55199a31ec077890c80e701d40e5800304ba1d540bf8f5500e60782056c0030c261824052870700ea068c2e981cb028642447aa9021201233349548275056e40aa052c0e90006009c01b80750ba6072c06280a5015a24f430995ad23c6360421d40198c260062062c5d3018a000c2c7813d0aa221d430984a90a4641d407d40c58ba6029400180ad0d02184c64384ba815b184c26540a5815a009c01b80a500ea068c040870d03ca495c5b480c521c902b60018613004e00dc03a832502ea029403a81a3010202b407c859b0192405a056c22116d100662a88875127a0e5c29184cb05ca0062052c0030cc21fa463a87070ba601d40e580030ffe070c0d18f548137000c32b92e902822962013c0750346174c1928175004e026c05280810d9a02b41b99256815b01d404082090b162da2052c0750396020400187ff01d2070c0cb80ad1e11026e013832500ea05d40d185d301aa000c32b808106a61c1c49e858f01c20ac452c939d06e6026c05282b7099e29e47d38f9904d23e8204dc0750006051c0e58113013635f206ac0030102009c1a980750346174c0e580e901b619843f487ff0c2631d41e481c301aa0fdc7cb8e1504b63e3a06dc081004e0c9403a817506e61cb481940d5800604f40a182b7256e29e47cf8fa504ea09a47c78c9d1f2d009e1928075000605d430481730696020406d8bf9171e192403a80810006195c0d183250f92249c482802714b203545ff40db8696000c0b9865703fe020403a81a30ba6072c0d58b9f042e089406d82070562066493d87b71ec5036e04080030e0e036c840891f0fd2455c38941ab9a4e01d20b9c34b064a020403a80e9035608ac5ab8b4102e62d8a115c08100ea02b40d18003258e4544234846110620824465867f188e1ffc60b41abaaca06ac41d83f507e220bc59f88891725085e5fc83f3173d082603a808100062d5c5ff87ff01d22fac22a8bf883cb01d4192817582ea55920dac297282503a6304800280eb000c30b808100ea03a457081c50006184c19281b481d301d404080030bfa2c743048b1b0b3e079418382b101d22c0203ac0750389081e2c782b101c20bea0fac1f504a209ac73641f59cea0a3c87f41f3a2560a3c74041e784ea0a6c73c41e58ab6000a0f0ce292012096c80a41959c62403c12d901c82fb3a24892825b221d) (ReplayFast.packedGroup 6 0x414c0e58023262200a470b8f871f3601540408fb1010a3eb2027c33f021a22c2014c09320a600a47448033024a01b2014c093006601b423a80db054e00a408c90f08053024c06d806d04ae04440e48159006604a423a826d0396008c0278055005202047a080851e85013e0498111006601b4988847501b609b40e58083009e0c5c07f408388ea008c0409129010a4492014c37d0052072c01180831022220419f83fa825301b401987b30046005400190cd024b11d408cd55901ff1e843f04085aab216ca036c09320a61b6c37491cb23ae09f4038806d010a02743d9827d0046005400190bf1de2157448d40db8066024c82986db19d64b8c451830100e2021402180da810b072c0118015000605340a280e10a0a1c1c85a90bb1ca23de486680850f3640da06dc30100460054001811b116221340d78f790a6e1c1a04fc023002a07ec0b540958046005400187e50c9e2052049c023002a027c3d993d101fe1ecc049847104fa02ea049c095013e0ae40118015014203fc08c87b30dde1bc4049811305aa036caac903882331e14239804302320f6a07fc7b3012a008c00a809f01421bbc15c86f10006049401987cd0086071405a88e3038609f47c3847501fe342411d41258f66008c00a93d1013d04661eb836f2689033601087f0813f1ecc01180150006027c06687b9215d027e0118015022e000c09493fd0f42027c09284490086046447181c32ab23eb2092c125013904a604f809d022e1fac092c33b0251033604f809d022e025406687b3024904a638a81d5095504961f0891900460054ac581251f7a1cd48409559210504961708da6819b0334356893d0dea145404a40cd812a2464011801500063ed404f809d022e433484587a70f361fac13890cb206e1c5435487430da20ec43288a5f0e0a1c3c127409f822e025448c8023002a000ca22844f0e0e4fcc04f83e101661de451b87a70f36498c81b80cd1f6a422c1d88168819b0cb406687d2813f008c08b8015288a1c1c04a8919024a0cb409487b50d2a4284840826f013d04a601180150ef24194849826f0fa504960118015000643343da90a8822f0c0408ac7b30175044e0118015000609fa081c09d006602e60219183123e457c1a888e8813f107c3e940958f72027c0818023002a000c04a82bb01721ab43778023002a000c9b29393072e1bec07f849f0065027e0818023002a000c13f810300460054001809501721c1c13e85370de6010c0bc809f029e150c065c7b30425027e2a3854901c9025605c86ad0196008c00a8003013e1c1c49e811d012a1bd204fc023002a000c05980cb013e008c00a867b0fa61de4202809d28ae1f0a088c0430065040e011801500064cd2074c32d117d03963d9809a8197008c00a80030f661ee409240998872342a049c77f2a6101ee22d87fd01261c541fa847d1122459c4f8884b05ea13140198023002a000c04c833702360394077807b0351024e01982f5098a11c412a809307fe0b6c92540938ffa116c01180150006045c23e89f1111e212c8af8cb501e2347201bc0cb0fa900ce088803700664d5c456403380461fc401b80150006040c019814711ca0ccc27b9477098900ce01b810301d2008c00a80330142024c3f88003067e3bc48668107127a134c85f86190191024e01180150006212c13d94b528ae21842b780930139040e019803701d2008c00a80f10226212c08184f7296a15bca4241138f2e00da019c0230fe200dc00a80030066044c50583e90e2a07543ba90cf1e4a4342089c113006d00ce42580330fc9044e8f9873c806f22c4278803728ae027201bc03702231814074403789e222c40118015109a044444a86490ea2061c41b875f006e203a088c023002a03a445884f10ef61d4441b40e981d213c438d80e9108e040492b84f080c3030432e80e1120600f420c817f01220182074c33f01d104060d088b081ef008c00a8003047205ac7da40e98fe202ee011801500063fba05ac023002a000c47186e6813350ec2774077a84e13c2030c0030586026405a404ba0c600fe001803f0309008e011812901d20d04030804b022a01dc3f58421146e11b408780f70e5a2394777407b911a3ed2030c04b022a01843f84023822a008c03081ac804703a401181cb00ce01ec47181c306823d22011c023022603a403dc0670ccd008e08880bb0086203445683e700460d1c27840238222010c08a82310176203445683e703422374656813d0b1620fc07b857f098a008c40e807b14d61c52065c8d50db1019e0338077020204543f785fd03ae275c1e7407780ce0454100406780ce45c405d807705da045411880cb064a043c3f58ec1059e203207ad5a51de649d2023c2bb0586011ca5940cb891a08c205ac257002501de07a806680c302d400a83410f9a0054155815500860f3c0ba87cd002a02ec15581550462010c1e780cb00ee01843e682ab02aa04b42bf80f729fe030c41f8203103a10c403d86cf0f7d01de0d1807703861a6a0a3c72d00c5029e8d481b8813707d404d403983162ab401c8abf014e0ee456940a7814e2adc00a91f304f1029e0c58aad0072029c55f403980720d445464039802a051c56987ff00722ada0a3c18b155a0054a56869d19e62adc1b484030356457c6da8c8308e2051a0d5c18b155a0054a56869d19e6)))) (q (q (ReplayFast.packedGroup 6 0x439448f80cf02ca05bc07e401f8046007400a800308de1fac48a8a51013a206c2a04007804600540019445000e007c1e384c4803f18fc2cb400780460054001844f27e65114383832d219a1fac00388b909de1a9c01740078046005400194450e0e0cb486687eb089e4fcc0038f5f1159001e011801500065114383832d219a1fac22793f3003a072c014831503423de49518037144a105400f83110d020ddc0034037865a0b2400e81cb01ea030c173401f8046005400194450e0e43343f5801d0396113c9f98137144a0c4425e90b50c02007a010c037003a072c021804f006e0084021801d14aa36144478891033e068c8e09167047e13dc3e282d91029008601b802308ee01340218021003a005422d95851b0a22440d191672876560c430864901c22304662815d111a0252026c01d03960134027c8e31b0901360218037867e00740e58477229601ea00ec023002a000c026801d108e00dc19f81c50f9a0b4a01bc01d009a211c19f81c50f9a008c00a80030fe246a48d790cc803b013400e80290046005400180550ef641240c1865d01c20ac4043817b006e016c0a28621041e111c25d804f048201d415f404f8602013a02dc023002a0ac40bd80e10cba025c03280c1041e229a01bc01d0046005402a82b102f6000c07080870cba060c824877b009a016c0f1830101ee008c00a80030472116c014814500c618841f0840f08f6526444888cd22ce00da032c2b102f6060c047813901c5018e1808023002a000c11c8029028a188413f80430b4e025407c80c90c3e1c7c85e405b804600540018087005202842118145058a0b0c31095690dba4dec03a405580460054001802900aa1c1c17e81b880ab008c383801500063f9c026830104fa108c0148023002a0964050800305863b7417e9484809f00a401180150006430c728829b2169013600e8023002a511434e8023002a1084001836d0c3218142278023002a522ca22892f00063b84026806301e501360148023002a000c05085930261007604e802900460054001801d009a103c02780cd0042015402d825904fd016e0148023002a000c08e83010242431c00082950146395202ad183123e455c03b404f881e02740148023002a000c202836d02c2013c40684c50e56129c38a82232999013e3288023002a000c1b6840501b9013600e809d004600540e28651009a101438288c8809b02743288029019a40c405d873314bd0076026801d038a00ac3e68032803b02740148023002a000c02a842301420b0c162824304460074081836d009e03a419694570989013e25384f7117e1314159842b27e1007602a809d00b601940118015003a07ec02d884d101e008c00a9183123e24a48af880729ba03c40c480c327a623ba00ec055013a016c032806d067e016c011801500060284014806d009e08a42308651006611d421182c304ae0b141118243109a460c48f89271252457c43b885f100e5374078818901860ba40fb82c70856058c18f83c103d2415c00e876f02be4a52036c023002a000c02d842306a221348c1891f124e457c42f890529ba03c409d4065813a0d44458405b80460054001836d0ca2016ca3888ac80b7008c00a800306da016ca2b884a80b7008c00a800306da5104650880d2306247c494915f100e5374078818901864f4c308887e80ab027401180150006015402d806506da510403f806d0052008c00a80030f8622ec1e195750c9d01b63088ca100d901fe0148023002a000c04a87e52aea0f0a036c0ef0e2a2034102887e80cb027432886110602046c44a88b1109a167c23081af2306247c8af888705c6084202dc023002a0f84210841b03f6184406b40558046005402a84210836016a02ac10300aa00a4011801500064ff403283c31c7e11348ce80a3011e10e497884f880cb09940448681089a46743d4809880ab02740118015000604741b6805480c700a401180150006018c13282630d0224f4002823d0515018e0148023002a000c031404d8c0a0132031ccfb1c7e028c65b80012136430c13b90ec80ab1f4c1df8714809b02740e29457100100a602a804d006600a402188e303861ecc7ae404d809a024c12a805504fa045202ac7b3009a008c9e88014809b00a404986db004600540018117009a11ac20280b70812563c1338d65146e015403287b3071a1cb4175806280ab24743cd8ec4809b045c0498023002a000c9e68ceb08da28ec02a807f00990156011801500061ab4ae38702809b024c36d88a3000a41cc038802900460054001880b05021ecc1858f5c80531864014860500460054049804d00da09549888105080a1b6c00180550dea06cc35880970602032a036c04d0052103c04995050c321bc43d9861105a2008c00a80030166181404988ff125a01b2026c0930052103c0268023002a1b6c4788619000605140a685050c0a4c443d980b300db09f4109404d809a186402ac09300521814988825500460054202800323fe1e843388301012a1ecc0c0404d8052103c30c80930052181412a8023002a101436d80030dea47fc1808fb503ba501c04f81b702a6164c0a540298f66008c00a802900064ff2014c09320a6036c14e81110252013c3d98029262238f47b79077009a1bc4379825b255641ba014c1110252013c019806d08ea024c06d82a704da) (ReplayFast.packedGroup 6 0x209c11792d303620dd479d81511fb501de00e806da3c601b4265406f80ea01dc04791e300db1a04084406b8d3a01dc095400780b201fc29c800701ca1784032d1e309960044aad4047849a440c02d910e8083010413482751e59010679b82511e61009e0628e02802f000406d401584e609a4701400780de01fc2e180e480030074026806d000e005400080a300ca000c00b81eb00aa021404680cb24b2482c01381390552030c160815b012a0392013c0150146032c042806d000e00040018145004e1ee402340279dba0c5c04c872c802f028c00180171b021b0c03680150082022c03284b5015e001c00a86e500ca028c001814509f6016c3d080310122030200bc0150086001c03280a30006009c00b814509f601ac361805900fe016c3dc87a101ca03a4048c09d2355005e00a806d000e000437280650146000c04886c3002d009e0368007002a01040458065096a02bc3dc818e802b00540328706802b016c00a806d00ca010425a903302fa449409c85cc802b001c051800320aa4bf40a24007800e005402d9136800f019429a800700da019402084b50116009c00a80ef227100560368065008212d40018015004e14d4045800702861ccc071408b80ca022a00ac06d017a02bc02d801501c102f6001805b22761ccc8664041808246a402d80bd0d0201b40739139226e04d400380ef81c2448c09c85651e01039e001805b0d0201b40738733219a04d4003814281cf01048d4805b0d0201b489d8135000e038e8888253224d02f6356805b0006028c359897e80c7065c0c7404180c6010405e806d0f42019402683a90f4a010c0719091241a063a071c06d032102f60368958802b028c0368014800f028c0368006814701fc02c806d014602f434580e30062132a071c05b027e038c036819481c3038489190ff053639d2051c0310146038c09f806d2aee016c0ca40a381ce18d431980e3027e01b40d293790996478c3468011003a16ba04ec09d01464baa070c0e104a609cc73640e9803a00c431a8633018249040c740e781ca016c69f40e380ca01b44759389008a1a0c03780bd00fe170c07180e5806618ea071c1eb034e2742070ce8504b6443206ecf9104a23e8a06dc29720510366222869c819f033c79c40d79f1209a47c640cd9c22383413a8e12804f14d4066850100621ecc1848026819b033400f805b003a1ecc6fa816c819b016c00185350d9603343d98026819f3cd41298f2e819b00fc99940bf8006208c0bc814c800302fc00040418082000200dc01b0001032e9748000804f009c0004017802e000200cc019000103260cd8000818f075c00040c383260002060c227000102ee0f8800081730a4400040b7850a000205ac323000102a612e800081470cac00040a185ee000204fca59000102767b6800081331ffc000409799b6000204acc8f0001024e9ec8000811f1854000408da7660002044d3b70001021e97a8000810b4adc000408389320002040c65f000101fe337800080f717d400040778c16000203ac5ff000101be329800080db164400040658b1e0002031c7e90001018633c800080b719dc00040598ce6000202ac6570001013e32a8000809b185c0004043838e0004021828700020134054869d0b1e000c8ae82d701c2538a026d4a10151010e27a872d00063fa481e82f1007b1fbc0004039807200f473e82751d0500f614d828f225900e68858e6b049a441201bc613000100ce0008613011900c62fe8000805f039402e402983460f3a011cdf3000100867c58f9304a63e7200fc21f01ce00e200ec6090001005636f8007a3c2000c034806e8003000404e8021006600c4003802f006e02e42784007806600c40008007003a072c0148023002a000c202846d083e01343f5935300860f1421988e30386007c0918fad1f523e6c39987370c1a3ebc7d1825304e649dcac58e6c8067001c0118015007a1014019804d80020074185809d11ba0c3c106403d8002027405d87f1019a02e2019c01d03961fac02180b48063000404e8007003a008c00a8301080a460c48f915f0676486c3e14001804600540008003000e11b451b87b70d2900060009421008600840009421106e00cc3df864d0a3615cca1d8927116a14cc063940f006224a44428707108a21342d285a3007a0b7402686a30e66042c0ab404d800e00740e58029004600540ae8148807b001c00e81cb00460054001815d026d00ce32680210a3615cca1d8927116a14cca078031120a24a4442891f108a0cec14c921123921c5c3888043109a530c2d1843705790006011801501c20084003801d039600a400180330fe2010c42681a3007a0c7406480010f7e018401b880f1162070c11a8f7705ba3a52000c021109a0cec000403d80460054070865d000e0304010801d00061834097867d007900060038029004600540018001063a032485c403380460054070865d000e03040108029000600cc3df830103fa203c01e810701b20912019c021000e00740e58029004600540308037006604040dd8cf7008618340e1884d099606f201bc021000e008c00a800302ba103430384f1052e11a48a980f10881007e0038021003a072c01180150c4e101417f40078042007400384f30226010c42681a300b1001e514801f098a00bc003809c805f00748c186511b4e)) (q (ReplayFast.packedGroup 6 0x2a00dc049001500660058009006e00c400e801100ae01fc02c803319ea003a00bc0c102b651f40164011801600c4254400b806e00240058023002e00443d9803a802f004401b800900461ecc04d8011009a1a7400c87b30046002c01b801d002e05cc00f85708033013434e80310346006c1e740118046002401b80fa8017008c02680370062002c0398009006e03ec3d98037002d002e01b802f0013008400c80370062013400e80270002016c00583cf007a004400487a1001a00fe19e8f5c80231a74848818e8013009c019805900fe016c0108031003a14e431d8011001216bca3e874f0f7500460138033004201fc02c85390c7600740268031006e00f400580150002016c25d917b0d0a1eec2d7876f002202ac0c781c50d4208b441a403d8066016403f8ccd097612dc342853900a500ae0e2877514f5009e0268015005600c41e78037003200749bd803f0f661e7401e8ccd0386009c95f863906ae076201ec00d007a176414b9010807f00ac01883cf003200dc10c403d9e9e3d4c1348f508057000c01b801d02ce013c04f803f283e011402580a6804300840268d37006e00749bd8031038610d4221839f19ea33746878aff1a3500860f6843d088600c4026802b038201c401083d6805710f422183d900431e7469f40198062007401b806c802b00dc018801d002a01b4028803d0282008400c8063006e00ac02b4051802a012601880372aed00ae01e8141009a00c4014802a802b00f40a0802100c600dc04d803d0282008400c804d006200ac00a85090719005601b801d26f600f40a080210032018c026803100560054024936d09761eec02880b70142144a028c197248e11346ee404180ae0f6c1c5403b81ba3e6a010c08700c200dc02680b10032018c018802b003a0d2415b8021007601ec254806a807701540424021806e013405882ad056e0d2400c8063007a00c4015801d089a0f3c01d8055011202840338133237e0bbc0d1819d00d21cb47d4802104d23e6201dc031006e013405882b7003a05cc254801900c60134018802b006e00746b69239008200ec0e78051004209d41288f9480c3013401e8019006e0184058406b832e010401d80ed039e087c010406181660a8403a4019807a01340188037003233340e1844b0b924afa00cc04d018e018c01e80370062007405a80b300f2000c0cb8025009e063400c80610aa5018e0188063009a070c666807d086a10bc21880c7003a01e40cb803700ee016403f802b00d60f5c3d0821501ca01bc29c80b880d7018c018804d007a02cc01b807700d62a54003406b80c600c4026801d006e00f403b95ad00d501f6031803d006201349f681c280d701ac01b81a4804700040114079807a00c40268691038501de000807280c700f40268031005600dc00e8077016600042368349289a124c058844d00c501de00080370b2a0164026803100560074040807701420ee40418781032e4b24223953b031e48e4105855480ef02043cc8031006e1b8c3d0803d01660164000804d0056007403e80b1055a0a8407591bf00ea01ec03c8077010b024c22781990265020601e80b300020134018802b006e025c03e80b1054201d4040407d8e5a034c093807d0339020604b8001006e165401e80b30066016403f804d006200ac05882b7054212a407587bb00f601e403b81eb0126022429e9223018101de0008037009a00740b9807680f31cb40878079039e3d1c17c8eae80ef00c41e7804d00ee00aa03dc03d0062007491c92af0d0a1a0422387bb01061e4a03bc1a31e1101d61bf954680df063cad681a480a301043ca81cf01ad0056028801480d733340e183d322f61eea028c0511a4a07340e9826b1efd014600a80511a4a073c70982691c1d009e018806a802b009c00a8f3704d63ce2035c04d00be227c0358006804b1a7400f80251c4901ae02f8061999a032200ac027002a093479a405f80be077c22585eb01f5010602080ce80bf56b402e4057819a029414d824d1f15014672d8e5904d2397201dc0d10076094413a90de808f0004001821a808b000401f84ba8077435c13490d2804b3c640e98ff4800f011c003802500760074900804f20c601146d080610f66011e0128007008e39cc73c82691d01011e023824d04d64472023d12b04e64452012c00700b600040188171079d002e019805900fe4dbc02485cb0a8a14e428180e50d0a002c0ad80750b5d002e024815b11e63902003c085000e002c012805b1d11009614d902a8017021400381e703e5001e03b804700be0144958808b00d6001c136939100ad001e958909b1a5e01bcad689591f4a40dc1dd800b10a2214c8f48827000e174c04085e100f64b4c29f937b1e7e3aa483c89d3004a1a7c340822f23c20dd40cc400792b240dc958909b2b5a3e940058855102634bc003912b00da31f42e58eff1e7e047c639406b80d6022e0239109010b00c4abb4077a0120c3405d800523c21a0403d84b480bf37946dc86b100bd01ae358957723ca001403d84ba808f011c028ce69006201da023c24d008e0144035830d1a5e001c03685cb1e760734ad68f9e80d701441268d2f0bd601ac003902080d74dbc21d4051849a34bc035800700de01dc2e9807b0bd217ac9bd90371f3e3ef4ab892b100a21a9414690990776002c428885323d2) (q (ReplayFast.packedGroup 4 0x401883cf006e000c3db8218800700dc004800b00b600540c8800b000600c401b8009002a006400b853d002200041e7805b009a007447f84a92b5a478c63e86e31b020f6c006818f006a00aa00ccd2b1a3e094c14d8d23095231da00bc0150006002c03f805b009e002401b8031003a0394032819080230064001800b00b607ac00a8001001200dc018804d003a005c29e808d08a205dc00881a48033002c02d8015001200dc018801d015205dc0c84017801601fc001804f01ca0054019805b0062007400b40158f4200c401b800b2aee00041e7805b00120134006819500e600fa008c19925cd002e005803700621ecc00480de8017002401b800b00ba56b402b8011006e00c4004800b009a006400a805700ba23fc05686e300720f6c1d99229195e2c2a00cc03700620024005804d003a011c02f80430022015a005c009006e00c425480fa8007002401b8031009a1a7400580210032000c02c801f0952004605681d101aa3892001c00b006212a4001807f0066008400c800b009a1a7401b8031003a003c68d81d118ed000e005803700621b8c00d8021003200dc018800b11fe013434e8009003a00440148003008e38fc0204021806e56b4005401f806e00c400589071046013400e805500b2360405f8024803300c400c80372aee) (ReplayFast.packedGroup 2 0x80030f6e1ee401b8031003a0014814903104ea093480781bf1c61001600080030f6e1ee401b9029206209a480e4001806e00c400084a9000e00740268031006e01fc02c80330002000c254800923c600142658681097601943dc853b00320392004d1e3000a003c0f781eb03da03646c080128003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33710 : (runProg 6 (evenMask 217) (s33710,get4 s33710 0) p33710).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1.H2 := by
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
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
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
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
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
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
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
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
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3954 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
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
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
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
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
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
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h15 h16 h22 h39 h56 h62 h64 h79 h80 h86 h103 h108 h120 h124 h126
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u30 := (R u62 (R u29 (R u22 Z1509 22) 29) 62)
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u45 (R u39 (R u15 Z2397 15) 39) 45)
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u62 (R u56 (R u22 Z2749 22) 56) 62)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have good : Claims4 f s33710 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3331,(R (R (R Z7443 u16 16) u64 64) u80 80),(R u1 Z3 1)⟩,⟨(R Z720 u80 80),Z4442,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1442,Z5610,Z1442,Z1442⟩,⟨(R u124 (R u108 Z2276 108) 124),Z6755,(R u124 (R u108 Z2276 108) 124),(R u124 (R u108 Z2276 108) 124)⟩⟩,⟨⟨Z161,Z3585,(R (R Z7560 u54 54) u64 64),Z161⟩,⟨Z999,Z4744,Z999,Z999⟩,⟨(R (R Z1631 u16 16) u64 64),Z5980,(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u113 Z2506 113),(R Z6869 u54 54),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u39 (R u15 Z318 15) 39),Z3826,Z7742,(R u39 (R u15 Z318 15) 39)⟩,⟨Z1172,Z4980,Z1172,Z1172⟩,⟨Z1854,Z6254,Z1854,Z1854⟩,⟨(R (R Z2781 u120 120) u126 126),(R Z7162 u64 64),(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨Z492,Z4083,Z492,Z492⟩,⟨Z1323,Z5328,Z1323,Z1323⟩,⟨(R u56 Z2042 56),Z6454,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u124 Z3030 124),Z7345,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3412,(R (R (R Z7463 u16 16) u54 54) u80 80),(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4510,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u124 Z1458 124),Z5667,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R (R (R u45 (R Z2312 u13 13) 45) u47 47) u61 61),(R (R Z6783 u16 16) u80 80),(R (R (R u45 (R Z2312 u13 13) 45) u47 47) u61 61),(R (R (R u45 (R Z2312 u13 13) 45) u47 47) u61 61)⟩⟩,⟨⟨Z184,Z3635,(R (R Z7626 u54 54) u64 64),Z184⟩,⟨Z1021,Z4817,Z1021,Z1021⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6030,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2524 49),(R (R (R Z6941 u16 16) u54 54) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z363,Z3874,Z7785,Z363⟩,⟨Z1199,Z5011,Z1199,Z1199⟩,⟨(R u45 (R u39 Z1886 39) 45),(R (R Z6312 u16 16) u80 80),(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨(R u39 Z2807 39),(R (R Z7200 u16 16) u80 80),(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨(R u15 Z518 15),Z4142,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1355,Z5367,Z1355,Z1355⟩,⟨(R u45 Z2090 45),Z6510,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u124 (R u108 Z3086 108) 124),Z7373,(R u124 (R u108 Z3086 108) 124),(R u124 (R u108 Z3086 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3465,(R (R (R Z7487 u16 16) u64 64) u80 80),(R u65 Z66 65)⟩,⟨(R Z934 u86 86),Z4564,(R Z934 u86 86),(R Z934 u86 86)⟩,⟨(R u93 Z1493 93),Z5720,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2331 45),Z6807,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z244,Z3686,(R Z7662 u54 54),Z244⟩,⟨Z1039,Z4853,Z1039,Z1039⟩,⟨(R u39 Z1770 39),(R (R Z6110 u16 16) u80 80),(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨Z2574,(R (R Z7071 u16 16) u80 80),Z2574,Z2574⟩⟩,⟨⟨Z395,Z3978,Z395,Z395⟩,⟨(R u56 (R u22 Z1217 22) 56),Z5077,(R u56 (R u22 Z1217 22) 56),(R u56 (R u22 Z1217 22) 56)⟩,⟨Z1961,(R (R (R Z6348 u16 16) u64 64) u80 80),Z1961,Z1961⟩,⟨(R (R u56 (R Z2866 u54 54) 56) u64 64),(R (R Z7286 u54 54) u64 64),(R (R u56 (R Z2866 u54 54) 56) u64 64),(R (R u56 (R Z2866 u54 54) 56) u64 64)⟩⟩,⟨⟨(R Z560 u79 79),Z4258,(R Z560 u79 79),(R Z560 u79 79)⟩,⟨Z1386,Z5516,Z1386,Z1386⟩,⟨(R Z2159 u44 44),(R Z6566 u64 64),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R (R Z7406 u16 16) u54 54) u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3534,Z7513,(R u1 Z104 1)⟩,⟨Z980,Z4670,Z980,Z980⟩,⟨(R u29 (R u15 Z1565 15) 29),Z5801,(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨(R u109 Z2411 109),Z6835,(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨Z288,Z3739,(R Z7700 u54 54),Z288⟩,⟨(R u22 Z1107 22),Z4910,(R u22 Z1107 22),(R u22 Z1107 22)⟩,⟨Z1828,Z6180,Z1828,Z1828⟩,⟨(R u113 Z2614 113),Z7092,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z455,Z4031,Z455,Z455⟩,⟨(R u29 Z1260 29),Z5138,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u39 Z1990 39),(R Z6398 u64 64),(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨(R Z2970 u60 60),Z7308,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u108 Z601 108),Z4296,(R u108 Z601 108),(R u108 Z601 108)⟩,⟨Z1413,Z5567,Z1413,Z1413⟩,⟨(R u108 Z2217 108),Z6618,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3259,(R (R Z7425 u16 16) u80 80),Z3259,Z3259⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3339,(R (R (R Z7448 u16 16) u54 54) u80 80),(R u65 Z21 65)⟩,⟨(R (R u15 (R Z745 u13 13) 15) u16 16),Z4451,(R (R u15 (R Z745 u13 13) 15) u16 16),(R (R u15 (R Z745 u13 13) 15) u16 16)⟩,⟨(R u124 Z1446 124),Z5619,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u124 (R u108 Z2280 108) 124),(R Z6763 u64 64),(R u124 (R u108 Z2280 108) 124),(R u124 (R u108 Z2280 108) 124)⟩⟩,⟨⟨Z165,Z3595,Z7572,Z165⟩,⟨Z1003,Z4754,Z1003,Z1003⟩,⟨Z1643,Z5988,Z1643,Z1643⟩,⟨(R u113 Z2510 113),(R (R Z6877 u54 54) u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R Z347 u79 79),Z3832,(R Z7754 u54 54),(R Z347 u79 79)⟩,⟨Z1177,Z4990,Z1177,Z1177⟩,⟨(R u108 Z1858 108),Z6278,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R (R Z2785 u86 86) u126 126),(R (R Z7173 u16 16) u80 80),(R (R Z2785 u86 86) u126 126),(R (R Z2785 u86 86) u126 126)⟩⟩,⟨⟨Z499,Z4094,Z499,Z499⟩,⟨(R Z1330 u30 30),Z5335,(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R u56 Z2050 56),Z6464,(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R u124 Z3035 124),Z7353,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3433,(R (R (R Z7467 u16 16) u64 64) u80 80),(R u1 Z38 1)⟩,⟨(R u22 Z896 22),Z4526,(R u22 Z896 22),(R u22 Z896 22)⟩,⟨(R u29 Z1474 29),Z5687,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2317 109),(R (R (R Z6788 u16 16) u54 54) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z188,Z3644,(R Z7638 u54 54),Z188⟩,⟨Z1025,Z4825,Z1025,Z1025⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6046,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2531 49),(R Z7022 u54 54),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z372,Z3878,(R Z7795 u64 64),Z372⟩,⟨(R u22 Z1203 22),Z5020,(R u22 Z1203 22),(R u22 Z1203 22)⟩,⟨Z1924,(R (R Z6320 u16 16) u80 80),Z1924,Z1924⟩,⟨(R Z2835 u120 120),Z7240,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R u15 Z525 15),Z4152,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1359,Z5377,Z1359,Z1359⟩,⟨(R u109 Z2110 109),Z6520,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u124 (R u108 Z3090 108) 124),(R Z7387 u64 64),(R u124 (R u108 Z3090 108) 124),(R u124 (R u108 Z3090 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3493,Z7492,(R u65 Z70 65)⟩,⟨Z943,Z4586,Z943,Z943⟩,⟨(R u93 Z1497 93),Z5738,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u62 (R u45 Z2335 45) 62),Z6818,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩⟩,⟨⟨(R u22 Z261 22),Z3708,(R Z7678 u54 54),(R u22 Z261 22)⟩,⟨(R u29 (R u22 Z1044 22) 29),Z4863,(R u29 (R u22 Z1044 22) 29),(R u29 (R u22 Z1044 22) 29)⟩,⟨Z1800,Z6122,Z1800,Z1800⟩,⟨(R u49 Z2578 49),(R (R Z7076 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z402,Z3995,Z402,Z402⟩,⟨Z1232,Z5083,Z1232,Z1232⟩,⟨Z1968,Z6356,Z1968,Z1968⟩,⟨(R u49 Z2907 49),(R (R Z7295 u16 16) u80 80),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R Z564 u79 79),Z4270,(R Z564 u79 79),(R Z564 u79 79)⟩,⟨Z1393,Z5527,Z1393,Z1393⟩,⟨(R u108 Z2176 108),Z6580,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R (R u62 (R (R (R Z3182 u30 30) u54 54) u61 61) 62) u64 64),(R (R Z7411 u16 16) u80 80),(R (R u62 (R (R (R Z3182 u30 30) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3182 u30 30) u54 54) u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3542,Z7520,(R u65 Z118 65)⟩,⟨Z986,Z4676,Z986,Z986⟩,⟨(R u29 (R u15 Z1569 15) 29),Z5838,(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨(R (R (R (R Z2458 u16 16) u44 44) u47 47) u64 64),(R Z6843 u54 54),(R (R (R (R Z2458 u16 16) u44 44) u47 47) u64 64),(R (R (R (R Z2458 u16 16) u44 44) u47 47) u64 64)⟩⟩,⟨⟨(R Z296 u86 86),Z3762,(R Z7707 u54 54),(R Z296 u86 86)⟩,⟨(R (R (R u22 Z1120 22) u30 30) u54 54),Z4920,(R (R (R u22 Z1120 22) u30 30) u54 54),(R (R (R u22 Z1120 22) u30 30) u54 54)⟩,⟨Z1837,Z6200,Z1837,Z1837⟩,⟨Z2628,Z7099,Z2628,Z2628⟩⟩,⟨⟨Z465,Z4050,Z465,Z465⟩,⟨(R u93 Z1281 93),Z5147,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R (R u39 Z1999 39) u47 47),Z6408,(R (R u39 Z1999 39) u47 47),(R (R u39 Z1999 39) u47 47)⟩,⟨(R u124 Z2987 124),Z7314,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R Z612 u80 80),Z4378,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1418,Z5580,Z1418,Z1418⟩,⟨(R u108 Z2223 108),Z6666,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u124 Z3296 124),(R (R Z7430 u16 16) u80 80),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3355,(R (R Z7453 u16 16) u80 80),(R u65 Z25 65)⟩,⟨(R (R u15 (R Z750 u13 13) 15) u47 47),Z4475,(R (R u15 (R Z750 u13 13) 15) u47 47),(R (R u15 (R Z750 u13 13) 15) u47 47)⟩,⟨Z1450,Z5642,Z1450,Z1450⟩,⟨(R u124 (R u108 Z2284 108) 124),Z6771,(R u124 (R u108 Z2284 108) 124),(R u124 (R u108 Z2284 108) 124)⟩⟩,⟨⟨Z173,Z3615,Z7582,Z173⟩,⟨Z1007,Z4762,Z1007,Z1007⟩,⟨Z1654,Z5998,Z1654,Z1654⟩,⟨(R u113 Z2514 113),(R (R Z6902 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R (R Z351 u79 79) u103 103),Z3850,(R Z7765 u64 64),(R (R Z351 u79 79) u103 103)⟩,⟨Z1181,Z4996,Z1181,Z1181⟩,⟨(R u108 Z1862 108),(R (R Z6296 u16 16) u80 80),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u56 (R u39 Z2790 39) 56),(R (R Z7190 u16 16) u80 80),(R u56 (R u39 Z2790 39) 56),(R u56 (R u39 Z2790 39) 56)⟩⟩,⟨⟨Z504,Z4103,Z504,Z504⟩,⟨Z1341,Z5342,Z1341,Z1341⟩,⟨Z2074,Z6480,Z2074,Z2074⟩,⟨Z3044,(R Z7361 u64 64),Z3044,Z3044⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3454,(R (R (R Z7478 u16 16) u64 64) u80 80),(R u1 Z42 1)⟩,⟨Z923,Z4533,Z923,Z923⟩,⟨(R u93 Z1485 93),Z5701,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2322 109),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z192,Z3671,Z7643,Z192⟩,⟨Z1031,Z4832,Z1031,Z1031⟩,⟨Z1736,Z6066,Z1736,Z1736⟩,⟨(R u113 Z2551 113),Z7054,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z380,Z3882,(R Z7808 u54 54),Z380⟩,⟨(R u56 Z1208 56),Z5028,(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨(R Z1947 u54 54),(R (R (R Z6332 u16 16) u54 54) u80 80),(R Z1947 u54 54),(R Z1947 u54 54)⟩,⟨(R u56 Z2846 56),Z7251,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z536,Z4166,Z536,Z536⟩,⟨Z1369,Z5398,Z1369,Z1369⟩,⟨Z2136,Z6538,Z2136,Z2136⟩,⟨(R u124 (R u108 Z3094 108) 124),(R Z7396 u64 64),(R u124 (R u108 Z3094 108) 124),(R u124 (R u108 Z3094 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3500,(R Z7500 u64 64),(R u1 Z90 1)⟩,⟨Z959,Z4596,Z959,Z959⟩,⟨(R u93 Z1532 93),Z5756,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u62 (R u45 Z2339 45) 62),(R Z6824 u54 54),(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩⟩,⟨⟨(R u22 Z266 22),Z3718,(R Z7687 u64 64),(R u22 Z266 22)⟩,⟨(R u29 Z1057 29),Z4871,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1815,Z6138,Z1815,Z1815⟩,⟨(R u49 Z2590 49),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z406,Z4006,Z406,Z406⟩,⟨(R Z1248 u86 86),Z5109,(R Z1248 u86 86),(R Z1248 u86 86)⟩,⟨Z1973,Z6366,Z1973,Z1973⟩,⟨(R u113 Z2933 113),(R (R Z7299 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z573,Z4278,Z573,Z573⟩,⟨Z1403,Z5541,Z1403,Z1403⟩,⟨Z2187,Z6594,Z2187,Z2187⟩,⟨(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R Z7415 u16 16) u80 80),(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R (R Z3234 u47 47) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3566,Z7533,(R u65 Z128 65)⟩,⟨Z991,Z4706,Z991,Z991⟩,⟨(R u93 Z1590 93),Z5954,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u108 Z2467 108),Z6850,(R u108 Z2467 108),(R u108 Z2467 108)⟩⟩,⟨⟨Z300,Z3773,(R (R Z7726 u54 54) u64 64),Z300⟩,⟨Z1155,Z4947,Z1155,Z1155⟩,⟨(R u108 Z1846 108),Z6220,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u124 Z2669 124),(R Z7117 u64 64),(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨Z473,Z4066,Z473,Z473⟩,⟨(R u93 Z1293 93),Z5156,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u39 Z2031 39),Z6426,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨Z3011,Z7320,Z3011,Z3011⟩⟩,⟨⟨Z671,Z4404,Z671,Z671⟩,⟨Z1425,Z5593,Z1425,Z1425⟩,⟨Z2235,(R Z6698 u64 64),Z2235,Z2235⟩,⟨(R (R Z3314 u120 120) u126 126),(R (R Z7434 u16 16) u80 80),(R (R Z3314 u120 120) u126 126),(R (R Z3314 u120 120) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3375,(R (R Z7458 u16 16) u80 80),(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4490,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u124 Z1454 124),Z5657,(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R u124 (R u108 Z2288 108) 124),(R (R Z6779 u16 16) u80 80),(R u124 (R u108 Z2288 108) 124),(R u124 (R u108 Z2288 108) 124)⟩⟩,⟨⟨Z179,Z3619,(R Z7607 u54 54),Z179⟩,⟨Z1017,Z4790,Z1017,Z1017⟩,⟨(R Z1658 u80 80),Z6014,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u113 Z2518 113),(R (R Z6935 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z356,Z3861,Z7774,Z356⟩,⟨Z1195,Z5003,Z1195,Z1195⟩,⟨Z1871,(R (R Z6304 u16 16) u80 80),Z1871,Z1871⟩,⟨(R u56 Z2794 56),(R (R Z7194 u16 16) u80 80),(R u56 Z2794 56),(R u56 Z2794 56)⟩⟩,⟨⟨Z509,Z4126,Z509,Z509⟩,⟨Z1350,Z5353,Z1350,Z1350⟩,⟨(R (R Z2081 u103 103) u120 120),(R Z6490 u64 64),(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨(R u124 (R u108 Z3081 108) 124),Z7366,(R u124 (R u108 Z3081 108) 124),(R u124 (R u108 Z3081 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3460,(R (R (R (R Z7482 u16 16) u54 54) u64 64) u80 80),(R u65 Z62 65)⟩,⟨(R Z930 u86 86),Z4550,(R Z930 u86 86),(R Z930 u86 86)⟩,⟨(R u93 Z1489 93),Z5712,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2326 109),Z6800,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3679,Z7654,(R u65 Z221 65)⟩,⟨Z1035,Z4843,Z1035,Z1035⟩,⟨Z1761,Z6094,Z1761,Z1761⟩,⟨(R u113 Z2555 113),(R Z7067 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z386,Z3886,(R Z7839 u64 64),Z386⟩,⟨(R u22 Z1213 22),Z5046,(R u22 Z1213 22),(R u22 Z1213 22)⟩,⟨Z1951,(R (R Z6340 u16 16) u80 80),Z1951,Z1951⟩,⟨(R (R u56 (R Z2862 u54 54) 56) u64 64),Z7266,(R (R u56 (R Z2862 u54 54) 56) u64 64),(R (R u56 (R Z2862 u54 54) 56) u64 64)⟩⟩,⟨⟨Z548,Z4171,Z548,Z548⟩,⟨Z1377,Z5509,Z1377,Z1377⟩,⟨Z2154,(R Z6552 u54 54),Z2154,Z2154⟩,⟨(R u124 (R u108 Z3098 108) 124),(R (R Z7401 u16 16) u80 80),(R u124 (R u108 Z3098 108) 124),(R u124 (R u108 Z3098 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3527,(R Z7507 u54 54),(R u1 Z100 1)⟩,⟨Z969,Z4604,Z969,Z969⟩,⟨(R u29 Z1555 29),Z5778,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2360 109),Z6830,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z277,Z3733,(R Z7692 u54 54),Z277⟩,⟨(R Z1091 u86 86),Z4889,(R Z1091 u86 86),(R Z1091 u86 86)⟩,⟨Z1821,Z6162,Z1821,Z1821⟩,⟨(R u113 Z2604 113),Z7085,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4016,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1252 u120 120),Z5117,(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨(R u39 Z1981 39),Z6386,(R u39 Z1981 39),(R u39 Z1981 39)⟩,⟨(R u62 Z2953 62),(R (R Z7304 u16 16) u80 80),(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨(R (R Z591 u16 16) u44 44),Z4292,(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨Z1409,Z5552,Z1409,Z1409⟩,⟨Z2209,Z6608,Z2209,Z2209⟩,⟨Z3245,(R (R Z7421 u16 16) u80 80),Z3245,Z3245⟩⟩⟩,⟨⟨⟨Z141,Z3575,(R Z7552 u54 54),Z141⟩,⟨Z995,Z4738,Z995,Z995⟩,⟨(R (R Z1627 u16 16) u30 30),(R (R Z5972 u16 16) u80 80),(R (R Z1627 u16 16) u30 30),(R (R Z1627 u16 16) u30 30)⟩,⟨(R Z2485 u80 80),(R Z6858 u54 54),(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨(R u39 Z310 39),Z3799,Z7735,(R u39 Z310 39)⟩,⟨Z1167,Z4973,Z1167,Z1167⟩,⟨Z1850,Z6238,Z1850,Z1850⟩,⟨(R u113 Z2708 113),(R Z7144 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z483,Z4075,Z483,Z483⟩,⟨Z1311,Z5178,Z1311,Z1311⟩,⟨(R u39 Z2037 39),(R Z6446 u64 64),(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨(R Z3021 u60 60),(R Z7338 u54 54),(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨Z714,Z4426,Z714,Z714⟩,⟨(R Z1437 u60 60),Z5601,(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u124 (R u108 Z2271 108) 124),(R (R Z6749 u16 16) u80 80),(R u124 (R u108 Z2271 108) 124),(R u124 (R u108 Z2271 108) 124)⟩,⟨Z3325,(R (R (R Z7439 u16 16) u54 54) u80 80),Z3325,Z3325⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3333,(R (R Z7444 u16 16) u80 80),(R u1 Z18 1)⟩,⟨(R Z721 u80 80),Z4446,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u124 Z1443 124),Z5611,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u108 Z2277 108),Z6756,(R u108 Z2277 108),(R u108 Z2277 108)⟩⟩,⟨⟨Z162,Z3589,(R Z7563 u64 64),Z162⟩,⟨Z1000,Z4745,Z1000,Z1000⟩,⟨(R (R (R Z1632 u16 16) u30 30) u64 64),Z5982,(R (R (R Z1632 u16 16) u30 30) u64 64),(R (R (R Z1632 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2507 113),Z6872,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u39 (R u15 Z320 15) 39),Z3827,(R Z7743 u54 54),(R u39 (R u15 Z320 15) 39)⟩,⟨Z1173,Z4981,Z1173,Z1173⟩,⟨(R u108 Z1855 108),Z6258,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R (R (R Z2782 u86 86) u120 120) u126 126),(R Z7163 u54 54),(R (R (R Z2782 u86 86) u120 120) u126 126),(R (R (R Z2782 u86 86) u120 120) u126 126)⟩⟩,⟨⟨Z496,Z4084,Z496,Z496⟩,⟨Z1327,Z5330,Z1327,Z1327⟩,⟨(R u56 Z2044 56),Z6458,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u124 Z3031 124),(R Z7348 u54 54),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩⟩,⟨⟨⟨Z35,Z3417,(R (R Z7464 u16 16) u80 80),Z35⟩,⟨Z883,Z4511,Z883,Z883⟩,⟨(R u124 Z1459 124),Z5671,(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨(R u109 Z2313 109),(R (R Z6784 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z185,Z3639,(R Z7629 u64 64),Z185⟩,⟨Z1022,Z4819,Z1022,Z1022⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6034,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2525 49),(R (R Z6944 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z365,Z3875,(R Z7786 u64 64),Z365⟩,⟨Z1200,Z5014,Z1200,Z1200⟩,⟨(R u109 Z1905 109),(R (R Z6314 u16 16) u80 80),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2828,(R (R (R Z7201 u16 16) u64 64) u80 80),Z2828,Z2828⟩⟩,⟨⟨(R u15 Z519 15),Z4146,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1356,Z5368,Z1356,Z1356⟩,⟨(R u45 Z2095 45),Z6512,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R u124 Z3087 124),(R Z7376 u64 64),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3467,(R (R (R Z7488 u16 16) u64 64) u80 80),(R u65 Z67 65)⟩,⟨Z936,Z4567,Z936,Z936⟩,⟨(R u93 Z1494 93),Z5732,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u62 (R u45 Z2332 45) 62),Z6812,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩⟩,⟨⟨Z247,Z3688,(R Z7673 u54 54),Z247⟩,⟨Z1040,Z4854,Z1040,Z1040⟩,⟨(R u39 Z1782 39),(R (R Z6112 u16 16) u80 80),(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨Z2575,(R (R Z7072 u16 16) u80 80),Z2575,Z2575⟩⟩,⟨⟨Z398,Z3986,Z398,Z398⟩,⟨(R u56 Z1219 56),Z5078,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z1962,Z6350,Z1962,Z1962⟩,⟨(R u49 Z2895 49),(R Z7291 u64 64),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z561 u79 79),Z4262,(R Z561 u79 79),(R Z561 u79 79)⟩,⟨Z1388,Z5520,Z1388,Z1388⟩,⟨(R u108 Z2164 108),Z6570,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R (R u62 (R (R Z3179 u54 54) u61 61) 62) u64 64),(R (R Z7408 u16 16) u80 80),(R (R u62 (R (R Z3179 u54 54) u61 61) 62) u64 64),(R (R u62 (R (R Z3179 u54 54) u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3536,Z7516,(R u65 Z115 65)⟩,⟨Z983,Z4671,Z983,Z983⟩,⟨(R u29 Z1566 29),Z5802,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2420 109),Z6836,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨Z291,Z3756,Z7702,Z291⟩,⟨(R (R u22 Z1116 22) u30 30),Z4911,(R (R u22 Z1116 22) u30 30),(R (R u22 Z1116 22) u30 30)⟩,⟨Z1830,Z6192,Z1830,Z1830⟩,⟨(R u113 Z2615 113),Z7093,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z459,Z4032,Z459,Z459⟩,⟨(R u29 Z1261 29),Z5141,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u39 Z1993 39),(R Z6400 u64 64),(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨(R u124 Z2975 124),Z7309,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u108 Z606 108),Z4310,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1414,Z5571,Z1414,Z1414⟩,⟨(R u108 Z2219 108),Z6622,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3260,(R (R Z7426 u16 16) u80 80),Z3260,Z3260⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3341,(R (R Z7450 u16 16) u80 80),(R u65 Z22 65)⟩,⟨(R (R (R u15 (R Z746 u13 13) 15) u16 16) u47 47),Z4452,(R (R (R u15 (R Z746 u13 13) 15) u16 16) u47 47),(R (R (R u15 (R Z746 u13 13) 15) u16 16) u47 47)⟩,⟨Z1447,Z5620,Z1447,Z1447⟩,⟨(R u108 Z2281 108),(R (R Z6764 u16 16) u80 80),(R u108 Z2281 108),(R u108 Z2281 108)⟩⟩,⟨⟨Z166,Z3596,(R Z7573 u54 54),Z166⟩,⟨Z1004,Z4755,Z1004,Z1004⟩,⟨Z1647,Z5990,Z1647,Z1647⟩,⟨(R u113 Z2511 113),(R Z6880 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z3843,Z7757,(R (R Z348 u79 79) u103 103)⟩,⟨Z1178,Z4991,Z1178,Z1178⟩,⟨(R u108 Z1859 108),Z6282,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R (R (R Z2786 u86 86) u120 120) u126 126),Z7180,(R (R (R Z2786 u86 86) u120 120) u126 126),(R (R (R Z2786 u86 86) u120 120) u126 126)⟩⟩,⟨⟨Z501,Z4095,Z501,Z501⟩,⟨(R Z1332 u30 30),Z5339,(R Z1332 u30 30),(R Z1332 u30 30)⟩,⟨Z2067,Z6470,Z2067,Z2067⟩,⟨Z3038,Z7354,Z3038,Z3038⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3434,(R (R (R Z7474 u16 16) u54 54) u80 80),(R u1 Z39 1)⟩,⟨(R u22 Z900 22),Z4527,(R u22 Z900 22),(R u22 Z900 22)⟩,⟨(R u29 Z1477 29),Z5688,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2318 109),(R (R Z6789 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z189,Z3649,Z7640,Z189⟩,⟨Z1026,Z4828,Z1026,Z1026⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6050,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2532 49),(R (R Z7030 u54 54) u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z374 u16 16),Z3879,(R Z7803 u54 54),(R Z374 u16 16)⟩,⟨(R u22 Z1204 22),Z5022,(R u22 Z1204 22),(R u22 Z1204 22)⟩,⟨Z1931,(R (R Z6326 u16 16) u80 80),Z1931,Z1931⟩,⟨(R (R Z2836 u103 103) u120 120),(R Z7247 u64 64),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z528,Z4155,Z528,Z528⟩,⟨Z1360,Z5381,Z1360,Z1360⟩,⟨(R u109 Z2121 109),Z6524,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u124 Z3091 124),(R Z7388 u54 54),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3495,Z7495,(R u65 Z71 65)⟩,⟨Z944,Z4587,Z944,Z944⟩,⟨(R u93 Z1499 93),Z5742,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2336 45),Z6819,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z262,Z3710,(R Z7679 u54 54),Z262⟩,⟨(R u29 (R u22 Z1050 22) 29),Z4867,(R u29 (R u22 Z1050 22) 29),(R u29 (R u22 Z1050 22) 29)⟩,⟨(R Z1812 u103 103),Z6126,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2579 49),(R (R (R Z7077 u16 16) u54 54) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z403 u80 80),Z3998,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1233,Z5102,Z1233,Z1233⟩,⟨Z1969,Z6358,Z1969,Z1969⟩,⟨(R u49 Z2908 49),(R (R Z7296 u16 16) u80 80),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z565,Z4274,Z565,Z565⟩,⟨Z1394,Z5532,Z1394,Z1394⟩,⟨(R u108 Z2177 108),Z6586,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u62 (R (R (R Z3183 u30 30) u54 54) u61 61) 62),(R (R Z7412 u16 16) u80 80),(R u62 (R (R (R Z3183 u30 30) u54 54) u61 61) 62),(R u62 (R (R (R Z3183 u30 30) u54 54) u61 61) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3543,(R Z7521 u64 64),(R u65 Z125 65)⟩,⟨Z988,Z4690,Z988,Z988⟩,⟨(R u93 Z1580 93),Z5842,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R (R Z2459 u16 16) u47 47) u64 64),Z6846,(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R (R Z2459 u16 16) u47 47) u64 64)⟩⟩,⟨⟨(R Z297 u86 86),Z3763,(R Z7711 u64 64),(R Z297 u86 86)⟩,⟨(R (R (R u22 Z1121 22) u30 30) u54 54),Z4939,(R (R (R u22 Z1121 22) u30 30) u54 54),(R (R (R u22 Z1121 22) u30 30) u54 54)⟩,⟨(R Z1840 u44 44),Z6202,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u56 Z2647 56),Z7105,(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z469,Z4051,Z469,Z469⟩,⟨(R u93 Z1286 93),Z5150,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R (R u39 Z2001 39) u47 47),Z6410,(R (R u39 Z2001 39) u47 47),(R (R u39 Z2001 39) u47 47)⟩,⟨(R u124 Z2988 124),(R Z7315 u54 54),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4401,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1419,Z5587,Z1419,Z1419⟩,⟨(R u108 Z2224 108),(R Z6676 u54 54),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u124 Z3297 124),(R (R Z7431 u16 16) u80 80),(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3357,(R (R Z7455 u16 16) u80 80),(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4478,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1451,Z5646,Z1451,Z1451⟩,⟨(R u124 (R u108 Z2285 108) 124),Z6773,(R u124 (R u108 Z2285 108) 124),(R u124 (R u108 Z2285 108) 124)⟩⟩,⟨⟨Z174,Z3616,(R Z7583 u54 54),Z174⟩,⟨Z1008,Z4763,Z1008,Z1008⟩,⟨(R Z1655 u80 80),Z6000,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2515 113),(R (R Z6917 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z3852,Z7770,(R (R Z352 u79 79) u103 103)⟩,⟨Z1184,Z4997,Z1184,Z1184⟩,⟨Z1863,(R (R Z6298 u16 16) u80 80),Z1863,Z1863⟩,⟨(R u56 Z2791 56),(R (R Z7191 u16 16) u80 80),(R u56 Z2791 56),(R u56 Z2791 56)⟩⟩,⟨⟨Z506,Z4104,Z506,Z506⟩,⟨Z1344,Z5345,Z1344,Z1344⟩,⟨(R (R Z2077 u103 103) u120 120),Z6484,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨Z3051,Z7362,Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3455,(R (R (R Z7479 u16 16) u54 54) u80 80),(R u1 Z43 1)⟩,⟨Z924,Z4534,Z924,Z924⟩,⟨(R u93 Z1486 93),Z5708,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2323 109),Z6793,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z193,Z3672,Z7646,Z193⟩,⟨Z1032,Z4833,Z1032,Z1032⟩,⟨Z1749,Z6070,Z1749,Z1749⟩,⟨(R u113 Z2552 113),Z7055,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z382,Z3883,(R (R Z7811 u54 54) u64 64),Z382⟩,⟨(R u56 Z1210 56),Z5037,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R Z1948 u54 54),(R (R Z6334 u16 16) u80 80),(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R u56 Z2847 56),(R Z7252 u54 54),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨Z541,Z4167,Z541,Z541⟩,⟨Z1370,Z5403,Z1370,Z1370⟩,⟨Z2144,Z6540,Z2144,Z2144⟩,⟨(R u124 (R u108 Z3095 108) 124),(R (R Z7398 u16 16) u80 80),(R u124 (R u108 Z3095 108) 124),(R u124 (R u108 Z3095 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3503,Z7501,(R u1 Z91 1)⟩,⟨Z960,Z4599,Z960,Z960⟩,⟨(R (R Z1552 u86 86) u126 126),Z5769,(R (R Z1552 u86 86) u126 126),(R (R Z1552 u86 86) u126 126)⟩,⟨(R u109 Z2356 109),Z6826,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R u22 Z267 22),Z3719,Z7688,(R u22 Z267 22)⟩,⟨(R u93 Z1082 93),Z4875,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1817 u103 103),Z6146,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2591 49),Z7082,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u1 Z408 1),Z4010,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R (R Z1249 u86 86) u120 120),Z5110,(R (R Z1249 u86 86) u120 120),(R (R Z1249 u86 86) u120 120)⟩,⟨Z1974,Z6368,Z1974,Z1974⟩,⟨(R u113 Z2934 113),(R (R Z7301 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z579,Z4280,Z579,Z579⟩,⟨Z1406,Z5545,Z1406,Z1406⟩,⟨Z2189,Z6596,Z2189,Z2189⟩,⟨(R (R (R Z3235 u47 47) u61 61) u64 64),(R (R Z7417 u16 16) u80 80),(R (R (R Z3235 u47 47) u61 61) u64 64),(R (R (R Z3235 u47 47) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3568,(R Z7534 u54 54),(R u65 Z129 65)⟩,⟨Z992,Z4707,Z992,Z992⟩,⟨(R u93 Z1592 93),Z5958,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u108 Z2472 108),(R Z6851 u54 54),(R u108 Z2472 108),(R u108 Z2472 108)⟩⟩,⟨⟨(R u15 Z305 15),Z3774,Z7728,(R u15 Z305 15)⟩,⟨Z1158,Z4951,Z1158,Z1158⟩,⟨Z1847,Z6224,Z1847,Z1847⟩,⟨(R u124 Z2674 124),Z7120,(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨Z475,Z4070,Z475,Z475⟩,⟨Z1304,Z5160,Z1304,Z1304⟩,⟨(R u56 (R u39 Z2033 39) 56),(R Z6432 u54 54),(R u56 (R u39 Z2033 39) 56),(R u56 (R u39 Z2033 39) 56)⟩,⟨Z3016,(R Z7327 u54 54),Z3016,Z3016⟩⟩,⟨⟨(R (R (R Z694 u13 13) u16 16) u30 30),Z4418,(R (R (R Z694 u13 13) u16 16) u30 30),(R (R (R Z694 u13 13) u16 16) u30 30)⟩,⟨Z1427,Z5597,Z1427,Z1427⟩,⟨Z2241,Z6704,Z2241,Z2241⟩,⟨Z3317,(R (R Z7435 u16 16) u80 80),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3393,(R (R Z7459 u16 16) u80 80),(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4494,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u124 Z1455 124),Z5658,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u108 Z2290 108),(R (R Z6780 u16 16) u80 80),(R u108 Z2290 108),(R u108 Z2290 108)⟩⟩,⟨⟨Z180,Z3620,(R Z7618 u54 54),Z180⟩,⟨Z1018,Z4793,Z1018,Z1018⟩,⟨Z1659,Z6016,Z1659,Z1659⟩,⟨(R u113 Z2519 113),(R (R Z6936 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z357,Z3866,(R Z7775 u64 64),Z357⟩,⟨Z1196,Z5005,Z1196,Z1196⟩,⟨(R u45 (R u39 Z1873 39) 45),(R (R Z6306 u16 16) u80 80),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u56 (R u39 Z2795 39) 56),(R (R Z7196 u16 16) u80 80),(R u56 (R u39 Z2795 39) 56),(R u56 (R u39 Z2795 39) 56)⟩⟩,⟨⟨Z510,Z4128,Z510,Z510⟩,⟨Z1351,Z5357,Z1351,Z1351⟩,⟨(R Z2082 u120 120),Z6498,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u124 Z3083 124),(R Z7369 u64 64),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3462,(R (R Z7484 u16 16) u80 80),(R u65 Z63 65)⟩,⟨(R Z931 u86 86),Z4556,(R Z931 u86 86),(R Z931 u86 86)⟩,⟨(R u93 Z1490 93),Z5716,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2328 109),(R Z6801 u54 54),(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨(R u65 Z226 65),Z3680,(R Z7655 u54 54),(R u65 Z226 65)⟩,⟨Z1036,Z4844,Z1036,Z1036⟩,⟨Z1762,(R Z6098 u64 64),Z1762,Z1762⟩,⟨(R u113 Z2556 113),(R (R Z7068 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z389,Z3954,(R (R Z7845 u54 54) u64 64),Z389⟩,⟨(R u56 (R u22 Z1214 22) 56),Z5050,(R u56 (R u22 Z1214 22) 56),(R u56 (R u22 Z1214 22) 56)⟩,⟨Z1953,(R (R Z6342 u16 16) u80 80),Z1953,Z1953⟩,⟨(R u56 (R Z2863 u54 54) 56),(R Z7267 u54 54),(R u56 (R Z2863 u54 54) 56),(R u56 (R Z2863 u54 54) 56)⟩⟩,⟨⟨Z554,Z4172,Z554,Z554⟩,⟨Z1380,Z5511,Z1380,Z1380⟩,⟨Z2156,Z6554,Z2156,Z2156⟩,⟨(R u124 Z3100 124),(R (R Z7402 u16 16) u80 80),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3528,Z7509,(R u1 Z101 1)⟩,⟨Z970,Z4651,Z970,Z970⟩,⟨(R u29 (R u15 Z1556 15) 29),Z5782,(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,⟨(R u109 Z2362 109),Z6831,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨Z282,Z3735,(R Z7696 u64 64),Z282⟩,⟨(R u22 Z1096 22),Z4893,(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z1822,Z6164,Z1822,Z1822⟩,⟨(R u113 Z2605 113),Z7086,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z441 65),Z4022,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R Z1253 u86 86) u120 120),Z5122,(R (R Z1253 u86 86) u120 120),(R (R Z1253 u86 86) u120 120)⟩,⟨(R u39 Z1983 39),Z6388,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u62 Z2963 62),(R (R Z7305 u16 16) u80 80),(R u62 Z2963 62),(R u62 Z2963 62)⟩⟩,⟨⟨Z593,Z4293,Z593,Z593⟩,⟨Z1410,Z5553,Z1410,Z1410⟩,⟨(R (R Z2210 u44 44) u47 47),(R Z6612 u54 54),(R (R Z2210 u44 44) u47 47),(R (R Z2210 u44 44) u47 47)⟩,⟨Z3246,(R (R (R Z7422 u16 16) u64 64) u80 80),Z3246,Z3246⟩⟩⟩,⟨⟨⟨Z158,Z3578,Z7553,Z158⟩,⟨Z996,Z4739,Z996,Z996⟩,⟨(R (R Z1628 u30 30) u64 64),Z5974,(R (R Z1628 u30 30) u64 64),(R (R Z1628 u30 30) u64 64)⟩,⟨(R u49 Z2490 49),Z6859,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u15 Z314 15),Z3801,(R Z7736 u54 54),(R u15 Z314 15)⟩,⟨Z1169,Z4974,Z1169,Z1169⟩,⟨Z1851,Z6242,Z1851,Z1851⟩,⟨(R u113 Z2714 113),Z7148,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z486,Z4078,Z486,Z486⟩,⟨Z1316,Z5182,Z1316,Z1316⟩,⟨(R u56 (R u39 Z2038 39) 56),(R Z6448 u64 64),(R u56 (R u39 Z2038 39) 56),(R u56 (R u39 Z2038 39) 56)⟩,⟨(R u124 Z3026 124),Z7341,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z715,Z4427,Z715,Z715⟩,⟨(R Z1439 u60 60),Z5602,(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨(R u108 Z2272 108),Z6750,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z3326,(R (R Z7440 u16 16) u80 80),Z3326,Z3326⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3335,(R (R Z7445 u16 16) u80 80),(R u65 Z19 65)⟩,⟨Z722,Z4447,Z722,Z722⟩,⟨Z1444,Z5612,Z1444,Z1444⟩,⟨(R u124 (R u108 Z2278 108) 124),Z6758,(R u124 (R u108 Z2278 108) 124),(R u124 (R u108 Z2278 108) 124)⟩⟩,⟨⟨Z163,Z3591,(R Z7566 u64 64),Z163⟩,⟨Z1001,Z4746,Z1001,Z1001⟩,⟨Z1637,Z5984,Z1637,Z1637⟩,⟨(R u113 Z2508 113),(R Z6873 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z329,Z3829,Z7746,Z329⟩,⟨Z1174,Z4985,Z1174,Z1174⟩,⟨Z1856,Z6262,Z1856,Z1856⟩,⟨(R (R Z2783 u86 86) u120 120),(R (R Z7166 u54 54) u64 64),(R (R Z2783 u86 86) u120 120),(R (R Z2783 u86 86) u120 120)⟩⟩,⟨⟨Z497,Z4086,Z497,Z497⟩,⟨(R Z1328 u30 30),Z5333,(R Z1328 u30 30),(R Z1328 u30 30)⟩,⟨(R u56 Z2046 56),Z6460,(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R u124 Z3032 124),Z7349,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3422,(R (R Z7465 u16 16) u80 80),(R u1 Z36 1)⟩,⟨(R u22 Z894 22),Z4516,(R u22 Z894 22),(R u22 Z894 22)⟩,⟨Z1460,Z5674,Z1460,Z1460⟩,⟨(R u109 Z2315 109),(R (R Z6785 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z186,Z3641,Z7634,Z186⟩,⟨Z1023,Z4820,Z1023,Z1023⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6038,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2526 49),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z366,Z3876,(R (R Z7790 u54 54) u64 64),Z366⟩,⟨Z1201,Z5015,Z1201,Z1201⟩,⟨(R u109 Z1906 109),(R (R Z6316 u16 16) u80 80),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2831,Z7206,Z2831,Z2831⟩⟩,⟨⟨Z522,Z4147,Z522,Z522⟩,⟨Z1357,Z5375,Z1357,Z1357⟩,⟨(R u45 Z2096 45),(R Z6516 u54 54),(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R u124 (R u108 Z3088 108) 124),(R Z7383 u54 54),(R u124 (R u108 Z3088 108) 124),(R u124 (R u108 Z3088 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3488,Z7489,(R u65 Z68 65)⟩,⟨Z941,Z4568,Z941,Z941⟩,⟨(R u93 Z1495 93),Z5733,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2333 45),(R Z6813 u54 54),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R u22 Z250 22),Z3706,Z7675,(R u22 Z250 22)⟩,⟨Z1041,Z4861,Z1041,Z1041⟩,⟨(R u39 Z1783 39),Z6114,(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨(R u49 Z2576 49),(R (R Z7073 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z400 u80 80),Z3988,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R u56 Z1220 56),Z5081,(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨Z1963,Z6352,Z1963,Z1963⟩,⟨(R u49 Z2901 49),(R (R Z7293 u16 16) u80 80),(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨Z562,Z4265,Z562,Z562⟩,⟨Z1390,Z5522,Z1390,Z1390⟩,⟨(R u108 Z2166 108),Z6572,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R (R u62 (R (R (R Z3180 u30 30) u54 54) u61 61) 62) u64 64),(R (R Z7409 u16 16) u80 80),(R (R u62 (R (R (R Z3180 u30 30) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3180 u30 30) u54 54) u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3538,(R Z7517 u54 54),(R u65 Z116 65)⟩,⟨Z984,Z4674,Z984,Z984⟩,⟨(R u29 (R u15 Z1567 15) 29),Z5806,(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨Z2435,(R Z6838 u64 64),Z2435,Z2435⟩⟩,⟨⟨(R Z294 u86 86),Z3758,(R Z7704 u64 64),(R Z294 u86 86)⟩,⟨(R (R (R u22 Z1117 22) u30 30) u54 54),Z4915,(R (R (R u22 Z1117 22) u30 30) u54 54),(R (R (R u22 Z1117 22) u30 30) u54 54)⟩,⟨Z1831,Z6194,Z1831,Z1831⟩,⟨(R u113 Z2616 113),(R Z7094 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z460,Z4046,Z460,Z460⟩,⟨(R u29 Z1266 29),Z5142,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u39 Z1996 39),Z6402,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u124 Z2976 124),Z7310,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u108 Z607 108),Z4370,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1415,Z5572,Z1415,Z1415⟩,⟨(R u108 Z2220 108),(R Z6656 u54 54),(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z3261,(R (R Z7428 u16 16) u80 80),Z3261,Z3261⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3351,(R (R Z7451 u16 16) u80 80),(R u65 Z23 65)⟩,⟨(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47),Z4466,(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47),(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47)⟩,⟨(R u124 Z1448 124),Z5633,(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u124 (R u108 Z2282 108) 124),Z6769,(R u124 (R u108 Z2282 108) 124),(R u124 (R u108 Z2282 108) 124)⟩⟩,⟨⟨Z167,Z3613,Z7576,Z167⟩,⟨Z1005,Z4759,Z1005,Z1005⟩,⟨Z1650,Z5994,Z1650,Z1650⟩,⟨(R u113 Z2512 113),(R (R Z6886 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R Z349 u103 103),Z3847,(R Z7758 u64 64),(R Z349 u103 103)⟩,⟨Z1179,Z4992,Z1179,Z1179⟩,⟨Z1860,Z6286,Z1860,Z1860⟩,⟨Z2787,(R Z7187 u64 64),Z2787,Z2787⟩⟩,⟨⟨Z502,Z4098,Z502,Z502⟩,⟨(R Z1333 u30 30),Z5340,(R Z1333 u30 30),(R Z1333 u30 30)⟩,⟨Z2069,Z6472,Z2069,Z2069⟩,⟨Z3041,Z7356,Z3041,Z3041⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3451,(R (R Z7476 u16 16) u80 80),(R u1 Z40 1)⟩,⟨(R u22 Z901 22),Z4530,(R u22 Z901 22),(R u22 Z901 22)⟩,⟨(R (R (R u29 (R Z1483 u13 13) 29) u30 30) u61 61),Z5693,(R (R (R u29 (R Z1483 u13 13) 29) u30 30) u61 61),(R (R (R u29 (R Z1483 u13 13) 29) u30 30) u61 61)⟩,⟨(R u109 Z2319 109),(R (R Z6790 u16 16) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z190,Z3652,Z7641,Z190⟩,⟨Z1027,Z4829,Z1027,Z1027⟩,⟨Z1723,Z6054,Z1723,Z1723⟩,⟨(R u113 Z2549 113),Z7039,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z377 u16 16),Z3880,Z7806,(R Z377 u16 16)⟩,⟨(R u56 (R u22 Z1205 22) 56),Z5023,(R u56 (R u22 Z1205 22) 56),(R u56 (R u22 Z1205 22) 56)⟩,⟨Z1937,(R (R Z6328 u16 16) u80 80),Z1937,Z1937⟩,⟨(R (R Z2837 u103 103) u120 120),Z7248,(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨(R u15 Z530 15),Z4162,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1362,Z5384,Z1362,Z1362⟩,⟨(R u109 Z2122 109),Z6534,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u124 (R u108 Z3092 108) 124),(R (R Z7391 u54 54) u64 64),(R u124 (R u108 Z3092 108) 124),(R u124 (R u108 Z3092 108) 124)⟩⟩⟩,⟨⟨⟨Z88,Z3496,(R Z7496 u54 54),Z88⟩,⟨Z957,Z4588,Z957,Z957⟩,⟨(R u93 Z1527 93),Z5746,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u62 (R u45 Z2337 45) 62),Z6820,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩⟩,⟨⟨(R u22 Z263 22),Z3715,(R (R Z7681 u54 54) u64 64),(R u22 Z263 22)⟩,⟨(R u29 (R u22 Z1051 22) 29),Z4869,(R u29 (R u22 Z1051 22) 29),(R u29 (R u22 Z1051 22) 29)⟩,⟨(R Z1813 u103 103),Z6130,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2588 49),(R (R Z7078 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z404 u80 80),Z4002,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1235,Z5106,Z1235,Z1235⟩,⟨Z1971,Z6360,Z1971,Z1971⟩,⟨(R u113 Z2921 113),(R (R Z7297 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z567,Z4275,Z567,Z567⟩,⟨Z1395,Z5536,Z1395,Z1395⟩,⟨(R u108 Z2178 108),Z6590,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨Z3211,(R (R Z7413 u16 16) u80 80),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3563,Z7522,(R u65 Z126 65)⟩,⟨Z989,Z4691,Z989,Z989⟩,⟨(R u93 Z1581 93),Z5846,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R (R (R Z2460 u16 16) u44 44) u47 47) u64 64),(R Z6847 u64 64),(R (R (R (R Z2460 u16 16) u44 44) u47 47) u64 64),(R (R (R (R Z2460 u16 16) u44 44) u47 47) u64 64)⟩⟩,⟨⟨(R Z298 u86 86),Z3764,(R Z7718 u54 54),(R Z298 u86 86)⟩,⟨Z1148,Z4942,Z1148,Z1148⟩,⟨(R Z1843 u44 44),Z6210,(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R Z2652 u60 60),Z7107,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z471,Z4058,Z471,Z471⟩,⟨(R u93 Z1287 93),Z5151,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R (R u39 Z2002 39) u47 47),Z6414,(R (R u39 Z2002 39) u47 47),(R (R u39 Z2002 39) u47 47)⟩,⟨(R Z2997 u126 126),Z7318,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4402,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1421,Z5588,Z1421,Z1421⟩,⟨(R u108 Z2225 108),Z6692,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3300,(R (R Z7432 u16 16) u80 80),Z3300,Z3300⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3366,(R (R (R Z7456 u16 16) u54 54) u80 80),(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4486,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u124 Z1452 124),Z5653,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u108 Z2286 108),(R Z6774 u54 54),(R u108 Z2286 108),(R u108 Z2286 108)⟩⟩,⟨⟨Z177,Z3617,Z7584,Z177⟩,⟨Z1009,Z4785,Z1009,Z1009⟩,⟨(R Z1656 u80 80),Z6006,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u113 Z2516 113),Z6923,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z353,Z3854,(R Z7771 u54 54),Z353⟩,⟨Z1187,Z5001,Z1187,Z1187⟩,⟨(R u108 Z1864 108),(R (R Z6300 u16 16) u80 80),(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R u56 Z2792 56),(R (R Z7192 u16 16) u80 80),(R u56 Z2792 56),(R u56 Z2792 56)⟩⟩,⟨⟨Z507,Z4118,Z507,Z507⟩,⟨Z1347,Z5346,Z1347,Z1347⟩,⟨(R (R Z2079 u103 103) u120 120),Z6486,(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨(R u124 Z3079 124),Z7364,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3456,(R (R (R Z7480 u16 16) u54 54) u80 80),(R u1 Z44 1)⟩,⟨Z925,Z4535,Z925,Z925⟩,⟨(R u93 Z1487 93),Z5710,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2324 109),Z6794,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3675,(R Z7647 u54 54),(R u1 Z195 1)⟩,⟨Z1033,Z4839,Z1033,Z1033⟩,⟨Z1759,Z6078,Z1759,Z1759⟩,⟨(R u113 Z2553 113),Z7057,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z383,Z3884,(R Z7833 u54 54),Z383⟩,⟨(R u56 Z1211 56),Z5041,(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨(R Z1949 u54 54),(R (R Z6336 u16 16) u80 80),(R Z1949 u54 54),(R Z1949 u54 54)⟩,⟨(R u56 Z2850 56),Z7257,(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨Z542,Z4169,Z542,Z542⟩,⟨Z1374,Z5407,Z1374,Z1374⟩,⟨Z2145,Z6546,Z2145,Z2145⟩,⟨(R u124 Z3096 124),(R (R Z7399 u16 16) u80 80),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3505,Z7503,(R u1 Z92 1)⟩,⟨Z967,Z4602,Z967,Z967⟩,⟨Z1553,Z5773,Z1553,Z1553⟩,⟨(R u109 Z2357 109),(R Z6828 u64 64),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z269,Z3722,Z7689,Z269⟩,⟨(R u93 Z1083 93),Z4883,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1818,Z6154,Z1818,Z1818⟩,⟨(R u113 Z2602 113),Z7083,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u1 Z421 1),Z4011,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R (R Z1250 u86 86) u120 120),Z5114,(R (R Z1250 u86 86) u120 120),(R (R Z1250 u86 86) u120 120)⟩,⟨Z1975,Z6378,Z1975,Z1975⟩,⟨Z2942,(R (R (R Z7302 u16 16) u54 54) u80 80),Z2942,Z2942⟩⟩,⟨⟨(R Z586 u16 16),Z4286,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1407,Z5546,Z1407,Z1407⟩,⟨Z2204,(R Z6598 u64 64),Z2204,Z2204⟩,⟨(R (R Z3237 u47 47) u61 61),(R (R (R Z7418 u16 16) u54 54) u80 80),(R (R Z3237 u47 47) u61 61),(R (R Z3237 u47 47) u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3570,Z7535,(R u65 Z130 65)⟩,⟨Z993,Z4708,Z993,Z993⟩,⟨(R u93 Z1594 93),Z5964,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u108 Z2473 108),(R Z6855 u64 64),(R u108 Z2473 108),(R u108 Z2473 108)⟩⟩,⟨⟨(R u15 Z308 15),Z3793,(R Z7729 u64 64),(R u15 Z308 15)⟩,⟨Z1160,Z4968,Z1160,Z1160⟩,⟨Z1848,(R (R Z6234 u16 16) u80 80),Z1848,Z1848⟩,⟨(R Z2677 u120 120),Z7126,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z478,Z4071,Z478,Z478⟩,⟨Z1307,Z5172,Z1307,Z1307⟩,⟨(R u39 Z2034 39),Z6434,(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨Z3018,Z7332,Z3018,Z3018⟩⟩,⟨⟨(R (R (R Z695 u13 13) u16 16) u30 30),Z4422,(R (R (R Z695 u13 13) u16 16) u30 30),(R (R (R Z695 u13 13) u16 16) u30 30)⟩,⟨Z1430,Z5598,Z1430,Z1430⟩,⟨(R u108 Z2269 108),(R (R Z6716 u16 16) u80 80),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3319,(R (R Z7436 u16 16) u80 80),Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3395,(R (R (R Z7460 u16 16) u64 64) u80 80),(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4495,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1456,Z5663,Z1456,Z1456⟩,⟨(R u45 Z2299 45),(R (R Z6781 u16 16) u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z181,Z3632,(R Z7622 u64 64),Z181⟩,⟨Z1019,Z4794,Z1019,Z1019⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6024,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2521 113),(R (R Z6937 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z359,Z3868,(R Z7782 u54 54),Z359⟩,⟨Z1197,Z5006,Z1197,Z1197⟩,⟨(R u45 Z1879 45),(R (R Z6308 u16 16) u80 80),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u56 Z2796 56),(R (R (R Z7197 u16 16) u54 54) u80 80),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨Z511,Z4134,Z511,Z511⟩,⟨Z1353,Z5358,Z1353,Z1353⟩,⟨Z2083,Z6500,Z2083,Z2083⟩,⟨(R u124 (R u108 Z3084 108) 124),Z7371,(R u124 (R u108 Z3084 108) 124),(R u124 (R u108 Z3084 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3463,(R (R (R Z7485 u16 16) u64 64) u80 80),(R u65 Z64 65)⟩,⟨(R Z932 u86 86),Z4562,(R Z932 u86 86),(R Z932 u86 86)⟩,⟨(R u93 Z1491 93),Z5718,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2329,(R Z6805 u64 64),Z2329,Z2329⟩⟩,⟨⟨(R u65 Z227 65),Z3682,Z7656,(R u65 Z227 65)⟩,⟨Z1037,Z4849,Z1037,Z1037⟩,⟨Z1763,Z6102,Z1763,Z1763⟩,⟨(R u113 Z2557 113),(R (R Z7069 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z391,Z3974,(R (R Z7847 u54 54) u64 64),Z391⟩,⟨(R u22 Z1215 22),Z5074,(R u22 Z1215 22),(R u22 Z1215 22)⟩,⟨Z1954,(R (R Z6344 u16 16) u80 80),Z1954,Z1954⟩,⟨(R (R u56 (R Z2864 u54 54) 56) u64 64),(R Z7271 u64 64),(R (R u56 (R Z2864 u54 54) 56) u64 64),(R (R u56 (R Z2864 u54 54) 56) u64 64)⟩⟩,⟨⟨Z558,Z4186,Z558,Z558⟩,⟨Z1381,Z5514,Z1381,Z1381⟩,⟨(R Z2157 u44 44),Z6558,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z7403 u16 16) u80 80),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3530,(R Z7511 u64 64),(R u1 Z102 1)⟩,⟨Z972,Z4655,Z972,Z972⟩,⟨(R u29 Z1557 29),Z5796,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2364 109),Z6833,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z284,Z3737,Z7697,Z284⟩,⟨(R u22 Z1098 22),Z4897,(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨Z1824,(R (R Z6174 u16 16) u80 80),Z1824,Z1824⟩,⟨(R u113 Z2612 113),Z7089,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z446 65),Z4026,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1254,Z5128,Z1254,Z1254⟩,⟨(R u39 Z1984 39),Z6392,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u62 Z2964 62),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨(R u108 Z595 108),Z4294,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1411,Z5554,Z1411,Z1411⟩,⟨(R (R Z2211 u44 44) u47 47),Z6614,(R (R Z2211 u44 44) u47 47),(R (R Z2211 u44 44) u47 47)⟩,⟨Z3255,(R (R Z7423 u16 16) u80 80),Z3255,Z3255⟩⟩⟩,⟨⟨⟨Z159,Z3581,(R Z7556 u64 64),Z159⟩,⟨Z997,Z4740,Z997,Z997⟩,⟨(R (R (R Z1629 u16 16) u30 30) u64 64),Z5976,(R (R (R Z1629 u16 16) u30 30) u64 64),(R (R (R Z1629 u16 16) u30 30) u64 64)⟩,⟨(R u49 Z2497 49),Z6861,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R u39 (R u15 Z315 15) 39),Z3806,Z7739,(R u39 (R u15 Z315 15) 39)⟩,⟨Z1170,Z4978,Z1170,Z1170⟩,⟨(R u108 Z1852 108),Z6246,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u113 Z2719 113),Z7150,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z488,Z4079,Z488,Z488⟩,⟨Z1321,Z5186,Z1321,Z1321⟩,⟨(R u39 Z2039 39),Z6450,(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨(R u124 Z3028 124),(R Z7342 u64 64),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R Z718 u80 80),Z4430,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1440,Z5603,Z1440,Z1440⟩,⟨(R u124 (R u108 Z2274 108) 124),Z6753,(R u124 (R u108 Z2274 108) 124),(R u124 (R u108 Z2274 108) 124)⟩,⟨Z3327,(R (R Z7441 u16 16) u80 80),Z3327,Z3327⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3337,(R (R Z7447 u16 16) u80 80),(R u65 Z20 65)⟩,⟨(R u15 Z741 15),Z4450,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1445,Z5616,Z1445,Z1445⟩,⟨(R u108 Z2279 108),Z6761,(R u108 Z2279 108),(R u108 Z2279 108)⟩⟩,⟨⟨Z164,Z3594,Z7567,Z164⟩,⟨Z1002,Z4750,Z1002,Z1002⟩,⟨Z1641,Z5986,Z1641,Z1641⟩,⟨(R u113 Z2509 113),(R Z6874 u54 54),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z332,Z3830,(R Z7747 u64 64),Z332⟩,⟨Z1175,Z4986,Z1175,Z1175⟩,⟨Z1857,Z6270,Z1857,Z1857⟩,⟨(R (R (R Z2784 u86 86) u120 120) u126 126),(R Z7169 u64 64),(R (R (R Z2784 u86 86) u120 120) u126 126),(R (R (R Z2784 u86 86) u120 120) u126 126)⟩⟩,⟨⟨Z498,Z4087,Z498,Z498⟩,⟨(R Z1329 u30 30),Z5334,(R Z1329 u30 30),(R Z1329 u30 30)⟩,⟨(R u56 Z2049 56),Z6462,(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R u124 Z3034 124),(R Z7352 u64 64),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3427,(R (R Z7466 u16 16) u80 80),(R u1 Z37 1)⟩,⟨(R u22 Z895 22),Z4518,(R u22 Z895 22),(R u22 Z895 22)⟩,⟨(R u29 Z1473 29),Z5675,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2316 109),(R (R Z6787 u16 16) u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨Z187,Z3642,Z7637,Z187⟩,⟨Z1024,Z4821,Z1024,Z1024⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6042 u16 16) u80 80),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2530 49),Z6950,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z369,Z3877,(R Z7793 u64 64),Z369⟩,⟨(R u22 Z1202 22),Z5016,(R u22 Z1202 22),(R u22 Z1202 22)⟩,⟨(R Z1920 u103 103),(R (R Z6318 u16 16) u80 80),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R (R Z2834 u103 103) u120 120),(R Z7233 u54 54),(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨(R u15 Z524 15),Z4151,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1358,Z5376,Z1358,Z1358⟩,⟨Z2107,Z6518,Z2107,Z2107⟩,⟨(R u124 Z3089 124),Z7384,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3489,Z7490,(R u65 Z69 65)⟩,⟨Z942,Z4572,Z942,Z942⟩,⟨(R u93 Z1496 93),Z5737,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2334 45),(R Z6817 u64 64),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R u22 Z257 22),Z3707,(R Z7677 u64 64),(R u22 Z257 22)⟩,⟨Z1042,Z4862,Z1042,Z1042⟩,⟨Z1789,Z6118,Z1789,Z1789⟩,⟨(R u49 Z2577 49),(R (R Z7074 u16 16) u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R Z401 u80 80),Z3994,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R u56 Z1221 56),Z5082,(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨Z1966,Z6354,Z1966,Z1966⟩,⟨(R u49 Z2902 49),(R (R Z7294 u16 16) u80 80),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R Z563 u79 79),Z4266,(R Z563 u79 79),(R Z563 u79 79)⟩,⟨Z1391,Z5525,Z1391,Z1391⟩,⟨(R u108 Z2175 108),Z6578,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R (R u62 (R (R Z3181 u30 30) u61 61) 62) u64 64),(R (R (R Z7410 u16 16) u64 64) u80 80),(R (R u62 (R (R Z3181 u30 30) u61 61) 62) u64 64),(R (R u62 (R (R Z3181 u30 30) u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3540,Z7518,(R u65 Z117 65)⟩,⟨Z985,Z4675,Z985,Z985⟩,⟨(R u29 Z1568 29),Z5810,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R (R (R Z2456 u44 44) u47 47) u64 64),Z6840,(R (R (R Z2456 u44 44) u47 47) u64 64),(R (R (R Z2456 u44 44) u47 47) u64 64)⟩⟩,⟨⟨Z295,Z3759,Z7706,Z295⟩,⟨(R (R (R u22 Z1119 22) u30 30) u54 54),Z4916,(R (R (R u22 Z1119 22) u30 30) u54 54),(R (R (R u22 Z1119 22) u30 30) u54 54)⟩,⟨Z1834,Z6198,Z1834,Z1834⟩,⟨(R u113 Z2617 113),Z7096,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z462,Z4047,Z462,Z462⟩,⟨(R u29 Z1267 29),Z5143,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R (R u39 Z1998 39) u47 47),Z6406,(R (R u39 Z1998 39) u47 47),(R (R u39 Z1998 39) u47 47)⟩,⟨(R u124 Z2986 124),Z7311,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u108 Z611 108),Z4374,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1416,Z5576,Z1416,Z1416⟩,⟨(R u108 Z2222 108),Z6658,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3263,(R (R (R Z7429 u16 16) u54 54) u80 80),Z3263,Z3263⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3352,(R (R (R Z7452 u16 16) u64 64) u80 80),(R u65 Z24 65)⟩,⟨(R (R (R u15 (R Z748 u13 13) 15) u16 16) u47 47),Z4470,(R (R (R u15 (R Z748 u13 13) 15) u16 16) u47 47),(R (R (R u15 (R Z748 u13 13) 15) u16 16) u47 47)⟩,⟨(R u124 Z1449 124),Z5638,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u108 Z2283 108),Z6770,(R u108 Z2283 108),(R u108 Z2283 108)⟩⟩,⟨⟨Z172,Z3614,(R Z7577 u64 64),Z172⟩,⟨Z1006,Z4761,Z1006,Z1006⟩,⟨(R Z1653 u80 80),Z5996,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 Z2513 113),Z6887,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R (R Z350 u79 79) u103 103),Z3848,(R (R Z7762 u54 54) u64 64),(R (R Z350 u79 79) u103 103)⟩,⟨Z1180,Z4993,Z1180,Z1180⟩,⟨(R u108 Z1861 108),(R (R Z6294 u16 16) u80 80),(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R u56 Z2789 56),(R (R Z7188 u16 16) u80 80),(R u56 Z2789 56),(R u56 Z2789 56)⟩⟩,⟨⟨Z503,Z4102,Z503,Z503⟩,⟨Z1335,Z5341,Z1335,Z1335⟩,⟨Z2071,Z6478,Z2071,Z2071⟩,⟨Z3042,(R Z7357 u54 54),Z3042,Z3042⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3452,(R (R Z7477 u16 16) u80 80),(R u1 Z41 1)⟩,⟨Z907,Z4531,Z907,Z907⟩,⟨(R u93 Z1484 93),Z5697,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2321 109),(R (R Z6791 u16 16) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z191,Z3656,(R Z7642 u64 64),Z191⟩,⟨Z1028,Z4831,Z1028,Z1028⟩,⟨Z1735,Z6062,Z1735,Z1735⟩,⟨(R u113 Z2550 113),(R (R Z7053 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z378 u16 16),Z3881,(R Z7807 u64 64),(R Z378 u16 16)⟩,⟨Z1206,Z5024,Z1206,Z1206⟩,⟨(R Z1945 u54 54),(R (R (R Z6330 u16 16) u54 54) u80 80),(R Z1945 u54 54),(R Z1945 u54 54)⟩,⟨(R (R Z2838 u103 103) u120 120),Z7249,(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨(R u15 Z531 15),Z4163,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1368,Z5385,Z1368,Z1368⟩,⟨Z2133,Z6536,Z2133,Z2133⟩,⟨(R u124 Z3093 124),(R Z7394 u64 64),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3498,Z7497,(R u1 Z89 1)⟩,⟨Z958,Z4595,Z958,Z958⟩,⟨(R u93 Z1529 93),Z5755,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2338 45),Z6823,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R u22 Z264 22),Z3716,(R Z7684 u64 64),(R u22 Z264 22)⟩,⟨(R u29 Z1056 29),Z4870,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R Z1814 u103 103),Z6134,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2589 49),(R (R Z7080 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R Z405 u80 80),Z4003,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1244,Z5108,Z1244,Z1244⟩,⟨Z1972,Z6362,Z1972,Z1972⟩,⟨(R u113 Z2927 113),(R (R Z7298 u16 16) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z568,Z4276,Z568,Z568⟩,⟨Z1400,Z5537,Z1400,Z1400⟩,⟨Z2182,Z6592,Z2182,Z2182⟩,⟨(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R Z7414 u16 16) u80 80),(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R (R Z3232 u47 47) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3564,(R Z7530 u64 64),(R u65 Z127 65)⟩,⟨Z990,Z4705,Z990,Z990⟩,⟨(R u93 Z1583 93),Z5856,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u108 Z2466 108),Z6848,(R u108 Z2466 108),(R u108 Z2466 108)⟩⟩,⟨⟨(R Z299 u86 86),Z3767,(R Z7722 u64 64),(R Z299 u86 86)⟩,⟨Z1154,Z4946,Z1154,Z1154⟩,⟨Z1845,Z6218,Z1845,Z1845⟩,⟨(R u124 Z2663 124),Z7114,(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨Z472,Z4060,Z472,Z472⟩,⟨(R u93 Z1292 93),Z5152,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2030,Z6418,Z2030,Z2030⟩,⟨Z2999,(R Z7319 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4403,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1424,Z5592,Z1424,Z1424⟩,⟨Z2231,Z6694,Z2231,Z2231⟩,⟨(R u124 Z3309 124),(R (R (R Z7433 u16 16) u64 64) u80 80),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3372,(R (R Z7457 u16 16) u80 80),(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4487,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1453,Z5656,Z1453,Z1453⟩,⟨(R u124 (R u108 Z2287 108) 124),(R Z6778 u64 64),(R u124 (R u108 Z2287 108) 124),(R u124 (R u108 Z2287 108) 124)⟩⟩,⟨⟨Z178,Z3618,(R Z7587 u64 64),Z178⟩,⟨Z1016,Z4789,Z1016,Z1016⟩,⟨(R Z1657 u80 80),Z6008,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u113 Z2517 113),(R (R Z6934 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z354,Z3857,Z7772,Z354⟩,⟨Z1193,Z5002,Z1193,Z1193⟩,⟨Z1867,(R (R Z6302 u16 16) u80 80),Z1867,Z1867⟩,⟨(R u56 (R u39 Z2793 39) 56),(R (R Z7193 u16 16) u80 80),(R u56 (R u39 Z2793 39) 56),(R u56 (R u39 Z2793 39) 56)⟩⟩,⟨⟨Z508,Z4119,Z508,Z508⟩,⟨Z1348,Z5347,Z1348,Z1348⟩,⟨(R (R Z2080 u103 103) u120 120),Z6488,(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨(R u124 Z3080 124),(R Z7365 u54 54),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3458,(R (R (R Z7481 u16 16) u54 54) u80 80),(R u1 Z45 1)⟩,⟨Z929,Z4536,Z929,Z929⟩,⟨(R u93 Z1488 93),Z5711,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2325 109),Z6795,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨(R Z218 u13 13),Z3677,(R Z7651 u64 64),(R Z218 u13 13)⟩,⟨Z1034,Z4840,Z1034,Z1034⟩,⟨Z1760,Z6086,Z1760,Z1760⟩,⟨(R u113 Z2554 113),Z7066,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z385,Z3885,(R (R Z7836 u54 54) u64 64),Z385⟩,⟨(R u22 Z1212 22),Z5042,(R u22 Z1212 22),(R u22 Z1212 22)⟩,⟨(R Z1950 u54 54),(R (R Z6338 u16 16) u80 80),(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨(R u56 Z2859 56),Z7259,(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨Z546,Z4170,Z546,Z546⟩,⟨Z1376,Z5411,Z1376,Z1376⟩,⟨Z2146,Z6548,Z2146,Z2146⟩,⟨(R u124 (R u108 Z3097 108) 124),(R (R Z7400 u16 16) u80 80),(R u124 (R u108 Z3097 108) 124),(R u124 (R u108 Z3097 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3506,Z7506,(R u1 Z99 1)⟩,⟨Z968,Z4603,Z968,Z968⟩,⟨(R u29 Z1554 29),Z5774,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2359 109),Z6829,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z275,Z3724,Z7691,Z275⟩,⟨(R u93 Z1088 93),Z4884,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1819,Z6156,Z1819,Z1819⟩,⟨(R u113 Z2603 113),Z7084,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z429 u13 13),Z4012,(R Z429 u13 13),(R Z429 u13 13)⟩,⟨(R (R Z1251 u86 86) u120 120),Z5116,(R (R Z1251 u86 86) u120 120),(R (R Z1251 u86 86) u120 120)⟩,⟨Z1976,(R Z6384 u54 54),Z1976,Z1976⟩,⟨Z2946,(R (R Z7303 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z4288,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨Z1408,Z5550,Z1408,Z1408⟩,⟨Z2205,Z6606,Z2205,Z2205⟩,⟨Z3242,(R (R Z7419 u16 16) u80 80),Z3242,Z3242⟩⟩⟩,⟨⟨⟨Z139,Z3572,(R Z7538 u64 64),Z139⟩,⟨Z994,Z4733,Z994,Z994⟩,⟨Z1606,(R (R Z5970 u16 16) u80 80),Z1606,Z1606⟩,⟨(R u108 Z2478 108),Z6857,(R u108 Z2478 108),(R u108 Z2478 108)⟩⟩,⟨⟨(R u39 (R u15 Z309 15) 39),Z3794,Z7733,(R u39 (R u15 Z309 15) 39)⟩,⟨Z1165,Z4969,Z1165,Z1165⟩,⟨(R u108 Z1849 108),(R (R Z6236 u16 16) u80 80),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R (R Z2705 u54 54) u61 61),Z7137,(R (R Z2705 u54 54) u61 61),(R (R Z2705 u54 54) u61 61)⟩⟩,⟨⟨Z481,Z4074,Z481,Z481⟩,⟨Z1309,Z5173,Z1309,Z1309⟩,⟨(R u56 (R u39 Z2036 39) 56),Z6442,(R u56 (R u39 Z2036 39) 56),(R u56 (R u39 Z2036 39) 56)⟩,⟨(R Z3020 u60 60),Z7334,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R (R Z696 u13 13) u30 30),Z4423,(R (R Z696 u13 13) u30 30),(R (R Z696 u13 13) u30 30)⟩,⟨(R Z1435 u60 60),Z5599,(R Z1435 u60 60),(R Z1435 u60 60)⟩,⟨(R u108 Z2270 108),(R (R Z6733 u16 16) u80 80),(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z3320,(R (R Z7438 u16 16) u80 80),Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3401,(R (R Z7462 u16 16) u80 80),(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4496,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u124 Z1457 124),Z5666,(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u45 Z2306 45),(R (R Z6782 u16 16) u80 80),(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z183,Z3633,(R Z7623 u54 54),Z183⟩,⟨Z1020,Z4816,Z1020,Z1020⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6028 u64 64),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2522,(R (R Z6938 u16 16) u80 80),Z2522,Z2522⟩⟩,⟨⟨Z360,Z3873,Z7784,Z360⟩,⟨Z1198,Z5007,Z1198,Z1198⟩,⟨(R u45 (R u39 Z1885 39) 45),(R (R Z6310 u16 16) u80 80),(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,⟨(R u56 (R u39 Z2797 39) 56),(R (R Z7199 u16 16) u80 80),(R u56 (R u39 Z2797 39) 56),(R u56 (R u39 Z2797 39) 56)⟩⟩,⟨⟨Z512,Z4138,Z512,Z512⟩,⟨Z1354,Z5366,Z1354,Z1354⟩,⟨(R u45 Z2084 45),Z6502,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u124 Z3085 124),(R Z7372 u54 54),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3464,(R (R Z7486 u16 16) u80 80),(R u65 Z65 65)⟩,⟨Z933,Z4563,Z933,Z933⟩,⟨(R u93 Z1492 93),Z5719,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2330 45),Z6806,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R u65 Z233 65),Z3684,(R Z7659 u64 64),(R u65 Z233 65)⟩,⟨Z1038,Z4850,Z1038,Z1038⟩,⟨Z1765,Z6106,Z1765,Z1765⟩,⟨(R u113 Z2558 113),(R (R Z7070 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z392,Z3975,Z392,Z392⟩,⟨(R u56 (R u22 Z1216 22) 56),Z5075,(R u56 (R u22 Z1216 22) 56),(R u56 (R u22 Z1216 22) 56)⟩,⟨Z1957,(R (R (R Z6346 u16 16) u64 64) u80 80),Z1957,Z1957⟩,⟨(R (R u56 Z2865 56) u64 64),(R Z7278 u54 54),(R (R u56 Z2865 56) u64 64),(R (R u56 Z2865 56) u64 64)⟩⟩,⟨⟨(R Z559 u79 79),Z4187,(R Z559 u79 79),(R Z559 u79 79)⟩,⟨Z1383,Z5515,Z1383,Z1383⟩,⟨(R Z2158 u44 44),Z6562,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7405 u16 16) u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3531,Z7512,(R u1 Z103 1)⟩,⟨Z979,Z4656,Z979,Z979⟩,⟨(R u29 Z1564 29),Z5797,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2409 109),(R Z6834 u54 54),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z286,Z3738,Z7699,Z286⟩,⟨(R u22 Z1101 22),Z4907,(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z1825,(R (R Z6176 u16 16) u80 80),Z1825,Z1825⟩,⟨(R u113 Z2613 113),Z7091,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z447 65),Z4030,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1255 29),Z5133,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u39 Z1987 39),Z6396,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u62 Z2965 62),Z7307,(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨(R u108 Z600 108),Z4295,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1412,Z5558,Z1412,Z1412⟩,⟨(R (R Z2212 u44 44) u47 47),Z6616,(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,⟨Z3258,(R (R Z7424 u16 16) u80 80),Z3258,Z3258⟩⟩⟩,⟨⟨⟨Z160,Z3582,(R Z7558 u54 54),Z160⟩,⟨Z998,Z4741,Z998,Z998⟩,⟨(R (R (R Z1630 u16 16) u30 30) u64 64),Z5978,(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R (R Z1630 u16 16) u30 30) u64 64)⟩,⟨(R u49 Z2505 49),(R Z6862 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u15 Z317 15),Z3823,(R Z7740 u64 64),(R u15 Z317 15)⟩,⟨Z1171,Z4979,Z1171,Z1171⟩,⟨(R u108 Z1853 108),Z6250,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u113 Z2720 113),(R Z7158 u54 54),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z491,Z4082,Z491,Z491⟩,⟨Z1322,Z5327,Z1322,Z1322⟩,⟨(R u56 (R u39 Z2040 39) 56),Z6452,(R u56 (R u39 Z2040 39) 56),(R u56 (R u39 Z2040 39) 56)⟩,⟨(R u124 Z3029 124),Z7344,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R Z719 u80 80),Z4431,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1441,Z5607,Z1441,Z1441⟩,⟨(R u108 Z2275 108),Z6754,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3328,(R (R Z7442 u16 16) u80 80),Z3328,Z3328⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33710 ok33710)
