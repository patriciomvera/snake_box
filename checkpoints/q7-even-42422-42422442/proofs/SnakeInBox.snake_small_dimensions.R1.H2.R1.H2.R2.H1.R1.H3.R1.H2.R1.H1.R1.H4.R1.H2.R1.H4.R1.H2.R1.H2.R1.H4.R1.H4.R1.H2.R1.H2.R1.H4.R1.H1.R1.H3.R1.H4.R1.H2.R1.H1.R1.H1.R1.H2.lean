import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def s11337 : Store4 := (node (node (node (node (node (lf 77978150488493595035746308) (lf 9003074085041038983332) (lf 138546787221532) (lf 77978150488493595035746308)) (node (lf 14429905047) (lf 140753999134952) (lf 1144008871808499756) (lf 14429905047)) (node (lf 12282405043) (lf 3285391) (lf 100062001102902) (lf 12282405043)) (node (lf 581699) (lf 131953610481718) (lf 1144031961552699476) (lf 581699))) (node (node (lf 11074183301) (lf 68726792233005) (lf 98967321575476) (lf 11074183301)) (node (lf 1368227) (lf 17249067249) (lf 9371765740242601426990) (lf 1368227)) (node (lf 7986405399) (lf 3506559) (lf 131953609932854) (lf 7986405399)) (node (lf 57729259986953) (lf 139646433132611) (lf 118756383260680) (lf 57729259986953))) (node (node (lf 42333143932939) (lf 1153054011597586608) (lf 1144031964371599446) (lf 42333143932939)) (node (lf 1044931881915957412) (lf 3522845) (lf 131953073061934) (lf 1044931881915957412)) (node (lf 1548459) (lf 139648916504604) (lf 139646433067072) (lf 1548459)) (node (lf 12618104422856248672326) (lf 1135001672419213340) (lf 972885281584218132) (lf 12618104422856248672326))) (node (node (lf 3557007381) (lf 16577880279) (lf 94563100786732) (lf 3557007381)) (node (lf 8707709976289488437388) (lf 3162439) (lf 900818887963639860) (lf 8707709976289488437388)) (node (lf 16980091053) (lf 94568939356204) (lf 9371909869724328706120) (lf 16980091053)) (node (lf 106994141370981130044981282) (lf 963870381587218460) (lf 1153051257985663012) (lf 106994141370981130044981282)))) (node (node (node (lf 1335443) (lf 1892519) (lf 139646433132572) (lf 1335443)) (node (lf 172041) (lf 2072701) (lf 131952938844204) (lf 172041)) (node (lf 3557187605) (lf 3449251) (lf 1080973873946099766) (lf 3557187605)) (node (lf 125907571875973) (lf 5637693504) (lf 1135039061855010902) (lf 125907571875973))) (node (node (lf 2617368583) (lf 139104127590573) (lf 131953610522678) (lf 2617368583)) (node (lf 99517413531813) (lf 3219847) (lf 95663954591790) (lf 99517413531813)) (node (lf 1107989974220161174) (lf 98966985670684) (lf 1144046258962284598) (lf 1107989974220161174)) (node (lf 127557845983428) (lf 100066832859164) (lf 1153011673955860492) (lf 127557845983428))) (node (node (lf 11610988677) (lf 68727329169461) (lf 1144052855092527228) (lf 11610988677)) (node (lf 3154485291) (lf 3277107) (lf 7379517383576880857140) (lf 3154485291)) (node (lf 104466222563498) (lf 98967322124340) (lf 139646433132608) (lf 104466222563498)) (node (lf 14497276054) (lf 95662612267036) (lf 738672807629848598) (lf 14497276054))) (node (node (lf 98966046916740) (lf 16577781975) (lf 131952938582060) (lf 98966046916740)) (node (lf 1450033) (lf 3359063) (lf 131953475551284) (lf 1450033)) (node (lf 8523358271) (lf 131953073610798) (lf 138546787287116) (lf 8523358271)) (node (lf 1876069) (lf 1144014369366392860) (lf 1062968271127281712) (lf 1876069)))) (node (node (node (lf 1409359877) (lf 15638241449) (lf 16106913820) (lf 1409359877)) (node (lf 1279055281468424212) (lf 140754468896956) (lf 810743594733699118) (lf 1279055281468424212)) (node (lf 1098981675319574676) (lf 3391869) (lf 100062001201206) (lf 1098981675319574676)) (node (lf 15302434948) (lf 138549404860480) (lf 139654083887200) (lf 15302434948))) (node (node (lf 11208417415) (lf 17114734823) (lf 109962437853256) (lf 11208417415)) (node (lf 125906229502117) (lf 3211529) (lf 9371846805035894243374) (lf 125906229502117)) (node (lf 4362526773) (lf 4496818204) (lf 131954817695808) (lf 4362526773)) (node (lf 59928820162573) (lf 139649252048924) (lf 140746884251660) (lf 59928820162573))) (node (node (lf 1450125) (lf 16980549861) (lf 810742497369554988) (lf 1450125)) (node (lf 59926672416781) (lf 3522875) (lf 9371765743541136310324) (lf 59926672416781)) (node (lf 4094074925) (lf 11275624544) (lf 1144031961552699456) (lf 4094074925)) (node (lf 778267) (lf 1144009971319816220) (lf 140747555340310) (lf 778267))) (node (node (lf 1237015) (lf 16577896681) (lf 9298059827641410191404) (lf 1237015)) (node (lf 132503030849705) (lf 3375457) (lf 1144013269855010868) (lf 132503030849705)) (node (lf 12819292335) (lf 98966985769012) (lf 1135024762163740748) (lf 12819292335)) (node (lf 15906709733) (lf 6442975260) (lf 14496170054) (lf 15906709733)))) (node (node (node (lf 11074084997) (lf 1941613) (lf 94569275064364) (lf 11074084997)) (node (lf 319523) (lf 1720444884831944766) (lf 7896026214343152943150) (lf 319523)) (node (lf 1499191) (lf 3539325) (lf 131953609834550) (lf 1499191)) (node (lf 57729259987013) (lf 117653516222531) (lf 14496088091) (lf 57729259987013))) (node (node (lf 13490266249) (lf 2089191) (lf 138549740404812) (lf 13490266249)) (node (lf 127005875314855) (lf 3375389) (lf 1144009971320061998) (lf 127005875314855)) (node (lf 1007677) (lf 10939531292) (lf 117653516156992) (lf 1007677)) (node (lf 1531270608053633044) (lf 94563100622876) (lf 140753326931982) (lf 1531270608053633044))) (node (node (lf 10134659219) (lf 69826975260759) (lf 819749696624312364) (lf 10134659219)) (node (lf 8707709976289488486564) (lf 3506497) (lf 963869282075672628) (lf 8707709976289488486564)) (node (lf 8389107757) (lf 819749701120606252) (lf 138554572243008) (lf 8389107757)) (node (lf 8523604055) (lf 131953475354652) (lf 90165322760228) (lf 8523604055))) (node (node (lf 12282159251) (lf 17248985321) (lf 1135001672419475500) (lf 12282159251)) (node (lf 16174686377) (lf 3539297) (lf 1135006070466150452) (lf 16174686377)) (node (lf 17114325167) (lf 98966986031156) (lf 139646433230924) (lf 17114325167)) (node (lf 15906676933) (lf 1144024264971190300) (lf 17181638736) (lf 15906676933))))) (node (node (node (node (lf 1204357) (lf 7047274567) (lf 139646433067036) (lf 1204357)) (node (lf 963870385950048390) (lf 140753999134936) (lf 963864884700430380) (lf 963870385950048390)) (node (lf 12148170899) (lf 3482023) (lf 131953609670710) (lf 12148170899)) (node (lf 680003) (lf 5100797987) (lf 138546787385428) (lf 680003))) (node (node (lf 13221666949) (lf 139104396091621) (lf 131953476304948) (lf 13221666949)) (node (lf 1400995) (lf 17249050865) (lf 900815587818078254) (lf 1400995)) (node (lf 65424633258023) (lf 11275624476) (lf 1135007169977778230) (lf 65424633258023)) (node (lf 44535120437257) (lf 138549404860512) (lf 1044953869933412360) (lf 44535120437257))) (node (node (lf 42333143932933) (lf 7852679219) (lf 16107503712) (lf 42333143932933)) (node (lf 1044928033423917192) (lf 3227941) (lf 1135002771931267118) (lf 1044928033423917192)) (node (lf 1564851) (lf 139646432993308) (lf 117653516222528) (lf 1564851)) (node (lf 12617996332616565440534) (lf 1144008871808172060) (lf 1153029266679037972) (lf 12617996332616565440534))) (node (node (lf 5704491029) (lf 16577880247) (lf 94563637657644) (lf 5704491029)) (node (lf 26941189349415) (lf 3342663) (lf 98961684267060) (lf 26941189349415)) (node (lf 138551150149804) (lf 131952939393068) (lf 131954817892424) (lf 138551150149804)) (node (lf 1876131) (lf 100062001020956) (lf 9076590809066900946982) (lf 1876131)))) (node (node (node (lf 89070240841860) (lf 1621353597059760200) (lf 131955757334556) (lf 89070240841860)) (node (lf 237595) (lf 1711436586065756220) (lf 1135001672419639340) (lf 237595)) (node (lf 3557072917) (lf 3187075) (lf 9371846809433940754486) (lf 3557072917)) (node (lf 15302459589) (lf 117653516083264) (lf 1144046261109768278) (lf 15302459589))) (node (node (lf 4764852231) (lf 138554573168868) (lf 1144014372185554998) (lf 4764852231)) (node (lf 99517145063557) (lf 3416479) (lf 1135002771931004974) (lf 99517145063557)) (node (lf 1107986125593821334) (lf 100066497314844) (lf 9372080996614564446262) (lf 1107986125593821334)) (node (lf 127557845983368) (lf 11274911772) (lf 1153012773467504652) (lf 127557845983368))) (node (node (lf 11543879812) (lf 13724904574675183108148) (lf 783720897457799212) (lf 11543879812)) (node (lf 11745468587) (lf 3326259) (lf 819754093328646196) (lf 11745468587)) (node (lf 4362575917) (lf 100066833752118) (lf 117654187327552) (lf 4362575917)) (node (lf 16510541974) (lf 963865983540641820) (lf 6494001593950499291158) (lf 16510541974))) (node (node (lf 10000416900) (lf 16577781943) (lf 1135001672419377196) (lf 10000416900)) (node (lf 35737416622125) (lf 3490135) (lf 1144013269854945332) (lf 35737416622125)) (node (lf 4228309039) (lf 1135002774548742190) (lf 139646433132620) (lf 4228309039)) (node (lf 7047258181) (lf 109955995140124) (lf 140750642348100) (lf 7047258181)))) (node (node (node (lf 2483134469) (lf 16175145161) (lf 138546787385372) (lf 2483134469)) (node (lf 1279055281468424204) (lf 140754468831420) (lf 810743596881182766) (lf 1279055281468424204)) (node (lf 1098977826827436180) (lf 3416479) (lf 131953609769014) (lf 1098977826827436180)) (node (lf 12027736542807803314182) (lf 139646432968739) (lf 1144052852273938528) (lf 12027736542807803314182))) (node (node (lf 1188989884648439812) (lf 1974503) (lf 131954818482248) (lf 1188989884648439812)) (node (lf 8412490009117514285188) (lf 3326217) (lf 95663954690094) (lf 8412490009117514285188)) (node (lf 450613) (lf 10939432988) (lf 1135017065582231616) (lf 450613)) (node (lf 59928551661581) (lf 783720896249823260) (lf 1153051256375050252) (lf 59928551661581))) (node (node (lf 1450121) (lf 16980549813) (lf 819749694476828716) (lf 1450121)) (node (lf 59926403915789) (lf 3350935) (lf 900818886352961588) (lf 59926403915789)) (node (lf 4094074909) (lf 16107503779) (lf 16106913856) (lf 4094074909)) (node (lf 1558312547588390938) (lf 98960341893148) (lf 1153012775078117412) (lf 1558312547588390938))) (node (node (lf 3691175955) (lf 17249001705) (lf 9371846803936382615596) (lf 3691175955)) (node (lf 16174686383) (lf 3408225) (lf 1080981570393391156) (lf 16174686383)) (node (lf 1564855) (lf 98966985932852) (lf 1144031961552699468) (lf 1564855)) (node (lf 15638241477) (lf 16106651676) (lf 127557845188678) (lf 15638241477)))) (node (node (node (lf 13221568645) (lf 68726792478797) (lf 131952939434028) (lf 13221568645)) (node (lf 352291) (lf 17249067255) (lf 819750796135940142) (lf 352291)) (node (lf 7986405427) (lf 3359103) (lf 1144014369366638646) (lf 7986405427)) (node (lf 40136939708425) (lf 10939531348) (lf 17180524571) (lf 40136939708425))) (node (node (lf 900812293645844612) (lf 2089135) (lf 139649252048972) (lf 900812293645844612)) (node (lf 8486322021408760414342) (lf 3391773) (lf 1135002771931168814) (lf 8486322021408760414342)) (node (lf 94905178124558540946620442) (lf 6442999836) (lf 6443073600) (lf 94905178124558540946620442)) (node (lf 1531287650685304852) (lf 963864884028997660) (lf 738671708118220820) (lf 1531287650685304852))) (node (node (lf 97866602414227) (lf 69826975162455) (lf 1080963977670213676) (lf 97866602414227)) (node (lf 8707655931444491223180) (lf 3522881) (lf 98962489475124) (lf 8707655931444491223180)) (node (lf 8389107741) (lf 94562295316515) (lf 139654083887168) (lf 8389107741)) (node (lf 23623114846) (lf 1144013269854748700) (lf 118758262308900) (lf 23623114846))) (node (node (lf 14429642899) (lf 17248985305) (lf 1144008871808434220) (lf 14429642899)) (node (lf 1080961229026328744) (lf 3260771) (lf 1135039059573309492) (lf 1080961229026328744)) (node (lf 2089151) (lf 1135006073083625524) (lf 139654083887180) (lf 2089151)) (node (lf 15906676901) (lf 117653516156956) (lf 140753326932048) (lf 15906676901))))) (node (node (node (node (lf 1335429) (lf 7986798631) (lf 6443139100) (lf 1335429)) (node (lf 1543675913) (lf 1024123) (lf 1080981569856520236) (lf 1543675913)) (node (lf 16308936883) (lf 3277173) (lf 1135007169977516086) (lf 16308936883)) (node (lf 46734412161093) (lf 10939367488) (lf 131955757416534) (lf 46734412161093))) (node (node (lf 13221798021) (lf 132507057823917) (lf 100066833039414) (lf 13221798021)) (node (lf 1466531) (lf 141304291885296) (lf 95662612414510) (lf 1466531)) (node (lf 855784546461073558) (lf 94568939094044) (lf 1144014369366736950) (lf 855784546461073558)) (node (lf 57729796874249) (lf 138554572562556) (lf 140751984984072) (lf 57729796874249))) (node (node (lf 42334217805837) (lf 135256306770098) (lf 138549740404832) (lf 42334217805837)) (node (lf 1044931881915957384) (lf 3457325) (lf 1144009971320225838) (lf 1044931881915957384)) (node (lf 1564843) (lf 94569275613228) (lf 6443139136) (lf 1564843)) (node (lf 12618104422856248672278) (lf 819750793317302300) (lf 140747421122580) (lf 12618104422856248672278))) (node (node (lf 5704687637) (lf 17114783959) (lf 963864884029161516) (lf 5704687637)) (node (lf 11142112670088899674150) (lf 3391829) (lf 963869282075770932) (lf 11142112670088899674150)) (node (lf 4362592311) (lf 819750800632234030) (lf 1135017065582428232) (lf 4362592311)) (node (lf 1892515) (lf 131953609588764) (lf 140748629082150) (lf 1892515)))) (node (node (node (lf 1089541) (lf 16175145189) (lf 1135024762163740700) (lf 1089541)) (node (lf 10478020865789331144716) (lf 1711436586065690684) (lf 1144008871808598060) (lf 10478020865789331144716)) (node (lf 846776247694688404) (lf 3219847) (lf 100061195894838) (lf 846776247694688404)) (node (lf 13423386756) (lf 6442999872) (lf 9372081014206750490710) (lf 13423386756))) (node (node (lf 10134560903) (lf 1135039063399366828) (lf 11275075648) (lf 10134560903)) (node (lf 125906229469349) (lf 3514795) (lf 1144009971319963694) (lf 125906229469349)) (node (lf 1107989974220062870) (lf 100060054863900) (lf 109956800512064) (lf 1107989974220062870)) (node (lf 59928820162629) (lf 11275075612) (lf 972885281047347212) (lf 59928820162629))) (node (node (lf 148435076464646) (lf 16980549875) (lf 783720899605282860) (lf 148435076464646)) (node (lf 1417261) (lf 3359035) (lf 819754094670823476) (lf 1417261)) (node (lf 4362575901) (lf 11275624512) (lf 131955757334592) (lf 4362575901)) (node (lf 14564384969) (lf 95663954444316) (lf 9076590800270807924758) (lf 14564384969))) (node (node (lf 12080816274) (lf 16577650871) (lf 1144008871808335916) (lf 12080816274)) (node (lf 11879702701) (lf 3359067) (lf 98962489638964) (lf 11879702701)) (node (lf 8523341879) (lf 1144009973803499566) (lf 117654187327564) (lf 8523341879)) (node (lf 7852630117) (lf 5100797980) (lf 140751985475652) (lf 7852630117)))) (node (node (node (lf 9463472261) (lf 16175145129) (lf 138554572242972) (lf 9463472261)) (node (lf 1556630) (lf 1720444884832141374) (lf 7379517380278345973806) (lf 1556630)) (node (lf 9002857884217955877012) (lf 3473789) (lf 1135007169977614390) (lf 9002857884217955877012)) (node (lf 1646665) (lf 139646432993344) (lf 74771488530440) (lf 1646665))) (node (node (lf 11342520455) (lf 2089201) (lf 11275075660) (lf 11342520455)) (node (lf 8412526040113556504708) (lf 3244301) (lf 131953072898094) (lf 8412526040113556504708)) (node (lf 532535) (lf 5637693468) (lf 1144024264971190336) (lf 532535)) (node (lf 53331750395977) (lf 819749693805658140) (lf 90165322481678) (lf 53331750395977))) (node (node (lf 11812307080) (lf 16443547829) (lf 7379517379178834346028) (lf 11812307080)) (node (lf 90673421238059478307651596) (lf 3375425) (lf 98961147297844) (lf 90673421238059478307651596)) (node (lf 8389107765) (lf 138549740724348) (lf 138546787385408) (lf 8389107765)) (node (lf 6510338135) (lf 98961147199516) (lf 1153018272636338212) (lf 6510338135))) (node (node (lf 3691175943) (lf 17249001689) (lf 94564443062316) (lf 3691175943)) (node (lf 11879686313) (lf 3490145) (lf 9371909858729212428340) (lf 11879686313)) (node (lf 17114325175) (lf 98961684193332) (lf 16106913868) (lf 17114325175)) (node (lf 15638241445) (lf 138546787123228) (lf 17181638726) (lf 15638241445)))) (node (node (node (lf 10000375941) (lf 68726792478765) (lf 95668786429998) (lf 10000375941)) (node (lf 417827) (lf 140754603131070) (lf 1080963977804431406) (lf 417827)) (node (lf 3691307031) (lf 3383707) (lf 1080981570527608886) (lf 3691307031)) (node (lf 57729796874311) (lf 6443139139) (lf 738665111048454152) (lf 57729796874311))) (node (node (lf 1006739467) (lf 139654084739246) (lf 16107503700) (lf 1006739467)) (node (lf 8486322024707295297670) (lf 3440925) (lf 1080981569990737966) (lf 8486322024707295297670)) (node (lf 1564861) (lf 16107462684) (lf 16106750016) (lf 1564861)) (node (lf 1531287650685190164) (lf 94564442800156) (lf 9002803822876323872788) (lf 1531287650685190164))) (node (node (lf 1220629) (lf 69826975031351) (lf 9371765739143089799212) (lf 1220629)) (node (lf 8707709976289488486540) (lf 3547567) (lf 131953475452980) (lf 8707709976289488486540)) (node (lf 12685058221) (lf 94568939257900) (lf 1144052852273938496) (lf 12685058221)) (node (lf 193520556818512) (lf 100059853537308) (lf 1044925280483409956) (lf 193520556818512))) (node (node (lf 12282159239) (lf 16443580633) (lf 94564443127852) (lf 12282159239)) (node (lf 3691421747) (lf 3342691) (lf 900819985864589366) (lf 3691421747)) (node (lf 1441187619047702576) (lf 100066497396790) (lf 1144052852273938508) (lf 1441187619047702576)) (node (lf 16443547845) (lf 6443073564) (lf 140753864687732) (lf 16443547845))))) (node (node (node (node (lf 1335431) (lf 2023655) (lf 138546787287068) (lf 1335431)) (node (lf 188425) (lf 1040507) (lf 9371909854331165917228) (lf 188425)) (node (lf 1482805) (lf 3252619) (lf 900819987475267638) (lf 1482805)) (node (lf 97926681079912863791333380) (lf 10939433024) (lf 1135024762163822678) (lf 97926681079912863791333380))) (node (node (lf 4764803079) (lf 139104396091565) (lf 100066833203254) (lf 4764803079)) (node (lf 10773348923200854310916) (lf 3195139) (lf 95663149285422) (lf 10773348923200854310916)) (node (lf 1107989974220161190) (lf 95668450738204) (lf 1135039059707527222) (lf 1107989974220161190)) (node (lf 119310502109321) (lf 138554572243011) (lf 1153051256106614792) (lf 119310502109321))) (node (node (lf 9887797121270128132100) (lf 2007157) (lf 138554572603516) (lf 9887797121270128132100)) (node (lf 1044931881915941000) (lf 3359023) (lf 819754092523339828) (lf 1044931881915941000)) (node (lf 1466539) (lf 95668787241006) (lf 16106815552) (lf 1466539)) (node (lf 16510550231) (lf 95661806960668) (lf 140751985082388) (lf 16510550231))) (node (node (lf 46732801187861) (lf 17114783927) (lf 94564442964012) (lf 46732801187861)) (node (lf 855780697969082534) (lf 3424597) (lf 98962489573428) (lf 855780697969082534)) (node (lf 4362592303) (lf 95668450885678) (lf 117653516222540) (lf 4362592303)) (node (lf 133056343867554) (lf 1135007169977434140) (lf 1153051258119880742) (lf 133056343867554)))) (node (node (node (lf 872488965) (lf 15638241481) (lf 1144031961552699420) (lf 872488965)) (node (lf 1279038238836817932) (lf 1153060609204256956) (lf 9372080991117006307372) (lf 1279038238836817932)) (node (lf 1098981675319574692) (lf 3375485) (lf 963870381587398710) (lf 1098981675319574692)) (node (lf 125357748953220) (lf 16107462720) (lf 138554572243040) (lf 125357748953220))) (node (node (lf 11208302727) (lf 131957302001836) (lf 16107503680) (lf 11208302727)) (node (lf 99517413499013) (lf 3547567) (lf 900815589428756526) (lf 99517413499013)) (node (lf 9076653868811560468630) (lf 10939269148) (lf 109957605818432) (lf 9076653868811560468630)) (node (lf 44535388872717) (lf 16107503644) (lf 1153029266142167052) (lf 44535388872717))) (node (node (lf 1155209) (lf 16443662517) (lf 810742495222071340) (lf 1155209)) (node (lf 59926403964941) (lf 3506491) (lf 1080963978207084596) (lf 59926403964941)) (node (lf 8389140541) (lf 11275624524) (lf 1135024762163740736) (lf 8389140541)) (node (lf 14564376776) (lf 1135002771930857500) (lf 118757322784790) (lf 14564376776))) (node (node (lf 12080816260) (lf 140204310192311) (lf 900814489917128748) (lf 12080816260)) (node (lf 11879702697) (lf 3391835) (lf 131953475616820) (lf 11879702697)) (node (lf 8523341871) (lf 819754099167117364) (lf 131955757334604) (lf 8523341871)) (node (lf 6778560549) (lf 5637668892) (lf 1153051260133146692) (lf 6778560549)))) (node (node (node (lf 10000343173) (lf 15638012073) (lf 1144052852273938460) (lf 10000343173)) (node (lf 303139) (lf 14093884496544902398014) (lf 819750795330633774) (lf 303139)) (node (lf 1098981675319459988) (lf 3506557) (lf 1144014369366573110) (lf 1098981675319459988)) (node (lf 44535120453701) (lf 16107462732) (lf 107756837699611) (lf 44535120453701))) (node (node (lf 11342520453) (lf 1974447) (lf 16107503692) (lf 11342520453)) (node (lf 100617059377319) (lf 3211535) (lf 1135002771931103278) (lf 100617059377319)) (node (lf 532533) (lf 117653516083228) (lf 5637767232) (lf 532533)) (node (lf 5839167571) (lf 94562295316508) (lf 17180524558) (lf 5839167571))) (node (node (lf 3422724115) (lf 2023543) (lf 7896026213243641315372) (lf 3422724115)) (node (lf 6936768500368374268044) (lf 3408193) (lf 98961684168756) (lf 6936768500368374268044)) (node (lf 4094009373) (lf 139649252352126) (lf 139646433230912) (lf 4094009373)) (node (lf 8523620447) (lf 98962489376796) (lf 882795692287361060) (lf 8523620447))) (node (node (lf 5838921751) (lf 16577798361) (lf 131952938680364) (lf 5838921751)) (node (lf 16174686381) (lf 3514795) (lf 131953475715124) (lf 16174686381)) (node (lf 1564847) (lf 963869287243235380) (lf 138546787385420) (lf 1564847)) (node (lf 16443613413) (lf 139646432968732) (lf 127557845188688) (lf 16443613413)))) (node (node (node (lf 13221601413) (lf 68726792429645) (lf 95668786692142) (lf 13221601413)) (node (lf 1351843) (lf 17249067261) (lf 9297978763947629002798) (lf 1351843)) (node (lf 7986405415) (lf 3408255) (lf 9371909859828724056118) (lf 7986405415)) (node (lf 44535120453641) (lf 16106815555) (lf 118756383178760) (lf 44535120453641))) (node (node (lf 1155085) (lf 17248952557) (lf 131955758006358) (lf 1155085)) (node (lf 792726454291169416) (lf 3490077) (lf 9371909855430677545006) (lf 792726454291169416)) (node (lf 1548467) (lf 138549404860444) (lf 138546787221568) (lf 1548467)) (node (lf 1761367) (lf 131952938418204) (lf 1153018271562596372) (lf 1761367))) (node (node (lf 1946329107) (lf 17114783987) (lf 900814488306450476) (lf 1946329107)) (node (lf 8707709974640019669132) (lf 3195205) (lf 1144013269854847028) (lf 8707709974640019669132)) (node (lf 16980091061) (lf 900814494413422636) (lf 109957605851208) (lf 16980091061)) (node (lf 23623114832) (lf 100060658843676) (lf 140748494864420) (lf 23623114832))) (node (node (lf 14429642887) (lf 17248887001) (lf 131952938745900) (lf 14429642887)) (node (lf 92487031301390908245950482) (lf 3178857) (lf 100060658925622) (lf 92487031301390908245950482)) (node (lf 565315) (lf 100061195821110) (lf 131955757334612) (lf 565315)) (node (lf 16443547813) (lf 16106749980) (lf 16443547813) (lf 16443547813))))))
set_option maxRecDepth 524288 in
private def p11337 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x7e00f818c840302c4100465585ba0bc2329c143027a043a328c1d702d20a9a2fbc09f0bed193e0b482b08c9b056c235464b82d21902324c06b0225191e13d81108c8b075c0ee4633829a024a2fbc0a301b117c60a78632804b0a341e7401f804a007a101c1d704050f0604f83c08b430574088459d82ba16721e0c0a1017d06862f885f7034216820fcc1f903150a660a6814b029e0f0206fc1010531007e0ae801f0046037a16dc14f05b6182a0e0c1d50381190617d86118c2218d2128c15b0576181c18981eb007e1902114c22904a20a3a2eac10b0ba9054e030815288fb11f42454205840a082a321c1610291190610c80da85ef03f4043415582ee0bda048c0910c2e055231fc09f0142030231ec16502d2149205ac0c1016a031231dc29f0b9110160198147061102d600c80b482a70194202409182a6019c048461382b60aec303861288fb055423e46138626184c0f54639862e0ab41654021822200840874427884e10b231bc07d00f2002a018c03101cd082608780210c4902ee0738209017506560af8253032918d60a5817c8c4f05cc31341c583b2097416281b700ee0712190c173024d07ee08083208167043c0fd80b28c6705a40be42db85b605f2310c1010c4118c610a82408c5f0534316c063012106ee03181ba802b057405780148c57091c087410584c2093c08241258202049208ac15b022908c60ad82308c5301ac08642398472079a061c2790185016602c802d0105005600a80d68c4f09b4310c0810251187e0d881ea822b0244015805d0229109e09a8426817b05ec05e405982060164086460b829e0a2a304c22705460bfa300c2130355177e0ae80b104aa043a2ddc5bb0121177605882550225176e08186088bb3056c04886170055175e15085c984ce0c022ddc61102f902f605e8031012916d60a38141021d041608282448167043c088802101650456123811481bf037c08a459d8c2a079a190c173029109ae08082ce81bf051c06f426384c609ac0f3431d8466079a154c10105510ac614382b0862b075430642cb82a60b2a167c15d059d061e009818681ff027407f40e1813a038217dc15705f50b160b682c485ff057c17f431382b6024a166c15b0576181c04882cd00550c46031830d82b60242184c0b706190b160ec82c48607075c0ed41d183aa076a0d7c081035d048e18d81e904160744091827e8407076c30f8202806705c4019430182f60a7217fc253051d0b260ae80a905920b3a118c09303c20c640f5412d82f60a74118812c85fb05ec04a404b83ee0c2200ec01d00950ad602780be8523056c0f54195853e0a42023c2b5008d063e0ca818e85f7011404942f78146028407342f580f601fc00542ef83aa075c2a841ff8c32076a0ddc1b7037502d60ff80b485db099414e42eb8c02080a166c05d05990b96129829085c708940f342c182d2080a0aac15504920a2a0e2c2c103890b86024800a85bf0b6c0f542dd863607a2169c15b043207aa167c0a9021d0b3612381108527089c14942cb80c20242164c14701b10b1612e8202811b0544022806701190b061758320857f095c1014033816e039a007c00f0065061e0f781868567040409442a982e604a209dc1db02760bca14cc175029106be0b98094830f06bc0c34297826a133214ac171024d02f605080bc851b0a1415440938116024a046c08b0119023e045808e84170a1c14a4203850e0a5a0f5c285051907a6143829883c30b7416041d385ee0bd207fc2d301fd04ee189813a83270c740c940e1860203820d4c2fd03c1066617d81e083270bb40e9413b85de074a07fc2cb01fd038616480fe816b027c05a40b3813e02ca015c15b051500362ec800d005616d206dc0db02820382095c01b035100460b8860a801b04ac2ec800d002206540cc85d700360632043c2bf02760bdc16740118bb6021c09585d904060042043c00d025607a40f5820a801b1674095800d03421762013c31305c900362ec859d004e021c0c982d3056600320c9c2e30256080c0c942b183ae188213fc31d059a04ea043c5c9010e1672105c2e10bad04fe02880de825b097c0f3412b8256177205dc0a1017504ae2ed827f0bbd029e15882de801b003401940118416064c05382fe801b00442dd8059001a01aa08bc12b028604b2089c117027e044a06ac0d5062a0c0c162430d82e20492168c13b05ba0b42185c0a300150a6e14d823c832706040c9430586020c12184c0a10412079a158c30d05610b9e18482e685c3069c00d818e85570c4415582c385e6076a0c3c17f030d029e18582e0812f025c05342b5856a0b0a312c05900d501be03781da8c47084c120461b82ce186a154c15904420a32153c1dd00df05f417a82f705b101b6036800300dd000600082a9054d18860ee82990c3f0c6c178461d8202049a30dc14f02f902f610480bc860f028405e42b5860e0ad2174c31d05d1186615d82f285d70bdc1754617855a0c5a309c03f0432184a30ac0a3014a0522309c0cb01b90a2e142828a8c230b5c15dc3130575183e054815d01ad11c60a7814b08e118360db81c48c170404304c0cb02ba0522048c08b01210b6e30382d6855f0abc16d42c7863a0b1a303c31306210c6e18e831a8c0b00fc06e460382ba0362300c31b063a0b52156c2ad057d17fe045814d0121) (ReplayFast.packedGroup 6 0x3c00380050146002404f80290c1e035c034816102ea006c006809f0baa16fa00dc00f0146003400380290c1e027c06b816102ea001400480690026047400d80810b7a0e4412483868053003400780a1013e0ad2009c00d001e001c0668046801f003c1ab823506a5003e014834d06a20d540b48013001e10a2014c34d014604dc1a4815f03f6043a009c14f001a027c066804702fa0b5c1288322801f0d141a6800d01d605541a3400d83c60424019805300a2011407a8013045e027c0068397013e038c073800f036206b42d7400f8b72169c2d985ef0052003a009c1e3000a0642006c5b1001a16dc2f585fb007a07bc06981b30025011608483528067042c029810901d2027c06a80450532047c152823b006603ec0b18097018604bc089805d0b75035607a812706990116074834d008a03bc06a410b853e042a087c1350695030e050809f0185042e084810b021e03a4091838f045a085c0be412386c60e5c16b82bb05f60cf2087c0e901de192a085c10b0146027c0b0813e8217078c0f2822e81cf0284073404586ba0cbc022838481ab0d9c1ae8391070a03240ac822101aa0a32084c0f9069a03dc1a280f3068e0c8c0d1834e81cf179c2f285ab01a606c41b040e3801a16a40d885e081bf057406f40c5842a03c406280190181007600e82ca814b099414f81790539025e13380e6811b0a1c091401f83f2007a027c2a10259011e04b80a3013e03a402385f70c0605840ba808107220524197404784da025c051809f01d209c4023813d01ae023402783c106a5023607480a3013e035c01f8219044e03a408f82310211011e05180a50c860234074804702ba0202046c2190146027c0748227023e038c1b58231052200fc18b80d7055a0574046817481c7089c07480e30213178c1aa40e382ce089c08f814d01160864050809f050a0a441878317055a043c18681750212042c13f80e3047e174a138c219012e09c401f8273072208c41974273844e0e3a138c219012e028c04f80e901ae05840ae8391065e0a541b8426d81d205520a4c091070d049e09b81490691025e0938344808f078c11585f68027004c0238096845b052c0a68324842f05a40b3836c83cb03d41a9417586e2020608f8175010204dc1bd4081826e0dcc0118377026a02041b74175823e0e8c1bc80910735043e0ae80a5013e043c016810c824f03a4003411f867e0cf419c81750682053c051809f0852029c074811f0432180c09341758542172409a832a8293057416f4127826e0ca208fc0e9000e0c8a08ec2790c7d045e15d82ca81cf02840528175024d02361658326806705ec30a401b8bda0cca003c63f0142028c10a8007023a05dc07340078c7e08540038381026a0e3a003c63f003609cc10a80330102001a019c0a1022e02341c0401b8c7e085405080a3013e052400d811d01ce00cc329811e803718fc10a81e3045e18fc10a8149000a002404f801b03ca192408f41e58c7e09dc10a81e501420294093826d02ea08f200dc63f042a085c0a48283045a006c1af422d8c7e08540f280a30bd20c8417f811f0b9200cc11e414983c6028405180a504fa09c40a482df04a604f411680e7024e04741ac83210bd10d661ae813506b1052605080a5029204f4093811f8b9a170408f4149814602940a481730b960e0208fc13706f904761b4836301d60e3a046c11d023d021e043808c86430e941108396852b18e414840078142001c00480a50642020a136c0a1014a0a52097c16502ce0d92040c0a1014a05cc040826d025d0cce199806106e517b603180650651178e10a863e8b9b17041b745cb85be1706099813506e10b7e0028009014a027c31442ab816e18720d1c16701d619020c3c2210243053c16f817c801f068c007411d824204742f1411f8b9a047c2e540a783ae0aaa007c187014e003a0a3c063011d05060a3814102190c5612b8314885305a40eb84288b5b055c31642ab855607aa2d2c16d056110f610782ca85cb017401f808e81a3057c172409382ae0344049443380c6171a214c14f00dd0bb60bd82ec88471864165441b82c2089c147429382c20a4a1d7c25705650bae080811184a6057c08841b38bd606cc2d842118152044a107c61903bd07d610a828083e705a410141f181ea0b2201dc03b0619066e30282fa832f0bcc15d8310831f0404166412581ea02a406d4089857a0b9c0dc406782b60aec303861f062500ee30b8290805b091c02e85d88047018c186801d8c32074200dc27304ee007401680230036169404485c6805b09dc139802d0be9007613b8273003a00b413b82730be9007600e818e805b00b42f6402f82d2076417585f0803b0844106820f086609cc13b81f3003a17b2016c1970bf100761398277003a066c2d2401d84220834217827103ea00743298113041e005c09a8429007600b40178124803b0834108842304e609dc138820f041a07c40f98211003a196c21e82490bf9007617f822908660ebc211843d083610dc0338045030a170400e85ac8cb7084410684468337066c2fa465982de080a326c14d0c9908a60b08228824705b4091465583ae19540ed464b86460d3c1a2834d0c960d5a32bc16902ce0594250464d82ae1932302c6170519037615d8313007e057406e8147059909561668313028e1812100c2550401)) (q (ReplayFast.packedGroup 6 0x49e09a83b4824b0ed414683e6810f021c1fb40c385f6030c2364123846e0002082c1db0c3216b2033c2dd05710106054800b024a048c08f400d87d20bec22e4001808200040068067035e04d432a8516801b039c0064103826a04dc265404382e20aaa006c001008206bc09a8512800300340008041020608d4021810502d208d408281b5035e075c093812d026a1252096c47100de04d40758454824f06bc009811d826e04d42644105836a06bc09a850a808708d40218105021305a432a4105836a12c423981a307f1040e0068001036a01040d781350a1100360e6800d020609940e34103847a081c0e340e3829e0534200406782ce05a425c40418082019c069c53d01ce150429f81d703b60bcc15d83ed062214da033c00101a601040da853307d606d429880e70a6a075c03382c281a70734000800d01a6049c17640418206038c02084a50a8205bc143804308c2032402184610a6e0a8c0d780d107da13fc26a808b0b5a055c17b40418206038c00081b5020a0a4c0d780d1001a128c296853509fa0fac22f804109a50416151810381c60004069c53d036a14c411e8207039a071a043c2fb08d901d620b83b107860fa41ed860b015204040ae862a80e70ec41e180d307d101960b38148803f14141468452800301940d7801f025e01940d7801f000201cc022810880e704d424f401f80ca007c0398075035e193c07e80450902068c2b5407580e6007c03280010c9e123c2be81a3082d01ce00f81af00ca039c043812b011d007e032800100e6007c32781af0026035200fc1af009a075c0ee82f3027e04ec0814013820a08cc00f8013001a0632039c00100ca06bc0398074820704dc09a84ce80e708d409f8235008a01ca03ac1af046a04d429340658002019425583c7008a129a035c46d07ee066c2a0406580ca06bc000806b00ea05bc158407587ee01142a4406b8a0a15740b582b080cb000411a811c800301940718001035e01d4096812e8093040c024806a825b075c0ee82f3057618bc084c135092d01d60d78135094101960718001051201d40a3812d0546034403685c50c9e042403283da825b054409683be82a30f0c043812a828f00040718075008606bc09f40fd826a0fa2043c2d903a6077a03ac1af00ea021c151864f01a20352043c14d010e1944075808f826a116a043c13508ba068c28b4075835e010c02681d703ba0bcc15d862f00e704d428c404d826a14a2020c28702de0324043400181c6000425284ad03ae077417982bb02aa12b40eb81dd05e60aec1e382cb0922094c2538147007e056420e40018002038c0d7804d00820f741fb83b707a605ac14381d70192054407e83f303ba0a8c178859b04fd010602082a300da1714031806109ad0136039804d07e501ce00080e30082013615180d0808311a429e82fb0576156c179864480030004021804107e5010e1518292808310f426e400181c606bc30483f30a0605ac0ef82f3057605d404a8143011e01d4039853d05620e4c2a481470082010c00082b7009a00cc2db408f83be0bcc15d816102c600fc04785cf0ba20174323417580f601fc00581638c12094c217815981ea047a0aac44b05f60f1a0a5c2fb0596113a0a4c0eb030d005e0ae8016827f04d41f2413b82ba059c0a682a7026a03a400b8526825f04d41e240fb829a0b2c07d412b82ce04aa096c14b01d61942095c0eb0c69030e3178480810f055c04580fd010d00661198306801b0734109800d0c01005e30380c2802b006400b81410029030e16980c28253112416683b0824f071c103829a824707dc06dc22b01b5047e05485b50c1d00ce0e582750391007e11980330026062400f411d83be044617982bb07e6151c1888558821f065c0ed410b84a60824088400d8256003200fc18b03fa007a058c0b10065042620380e3081103ee31684f081cf0a8417640e3853e0bb206bc4df087a0fda006c00d0391035609a813709a1004e0098033041a0802069c25304d5030e15d8254814704d422b409f84960c1404b4027804e06a204bc027033100060138000811304d428e4083826a1262038c5db0022020a034c3110afd014614f8229053a097c014404f85720c3c0498290804f027c0138395009e0e82013c02705da0a841cf8051004e0bb4150829f074e056c028862d00c6025a013c17b00a202240c1818101460bc417982e90576009c165807106ea0e241cc813503aa07041bf81c304ae01a2051c08903a20e64027838a80e301c402840a182c2062c0fc81fd051d027e044805103060a1c04581d7027501c60318070812f0af41738070801309a4130800881130e741c6804f809e0142042c02100090206006809480e305fc0c181b880d30404038812880a705ec137862080a30cc40298337035e0142029c3350676014c0bf818100d2165c0298069037e060404081cf0b310206029806903b2060404081db02fe060c0c082f105e60ba401381c3010a06e2040c599034e1652034c1d9050e060c09d40538306060419d834303aa074417882e9038601c417e4051826a0cb2027c17f0306018c044862e808f04043134045841e0c4201ec1010b41001600286368067001418e4029800a08e200dc005009d004e00282e2801f0014131400d800a0bd2005c00505c1002600281e6800f002c002c013001a) (ReplayFast.packedGroup 6 0x24a018c031001a074417982bb008a010430480ba808b00c40e882f30c0e0aec178831b05f200340228107070615041f6853f058a022c0ad830d06260a4401584ff00be07b4123801708c2033c10e804b046e1292025c28702de1964168825904b6025a022c03103a20bcc15d800d008304141f64031801a000429c4025842a03e41208223001e0a04126804b0169007e0af825305fe040411180b3001e07d200bc15d020200842ef800f010d003600b800d000200c400f8025053e08ec2e48127008207540ed82f9055e04ac0974041826a0f82012c01f0062005c0068001053e08d411d85c9004a074417982bb05f6023a012c0a30346020a00fc031002e0034000801f008207540ed82f305f2181c1578135024a1724150823b004a04ac1df4041815608ec1e5401f8062005c0068001003e074417982bb05f618bc11a847e803f08d400f4025804a0eca018c00d006205ec0284031802e00340008235008216240ea81db05e20bcc15d8045009e08ec0ea8030809f07540b381db05e60aec20a8447029a18cc2ff80a900de00fc02e85dd01d2036a018c3cf006212ea022c1db05e60aec0424041801a005c11a804103aa076c17986070c1604d41238045009e08ec011849c809f076c17986070c16091c17c82af026a186c074802300e101160ea81db05e60bc415d813707b200c427740418002003400b8235047612f417e806700820b5c15d80690815010630d8089087e03a403e80790081008e06f80730b69005e011800d0002005c0ea81db05e60aec17882e9008a013c17d863b07ba01dc14f8301062a0fba027c1d503b60bcc15d82f1076e00c4231404583aa076c17986070576011417d828d07e9011611a84688047013c022800d000202bc17e802301ea10ba011c17b00b2032c011405982ba02f421780a900b102be11a800c80b3016405f4045801a000400b81d503b60bcc15d82350089021627d82cb0829013e027800d0002005c0068195046a075408881da80eb181c15d811480e702bc00282fc80d702e430e404f801a01ac0ea81db05e60aec02785c880d700340008016809f0a84022c4dd05960fca018c08b036e00c43164017846a1532006c06b002e0004022804f00e6074417982bb026a0032027c001002e01ac022804f03aa076c17982f90c0e0abc03a83c3051a04ac20b83d1016e04040af83b104a6021418440b7826e0f6a03ac06b002e0004022804f03aa076c17982bb0185013e2078487034612fc11b858a808b011406a807303aa03f40ed82f3057605343168075009e059428d404f829a076c17982bb00de04d40748253009e10aa03ac14d03b60bcc0ae807502ca195c29580ed0c2501d60ed82f300de04d407480710a5501ce09a851e808b031402281d502020464066807500e6076c17982bb016d01d60ed82f30c0e041c066807503b60bcc15d815d0bfe017408680a9025101162078045007a1632022c173008a06d42b0858b012a03dc03c807d0882002c09d4045808a1602062c0c503aa076c17982bb026e03ec1ed40c5826e13d204bc0e1012d02de2ff805d05d502ae1dd80650819021e00282a880e3181c0a7860b03d6091c10c82c901ba0ea2035c109002d019e09b84f280c303c405b80c5000a1012018c1390325005e00b80310ab5013e054811f05ca044a01ec15d02e6040412985df0042003c00282b28063005c00081d70a9a076c178831b058a140c1f981d703b60bcc15d82cb03ae076c17982bb05f605cc26e846902ba040404a807900fa0b342ac864304a600841854023806201c200fc5890816066c2424017846e005c1fb83c702de195200bc001002e007c2a881d105e60aec1658023010d007e00f81d105e20bcc18d82bb058a0b2c17d802308a6112c0a5865902be040412b810b0551008e15180f70c12089c31184d700da073c219401f85de007c01e81da803f0a8c07b8609044e1364311806d039e01842e340178002007c2a881d105e60aec165855d010e005c26f401f8002008c02781d105e20bcc18d82bb0c0e0b14165801f0a0a005c263404f83ae0004033403d85e60aec17d84648047008c2a8855d03a2056c03582f30576181c165830d0516137c02e82470079008e05581d105e20bcc18d82bb0c0e0b2c17d804f08d619341ad844b0046029c14586590436087c069c259013f096c04f404f81ee013c0eb816f03d102ae0eb80678a9e043c2a1401781ee005a027c4ab002e124201cc2d5009e18d2000c03900ce06bc0558001024600e4069823b0af5034e03381af0072035a052c0c703b5019e000803907da034c052854102ee06bc04a807b00fe019c05d40d38072034a033c0ed00cd041616584d481af0c0c063c2f3057618bc09a850c81770fb42a084610a6e075c08240ab826a0f7a033c4ff02da075c065800b0176183c0f484d5022e0c7a01cc03904760002026c0ab018d00e600081af024600e4033804d03ae023c09f81ff05f5019e0bb809500fe01ec0d780cb01da002c05d860f023a06bc06580ed02ee025403d807f001602ec30780d48073048c00081af00720fcc281855b08d205b40eb806705f500e60bb809500fe01ec0d780cb01da002c05d860f01ae06d402a80390a61035e0d7812d01ad047632781b500aa00e408e413b80720152096c1d70b4a07741ee8423098d))) (q (q (ReplayFast.packedGroup 6 0x4600f80e9008500360638027001a016405f400d80e601ac080862701aa0034041801100b50036063810102ce00e4006825704ce00f4034400d811e0aa403e807900d6003402dc0b3033601d2006c0f50016003201cc06b063e0c6c166803902ba02ca02cc137018d008e0d0802301ee167a02bc0c3026603b2029c16902ce0162025c11f009500ce03180c4802704dc05e4003800606bc009802b826e04d407e40138056004c0298027021900ae0738013800606bc0098027826a01c2009c013004e06bc0018135020a08dc0384027803e000c00d81af022a041c02d807b00fe020402e801f053200cc16a82d7063609fc15d8607040a009c0468102804f026418682910056015c0f68243011a02ec07f821d004d020600181af0192045a03fc01f01d101ee09a80e280bb000c0d7805c80ef021404e405d80660b54163811501ca03ac08b405b811600ee09a8102806704ac08c401b850e0a1402f40098186028407080910085000e0d780ed003e010c086806d0142048c03b8003016a03240ad80e1011605b4143862d05720c6c13f811b0415000e06380f5000601fc0e5803300360022001c0f50006002c0038055006e029a001c0f5018e007c02180a1021a01b40d780ed02da000c03d8081028604f40a2805b00ba00ec18685d904320ae412380d90636082c0998257018609140584123846e031a086c0e7018d03a609a80e881ef06742d140f581ee03d4047406b803e0432007c10102e6005c2ef824f001e01ac2ce411f826e032a08ec01f0171033e06780b503360282042c1090146021403280a0823302d408bc13501750006000815280630004018401f8002007a08ac0010c79044e000842682230004226410f8002130a086c0010b1d042e00085768213000420941058002126a081c00107c503f600084cc81f7000428840f18002141a076c0010a0103a6000852281c7000429240e18002151206fc0010b050376000848281b700042b640d78002152a06ac0010b0903460008586819f000429d40cb800214ba063c0010aa5031600084ec8187000426d40bf800213da05ec00109f102ee00084588173000424540b7800211d205ac00108cd02ce0008488815f000421040ad8002107a055c0010831029e000842c814b000422240a380020ef2050c00107e1027600083fc813700041eb409780020eb2049c0010869023e0008442811300042184087800212ca042c0010799020e00084c080ef00042544075800215d2039c001082101c6000852080df00042b2406d8002155a034c0010b21019e000857880bf00042c9405980021312028c0010919013e0008562809b00042af404b80021382024c001095d0116000846e808700042aa4041800211f4228403d83b20b02016c247037500960008492804706940cf85f2804300dc026401f8046008400f803d084d008e010801f015203d412985b50c1e084402482ce803f0084011822701ee0a8c311806d0142007c26d853b0a8a14bc0a981850b85007e01180210546106c123822701ee188c09b83d709ce13b4270862f00c6061400f82bc8047008c2a9402180420a8c0688024805303e43184025804a00b409b8025005100b614b84da804b00b4012842c806303ac20f402d804a04dc210402580420a8c01240218042154a014c1330a0100862ba802909121044016859102d20bec15c831b02e604dc27b815f04a6040417580470042161431281d9057e0aca016c63b005304d42904023826e13da00fc2e70379007604d809d04fd006e106822504810036054860f023e00b40a040018036007c006800103aa007403b829f0602095c0e882f105d2183409a8536803b0004011800d09fe0f7c0a681d105e60aec316850c8037006c00f800d026a08d429e401b801a008c00081d105e6181c15d801d003e145427f83df0c1617fc123805d02261094056801b0a250006011800d0002011200ec023001a0004014801d0206135200ec01d07be04c41f64029806214e2011c01f0c760034011804107fd008e000800d003e00a40e882f9055e013c02080510a7e10e413380230086012a028c2f300a214f417c82af08ee04ac25a8267008610da028c10100e6057403a404f8002003400f802903a20bcc15d82cb09d201062eb801e805308d42b740238202008c2ef824f0051007e0068041003e15ea020c01f0082003400080450a2605b412e8202808b014429c4041809e011400f800d02e601040af8101007a02ec08583af03e5010600681d105e60aec020813709d10116000800d003e15bc0e882f106360b1417982bb00b201142894059880214fc3178568808b181c29e83ff01c604dc022860b09d211dc123801680a304d4287404f801a007c000856e809711e409584b6806304dc272401f80620034000804b009e0fec20181f304ba0f7c09b82a307aa182400f404f80020034018804b009e074417982bb0bfe0174165862f09c60bac063404f8ae6075c09b84e50546182400f80a48097038c02583fb080610040e881f3014e10a417982f904ba08640748607055e04dc1ef828b07560f54123806105920f2409583b88097012c0e882f305f20aec157862f059604d408484eb0a2e013c23d812b0972018421d404f82ba063c2b4404b8ae615c40eb810f0acd01160b481d700de0c0c05382f30576) (ReplayFast.packedGroup 4 0x102002c0130512001400380a68027007c02180df002a00ec31782bd05ce004c0238017005a0342009c01f0026010a00ac11d0076007c06f803d021e08d402f816f008603ac308862e800f002c01c801b007600f400380450215001e01e805302e6025403c8007002a00da003c0490462048401f8027000e015200ac03d0006041c00a8027001a00160b98095009208540108004802b0534045817d05b6012c16a82d703da007415d862d002a02dc06e821b01a600ba00ac14d02fa0b5c15d862d01160b5400e82db03da066c10e80c901b609fc0178243013d002e0b980330092025403e8079000a002c00a8054806705cc024809500fa01e40058055000e00ca025c0870c82044201dc0a10076012c051804902e6025403e80790016015400380968097007c066803d00ed01260258049003e012c08580f50089012e00680f301f2013402580ad00ca024a026c0f5001a03e4055404b801a03e40534049803e03bc0524045803e010c08780b90346042201bc0510336019a018c0f90275009e01880aa800f00dc01a80068047009c09a81030176066c07d400f8356008c007403d846e0032007c00f019500e62eb800c801f013c09a804b01e202240078061008a012400f806f00ca0132019c0a7026e02ba000c0010066026a013c0cf0085)) (q (ReplayFast.packedGroup 2 0x1c0048001002200f402480c1015200540018017026a041405d80650009005e00080ed01ae0714070401580f601b2009c0010225002e0008113042a0032004c2350019001e0008057000200aa002c0fb0003003400280130512002401e80050002004c01d8289026e0c3401282bb03c20b5c18c800b0256) (q (ReplayFast.packedGroup 1 0x3400f8003005209ec0f8802280070004008800d0076001410c8231007e000c01881ce800b0034000803d0016004c002800f006a0062002c0130016) (ReplayFast.packedGroup 0 0x1022600040088005000e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok11337 : (runProg 5 (evenMask 217) (s11337,get4 s11337 0) p11337).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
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
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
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
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [12] 0 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6625 := (m.poolC false [39, 63] [12] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  intro h12 h20 h28 h44 h46 h56 h64 h72 h76 h79 h80 h99 h103 h104 h106 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u103 (R u79 (R u72 Z335 72) 79) 103)
  have u8 := (R u72 Z353 72)
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u78 := (R u80 (R u79 (R u72 Z805 72) 79) 80)
  have u96 := (R u80 (R u79 (R u72 Z811 72) 79) 80)
  have u112 := (R u80 (R u79 (R u72 Z812 72) 79) 80)
  have u92 := (R u28 Z1413 28)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u109 (R u103 (R u79 Z2423 79) 103) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have u101 := (R (R (R u103 (R (R Z2025 u71 71) u99 99) 103) u104 104) u111 111)
  have u119 := (R (R (R u103 (R (R Z2028 u71 71) u99 99) 103) u104 104) u111 111)
  have u110 := (R u109 (R u101 Z2315 101) 109)
  have u105 := (R u109 (R u101 Z2322 101) 109)
  have u125 := (R u109 (R u101 Z2325 101) 109)
  have u117 := (R u119 (R u113 (R u101 Z2719 101) 113) 119)
  have u55 := (R u119 Z2787 119)
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have u37 := (R u101 Z1871 101)
  have u102 := (R u109 (R u103 (R u101 Z1899 101) 103) 109)
  have u69 := (R u109 (R u103 (R u101 Z1912 101) 103) 109)
  have good : Claims4 f s11337 := ⟨⟨⟨⟨⟨(R u1 Z18 1),Z2574,(R (R Z5163 u78 78) u102 102),(R u1 Z18 1)⟩,⟨(R u79 Z557 79),(R u124 (R Z3100 u92 92) 124),(R Z5493 u106 106),(R u79 Z557 79)⟩,⟨(R u93 Z1281 93),Z3823,(R (R Z5658 u96 96) u112 112),(R u93 Z1281 93)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z4498 u56 56),(R Z5842 u106 106),(R u49 (R u1 Z1675 1) 49)⟩⟩,⟨⟨(R u65 Z69 65),Z2754,(R (R Z5347 u20 20) u112 112),(R u65 Z69 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R u124 Z3295 124),Z5531,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u28 Z1370 28),Z3885,(R (R Z5698 u56 56) u112 112),(R u28 Z1370 28)⟩,⟨Z1828,(R Z4671 u106 106),(R (R Z6856 u44 44) u104 104),Z1828⟩⟩,⟨⟨Z256,(R Z2892 u104 104),(R Z5407 u20 20),Z256⟩,⟨(R Z1037 u92 92),Z3458,(R (R Z5577 u56 56) u112 112),(R Z1037 u92 92)⟩,⟨(R u93 Z1486 93),(R Z4186 u78 78),(R (R Z5724 u96 96) u102 102),(R u93 Z1486 93)⟩,⟨(R Z2210 u44 44),(R Z5100 u78 78),(R Z7250 u44 44),(R Z2210 u44 44)⟩⟩,⟨⟨(R u12 Z471 12),(R u124 Z3028 124),(R (R Z5455 u96 96) u102 102),(R u12 Z471 12)⟩,⟨Z1147,Z3642,(R Z5612 u112 112),Z1147⟩,⟨(R u93 Z1535 93),(R Z4334 u102 102),Z5778,(R u93 Z1535 93)⟩,⟨(R u49 Z2505 49),(R Z5132 u78 78),(R Z7560 u64 64),(R u49 Z2505 49)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u119 (R u113 Z2614 113) 119),(R (R Z5177 u78 78) u106 106),(R u65 Z31 65)⟩,⟨(R u28 (R u12 Z579 12) 28),Z3158,(R (R Z5499 u56 56) u112 112),(R u28 (R u12 Z579 12) 28)⟩,⟨(R u28 Z1310 28),Z3861,(R Z5668 u56 56),(R u28 Z1310 28)⟩,⟨Z1754,(R (R Z4527 u96 96) u106 106),(R Z5858 u56 56),Z1754⟩⟩,⟨⟨(R u1 Z100 1),Z2778,(R (R Z5359 u20 20) u56 56),(R u1 Z100 1)⟩,⟨Z920,Z3320,(R (R Z5537 u96 96) u112 112),Z920⟩,⟨(R Z1409 u92 92),(R Z4138 u78 78),(R Z5704 u56 56),(R Z1409 u92 92)⟩,⟨(R (R Z1865 u99 99) u104 104),(R (R Z5076 u20 20) u78 78),(R Z6958 u64 64),(R (R Z1865 u99 99) u104 104)⟩⟩,⟨⟨(R u72 Z285 72),Z2965,(R Z5417 u20 20),(R u72 Z285 72)⟩,⟨(R u29 Z1044 29),Z3559,Z5588,(R u29 Z1044 29)⟩,⟨(R (R u93 (R Z1499 u77 77) 93) u125 125),(R Z4262 u20 20),(R (R Z5737 u96 96) u106 106),(R (R u93 (R Z1499 u77 77) 93) u125 125)⟩,⟨(R (R (R Z2237 u99 99) u105 105) u111 111),(R (R Z5106 u78 78) u102 102),(R Z7312 u104 104),(R (R (R Z2237 u99 99) u105 105) u111 111)⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),(R u124 Z3033 124),(R (R Z5460 u56 56) u96 96),(R (R Z506 u76 76) u78 78)⟩,⟨Z1201,Z3716,(R (R Z5621 u56 56) u102 102),Z1201⟩,⟨(R u29 Z1557 29),(R Z4406 u56 56),(R (R Z5800 u102 102) u106 106),(R u29 Z1557 29)⟩,⟨Z2522,(R Z5137 u78 78),(R Z7668 u44 44),Z2522⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u124 Z2669 124),(R (R (R Z5183 u56 56) u78 78) u112 112),(R u1 Z37 1)⟩,⟨(R (R Z694 u16 16) u46 46),(R (R Z3207 u110 110) u125 125),(R Z5510 u96 96),(R (R Z694 u16 16) u46 46)⟩,⟨(R Z1356 u92 92),Z3874,(R (R Z5675 u102 102) u112 112),(R Z1356 u92 92)⟩,⟨(R (R (R Z1763 u97 97) u102 102) u106 106),(R Z4546 u96 96),(R (R Z5865 u56 56) u112 112),(R (R (R Z1763 u97 97) u102 102) u106 106)⟩⟩,⟨⟨(R u65 Z128 65),(R u119 Z2818 119),(R (R Z5377 u20 20) u112 112),(R u65 Z128 65)⟩,⟨Z927,Z3352,Z5550,Z927⟩,⟨(R u28 Z1414 28),(R (R Z4147 u78 78) u96 96),(R (R Z5713 u56 56) u96 96),(R u28 Z1414 28)⟩,⟨Z1940,(R (R Z5087 u20 20) u78 78),(R (R Z7015 u64 64) u104 104),Z1940⟩⟩,⟨⟨(R u80 (R u72 Z393 72) 80),(R u124 Z2983 124),(R Z5438 u112 112),(R u80 (R u72 Z393 72) 80)⟩,⟨Z1111,Z3596,Z5597,Z1111⟩,⟨(R u29 Z1505 29),(R (R Z4294 u20 20) u112 112),(R Z5742 u96 96),(R u29 Z1505 29)⟩,⟨(R u45 Z2305 45),(R Z5114 u78 78),(R (R Z7376 u64 64) u104 104),(R u45 Z2305 45)⟩⟩,⟨⟨Z512,(R u124 Z3080 124),Z5471,Z512⟩,⟨Z1234,Z3758,(R Z5637 u106 106),Z1234⟩,⟨(R u93 Z1590 93),(R Z4426 u96 96),(R Z5805 u102 102),(R u93 Z1590 93)⟩,⟨(R u113 Z2549 113),(R (R (R Z5143 u78 78) u96 96) u112 112),(R (R (R Z7769 u44 44) u99 99) u104 104),(R u113 Z2549 113)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z2734,(R (R Z5322 u20 20) u112 112),(R u65 Z64 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z3235 u55 55) u64 64),Z5526,(R u49 (R u1 Z846 1) 49)⟩,⟨Z1360,Z3879,(R (R Z5689 u56 56) u106 106),Z1360⟩,⟨Z1821,(R Z4651 u106 106),(R (R Z6573 u44 44) u99 99),Z1821⟩⟩,⟨⟨(R u72 Z186 72),(R u119 (R u103 Z2830 103) 119),(R (R Z5388 u20 20) u102 102),(R u72 Z186 72)⟩,⟨Z971,Z3451,(R Z5558 u102 102),Z971⟩,⟨(R u29 Z1472 29),(R (R Z4170 u78 78) u112 112),(R (R Z5719 u96 96) u102 102),(R u29 Z1472 29)⟩,⟨(R (R Z2158 u44 44) u46 46),(R (R Z5093 u78 78) u102 102),(R (R Z7166 u64 64) u71 71),(R (R Z2158 u44 44) u46 46)⟩⟩,⟨⟨(R u65 Z434 65),Z3011,(R Z5449 u112 112),(R u65 Z434 65)⟩,⟨Z1143,Z3618,(R Z5602 u96 96),Z1143⟩,⟨(R u29 Z1509 29),Z4322,(R (R Z5748 u56 56) u96 96),(R u29 Z1509 29)⟩,⟨(R u45 Z2394 45),(R (R Z5123 u56 56) u78 78),(R (R Z7531 u99 99) u104 104),(R u45 Z2394 45)⟩⟩,⟨⟨(R u79 Z550 79),(R u124 Z3089 124),(R Z5479 u102 102),(R u79 Z550 79)⟩,⟨(R u72 Z1246 72),Z3764,(R Z5645 u112 112),(R u72 Z1246 72)⟩,⟨(R u93 Z1594 93),(R Z4450 u112 112),(R (R Z5810 u102 102) u112 112),(R u93 Z1594 93)⟩,⟨(R u113 Z2554 113),(R Z5156 u78 78),(R (R (R Z7802 u44 44) u64 64) u104 104),(R u113 Z2554 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u49 Z2578 49),(R (R Z5164 u78 78) u102 102),(R u65 Z21 65)⟩,⟨(R Z562 u76 76),(R u124 (R Z3101 u92 92) 124),(R Z5494 u112 112),(R Z562 u76 76)⟩,⟨(R u93 Z1286 93),Z3830,(R (R Z5659 u56 56) u96 96),(R u93 Z1286 93)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z4517 u96 96) u102 102),(R (R Z5845 u106 106) u112 112),(R u49 (R u1 Z1679 1) 49)⟩⟩,⟨⟨(R u65 Z70 65),Z2771,(R (R Z5348 u20 20) u56 56),(R u65 Z70 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R u124 Z3301 124),(R Z5532 u96 96),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1375,(R (R Z4126 u20 20) u78 78),(R Z5700 u112 112),Z1375⟩,⟨Z1831,(R Z4702 u112 112),(R Z6863 u44 44),Z1831⟩⟩,⟨⟨Z265,(R u49 Z2902 49),(R (R (R Z5408 u20 20) u56 56) u112 112),Z265⟩,⟨(R Z1039 u92 92),Z3491,(R Z5579 u112 112),(R Z1039 u92 92)⟩,⟨(R u93 Z1489 93),(R Z4187 u78 78),(R (R Z5732 u96 96) u106 106),(R u93 Z1489 93)⟩,⟨(R Z2211 u44 44),(R Z5101 u78 78),(R Z7256 u64 64),(R Z2211 u44 44)⟩⟩,⟨⟨(R u12 Z472 12),(R u124 Z3029 124),(R (R Z5457 u96 96) u106 106),(R u12 Z472 12)⟩,⟨Z1149,Z3651,(R (R Z5618 u102 102) u106 106),Z1149⟩,⟨(R (R Z1552 u78 78) u96 96),(R Z4354 u56 56),(R (R Z5779 u56 56) u112 112),(R (R Z1552 u78 78) u96 96)⟩,⟨(R u113 Z2510 113),(R (R Z5133 u78 78) u112 112),Z7576,(R u113 Z2510 113)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),(R (R Z2652 u20 20) u60 60),(R (R Z5179 u56 56) u78 78),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨(R u45 (R u29 Z628 29) 45),(R (R Z3181 u46 46) u64 64),(R Z5501 u112 112),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u28 Z1321 28),Z3866,Z5671,(R u28 Z1321 28)⟩,⟨(R (R (R Z1759 u97 97) u102 102) u106 106),(R Z4531 u96 96),(R Z5859 u56 56),(R (R (R Z1759 u97 97) u102 102) u106 106)⟩⟩,⟨⟨(R u1 Z101 1),(R (R Z2781 u102 102) u117 117),(R Z5362 u20 20),(R u1 Z101 1)⟩,⟨Z923,Z3331,(R Z5540 u96 96),Z923⟩,⟨(R Z1410 u92 92),(R Z4142 u78 78),Z5707,(R Z1410 u92 92)⟩,⟨(R (R Z1869 u99 99) u104 104),(R (R (R Z5079 u20 20) u78 78) u102 102),(R Z6970 u64 64),(R (R Z1869 u99 99) u104 104)⟩⟩,⟨⟨(R (R (R Z298 u69 69) u78 78) u102 102),(R Z2970 u60 60),(R Z5420 u96 96),(R (R (R Z298 u69 69) u78 78) u102 102)⟩,⟨(R u93 Z1070 93),Z3561,(R Z5589 u102 102),(R u93 Z1070 93)⟩,⟨(R u29 Z1502 29),(R Z4266 u20 20),(R (R Z5738 u96 96) u112 112),(R u29 Z1502 29)⟩,⟨(R (R (R Z2241 u99 99) u105 105) u111 111),(R Z5109 u78 78),Z7320,(R (R (R Z2241 u99 99) u105 105) u111 111)⟩⟩,⟨⟨(R (R (R Z507 u76 76) u78 78) u106 106),(R u124 Z3034 124),(R Z5462 u96 96),(R (R (R Z507 u76 76) u78 78) u106 106)⟩,⟨Z1203,Z3722,(R Z5624 u102 102),Z1203⟩,⟨(R u29 Z1564 29),Z4414,(R (R Z5801 u102 102) u106 106),(R u29 Z1564 29)⟩,⟨(R u49 Z2525 49),(R (R Z5138 u78 78) u96 96),(R (R Z7747 u64 64) u104 104),(R u49 Z2525 49)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u124 Z2671 124),(R (R Z5185 u78 78) u112 112),(R u1 Z41 1)⟩,⟨(R (R Z695 u16 16) u46 46),(R (R Z3208 u110 110) u125 125),(R Z5516 u112 112),(R (R Z695 u16 16) u46 46)⟩,⟨(R Z1357 u92 92),Z3875,(R (R Z5676 u56 56) u102 102),(R Z1357 u92 92)⟩,⟨(R Z1788 u39 39),(R Z4549 u96 96),(R Z5868 u112 112),(R Z1788 u39 39)⟩⟩,⟨⟨(R (R Z164 u8 8) u20 20),(R u119 (R u103 Z2819 103) 119),(R (R Z5378 u20 20) u56 56),(R (R Z164 u8 8) u20 20)⟩,⟨Z932,Z3359,(R (R Z5554 u102 102) u112 112),Z932⟩,⟨(R u28 (R u12 Z1416 12) 28),(R (R Z4162 u78 78) u106 106),(R Z5715 u96 96),(R u28 (R u12 Z1416 12) 28)⟩,⟨Z1943,(R Z5088 u78 78),(R Z7030 u64 64),Z1943⟩⟩,⟨⟨(R u80 (R u72 Z396 72) 80),(R u124 Z2985 124),(R Z5443 u96 96),(R u80 (R u72 Z396 72) 80)⟩,⟨Z1114,Z3613,(R Z5598 u96 96),Z1114⟩,⟨(R u29 Z1506 29),(R (R Z4298 u20 20) u56 56),(R (R (R Z5743 u56 56) u96 96) u112 112),(R u29 Z1506 29)⟩,⟨(R (R u45 (R Z2312 u37 37) 45) u46 46),(R (R Z5116 u78 78) u96 96),(R Z7500 u64 64),(R (R u45 (R Z2312 u37 37) 45) u46 46)⟩⟩,⟨⟨(R u12 Z515 12),(R u124 Z3083 124),Z5472,(R u12 Z515 12)⟩,⟨(R u72 Z1237 72),Z3759,(R Z5639 u56 56),(R u72 Z1237 72)⟩,⟨(R u93 (R u79 Z1591 79) 93),(R Z4442 u106 106),(R Z5806 u102 102),(R u93 (R u79 Z1591 79) 93)⟩,⟨(R u113 Z2551 113),(R (R (R Z5144 u56 56) u78 78) u96 96),(R (R Z7776 u44 44) u99 99),(R u113 Z2551 113)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z2742,(R (R Z5323 u20 20) u56 56),(R u65 Z65 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R u119 Z3242 119),(R Z5527 u112 112),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u28 Z1364 28),Z3880,(R Z5692 u106 106),(R u28 Z1364 28)⟩,⟨Z1822,(R (R Z4654 u106 106) u112 112),(R (R Z6625 u64 64) u104 104),Z1822⟩⟩,⟨⟨(R Z191 u76 76),(R u119 (R u103 Z2833 103) 119),(R (R Z5389 u20 20) u102 102),(R Z191 u76 76)⟩,⟨Z986,Z3452,(R Z5570 u106 106),Z986⟩,⟨(R u29 Z1483 29),(R (R Z4171 u78 78) u112 112),(R (R (R Z5720 u96 96) u102 102) u112 112),(R u29 Z1483 29)⟩,⟨(R (R Z2159 u44 44) u46 46),(R Z5096 u78 78),(R Z7207 u104 104),(R (R Z2159 u44 44) u46 46)⟩⟩,⟨⟨(R (R Z455 u77 77) u105 105),Z3016,(R Z5450 u56 56),(R (R Z455 u77 77) u105 105)⟩,⟨Z1144,Z3619,(R (R Z5603 u96 96) u112 112),Z1144⟩,⟨(R u29 Z1510 29),(R Z4325 u96 96),(R (R Z5749 u56 56) u96 96),(R u29 Z1510 29)⟩,⟨(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64),(R Z5126 u78 78),(R (R Z7539 u44 44) u104 104),(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64)⟩⟩,⟨⟨(R u79 Z551 79),(R u124 Z3090 124),(R Z5480 u102 102),(R u79 Z551 79)⟩,⟨(R Z1249 u96 96),Z3771,(R Z5648 u56 56),(R Z1249 u96 96)⟩,⟨(R u93 (R u79 Z1595 79) 93),Z4462,(R (R Z5813 u56 56) u102 102),(R u93 (R u79 Z1595 79) 93)⟩,⟨(R u113 Z2555 113),(R (R Z5159 u78 78) u102 102),(R (R Z7811 u64 64) u104 104),(R u113 Z2555 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u49 Z2590 49),(R (R (R Z5173 u78 78) u106 106) u112 112),(R u65 Z22 65)⟩,⟨(R u12 Z567 12),(R u45 (R u29 Z3115 29) 45),(R Z5495 u56 56),(R u12 Z567 12)⟩,⟨(R u93 Z1287 93),Z3847,(R Z5661 u96 96),(R u93 Z1287 93)⟩,⟨Z1723,(R (R Z4518 u96 96) u102 102),(R (R Z5853 u56 56) u112 112),Z1723⟩⟩,⟨⟨(R u65 Z71 65),Z2773,(R (R Z5354 u20 20) u102 102),(R u65 Z71 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z3314 u96 96) u112 112),(R (R Z5533 u96 96) u102 102),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1407 u92 92),(R Z4130 u78 78),(R Z5701 u112 112),(R Z1407 u92 92)⟩,⟨Z1837,(R Z4714 u56 56),(R (R Z6868 u44 44) u64 64),Z1837⟩⟩,⟨⟨Z267,(R (R Z2942 u105 105) u125 125),(R (R Z5410 u20 20) u112 112),Z267⟩,⟨(R Z1040 u92 92),Z3531,(R Z5580 u112 112),(R Z1040 u92 92)⟩,⟨(R u93 Z1490 93),(R Z4254 u20 20),(R (R (R Z5733 u96 96) u106 106) u112 112),(R u93 Z1490 93)⟩,⟨(R Z2212 u44 44),(R Z5103 u78 78),(R (R Z7271 u64 64) u104 104),(R Z2212 u44 44)⟩⟩,⟨⟨(R u12 Z475 12),(R u124 Z3031 124),(R Z5458 u96 96),(R u12 Z475 12)⟩,⟨(R Z1170 u55 55),Z3708,(R Z5619 u102 102),(R Z1170 u55 55)⟩,⟨(R u29 Z1554 29),Z4374,(R Z5781 u112 112),(R u29 Z1554 29)⟩,⟨(R u113 Z2514 113),(R (R Z5134 u56 56) u78 78),(R (R Z7611 u64 64) u104 104),(R u113 Z2514 113)⟩⟩⟩,⟨⟨⟨Z35,(R u124 Z2665 124),(R Z5181 u78 78),Z35⟩,⟨(R Z692 u16 16),(R (R Z3182 u46 46) u64 64),(R Z5502 u112 112),(R Z692 u16 16)⟩,⟨(R Z1354 u92 92),Z3868,(R (R Z5673 u102 102) u106 106),(R Z1354 u92 92)⟩,⟨(R (R (R Z1760 u97 97) u102 102) u106 106),(R (R Z4535 u96 96) u112 112),Z5862,(R (R (R Z1760 u97 97) u102 102) u106 106)⟩⟩,⟨⟨(R u65 Z116 65),(R Z2782 u117 117),(R (R (R Z5368 u20 20) u96 96) u112 112),(R u65 Z116 65)⟩,⟨Z924,Z3337,(R Z5541 u96 96),Z924⟩,⟨(R Z1411 u92 92),(R Z4143 u78 78),(R (R Z5710 u96 96) u106 106),(R Z1411 u92 92)⟩,⟨Z1936,(R (R (R Z5083 u20 20) u78 78) u112 112),(R Z6994 u44 44),Z1936⟩⟩,⟨⟨(R (R (R Z322 u8 8) u15 15) u39 39),(R u124 Z2973 124),(R Z5426 u112 112),(R (R (R Z322 u8 8) u15 15) u39 39)⟩,⟨Z1095,Z3589,(R Z5593 u112 112),Z1095⟩,⟨(R u29 Z1503 29),(R (R Z4270 u20 20) u96 96),(R (R Z5739 u56 56) u96 96),(R u29 Z1503 29)⟩,⟨(R u124 Z2276 124),(R (R Z5110 u78 78) u112 112),Z7341,(R u124 Z2276 124)⟩⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u106 106),(R u124 Z3035 124),(R Z5463 u96 96),(R (R (R Z508 u76 76) u78 78) u106 106)⟩,⟨(R u72 Z1230 72),Z3733,(R (R Z5633 u106 106) u112 112),(R u72 Z1230 72)⟩,⟨(R u29 Z1566 29),Z4418,(R (R Z5802 u102 102) u112 112),(R u29 Z1566 29)⟩,⟨(R u49 Z2527 49),(R (R (R Z5139 u78 78) u96 96) u102 102),(R (R Z7753 u44 44) u64 64),(R u49 Z2527 49)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u124 Z2672 124),(R (R Z5188 u56 56) u78 78),(R u65 Z62 65)⟩,⟨(R (R u79 (R (R Z776 u71 71) u77 77) 79) u111 111),(R (R Z3233 u55 55) u64 64),Z5522,(R (R u79 (R (R Z776 u71 71) u77 77) 79) u111 111)⟩,⟨Z1358,Z3877,(R Z5678 u102 102),Z1358⟩,⟨Z1818,(R Z4551 u96 96),(R Z5993 u99 99),Z1818⟩⟩,⟨⟨(R u72 Z173 72),(R u119 (R u103 Z2821 103) 119),(R (R (R Z5385 u20 20) u102 102) u112 112),(R u72 Z173 72)⟩,⟨Z934,Z3375,(R (R Z5555 u56 56) u102 102),Z934⟩,⟨(R u28 (R u12 Z1419 12) 28),(R (R Z4163 u78 78) u106 106),(R Z5716 u96 96),(R u28 (R u12 Z1419 12) 28)⟩,⟨Z2041,(R Z5090 u78 78),(R (R Z7087 u71 71) u104 104),Z2041⟩⟩,⟨⟨(R (R u72 (R Z402 u71 71) 72) u104 104),(R u124 Z2987 124),Z5444,(R (R u72 (R Z402 u71 71) 72) u104 104)⟩,⟨Z1119,Z3614,(R (R Z5599 u96 96) u102 102),Z1119⟩,⟨(R u29 Z1507 29),(R Z4306 u20 20),(R (R Z5745 u96 96) u112 112),(R u29 Z1507 29)⟩,⟨(R u45 Z2383 45),(R (R Z5118 u78 78) u102 102),(R Z7511 u64 64),(R u45 Z2383 45)⟩⟩,⟨⟨(R u12 Z520 12),(R u124 Z3084 124),(R (R Z5476 u102 102) u112 112),(R u12 Z520 12)⟩,⟨(R u72 Z1239 72),Z3762,Z5642,(R u72 Z1239 72)⟩,⟨(R u93 Z1592 93),(R Z4443 u106 106),(R (R (R Z5807 u56 56) u102 102) u112 112),(R u93 Z1592 93)⟩,⟨(R u113 Z2552 113),(R (R Z5146 u78 78) u96 96),(R (R (R Z7781 u44 44) u64 64) u99 99),(R u113 Z2552 113)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z2743,(R (R Z5329 u20 20) u96 96),(R u65 Z66 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z3260 u111 111) u125 125),(R Z5528 u56 56),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u28 Z1368 28),Z3881,(R Z5694 u56 56),(R u28 Z1368 28)⟩,⟨Z1824,(R (R Z4655 u106 106) u112 112),(R Z6798 u104 104),Z1824⟩⟩,⟨⟨(R u1 Z195 1),(R u119 (R Z2835 u117 117) 119),(R (R (R Z5399 u20 20) u56 56) u106 106),(R u1 Z195 1)⟩,⟨Z988,Z3454,(R Z5573 u56 56),Z988⟩,⟨(R u93 Z1484 93),(R (R Z4174 u56 56) u78 78),(R (R (R Z5721 u56 56) u96 96) u102 102),(R u93 Z1484 93)⟩,⟨(R (R Z2162 u44 44) u46 46),(R (R Z5097 u78 78) u112 112),Z7235,(R (R Z2162 u44 44) u46 46)⟩⟩,⟨⟨Z459,Z3018,Z5453,Z459⟩,⟨Z1145,Z3620,(R (R Z5604 u56 56) u96 96),Z1145⟩,⟨(R u93 Z1531 93),(R Z4326 u96 96),(R Z5752 u96 96),(R u93 Z1531 93)⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R Z5127 u78 78) u96 96),(R Z7540 u104 104),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩⟩,⟨⟨(R u79 Z555 79),(R u124 Z3092 124),(R (R Z5489 u106 106) u112 112),(R u79 Z555 79)⟩,⟨(R u29 Z1255 29),Z3774,(R Z5653 u96 96),(R u29 Z1255 29)⟩,⟨(R (R Z1630 u16 16) u64 64),(R Z4470 u96 96),(R Z5816 u102 102),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u113 Z2556 113),(R (R (R Z5160 u78 78) u102 102) u112 112),(R (R Z7831 u44 44) u64 64),(R u113 Z2556 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u119 (R u113 Z2612 113) 119),(R (R Z5176 u78 78) u106 106),(R u65 Z26 65)⟩,⟨(R u28 (R u12 Z573 12) 28),(R u45 (R u29 Z3121 29) 45),Z5498,(R u28 (R u12 Z573 12) 28)⟩,⟨Z1307,Z3854,(R Z5667 u112 112),Z1307⟩,⟨Z1735,(R (R Z4526 u96 96) u106 106),(R Z5855 u112 112),Z1735⟩⟩,⟨⟨(R u1 Z92 1),Z2775,(R (R Z5358 u20 20) u112 112),(R u1 Z92 1)⟩,⟨(R Z906 u20 20),Z3319,(R (R Z5535 u96 96) u106 106),(R Z906 u20 20)⟩,⟨(R Z1408 u92 92),(R Z4134 u78 78),(R Z5703 u56 56),(R Z1408 u92 92)⟩,⟨Z1859,(R Z4715 u56 56),(R Z6877 u64 64),Z1859⟩⟩,⟨⟨(R Z270 u8 8),Z2946,(R (R Z5413 u20 20) u56 56),(R Z270 u8 8)⟩,⟨(R Z1041 u92 92),Z3536,(R Z5587 u96 96),(R Z1041 u92 92)⟩,⟨(R u93 Z1493 93),(R Z4258 u20 20),(R (R (R Z5734 u56 56) u96 96) u106 106),(R u93 Z1493 93)⟩,⟨(R (R (R Z2236 u99 99) u105 105) u111 111),(R (R Z5104 u78 78) u96 96),(R (R Z7277 u44 44) u64 64),(R (R (R Z2236 u99 99) u105 105) u111 111)⟩⟩,⟨⟨Z478,(R u124 Z3032 124),(R (R Z5459 u96 96) u112 112),Z478⟩,⟨(R Z1195 u71 71),Z3710,(R (R Z5620 u102 102) u112 112),(R Z1195 u71 71)⟩,⟨(R u29 Z1555 29),(R Z4378 u96 96),(R (R Z5796 u102 102) u106 106),(R u29 Z1555 29)⟩,⟨(R (R u113 (R Z2521 u97 97) 113) u117 117),(R Z5136 u78 78),(R Z7626 u64 64),(R (R u113 (R Z2521 u97 97) 113) u117 117)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u124 Z2668 124),(R Z5182 u78 78),(R u1 Z36 1)⟩,⟨(R (R Z693 u16 16) u46 46),(R Z3206 u125 125),Z5508,(R (R Z693 u16 16) u46 46)⟩,⟨(R Z1355 u92 92),Z3873,(R Z5674 u102 102),(R Z1355 u92 92)⟩,⟨(R (R Z1762 u97 97) u106 106),(R (R Z4538 u56 56) u96 96),(R (R Z5864 u56 56) u112 112),(R (R Z1762 u97 97) u106 106)⟩⟩,⟨⟨(R u65 Z117 65),(R (R Z2783 u102 102) u117 117),(R (R (R Z5369 u20 20) u56 56) u96 96),(R u65 Z117 65)⟩,⟨Z926,Z3339,(R Z5546 u112 112),Z926⟩,⟨Z1412,(R (R Z4146 u78 78) u96 96),(R (R Z5712 u96 96) u112 112),Z1412⟩,⟨Z1937,(R (R (R Z5084 u20 20) u56 56) u78 78),(R Z7000 u64 64),Z1937⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),(R u124 Z2976 124),(R Z5432 u96 96),(R u80 (R u72 Z390 72) 80)⟩,⟨Z1105,Z3595,(R Z5594 u56 56),Z1105⟩,⟨(R u29 Z1504 29),(R (R Z4278 u20 20) u102 102),(R Z5741 u96 96),(R u29 Z1504 29)⟩,⟨(R (R (R Z2290 u76 76) u106 106) u112 112),(R Z5113 u78 78),(R (R Z7370 u44 44) u104 104),(R (R (R Z2290 u76 76) u106 106) u112 112)⟩⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u106 106),Z3044,(R Z5468 u112 112),(R (R (R Z511 u76 76) u78 78) u106 106)⟩,⟨(R u72 Z1233 72),Z3735,(R (R Z5634 u56 56) u106 106),(R u72 Z1233 72)⟩,⟨(R u29 Z1568 29),Z4422,(R (R Z5803 u56 56) u102 102),(R u29 Z1568 29)⟩,⟨(R u49 Z2532 49),(R (R (R Z5141 u78 78) u96 96) u106 106),(R Z7762 u64 64),(R u49 Z2532 49)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u124 Z2674 124),(R Z5192 u78 78),(R u65 Z63 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z3234 u64 64),(R Z5525 u106 106),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1359 u92 92),Z3878,(R Z5679 u102 102),(R Z1359 u92 92)⟩,⟨Z1819,(R (R Z4606 u56 56) u102 102),(R Z6533 u99 99),Z1819⟩⟩,⟨⟨(R u72 Z179 72),(R u119 (R u103 Z2823 103) 119),(R (R (R Z5386 u20 20) u56 56) u102 102),(R u72 Z179 72)⟩,⟨Z967,Z3384,(R Z5557 u102 102),Z967⟩,⟨(R u28 (R u12 Z1425 12) 28),(R Z4167 u78 78),(R (R (R Z5718 u96 96) u102 102) u106 106),(R u28 (R u12 Z1425 12) 28)⟩,⟨(R u45 Z2084 45),(R (R Z5091 u78 78) u96 96),(R (R (R Z7151 u64 64) u71 71) u104 104),(R u45 Z2084 45)⟩⟩,⟨⟨(R u1 Z414 1),Z2999,Z5448,(R u1 Z414 1)⟩,⟨Z1142,Z3615,(R (R Z5601 u96 96) u106 106),Z1142⟩,⟨(R u29 Z1508 29),(R Z4310 u20 20),(R (R Z5746 u96 96) u112 112),(R u29 Z1508 29)⟩,⟨(R u45 Z2385 45),(R (R Z5122 u78 78) u112 112),(R Z7523 u104 104),(R u45 Z2385 45)⟩⟩,⟨⟨(R u12 Z522 12),(R u124 Z3086 124),(R (R Z5477 u56 56) u102 102),(R u12 Z522 12)⟩,⟨(R u72 Z1243 72),Z3763,(R (R Z5643 u56 56) u112 112),(R u72 Z1243 72)⟩,⟨(R u93 (R u79 Z1593 79) 93),Z4446,(R (R Z5809 u102 102) u112 112),(R u93 (R u79 Z1593 79) 93)⟩,⟨(R u113 Z2553 113),(R (R Z5147 u78 78) u96 96),(R (R Z7797 u44 44) u104 104),(R u113 Z2553 113)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z2751,(R (R Z5335 u20 20) u112 112),(R u65 Z68 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R u124 Z3291 124),Z5530,(R u113 (R u65 Z866 65) 113)⟩,⟨(R u28 Z1369 28),Z3882,Z5697,(R u28 Z1369 28)⟩,⟨Z1825,(R (R Z4659 u56 56) u106 106),(R (R Z6849 u44 44) u99 99),Z1825⟩⟩,⟨⟨Z247,(R u119 Z2868 119),(R (R Z5404 u20 20) u56 56),Z247⟩,⟨(R Z1036 u92 92),Z3456,Z5576,(R Z1036 u92 92)⟩,⟨(R u93 Z1485 93),(R Z4182 u78 78),(R (R Z5723 u96 96) u102 102),(R u93 Z1485 93)⟩,⟨Z2189,(R (R Z5098 u56 56) u78 78),(R Z7237 u64 64),Z2189⟩⟩,⟨⟨(R u12 Z460 12),(R u124 Z3026 124),(R Z5454 u96 96),(R u12 Z460 12)⟩,⟨Z1146,Z3633,(R Z5607 u96 96),Z1146⟩,⟨(R u93 Z1533 93),Z4330,(R (R Z5756 u102 102) u112 112),(R u93 Z1533 93)⟩,⟨(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),(R (R Z5129 u78 78) u102 102),(R (R Z7545 u64 64) u104 104),(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64)⟩⟩,⟨⟨(R u79 Z556 79),(R u124 Z3095 124),(R (R Z5490 u56 56) u106 106),(R u79 Z556 79)⟩,⟨Z1278,Z3793,(R (R Z5654 u96 96) u102 102),Z1278⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z4487 u106 106),(R (R Z5839 u56 56) u106 106),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2557 113),(R (R (R Z5161 u56 56) u78 78) u102 102),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p11337 ok11337)
