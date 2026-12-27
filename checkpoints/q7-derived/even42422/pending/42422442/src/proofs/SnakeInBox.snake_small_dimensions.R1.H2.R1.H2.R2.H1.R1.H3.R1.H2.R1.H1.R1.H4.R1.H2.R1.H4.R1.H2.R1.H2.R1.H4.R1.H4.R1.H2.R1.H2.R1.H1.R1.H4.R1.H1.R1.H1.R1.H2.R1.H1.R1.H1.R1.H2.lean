import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s40899 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457297) (lf 130853024677926) (lf 57349)) (node (lf 1253401) (lf 1008913530995081268) (lf 1253401) (lf 1253401)) (node (lf 1107989974220161190) (lf 9371909845535072895004) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1549291054145536024) (lf 85221279006728) (lf 1549291054145536024) (lf 1549291054145536024))) (node (node (lf 13356032135) (lf 3195205) (lf 9076870048736472842308) (lf 13356032135)) (node (lf 10773348927598900822020) (lf 7822104113566684741648) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 12819226783) (lf 12886278208) (lf 12819226783) (lf 12819226783)) (node (lf 1925315) (lf 13153894427) (lf 1925315) (lf 1925315))) (node (node (lf 1171471) (lf 3473791) (lf 1171471) (lf 1171471)) (node (lf 59926672416805) (lf 7896107262643771342864) (lf 59926672416805) (lf 59926672416805)) (node (lf 57729796874309) (lf 7822284274044454305838) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040943819) (lf 1098987171132375110) (lf 16040943819) (lf 16040943819))) (node (node (lf 15944596496403) (lf 963856087936163868) (lf 15944596496403) (lf 15944596496403)) (node (lf 106114751783081) (lf 116558433779736) (lf 106114751783081) (lf 106114751783081)) (node (lf 15034097864) (lf 7822320312737077985344) (lf 15034097864) (lf 15034097864)) (node (lf 16577781975) (lf 9529917454) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 1597575) (lf 3490079) (lf 15972810808) (lf 1597575)) (node (lf 10268885128) (lf 12885426211) (lf 10268885128) (lf 10268885128)) (node (lf 417835) (lf 810734799445983262) (lf 417835) (lf 417835)) (node (lf 999920077649821850) (lf 1062934733606715404) (lf 999920077649821850) (lf 999920077649821850))) (node (node (lf 110511187370119) (lf 3539279) (lf 110511187370119) (lf 110511187370119)) (node (lf 1368103) (lf 6420178585559972954128) (lf 1368103) (lf 1368103)) (node (lf 12953567408) (lf 783720898263105580) (lf 12953567408) (lf 12953567408)) (node (lf 15906709733) (lf 747687708499165220) (lf 15906709733) (lf 15906709733))) (node (node (lf 96217938911367) (lf 864770297789153296) (lf 96217938911367) (lf 96217938911367)) (node (lf 130304007577741) (lf 9371648634557661675544) (lf 130304007577741) (lf 130304007577741)) (node (lf 114912455598217) (lf 9371909855430677545006) (lf 114912455598217) (lf 114912455598217)) (node (lf 8523735087) (lf 81372987424776) (lf 8523735087) (lf 8523735087))) (node (node (lf 99516071190661) (lf 107213927809068) (lf 99516071190661) (lf 99516071190661)) (node (lf 12282405043) (lf 92369446338588) (lf 12282405043) (lf 12282405043)) (node (lf 5704933445) (lf 123158187999296) (lf 5704933445) (lf 5704933445)) (node (lf 1007731) (lf 8781532962685419290638) (lf 1007731) (lf 1007731)))) (node (node (node (lf 4630683653) (lf 3359023) (lf 13288603718) (lf 4630683653)) (node (lf 85837127663780156267462668) (lf 116553870311491) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4362575901) (lf 954849988058906654) (lf 4362575901) (lf 4362575901)) (node (lf 15101321375) (lf 1044920335231418382) (lf 15101321375) (lf 15101321375))) (node (node (lf 1138699) (lf 3473761) (lf 1138699) (lf 1138699)) (node (lf 8486322021408760414342) (lf 6641602564839673528336) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 97926681079912863791333380) (lf 100067101294636) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7449927751) (lf 1062940781927301158) (lf 7449927751) (lf 7449927751))) (node (node (lf 44533509398541) (lf 734172511369134104) (lf 44533509398541) (lf 44533509398541)) (node (lf 61026049810471) (lf 6641602569237720039448) (lf 61026049810471) (lf 61026049810471)) (node (lf 42336231399437) (lf 109963242962996) (lf 42336231399437) (lf 42336231399437)) (node (lf 16577880243) (lf 882780302345797640) (lf 16577880243) (lf 16577880243))) (node (node (lf 30238650343447) (lf 810742495423397932) (lf 30238650343447) (lf 30238650343447)) (node (lf 99517816152213) (lf 8264925057125391384604) (lf 99517816152213) (lf 99517816152213)) (node (lf 1098995421161226388) (lf 17046683724) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 140204243140798) (lf 8560172037099036901396) (lf 140204243140798) (lf 140204243140798)))) (node (node (node (lf 4764803079) (lf 3211577) (lf 7305703376888051138596) (lf 4764803079)) (node (lf 855771350710796430) (lf 14362894422) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 4362592303) (lf 1144008874627416108) (lf 4362592303) (lf 4362592303)) (node (lf 942181) (lf 738675561106538518) (lf 942181) (lf 942181))) (node (node (lf 80999653353768227677749252) (lf 3285391) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1044931881915957384) (lf 810727102864588816) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 963880284776317062) (lf 9371900847131911159852) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1621353597059760200) (lf 114359611818040) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 114910844559497) (lf 711654507528044572) (lf 114910844559497) (lf 114910844559497)) (node (lf 8781505959783715651750) (lf 9371756720948718764056) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1504262754050588742) (lf 105565330604086) (lf 1504262754050588742) (lf 1504262754050588742)) (node (lf 16443547861) (lf 129751768203276) (lf 16443547861) (lf 16443547861))) (node (node (lf 100615582834823) (lf 864786796906020910) (lf 100615582834823) (lf 100615582834823)) (node (lf 65424767508519) (lf 8265006121918684200988) (lf 65424767508519) (lf 65424767508519)) (node (lf 999917328870719638) (lf 698136016694919176) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3547567) (lf 96768029491236) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 286727) (lf 3162391) (lf 108863462883376) (lf 286727)) (node (lf 31337759301641) (lf 900819985864613942) (lf 31337759301641) (lf 31337759301641)) (node (lf 9076653868811560468630) (lf 783718704742776862) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 680011) (lf 698140415009931276) (lf 680011) (lf 680011))) (node (node (lf 40133315338247) (lf 3342661) (lf 9076870049835984470086) (lf 40133315338247)) (node (lf 125905692598437) (lf 756690508969115664) (lf 125905692598437) (lf 125905692598437)) (node (lf 1581121) (lf 13423149128) (lf 1581121) (lf 1581121)) (node (lf 8929278100447367282850) (lf 13288562758) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 25840603750411) (lf 734170311808974864) (lf 25840603750411) (lf 25840603750411)) (node (lf 90671650296583557193433100) (lf 1143993478645645328) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 57729259970569) (lf 9371810776238875213870) (lf 57729259970569) (lf 57729259970569)) (node (lf 59930564993069) (lf 1062963871671484496) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 46731190542357) (lf 878296495940796446) (lf 46731190542357) (lf 46731190542357)) (node (lf 97318390276241) (lf 9371909843336049639448) (lf 97318390276241) (lf 97318390276241)) (node (lf 123159329702032) (lf 954868679756578880) (lf 123159329702032) (lf 123159329702032)) (node (lf 140204310421687) (lf 127552879132686) (lf 140204310421687) (lf 140204310421687)))) (node (node (node (lf 1335443) (lf 3227941) (lf 108864805060676) (lf 1335443)) (node (lf 253979) (lf 1144019869408149568) (lf 253979) (lf 253979)) (node (lf 1548459) (lf 7822239229252087496734) (lf 1548459) (lf 1548459)) (node (lf 6510321693) (lf 85221547442188) (lf 6510321693) (lf 6510321693))) (node (node (lf 110510650499205) (lf 3424599) (lf 110510650499205) (lf 110510650499205)) (node (lf 100617059377319) (lf 8264852992934283558928) (lf 100617059377319) (lf 100617059377319)) (node (lf 614467) (lf 9371729710346070769708) (lf 614467) (lf 614467)) (node (lf 16443613413) (lf 891802896575283236) (lf 16443613413) (lf 16443613413))) (node (node (lf 783713206245908618) (lf 79169937760272) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 8707709976289488486564) (lf 711652309108768792) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 936859236700815496) (lf 7822239241346715402292) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1144045712696983726) (lf 96766150443016) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 117108525670533) (lf 100066832859171) (lf 117108525670533) (lf 117108525670533)) (node (lf 16308953267) (lf 6641602571436743295004) (lf 16308953267) (lf 16308953267)) (node (lf 5704818709) (lf 116561655005256) (lf 5704818709) (lf 5704818709)) (node (lf 16376496316) (lf 91269397528596) (lf 16376496316) (lf 16376496316)))) (node (node (node (lf 11074084997) (lf 3506479) (lf 135253889826896) (lf 11074084997)) (node (lf 990878240020267148) (lf 622659) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12953559221) (lf 8265105202209998159902) (lf 12953559221) (lf 12953559221)) (node (lf 1144037465621446814) (lf 1107970730014720014) (lf 1144037465621446814) (lf 1144037465621446814))) (node (node (lf 11476770955) (lf 3162467) (lf 11476770955) (lf 11476770955)) (node (lf 128104447402149) (lf 774698305845559312) (lf 128104447402149) (lf 128104447402149)) (node (lf 1026937276696404162) (lf 7896071249239915102252) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 6912794663) (lf 96767425577008) (lf 6912794663) (lf 6912794663))) (node (node (lf 10035389090457605750796) (lf 810737553325326360) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 91277957943850287122169870) (lf 7895981166252251250712) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 59928551661581) (lf 12080218164) (lf 59928551661581) (lf 59928551661581)) (node (lf 1675403390463279156) (lf 8560226073697495678984) (lf 1675403390463279156) (lf 1675403390463279156))) (node (node (lf 47830836371475) (lf 900814488306475052) (lf 47830836371475) (lf 47830836371475)) (node (lf 134702322458773) (lf 7822230220953321111580) (lf 134702322458773) (lf 134702322458773)) (node (lf 5839151175) (lf 139652204838996) (lf 5839151175) (lf 5839151175)) (node (lf 211114890362944) (lf 91269531746326) (lf 211114890362944) (lf 211114890362944)))) (node (node (node (lf 2617434119) (lf 3473723) (lf 8781532975879558823974) (lf 2617434119)) (node (lf 8191210140077751713934) (lf 15033172035) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4228309023) (lf 954858789789138990) (lf 4228309023) (lf 4228309023)) (node (lf 843843) (lf 891797948437413910) (lf 843843) (lf 843843))) (node (node (lf 95117487743115) (lf 3211639) (lf 95117487743115) (lf 95117487743115)) (node (lf 11745468587) (lf 7379517363785671557136) (lf 11745468587) (lf 11745468587)) (node (lf 1646665) (lf 139649520484396) (lf 1646665) (lf 1646665)) (node (lf 197919140266056) (lf 936856485035114564) (lf 197919140266056) (lf 197919140266056))) (node (node (lf 936845489248256136) (lf 783715955829489692) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 8781505959233624260750) (lf 100065759117336) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1712209) (lf 963870381587398710) (lf 1712209) (lf 1712209)) (node (lf 2023543) (lf 9396289548) (lf 2023543) (lf 2023543))) (node (node (lf 118208171532435) (lf 107214061273134) (lf 118208171532435) (lf 118208171532435)) (node (lf 34638307581975) (lf 7896107269240841109532) (lf 34638307581975) (lf 34638307581975)) (node (lf 9076798001593970114710) (lf 738675560167014408) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3227913) (lf 129753378816036) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 1106053) (lf 3440925) (lf 130853695766576) (lf 1106053)) (node (lf 1677893641) (lf 12214362166) (lf 1677893641) (lf 1677893641)) (node (lf 35737953542169) (lf 774706002426953758) (lf 35737953542169) (lf 35737953542169)) (node (lf 1810635) (lf 792718755963994124) (lf 1810635) (lf 1810635))) (node (node (lf 9740205138888510980100) (lf 3293511) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 99517413499013) (lf 7084252365015470014480) (lf 99517413499013) (lf 99517413499013)) (node (lf 11806492703664705601592) (lf 14228455508) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7047258181) (lf 15570526312) (lf 7047258181) (lf 7047258181))) (node (node (lf 3154370575) (lf 878287698908119056) (lf 3154370575) (lf 3154370575)) (node (lf 90673421238057828838834188) (lf 123154966773776) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 7047028745) (lf 1008901980485681198) (lf 7047028745) (lf 7047028745)) (node (lf 1639370194458083372) (lf 1071984265065775208) (lf 1639370194458083372) (lf 1639370194458083372))) (node (node (lf 86321931657363) (lf 954849988058832926) (lf 86321931657363) (lf 86321931657363)) (node (lf 797232803100295312) (lf 7084261378811794538524) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 5704933395) (lf 1144019866924712000) (lf 5704933395) (lf 5704933395)) (node (lf 16577896681) (lf 135249460641806) (lf 16577896681) (lf 16577896681)))) (node (node (node (lf 872488965) (lf 3162407) (lf 134153572876356) (lf 872488965)) (node (lf 1302683) (lf 109964249628744) (lf 1302683) (lf 1302683)) (node (lf 1564827) (lf 9371765731446508404766) (lf 1564827) (lf 1564827)) (node (lf 15101305045) (lf 9530466318) (lf 15101305045) (lf 15101305045))) (node (node (lf 92919001391241) (lf 3359067) (lf 92919001391241) (lf 92919001391241)) (node (lf 127005875314855) (lf 783718703803252752) (lf 127005875314855) (lf 127005875314855)) (node (lf 1663171) (lf 7896017206044386557996) (lf 1663171) (lf 1663171)) (node (lf 16443547813) (lf 1098968479434702884) (lf 16443547813) (lf 16443547813))) (node (node (lf 9346855575561) (lf 963859940119330832) (lf 9346855575561) (lf 9346855575561)) (node (lf 8707709976289488437388) (lf 86871619387416) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1044949476249731208) (lf 864790089602433076) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 1144045712696983726) (lf 114358336749576) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 7822122132367603810436) (lf 116561320149076) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 31339638579221) (lf 7895981168451274506268) (lf 31339638579221) (lf 31339638579221)) (node (lf 134704470319301) (lf 139651399532616) (lf 134704470319301) (lf 134704470319301)) (node (lf 2089087) (lf 108861583835156) (lf 2089087) (lf 2089087)))) (node (node (node (lf 13221601413) (lf 3244337) (lf 134155988795496) (lf 13221601413)) (node (lf 1302559) (lf 963886881576763476) (lf 1302559) (lf 1302559)) (node (lf 12685058221) (lf 9371954882630858309662) (lf 12685058221) (lf 12685058221)) (node (lf 1585337444088905808) (lf 792718756500865044) (lf 1585337444088905808) (lf 1585337444088905808))) (node (node (lf 7453250302387237781643) (lf 3211625) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 97318121808009) (lf 7379481334988652527632) (lf 97318121808009) (lf 97318121808009)) (node (lf 1026937276495052932) (lf 109962706092076) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15638257831) (lf 1044931880975925296) (lf 15638257831) (lf 15638257831))) (node (node (lf 97316511015053) (lf 900803493190197272) (lf 97316511015053) (lf 97316511015053)) (node (lf 131403519221927) (lf 6715398552731947221016) (lf 131403519221927) (lf 131403519221927)) (node (lf 5436432455) (lf 116560312827956) (lf 5436432455) (lf 5436432455)) (node (lf 16443662549) (lf 81373255860236) (lf 16443662549) (lf 16443662549))) (node (node (lf 84022336846697872777953286) (lf 954857684640227372) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1098977826827436180) (lf 9371756723147742019612) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 7986667543) (lf 85221681618958) (lf 7986667543) (lf 7986667543)) (node (lf 3219847) (lf 108861718052886) (lf 3219847) (lf 3219847)))) (node (node (node (lf 10134560903) (lf 3375425) (lf 9002947953457562779696) (lf 10134560903)) (node (lf 1368227) (lf 17047249022) (lf 1368227) (lf 1368227)) (node (lf 8523341855) (lf 98967321411636) (lf 8523341855) (lf 8523341855)) (node (lf 1990885) (lf 1107970730551590934) (lf 1990885) (lf 1990885))) (node (node (lf 95118293082253) (lf 3449251) (lf 95118293082253) (lf 95118293082253)) (node (lf 15772016811) (lf 100065222246416) (lf 15772016811) (lf 15772016811)) (node (lf 40136939708425) (lf 98967723868206) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638241481) (lf 1098986071620747332) (lf 15638241481) (lf 15638241481))) (node (node (lf 82814444134824463330082835) (lf 864780749122306076) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 35737416622097) (lf 7896071238244798824472) (lf 35737416622097) (lf 35737416622097)) (node (lf 6510223433) (lf 7896161326730020814902) (lf 6510223433) (lf 6510223433)) (node (lf 13798700558169410289718) (lf 9002803818478277361676) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 118209782210711) (lf 13087653934) (lf 118209782210711) (lf 118209782210711)) (node (lf 93696104730989123407855638) (lf 1008892084881031196) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6510272585) (lf 882790748243132424) (lf 6510272585) (lf 6510272585)) (node (lf 3457291) (lf 11006902308) (lf 3457291) (lf 3457291))))) (node (node (node (node (lf 1597573) (lf 3359007) (lf 13153894456) (lf 1597573)) (node (lf 84122707067016) (lf 954868679756505152) (lf 84122707067016) (lf 84122707067016)) (node (lf 516157) (lf 783713201681711134) (lf 516157) (lf 516157)) (node (lf 1826971) (lf 936825693675937804) (lf 1826971) (lf 1826971))) (node (node (lf 84122371432583) (lf 3457357) (lf 84122371432583) (lf 84122371432583)) (node (lf 8412526040113757855906) (lf 85771570872336) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 106115624304816) (lf 17047027838) (lf 106115624304816) (lf 106115624304816)) (node (lf 7315693605) (lf 16509747227) (lf 7315693605) (lf 7315693605))) (node (node (lf 87420906365063) (lf 878296495001272336) (lf 87420906365063) (lf 87420906365063)) (node (lf 130303739125901) (lf 6346382606463792283672) (lf 130303739125901) (lf 130303739125901)) (node (lf 128107132035271) (lf 8265096203806836424750) (lf 128107132035271) (lf 128107132035271)) (node (lf 1957999) (lf 1071986464089030764) (lf 1957999) (lf 1957999))) (node (node (lf 117108525670547) (lf 10603749406) (lf 117108525670547) (lf 117108525670547)) (node (lf 1466419) (lf 774711505353801756) (lf 1466419) (lf 1466419)) (node (lf 16309215443) (lf 9371900858127027437632) (lf 16309215443) (lf 16309215443)) (node (lf 16510779624) (lf 7674638246268285353998) (lf 16510779624) (lf 16510779624)))) (node (node (node (lf 1409392645) (lf 3326247) (lf 127556637229126) (lf 1409392645)) (node (lf 10478020865789331144716) (lf 1008916280780783688) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 855787295240175770) (lf 8265006123018195828766) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 14832803997) (lf 85221681070094) (lf 14832803997) (lf 14832803997))) (node (node (lf 6198790635083801870468) (lf 3539291) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 127005875298439) (lf 963862688898400272) (lf 127005875298439) (lf 127005875298439)) (node (lf 55531042086981) (lf 7379517379178834346028) (lf 55531042086981) (lf 55531042086981)) (node (lf 7986815079) (lf 882796796832153638) (lf 7986815079) (lf 7986815079))) (node (node (lf 44531361898505) (lf 10939924496) (lf 44531361898505) (lf 44531361898505)) (node (lf 26941189316623) (lf 900812294651969560) (lf 26941189316623) (lf 26941189316623)) (node (lf 614411) (lf 105565196386356) (lf 614411) (lf 614411)) (node (lf 7986896979) (lf 9127854088) (lf 7986896979) (lf 7986896979))) (node (node (lf 7822230220957885309060) (lf 139649252352126) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 64325255864341) (lf 6715398554930970476572) (lf 64325255864341) (lf 64325255864341)) (node (lf 134704470204565) (lf 1144030862041055308) (lf 134704470204565) (lf 134704470204565)) (node (lf 14093889002893577404478) (lf 9933160468) (lf 14093889002893577404478) (lf 14093889002893577404478)))) (node (node (node (lf 1105927) (lf 3473717) (lf 135255903092846) (lf 1105927)) (node (lf 1288063580369010702) (lf 1144030862041055299) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 1548461) (lf 900814494748966956) (lf 1548461) (lf 1548461)) (node (lf 15101313232) (lf 936833944576983060) (lf 15101313232) (lf 15101313232))) (node (node (lf 24740957921293) (lf 3342697) (lf 24740957921293) (lf 24740957921293)) (node (lf 792726454291169416) (lf 8264925050528321617936) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 127008023060679) (lf 11543347244) (lf 127008023060679) (lf 127008023060679)) (node (lf 16577781959) (lf 1098975076504469552) (lf 16577781959) (lf 16577781959))) (node (node (lf 114910844559503) (lf 963853888912908312) (lf 114910844559503) (lf 114910844559503)) (node (lf 131403384971407) (lf 7895990173451506008088) (lf 131403384971407) (lf 131403384971407)) (node (lf 7449747471) (lf 123157382692916) (lf 7449747471) (lf 7449747471)) (node (lf 2007221) (lf 9395699724) (lf 2007221) (lf 2007221))) (node (node (lf 118207768879251) (lf 11544059948) (lf 118207768879251) (lf 118207768879251)) (node (lf 31339772796967) (lf 100066027552796) (lf 31339772796967) (lf 31339772796967)) (node (lf 12618104419007622332438) (lf 114359612170320) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3350935) (lf 135249997512726) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11208351879) (lf 3506497) (lf 7674737355146901635140) (lf 11208351879)) (node (lf 29140078338053) (lf 6420151563962208682000) (lf 29140078338053) (lf 29140078338053)) (node (lf 17114341567) (lf 12215189558) (lf 17114341567) (lf 17114341567)) (node (lf 1990887) (lf 11812167728) (lf 1990887) (lf 1990887))) (node (node (lf 774698310208405636) (lf 3359103) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 26941055131661) (lf 105562780467216) (lf 26941055131661) (lf 26941055131661)) (node (lf 7047028807) (lf 8264961095818015064110) (lf 7047028807) (lf 7047028807)) (node (lf 7449976939) (lf 936857584546742342) (lf 7449976939) (lf 7449976939))) (node (node (lf 12013723795) (lf 107212853313564) (lf 12013723795) (lf 12013723795)) (node (lf 1369129474381414416) (lf 7822320290746845429784) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 44535388905489) (lf 9371909859828724056118) (lf 44535388905489) (lf 44535388905489)) (node (lf 16577880247) (lf 82472901722126) (lf 16577880247) (lf 16577880247))) (node (node (lf 7896026205551489900690) (lf 900818886352986164) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 105015642742935) (lf 8265096193911231774748) (lf 105015642742935) (lf 105015642742935)) (node (lf 6510256153) (lf 1062934733338279944) (lf 6510256153) (lf 6510256153)) (node (lf 3293453) (lf 108862791794726) (lf 3293453) (lf 3293453)))))) (node (node (node (node (node (lf 548869) (lf 3522833) (lf 134151559610406) (lf 548869)) (node (lf 13745439023113) (lf 12080930868) (lf 13745439023113) (lf 13745439023113)) (node (lf 1107989974220161174) (lf 123155772080156) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1549291054011318296) (lf 74775381630984) (lf 1549291054011318296) (lf 1549291054011318296))) (node (node (lf 7305658333200028598407) (lf 3227973) (lf 1071964472044535876) (lf 7305658333200028598407)) (node (lf 88255274414894044026257412) (lf 83572547584016) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 17114325167) (lf 109962437689416) (lf 17114325167) (lf 17114325167)) (node (lf 1925283) (lf 13154607172) (lf 1925283) (lf 1925283))) (node (node (lf 25840603766799) (lf 3506559) (lf 25840603766799) (lf 25840603766799)) (node (lf 59926672416781) (lf 109960827043856) (lf 59926672416781) (lf 59926672416781)) (node (lf 44535120437257) (lf 7896071250339426730030) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040943787) (lf 1107994370387132486) (lf 16040943787) (lf 16040943787))) (node (node (lf 29139004465171) (lf 10940022812) (lf 29139004465171) (lf 29139004465171)) (node (lf 97318524493969) (lf 9371900836136794882072) (lf 97318524493969) (lf 97318524493969)) (node (lf 14027391120) (lf 7896107289032050409536) (lf 14027391120) (lf 14027391120)) (node (lf 16577781943) (lf 107761669537806) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 1204363) (lf 3522847) (lf 16375513144) (lf 1204363)) (node (lf 10268868744) (lf 12886237248) (lf 10268868744) (lf 10268868744)) (node (lf 94905178124558540946620442) (lf 98966650126366) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1810525) (lf 1071941932861472780) (lf 1810525) (lf 1810525))) (node (node (lf 110512261111943) (lf 3375445) (lf 110512261111943) (lf 110512261111943)) (node (lf 10846928735012479320070) (lf 6641539514444890226704) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 12953551024) (lf 7822203208151649861676) (lf 12953551024) (lf 12953551024)) (node (lf 16443580645) (lf 792723704772952100) (lf 16443580645) (lf 16443580645))) (node (node (lf 6420178585566483398790) (lf 878307490117713936) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 130304812884133) (lf 6346391613663047041048) (lf 130304812884133) (lf 130304812884133)) (node (lf 128106595131529) (lf 123156980039726) (lf 128106595131529) (lf 128106595131529)) (node (lf 140203773485231) (lf 7674512142180183867400) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 117108257235077) (lf 95668787241006) (lf 117108257235077) (lf 117108257235077)) (node (lf 12148170899) (lf 954855490448949276) (lf 12148170899) (lf 12148170899)) (node (lf 7852433491) (lf 139650862661696) (lf 7852433491) (lf 7852433491)) (node (lf 1007723) (lf 9076734911060837531662) (lf 1007723) (lf 1007723)))) (node (node (node (lf 4630814725) (lf 3408175) (lf 127557308317776) (lf 4630814725)) (node (lf 103914386137229) (lf 116561319460940) (lf 103914386137229) (lf 103914386137229)) (node (lf 4094074925) (lf 10603823134) (lf 4094074925) (lf 4094074925)) (node (lf 17114587351) (lf 1062934733740933134) (lf 17114587351) (lf 17114587351))) (node (node (lf 1006739467) (lf 3490145) (lf 1006739467) (lf 1006739467)) (node (lf 8486322024707295297670) (lf 6715389541134645952528) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 97926681115941660810297348) (lf 9371765739143089799212) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7449927719) (lf 1071947981182058534) (lf 7449927719) (lf 7449927719))) (node (node (lf 44533509398537) (lf 711652308504789016) (lf 44533509398537) (lf 44533509398537)) (node (lf 34637770711055) (lf 6715389545532692463640) (lf 34637770711055) (lf 34637770711055)) (node (lf 59928820162629) (lf 954862082686812212) (lf 59928820162629) (lf 59928820162629)) (node (lf 1108019665060905138) (lf 7674737322161552801800) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 47830836387863) (lf 819749701120606252) (lf 47830836387863) (lf 47830836387863)) (node (lf 134702322573461) (lf 95667980976156) (lf 134702322573461) (lf 134702322573461)) (node (lf 9003002017000365523092) (lf 117661971955796) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 140203706269886) (lf 8781532965983954173972) (lf 140203706269886) (lf 140203706269886)))) (node (node (node (lf 1543626759) (lf 3277113) (lf 8781532974780047196196) (lf 1543626759)) (node (lf 999886538786652302) (lf 1144031964036055126) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 4362592287) (lf 810743601713020974) (lf 4362592287) (lf 4362592287)) (node (lf 827459) (lf 747682760361295894) (lf 827459) (lf 827459))) (node (node (lf 81000833945388945089052676) (lf 3482023) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1044931881915941000) (lf 7822230214356251344912) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 1035937878814244998) (lf 117659287601196) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 197919140266084) (lf 130852286480440) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 792713258540826760) (lf 92369916755996) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 8781442908838841073806) (lf 7379517368183718068248) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1504246260973486094) (lf 9371810780636921724982) (lf 1504246260973486094) (lf 1504246260973486094)) (node (lf 16443547829) (lf 130851279847436) (lf 16443547829) (lf 16443547829))) (node (node (lf 118207768879239) (lf 900815593925050414) (lf 118207768879239) (lf 118207768879239)) (node (lf 65424767508503) (lf 105563585773596) (lf 65424767508503) (lf 65424767508503)) (node (lf 1108007568553951382) (lf 698139315229851656) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3383707) (lf 108862657576996) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 548871) (lf 3277079) (lf 114361021104176) (lf 548871)) (node (lf 1677910025) (lf 100060658950198) (lf 1677910025) (lf 1677910025)) (node (lf 35737953558581) (lf 810740302507048990) (lf 35737953558581) (lf 35737953558581)) (node (lf 12765696388744587329562) (lf 10403020812) (lf 12765696388744587329562) (lf 12765696388744587329562))) (node (node (lf 40133852274697) (lf 3162439) (lf 1071971069114302544) (lf 40133852274697)) (node (lf 99517145063557) (lf 6346382602065745772560) (lf 99517145063557) (lf 99517145063557)) (node (lf 70922862534705) (lf 116559507521612) (lf 70922862534705) (lf 70922862534705)) (node (lf 1876069) (lf 13959299099) (lf 1876069) (lf 1876069))) (node (node (lf 2080497675) (lf 684626312694005776) (lf 2080497675) (lf 2080497675)) (node (lf 90673421238059478307651620) (lf 116557896908816) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 7047094345) (lf 900815588086579246) (lf 7047094345) (lf 7047094345)) (node (lf 59930162339885) (lf 1071971070926241872) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 46732801155093) (lf 810737553727979550) (lf 46732801155093) (lf 46732801155093)) (node (lf 106114751766673) (lf 123155503644696) (lf 106114751766673) (lf 106114751766673)) (node (lf 1728595) (lf 963875879145537600) (lf 1728595) (lf 1728595)) (node (lf 140204310323415) (lf 129751902421006) (lf 140204310323415) (lf 140204310323415)))) (node (node (node (lf 1597587) (lf 3260709) (lf 114362363281476) (lf 1597587)) (node (lf 221203) (lf 1144019866924638272) (lf 221203) (lf 221203)) (node (lf 1548443) (lf 7896026205547059920926) (lf 1548443) (lf 1548443)) (node (lf 6241820749) (lf 698139315632504846) (lf 6241820749) (lf 6241820749))) (node (node (lf 92919001325701) (lf 3211609) (lf 92919001325701) (lf 92919001325701)) (node (lf 96218610196615) (lf 86871082516496) (lf 96218610196615) (lf 96218610196615)) (node (lf 680003) (lf 7084360466799689891884) (lf 680003) (lf 680003)) (node (lf 15906676933) (lf 1044925283906158628) (lf 15906676933) (lf 15906676933))) (node (node (lf 783713206245908614) (lf 107212048007184) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 8707655931444491223180) (lf 7822131139562495524888) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8560226109437932765320) (lf 7896026217641687826484) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 131407344877742) (lf 9127264264) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 117110136348821) (lf 109964250382408) (lf 117110136348821) (lf 117110136348821)) (node (lf 8929043885775664726162) (lf 7084324429206577840156) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 7852433429) (lf 117661166649416) (lf 7852433429) (lf 7852433429)) (node (lf 16376365244) (lf 96766955749396) (lf 16376365244) (lf 16376365244)))) (node (node (node (lf 13221568645) (lf 3522863) (lf 13959692368) (lf 13221568645)) (node (lf 990895282651873428) (lf 1597516) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12953559213) (lf 117658348077086) (lf 12953559213) (lf 12953559213)) (node (lf 1843297) (lf 10403086356) (lf 1843297) (lf 1843297))) (node (node (lf 13624254603) (lf 3195235) (lf 13624254603) (lf 13624254603)) (node (lf 97318121824393) (lf 7822194185559232315408) (lf 97318121824393) (lf 97318121824393)) (node (lf 954873085387358340) (lf 105564659515436) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 16040927463) (lf 882802294390292528) (lf 16040927463) (lf 16040927463))) (node (node (lf 10035389090457605750792) (lf 819744752580083736) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 97318524510375) (lf 94568200896536) (lf 97318524510375) (lf 97318524510375)) (node (lf 100344827939109294114947140) (lf 1144013269854945332) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 2007283) (lf 8707908112678497615880) (lf 2007283) (lf 2007283))) (node (node (lf 47832446984211) (lf 900827139401121836) (lf 47832446984211) (lf 47832446984211)) (node (lf 846776247694688404) (lf 7896017197248293535772) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 7986667603) (lf 123159664394326) (lf 7986667603) (lf 7986667603)) (node (lf 3162371) (lf 96767089967126) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4764917767) (lf 3506491) (lf 936845484885475376) (lf 4764917767)) (node (lf 303139) (lf 15033983072) (lf 303139) (lf 303139)) (node (lf 8523341879) (lf 963865989043896366) (lf 8523341879) (lf 8523341879)) (node (lf 106994141370981130044981282) (lf 936833944711200790) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 95118293049483) (lf 3252619) (lf 95118293049483) (lf 95118293049483)) (node (lf 11611234443) (lf 819734302119346192) (lf 11611234443) (lf 11611234443)) (node (lf 44535120453701) (lf 6715425586424339398702) (lf 44535120453701) (lf 44535120453701)) (node (lf 197919140249672) (lf 1044942876092203076) (lf 197919140249672) (lf 197919140249672))) (node (node (lf 936845489248239752) (lf 878297595318222876) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 1450033) (lf 9371765728147973521432) (lf 1450033) (lf 1450033)) (node (lf 5436448841) (lf 1008906378532192310) (lf 5436448841) (lf 5436448841)) (node (lf 69826975031351) (lf 7305649320498383061004) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 118209782145171) (lf 11677319203) (lf 118209782145171) (lf 118209782145171)) (node (lf 65424633159703) (lf 109961632350236) (lf 65424633159703) (lf 65424633159703)) (node (lf 6510272597) (lf 747682759421771784) (lf 6510272597) (lf 6510272597)) (node (lf 3260681) (lf 130852890460196) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 1138821) (lf 3473693) (lf 134152230699056) (lf 1138821)) (node (lf 3825410069) (lf 105564055633984) (lf 3825410069) (lf 3825410069)) (node (lf 1405154423445291032) (lf 7895981169550786134046) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 1810587) (lf 85221546852364) (lf 1810587) (lf 1810587))) (node (node (lf 9740205143286557491204) (lf 3342663) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 125906229502117) (lf 7379400270195359711248) (lf 125906229502117) (lf 125906229502117)) (node (lf 11806492703664705601584) (lf 1144030864859971668) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 7047258149) (lf 15838961772) (lf 7047258149) (lf 7047258149))) (node (node (lf 81604190059559036492267526) (lf 92369916657680) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 90673421238059478307602444) (lf 9371954874934276915216) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 114912455614661) (lf 11677564974) (lf 114912455614661) (lf 114912455614661)) (node (lf 15906726061) (lf 1099005862830047336) (lf 15906726061) (lf 15906726061))) (node (node (lf 99516071190675) (lf 963857187447791646) (lf 99516071190675) (lf 99516071190675)) (node (lf 864788446912544912) (lf 711654508132024348) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14430150867) (lf 7896161332227578953792) (lf 14430150867) (lf 14430150867)) (node (lf 16510779624) (lf 9530507278) (lf 16510779624) (lf 16510779624)))) (node (node (node (lf 1409359877) (lf 3211559) (lf 135253084520516) (lf 1409359877)) (node (lf 1269907) (lf 954873085252239432) (lf 1269907) (lf 1269907)) (node (lf 1466539) (lf 7379562407478526738462) (lf 1466539) (lf 1466539)) (node (lf 1843421) (lf 738675560569667598) (lf 1843421) (lf 1843421))) (node (node (lf 110511187435657) (lf 3391835) (lf 110511187435657) (lf 110511187435657)) (node (lf 127004935774343) (lf 810740301567524880) (lf 127004935774343) (lf 127004935774343)) (node (lf 1728707) (lf 98967589650476) (lf 1728707) (lf 1728707)) (node (lf 15369543845) (lf 1107975678689460260) (lf 15369543845) (lf 15369543845))) (node (node (lf 26939175854093) (lf 963849490866397200) (lf 26939175854093) (lf 26939175854093)) (node (lf 1433647) (lf 783718704340123672) (lf 1433647) (lf 1433647)) (node (lf 630859) (lf 7822284277342989189172) (lf 630859) (lf 630859)) (node (lf 1990771) (lf 127552476479496) (lf 1990771) (lf 1990771))) (node (node (lf 7822230220957885309074) (lf 117660831776854) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 33538930286629) (lf 8264916049926136627228) (lf 33538930286629) (lf 33538930286629)) (node (lf 117112149942421) (lf 963886874261880908) (lf 117112149942421) (lf 117112149942421)) (node (lf 70927023792239) (lf 114359142055956) (lf 70927023792239) (lf 70927023792239)))) (node (node (node (lf 11074183301) (lf 3309873) (lf 135255500439656) (lf 11074183301)) (node (lf 34636696838159) (lf 14228414548) (lf 34636696838159) (lf 34636696838159)) (node (lf 12685058205) (lf 139648580960286) (lf 12685058205) (lf 12685058205)) (node (lf 123709958095056) (lf 85222083723284) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 1155085) (lf 3228009) (lf 1155085) (lf 1155085)) (node (lf 128104984289445) (lf 783705505100316688) (lf 128104984289445) (lf 128104984289445)) (node (lf 1630279) (lf 954857684640301100) (lf 1630279) (lf 1630279)) (node (lf 16577847527) (lf 1062946279485440048) (lf 16577847527) (lf 16577847527))) (node (node (lf 114908697059469) (lf 954852741401444376) (lf 114908697059469) (lf 114908697059469)) (node (lf 131404458762415) (lf 7084333434206809341976) (lf 131404458762415) (lf 131404458762415)) (node (lf 7449747531) (lf 9371900851529957670964) (lf 7449747531) (lf 7449747531)) (node (lf 16443662517) (lf 666609714423037964) (lf 16443662517) (lf 16443662517))) (node (node (lf 84023517546404981246148614) (lf 963864884029186092) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 9002857884217955877012) (lf 819740899189112860) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 47834326425623) (lf 90170356359204) (lf 47834326425623) (lf 47834326425623)) (node (lf 3260675) (lf 114359276273686) (lf 3260675) (lf 3260675)))) (node (node (node (lf 11208302727) (lf 3408193) (lf 9076734929752535203888) (lf 11208302727)) (node (lf 1400995) (lf 5756068777307456864272) (lf 1400995) (lf 1400995)) (node (lf 12953575607) (lf 12080971828) (lf 12953575607) (lf 12953575607)) (node (lf 1876163) (lf 11007123492) (lf 1876163) (lf 1876163))) (node (node (lf 95118293049477) (lf 3187075) (lf 95118293049477) (lf 95118293049477)) (node (lf 8633859947400709554314) (lf 9371765723749927010320) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 5436416071) (lf 7084369475098456277038) (lf 5436416071) (lf 5436416071)) (node (lf 15638241449) (lf 1107993270875504708) (lf 15638241449) (lf 15638241449))) (node (node (lf 10134659219) (lf 900805692213452828) (lf 10134659219) (lf 10134659219)) (node (lf 35737416605713) (lf 8265006119719660945432) (lf 35737416605713) (lf 35737416605713)) (node (lf 5436416017) (lf 116560447045686) (lf 5436416017) (lf 5436416017)) (node (lf 13798732086115580952630) (lf 8781532961585907662860) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 118209782145159) (lf 1144009973803499566) (lf 118209782145159) (lf 118209782145159)) (node (lf 93696104730988573316399126) (lf 10469605404) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 6510272537) (lf 891797947497889800) (lf 6510272537) (lf 6510272537)) (node (lf 3522827) (lf 96768163708966) (lf 3522827) (lf 3522827))))) (node (node (node (node (lf 1138823) (lf 3408159) (lf 13288128568) (lf 1138823)) (node (lf 84122707067016) (lf 963875884313002048) (lf 84122707067016) (lf 84122707067016)) (node (lf 499763) (lf 8264925058224903012382) (lf 499763) (lf 499763)) (node (lf 1728715) (lf 936833944040112140) (lf 1728715) (lf 1728715))) (node (node (lf 92918464454791) (lf 3359055) (lf 92918464454791) (lf 92918464454791)) (node (lf 8412490009117514285188) (lf 9371648630159615164432) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 106115624304816) (lf 6641611587432091074604) (lf 106115624304816) (lf 106115624304816)) (node (lf 7852564549) (lf 16510050422) (lf 7852564549) (lf 7852564549))) (node (node (lf 96216999387271) (lf 783715955024183312) (lf 96216999387271) (lf 96216999387271)) (node (lf 103915728511141) (lf 6420169582758764707864) (lf 103915728511141) (lf 103915728511141)) (node (lf 114912455614601) (lf 116559910174766) (lf 114912455614601) (lf 114912455614601)) (node (lf 8523735147) (lf 1099009161364930670) (lf 8523735147) (lf 8523735147))) (node (node (lf 86321931657349) (lf 13087522846) (lf 86321931657349) (lf 86321931657349)) (node (lf 3691421747) (lf 783718704608559132) (lf 3691421747) (lf 3691421747)) (node (lf 14430134419) (lf 8265105220901695832128) (lf 14430134419) (lf 14430134419)) (node (lf 2015464) (lf 8781442890692871716878) (lf 2015464) (lf 2015464)))) (node (node (node (lf 2483134469) (lf 3375405) (lf 129755660517446) (lf 2483134469)) (node (lf 10478164980977407000588) (lf 13422362691) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1548349) (lf 105563719991326) (lf 1548349) (lf 1548349)) (node (lf 1810589) (lf 882790748645785614) (lf 1810589) (lf 1810589))) (node (node (lf 7379382255801213173892) (lf 3318163) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 6715398561535624495238) (lf 11275468816) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 46734412128261) (lf 819749695282135084) (lf 46734412128261) (lf 46734412128261)) (node (lf 7047274567) (lf 891803996086911014) (lf 7047274567) (lf 7047274567))) (node (node (lf 44533509398543) (lf 9664225296) (lf 44533509398543) (lf 44533509398543)) (node (lf 61026184060967) (lf 963862689435271192) (lf 61026184060967) (lf 61026184060967)) (node (lf 15772246155) (lf 9371810779537410097204) (lf 15772246155) (lf 15772246155)) (node (lf 111830139851395719213236274) (lf 936823494652919816) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 1237015) (lf 783720904101576748) (lf 1237015) (lf 1237015)) (node (lf 64324987297813) (lf 7084333436405832597532) (lf 64324987297813) (lf 64324987297813)) (node (lf 1098999269653364932) (lf 14362001484) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 14093884496544902529086) (lf 936830091722686484) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 1006706695) (lf 3359031) (lf 15972958318) (lf 1006706695)) (node (lf 10551816850382935736334) (lf 1008923977362178134) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1548445) (lf 94569274900524) (lf 1548445) (lf 1548445)) (node (lf 15101296848) (lf 1044920335634071572) (lf 15101296848) (lf 15101296848))) (node (node (lf 42333143965709) (lf 3195245) (lf 42333143965709) (lf 42333143965709)) (node (lf 1044931881915957412) (lf 95667175669776) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 118210990497927) (lf 1144008871808434220) (lf 118210990497927) (lf 118210990497927)) (node (lf 16577781927) (lf 1107982275759226928) (lf 16577781927) (lf 16577781927))) (node (node (lf 97316510998665) (lf 10201096216) (lf 97316510998665) (lf 97316510998665)) (node (lf 105015105872015) (lf 95667712540696) (lf 105015105872015) (lf 105015105872015)) (node (lf 7449698375) (lf 139650057355316) (lf 7449698375) (lf 7449698375)) (node (lf 16443547861) (lf 108861046964236) (lf 16443547861) (lf 16443547861))) (node (node (lf 87421443301511) (lf 11543273516) (lf 87421443301511) (lf 87421443301511)) (node (lf 65424767508531) (lf 864776895462899740) (lf 65424767508531) (lf 65424767508531)) (node (lf 122609976533143) (lf 129752774959212) (lf 122609976533143) (lf 122609976533143)) (node (lf 3449251) (lf 10067378198) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13355835527) (lf 3522881) (lf 8781541999571487998020) (lf 13355835527)) (node (lf 10773132750418740527108) (lf 6641512492847125954576) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 12819292335) (lf 105564391178304) (lf 12819292335) (lf 12819292335)) (node (lf 1892547) (lf 458779) (lf 1892547) (lf 1892547))) (node (node (lf 774704907479523466) (lf 3383707) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 59926403964965) (lf 9371810759746200797200) (lf 59926403964965) (lf 59926403964965)) (node (lf 4899528713) (lf 100067235512366) (lf 4899528713) (lf 4899528713)) (node (lf 16040960235) (lf 1044943975603830854) (lf 16040960235) (lf 16040960235))) (node (node (lf 14161207443) (lf 954852741669879836) (lf 14161207443) (lf 14161207443)) (node (lf 97318524526761) (lf 109961363914776) (lf 97318524526761) (lf 97318524526761)) (node (lf 53331750395921) (lf 123157516910646) (lf 53331750395921) (lf 53331750395921)) (node (lf 17114783975) (lf 90169483231246) (lf 17114783975) (lf 17114783975))) (node (node (lf 7896026202252887867526) (lf 98961147322420) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 135802505322647) (lf 116558702215196) (lf 135802505322647) (lf 135802505322647)) (node (lf 5704851481) (lf 1071941932593037320) (lf 5704851481) (lf 5704851481)) (node (lf 3162383) (lf 114360350015526) (lf 3162383) (lf 3162383)))))) (node (node (node (node (node (lf 90119) (lf 3522835) (lf 135251071254566) (lf 90119)) (node (lf 31337759301653) (lf 12080144436) (lf 31337759301653) (lf 31337759301653)) (node (lf 1107986125593821334) (lf 139648446742556) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 761931) (lf 698136016963354636) (lf 761931) (lf 761931))) (node (node (lf 1122313) (lf 3260741) (lf 8560226107782356140102) (lf 1122313)) (node (lf 99517413531813) (lf 9371630615761105649680) (lf 99517413531813) (lf 99517413531813)) (node (lf 17114325151) (lf 954873083440300104) (lf 17114325151) (lf 17114325151)) (node (lf 1990851) (lf 13154345028) (lf 1990851) (lf 1990851))) (node (node (lf 2080514063) (lf 3539327) (lf 2080514063) (lf 2080514063)) (node (lf 59927477723173) (lf 954842291477512208) (lf 59927477723173) (lf 59927477723173)) (node (lf 7047028805) (lf 8265006131814288850990) (lf 7047028805) (lf 7047028805)) (node (lf 1071986469458493610) (lf 108860242092102) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 46731190509587) (lf 10469531676) (lf 46731190509587) (lf 46731190509587)) (node (lf 106114751783057) (lf 8265105198911463276568) (lf 106114751783057) (lf 106114751783057)) (node (lf 15034097808) (lf 109964048269376) (lf 15034097808) (lf 15034097808)) (node (lf 16577650871) (lf 108861181181966) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 1335435) (lf 3178789) (lf 16509747256) (lf 1335435)) (node (lf 1269787) (lf 12885450816) (lf 1269787) (lf 1269787)) (node (lf 1564861) (lf 9371756724247253647390) (lf 1564861) (lf 1564861)) (node (lf 6510321749) (lf 1098963530625744908) (lf 6510321749) (lf 6510321749))) (node (node (lf 84122371432581) (lf 3359063) (lf 84122371432581) (lf 84122371432581)) (node (lf 10847144907794593103878) (lf 7379409277394614468624) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 565315) (lf 8264925065921484406828) (lf 565315) (lf 565315)) (node (lf 15638241477) (lf 90170355810340) (lf 15638241477) (lf 15638241477))) (node (node (lf 711647915559436422) (lf 900809545336029200) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 130303739076749) (lf 6641539518842936737816) (lf 130303739076749) (lf 130303739076749)) (node (lf 128107132035209) (lf 139649654702126) (lf 128107132035209) (lf 128107132035209)) (node (lf 140203773452463) (lf 82472499068936) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 117110136316053) (lf 107214062026798) (lf 117110136316053) (lf 117110136316053)) (node (lf 16308936883) (lf 11275567132) (lf 16308936883) (lf 16308936883)) (node (lf 46734814781461) (lf 954873077803089992) (lf 46734814781461) (lf 46734814781461)) (node (lf 16443613405) (lf 82473304375316) (lf 16443613405) (lf 16443613405)))) (node (node (node (lf 9463472261) (lf 3440943) (lf 130855843250256) (lf 9463472261)) (node (lf 121506572181645) (lf 117653516156995) (lf 121506572181645) (lf 121506572181645)) (node (lf 4094074909) (lf 1144001175227039774) (lf 4094074909) (lf 4094074909)) (node (lf 14967038111) (lf 1071941932995690510) (lf 14967038111) (lf 14967038111))) (node (node (lf 80396297311661228071944203) (lf 3514795) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 97318121824421) (lf 7084324422609508073488) (lf 97318121824421) (lf 97318121824421)) (node (lf 97926681115943859833552900) (lf 864785691555921964) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7986798663) (lf 1098969578946330662) (lf 7986798663) (lf 7986798663))) (node (node (lf 10035244958226898321416) (lf 774708756306296856) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 61026049777679) (lf 774702703892070424) (lf 61026049777679) (lf 61026049777679)) (node (lf 44535388872717) (lf 963869282075770932) (lf 44535388872717) (lf 44535388872717)) (node (lf 2007157) (lf 8707754990291166740488) (lf 2007157) (lf 2007157))) (node (node (lf 47832447000599) (lf 864785697394393132) (lf 47832447000599) (lf 47832447000599)) (node (lf 103915996881045) (lf 9371729701549977747484) (lf 103915996881045) (lf 103915996881045)) (node (lf 1098999269653250196) (lf 9371909876321398472788) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 1148553160883421374) (lf 8560181044298291658772) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 2617368583) (lf 3359035) (lf 8707755005684329529380) (lf 2617368583)) (node (lf 999903581552459926) (lf 1144031961552699459) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 8523358271) (lf 900815594260594734) (lf 8523358271) (lf 8523358271)) (node (lf 827427) (lf 792718756635082774) (lf 827427) (lf 827427))) (node (node (lf 81000834017446539126980612) (lf 3539315) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1400875) (lf 98965710602256) (lf 1400875) (lf 1400875)) (node (lf 8486466154191170060422) (lf 9371909854331165917228) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1621353597059760200) (lf 10402922552) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 936828446616682632) (lf 774708756574732316) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 8781505959783715651726) (lf 7822239225953552613400) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1504262754050588686) (lf 109963377180726) (lf 1504262754050588686) (lf 1504262754050588686)) (node (lf 16443416757) (lf 134149814779916) (lf 16443416757) (lf 16443416757))) (node (node (lf 118209782161559) (lf 900827139535339566) (lf 118209782161559) (lf 118209782161559)) (node (lf 30239992635415) (lf 9371810766343270563868) (lf 30239992635415) (lf 30239992635415)) (node (lf 1108003719927611542) (lf 698140414741495816) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3178761) (lf 114360215797796) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 548883) (lf 3375389) (lf 127555160834096) (lf 548883)) (node (lf 3825410071) (lf 1008913531129298998) (lf 3825410071) (lf 3825410071)) (node (lf 31339772813337) (lf 900812295054622750) (lf 31339772813337) (lf 31339772813337)) (node (lf 1827037) (lf 738675560435449868) (lf 1827037) (lf 1827037))) (node (node (lf 9739988966106397196292) (lf 3211591) (lf 1099009159552991342) (lf 9739988966106397196292)) (node (lf 125906229469349) (lf 6420169578360718196752) (lf 125906229469349) (lf 125906229469349)) (node (lf 11806208975238779568176) (lf 1376332) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7315726437) (lf 13959913552) (lf 7315726437) (lf 7315726437))) (node (node (lf 3154239499) (lf 878285499884830736) (lf 3154239499) (lf 3154239499)) (node (lf 90673421184014633310388236) (lf 9371900831738748370960) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 5436416009) (lf 109962840309806) (lf 5436416009) (lf 5436416009)) (node (lf 13429720636300764741676) (lf 114359612211280) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 46732801187861) (lf 900806791725080606) (lf 46732801187861) (lf 46732801187861)) (node (lf 106114751733905) (lf 139648178307096) (lf 106114751733905) (lf 106114751733905)) (node (lf 5839167571) (lf 1008911876090331200) (lf 5839167571) (lf 5839167571)) (node (lf 140204310192311) (lf 130851414065166) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 7158066364012550996100) (lf 3309861) (lf 127556503011396) (lf 7158066364012550996100)) (node (lf 221195) (lf 109956263641123) (lf 221195) (lf 221195)) (node (lf 1564851) (lf 8264961087021922041886) (lf 1564851) (lf 1564851)) (node (lf 6241820701) (lf 698140415144149006) (lf 6241820701) (lf 6241820701))) (node (node (lf 110511187370117) (lf 3277145) (lf 110511187370117) (lf 110511187370117)) (node (lf 127005338443943) (lf 9371657637358869921808) (lf 127005338443943) (lf 127005338443943)) (node (lf 1614019) (lf 810742496027377708) (lf 1614019) (lf 1614019)) (node (lf 15906676901) (lf 1062939682415673380) (lf 15906676901) (lf 15906676901))) (node (node (lf 783713206178758790) (lf 954852740864573456) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 8707709976289488486540) (lf 7895918115857467949080) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1044945627757707400) (lf 100067638165556) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 139654017663150) (lf 107761266884616) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 117110136283269) (lf 11275624524) (lf 117110136283269) (lf 117110136283269)) (node (lf 1482805) (lf 774704902915325980) (lf 1482805) (lf 1482805)) (node (lf 64327135043605) (lf 9371909869724328706120) (lf 64327135043605) (lf 64327135043605)) (node (lf 15839494332) (lf 9932570644) (lf 15839494332) (lf 15839494332)))) (node (node (node (lf 10000375941) (lf 3178801) (lf 129757942218856) (lf 10000375941)) (node (lf 990895282651873420) (lf 139648916504652) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12953559197) (lf 9371909846634584522782) (lf 12953559197) (lf 12953559197)) (node (lf 8657838173) (lf 738675560972320788) (lf 8657838173) (lf 8657838173))) (node (node (lf 11476787339) (lf 3309923) (lf 11476787339) (lf 11476787339)) (node (lf 128104984289447) (lf 94567664025616) (lf 128104984289447) (lf 128104984289447)) (node (lf 1026930679425286276) (lf 9371810775139363586092) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16577798375) (lf 891809493645049904) (lf 16577798375) (lf 16577798375))) (node (node (lf 10035389090457605734408) (lf 864780748853870616) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 97318524510351) (lf 9371720692151699734552) (lf 97318524510351) (lf 97318524510351)) (node (lf 100344237589254090412032012) (lf 7896161325630509187124) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16443662549) (lf 5460875833932270125068) (lf 16443662549) (lf 16443662549))) (node (node (lf 47830836371463) (lf 94568939356204) (lf 47830836371463) (lf 47830836371463)) (node (lf 1098981675319574692) (lf 8264952078723155656732) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 7986667591) (lf 139652339056726) (lf 7986667591) (lf 7986667591)) (node (lf 3187075) (lf 10066788374) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4765048839) (lf 3522875) (lf 8781532981377116962864) (lf 4765048839)) (node (lf 319523) (lf 17046986878) (lf 319523) (lf 319523)) (node (lf 4228243487) (lf 11678318638) (lf 4228243487) (lf 4228243487)) (node (lf 1892581) (lf 1044920335768289302) (lf 1892581) (lf 1892581))) (node (node (lf 86321394720901) (lf 3277175) (lf 86321394720901) (lf 86321394720901)) (node (lf 15772000427) (lf 7822239221555506102288) (lf 15772000427) (lf 15772000427)) (node (lf 4899528773) (lf 7896017207143898185774) (lf 4899528773) (lf 4899528773)) (node (lf 15638257865) (lf 1062957274601717828) (lf 15638257865) (lf 15638257865))) (node (node (lf 1204243) (lf 810737553593761820) (lf 1204243) (lf 1204243)) (node (lf 35737416622125) (lf 864774696439644184) (lf 35737416622125) (lf 35737416622125)) (node (lf 6510223437) (lf 12214435894) (lf 6510223437) (lf 6510223437)) (node (lf 13798732086116386390102) (lf 9002749775282748817420) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 100615985488007) (lf 11678277678) (lf 100615985488007) (lf 100615985488007)) (node (lf 93694038668630720082395158) (lf 954848888547278876) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 5839167561) (lf 792718755695558664) (lf 5839167561) (lf 5839167561)) (node (lf 3293449) (lf 134151425392676) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1204357) (lf 3490077) (lf 135251742343216) (lf 1204357)) (node (lf 3825410057) (lf 105558217089088) (lf 3825410057) (lf 3825410057)) (node (lf 1405158271937331224) (lf 94568603549726) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 1827027) (lf 882790748511567884) (lf 1827027) (lf 1827027))) (node (node (lf 9740205143287027277830) (lf 3375437) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 125905692565637) (lf 702640711807500304) (lf 125905692565637) (lf 125905692565637)) (node (lf 11806492703664705568816) (lf 14362673238) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 7852630117) (lf 15973179502) (lf 7852630117) (lf 7852630117))) (node (node (lf 87420906365067) (lf 774708755769425936) (lf 87420906365067) (lf 87420906365067)) (node (lf 97318390292645) (lf 139647641436176) (lf 97318390292645) (lf 97318390292645)) (node (lf 128106595147973) (lf 1144009971320061998) (lf 128106595147973) (lf 128106595147973)) (node (lf 15906676909) (lf 1108013062084804712) (lf 15906676909) (lf 15906676909))) (node (node (lf 117108257235091) (lf 1008913529518686238) (lf 117108257235091) (lf 117108257235091)) (node (lf 864788446912512144) (lf 7895918118056491204636) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 16309199059) (lf 8265096213702441074752) (lf 16309199059) (lf 16309199059)) (node (lf 16510779624) (lf 8781388847497343172622) (lf 16510779624) (lf 16510779624)))) (node (node (node (lf 2483101701) (lf 3227943) (lf 13154385988) (lf 2483101701)) (node (lf 1269899) (lf 963880282359513160) (lf 1269899) (lf 1269899)) (node (lf 1466523) (lf 864777994974527518) (lf 1466523) (lf 1466523)) (node (lf 15101304989) (lf 747682759824424974) (lf 15101304989) (lf 15101304989))) (node (node (lf 110512261177481) (lf 3473755) (lf 110512261177481) (lf 110512261177481)) (node (lf 100617059360903) (lf 900812294115098640) (lf 100617059360903) (lf 100617059360903)) (node (lf 1613893) (lf 9371756731943835041836) (lf 1613893) (lf 1613893)) (node (lf 1892455) (lf 90170356400164) (lf 1892455) (lf 1892455))) (node (node (lf 44531361898509) (lf 1008895936393117712) (lf 44531361898509) (lf 44531361898509)) (node (lf 26941189349415) (lf 819747501359153176) (lf 26941189349415) (lf 26941189349415)) (node (lf 5167996939) (lf 7896071253637961613364) (lf 5167996939) (lf 5167996939)) (node (lf 7986913395) (lf 130851011411976) (lf 7986913395) (lf 7986913395))) (node (node (lf 7822230218758660702340) (lf 1376419) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 31339638464533) (lf 94568469331996) (lf 31339638464533) (lf 31339638464533)) (node (lf 134705007206597) (lf 1008922871206674508) (lf 134705007206597) (lf 134705007206597)) (node (lf 14093889002893577470062) (lf 134150351650836) (lf 14093889002893577470062) (lf 14093889002893577470062)))) (node (node (node (lf 13221666949) (lf 3391797) (lf 130857722298476) (lf 13221666949)) (node (lf 1288046537603203086) (lf 14227767363) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 1548469) (lf 783720904437121068) (lf 1548469) (lf 1548469)) (node (lf 123709958095056) (lf 882790749048438804) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 24740957888523) (lf 3260777) (lf 24740957888523) (lf 24740957888523)) (node (lf 128104447385737) (lf 7822203192758487072784) (lf 128104447385737) (lf 128104447385737)) (node (lf 5839069255) (lf 963864884029259820) (lf 5839069255) (lf 5839069255)) (node (lf 16040911047) (lf 1071953475719790619) (lf 16040911047) (lf 16040911047))) (node (node (lf 97316511015049) (lf 954846689523949592) (lf 97316511015049) (lf 97316511015049)) (node (lf 131403519221903) (lf 783709903146827800) (lf 131403519221903) (lf 131403519221903)) (node (lf 7449747527) (lf 117659824472116) (lf 7449747527) (lf 7449747527)) (node (lf 2007269) (lf 90169349013516) (lf 2007269) (lf 2007269))) (node (node (lf 87421443301523) (lf 1008900885470511148) (lf 87421443301523) (lf 87421443301523)) (node (lf 1098981675319459988) (lf 7822239228152575868956) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 65426781003799) (lf 96767426125872) (lf 65426781003799) (lf 65426781003799)) (node (lf 3285391) (lf 127553416003606) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13355786375) (lf 3440961) (lf 936856480001851448) (lf 13355786375)) (node (lf 1466531) (lf 756688309945827344) (lf 1466531) (lf 1466531)) (node (lf 12953575599) (lf 900819992307105846) (lf 12953575599) (lf 12953575599)) (node (lf 1876131) (lf 11141341222) (lf 1876131) (lf 1876131))) (node (node (lf 6346382602072256233604) (lf 3219847) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1417261) (lf 864770298393133072) (lf 1417261) (lf 1417261)) (node (lf 57729796874311) (lf 7822239238048180518958) (lf 57729796874311) (lf 57729796874311)) (node (lf 15638012073) (lf 107762542444612) (lf 15638012073) (lf 15638012073))) (node (node (lf 12013707411) (lf 900827138327379996) (lf 12013707411) (lf 12013707411)) (node (lf 1369121227842879504) (lf 105563317338136) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 6510223377) (lf 9371900852629469298742) (lf 6510223377) (lf 6510223377)) (node (lf 17114783987) (lf 8707754992490189996044) (lf 17114783987) (lf 17114783987))) (node (node (lf 6715326495144419672198) (lf 819754099167117364) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 100617327796375) (lf 1144000075715411996) (lf 100617327796375) (lf 100617327796375)) (node (lf 5839069209) (lf 936833943771676680) (lf 5839069209) (lf 5839069209)) (node (lf 3195149) (lf 11140530214) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1204359) (lf 3440927) (lf 13959299128) (lf 1204359)) (node (lf 10268885140) (lf 963875879145463872) (lf 10268885140) (lf 10268885140)) (node (lf 499755) (lf 95668115193886) (lf 499755) (lf 499755)) (node (lf 1728667) (lf 936825696562053132) (lf 1728667) (lf 1728667))) (node (node (lf 110510650499207) (lf 3408207) (lf 110510650499207) (lf 110510650499207)) (node (lf 8412526037914533249156) (lf 756691608480759824) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12953567420) (lf 7084333445201925619756) (lf 12953567420) (lf 12953567420)) (node (lf 7852564517) (lf 16509788278) (lf 7852564517) (lf 7852564517))) (node (node (lf 96217938927759) (lf 878297594512916496) (lf 96217938927759) (lf 96217938927759)) (node (lf 97318390243469) (lf 702645109854011416) (lf 97318390243469) (lf 97318390243469)) (node (lf 128106595147913) (lf 9371900848231422787630) (lf 128106595147913) (lf 128106595147913)) (node (lf 69826438324271) (lf 1108016360619688046) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 99516339658901) (lf 1144001175226966046) (lf 99516339658901) (lf 99516339658901)) (node (lf 3557187603) (lf 810740302372831260) (lf 3557187603) (lf 3557187603)) (node (lf 8929188018558074372242) (lf 117660629778496) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1999080) (lf 936826793187803150) (lf 1999080) (lf 1999080)))) (node (node (node (lf 4630618117) (lf 3391789) (lf 130855172161606) (lf 4630618117)) (node (lf 10478164998020038606868) (lf 13423370312) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 4362575925) (lf 900806791993557022) (lf 4362575925) (lf 4362575925)) (node (lf 15101321431) (lf 891797947900542990) (lf 15101321431) (lf 15101321431))) (node (node (lf 7379454313395251101828) (lf 3375457) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 8486322024707362447522) (lf 1144006673993547792) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 97926681115943860034904130) (lf 7822239236948668891180) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7047274535) (lf 936839992360697894) (lf 7047274535) (lf 7047274535))) (node (node (lf 26939175837705) (lf 13087408144) (lf 26939175837705) (lf 26939175837705)) (node (lf 61026184060943) (lf 11275534360) (lf 61026184060943) (lf 61026184060943)) (node (lf 128656485138570) (lf 900818886621462580) (lf 128656485138570) (lf 128656485138570)) (node (lf 16577896691) (lf 7674728314962298044424) (lf 16577896691) (lf 16577896691))) (node (node (lf 17044108140563) (lf 878297596391964716) (lf 17044108140563) (lf 17044108140563)) (node (lf 93089501971846011145191444) (lf 783712102170083356) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 990909030104334484) (lf 1144031961552699468) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 140204243271902) (lf 81372450848788) (lf 140204243271902) (lf 140204243271902)))) (node (node (node (lf 1543577607) (lf 3424567) (lf 135256305746036) (lf 1543577607)) (node (lf 105014031999119) (lf 14362632278) (lf 105014031999119) (lf 105014031999119)) (node (lf 1564735) (lf 954857690277511212) (lf 1564735) (lf 1564735)) (node (lf 843877) (lf 1071941933398343700) (lf 843877) (lf 843877))) (node (node (lf 42334217707533) (lf 3244397) (lf 42334217707533) (lf 42334217707533)) (node (lf 8560081976655523119240) (lf 9371729694952907980816) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 127007083520135) (lf 7896161321232462676012) (lf 127007083520135) (lf 127007083520135)) (node (lf 15503777959) (lf 107762541953080) (lf 15503777959) (lf 15503777959))) (node (node (lf 114908697043081) (lf 13087473688) (lf 114908697043081) (lf 114908697043081)) (node (lf 131403384938639) (lf 9371729699350954491928) (lf 131403384938639) (lf 131403384938639)) (node (lf 5033746447) (lf 864791189114060854) (lf 5033746447) (lf 5033746447)) (node (lf 16443547829) (lf 114358605185036) (lf 16443547829) (lf 16443547829))) (node (node (lf 100615985504407) (lf 13087637548) (lf 100615985504407) (lf 100615985504407)) (node (lf 34638441930791) (lf 7822284264148849655836) (lf 34638441930791) (lf 34638441930791)) (node (lf 135804116066455) (lf 130852286586990) (lf 135804116066455) (lf 135804116066455)) (node (lf 3482023) (lf 936831191234314262) (lf 3482023) (lf 3482023)))) (node (node (node (lf 11208417415) (lf 3547567) (lf 891820486949388356) (lf 11208417415)) (node (lf 10773348927599370608674) (lf 7379382255796850196496) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 12819292319) (lf 954868685393788992) (lf 12819292319) (lf 12819292319)) (node (lf 1892515) (lf 1269816) (lf 1892515) (lf 1892515))) (node (node (lf 774704907278172292) (lf 3408255) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 33538393350181) (lf 900799095412162576) (lf 33538393350181) (lf 33538393350181)) (node (lf 57729259986953) (lf 9371765740242601426990) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906726091) (lf 1062958374113345606) (lf 15906726091) (lf 15906726091))) (node (node (lf 7748434236364146507923) (lf 954848888547205148) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 106114751783085) (lf 10201169944) (lf 106114751783085) (lf 106114751783085)) (node (lf 53331750363153) (lf 139650191573046) (lf 53331750363153) (lf 53331750363153)) (node (lf 17114783959) (lf 91268994875406) (lf 17114783959) (lf 17114783959))) (node (node (lf 7896026205551489900678) (lf 954862087988478004) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 135801968320663) (lf 9371900838335818137628) (lf 135801968320663) (lf 135801968320663)) (node (lf 6510157849) (lf 1098963530357309448) (lf 6510157849) (lf 6510157849)) (node (lf 3375377) (lf 127554489745446) (lf 3375377) (lf 3375377)))))) (node (node (node (node (node (lf 155655) (lf 3195157) (lf 107763951239216) (lf 155655)) (node (lf 1677910037) (lf 864791194952532022) (lf 1677910037) (lf 1677910037)) (node (lf 1107989974220062870) (lf 774711505488019486) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1007709) (lf 698139315498287116) (lf 1007709) (lf 1007709))) (node (node (lf 13745036271623) (lf 3293509) (lf 8707908146763358076998) (lf 13745036271623)) (node (lf 95119098552453) (lf 5829873768000938803216) (lf 95119098552453) (lf 95119098552453)) (node (lf 9371810785588483047582) (lf 963880282695057480) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1990819) (lf 13288824902) (lf 1990819) (lf 1990819))) (node (node (lf 3154255887) (lf 3178881) (lf 3154255887) (lf 3154255887)) (node (lf 59926403915789) (lf 9664299024) (lf 59926403915789) (lf 59926403915789)) (node (lf 4899512329) (lf 105564793733166) (lf 4899512329) (lf 4899512329)) (node (lf 1941613) (lf 1044949473161969744) (lf 1941613) (lf 1941613))) (node (node (lf 29139004497941) (lf 1144003926019784732) (lf 29139004497941) (lf 29139004497941)) (node (lf 106114751766697) (lf 117657945423896) (lf 106114751766697) (lf 106114751766697)) (node (lf 123159329702032) (lf 9371846814931498893376) (lf 123159329702032) (lf 123159329702032)) (node (lf 140204310421719) (lf 114358739402766) (lf 140204310421719) (lf 140204310421719)))) (node (node (node (lf 1597579) (lf 3195173) (lf 1048632) (lf 1597579)) (node (lf 237595) (lf 13087801408) (lf 237595) (lf 237595)) (node (lf 1548467) (lf 819741998700740638) (lf 1548467) (lf 1548467)) (node (lf 6510321741) (lf 1107970729880502284) (lf 6510321741) (lf 6510321741))) (node (node (lf 92918464454789) (lf 3408215) (lf 92918464454789) (lf 92918464454789)) (node (lf 10847144912192639614982) (lf 711647911062257680) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 581699) (lf 95669054717996) (lf 581699) (lf 581699)) (node (lf 15638241445) (lf 882795697320525860) (lf 15638241445) (lf 15638241445))) (node (node (lf 783705509597364358) (lf 900799095143686160) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 6936768500368374268044) (lf 7084261376612771282968) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1044949476249747652) (lf 819754093328646196) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 139654017663206) (lf 7674521149379438624776) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 99516339626117) (lf 98967322124340) (lf 99516339626117) (lf 99516339626117)) (node (lf 12282388627) (lf 6420241642551826022428) (lf 12282388627) (lf 12282388627)) (node (lf 7852433477) (lf 13422395464) (lf 7852433477) (lf 7852433477)) (node (lf 16376496348) (lf 7674521155976508391444) (lf 16376496348) (lf 16376496348)))) (node (node (node (lf 10000343173) (lf 3457327) (lf 134154378182736) (lf 10000343173)) (node (lf 846763051944411276) (lf 1335372) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 4094009373) (lf 116558836432926) (lf 4094009373) (lf 4094009373)) (node (lf 17114587295) (lf 1098963530759962638) (lf 17114587295) (lf 17114587295))) (node (node (lf 9597722763) (lf 3539297) (lf 9597722763) (lf 9597722763)) (node (lf 92919941079177) (lf 7379472327789397770256) (lf 92919941079177) (lf 92919941079177)) (node (lf 117111478853765) (lf 7822284272944942678060) (lf 117111478853765) (lf 117111478853765)) (node (lf 7986798631) (lf 1107976778201088038) (lf 7986798631) (lf 7986798631))) (node (node (lf 10035389073414974177288) (lf 783709901133471768) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 91276186993368266130636814) (lf 7822194189957278826520) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 59928820162573) (lf 1008905279020564532) (lf 59928820162573) (lf 59928820162573)) (node (lf 64329148440629) (lf 891787501600555016) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 30238650327059) (lf 900814494413422636) (lf 30238650327059) (lf 30238650327059)) (node (lf 134702859460757) (lf 810733699934355484) (lf 134702859460757) (lf 134702859460757)) (node (lf 1761367) (lf 123159530176596) (lf 1761367) (lf 1761367)) (node (lf 70927023611969) (lf 90170020102166) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 4764852231) (lf 3391803) (lf 7674638259462424887334) (lf 4764852231)) (node (lf 999903581552459918) (lf 15033720928) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 4228309039) (lf 95668786528302) (lf 4228309039) (lf 4228309039)) (node (lf 942183) (lf 882790749182656534) (lf 942183) (lf 942183))) (node (node (lf 86321394720907) (lf 3277173) (lf 86321394720907) (lf 86321394720907)) (node (lf 3154485291) (lf 9371756716550672252944) (lf 3154485291) (lf 3154485291)) (node (lf 1035945575395639430) (lf 123156845821996) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1621353597059760200) (lf 891820488761327684) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 7674638247921714299016) (lf 878296495806578716) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 8781505959783715618958) (lf 7896026202248525037592) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1504262754050555918) (lf 954863182198439990) (lf 1504262754050555918) (lf 1504262754050555918)) (node (lf 134705544077493) (lf 135249326424076) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 100615985488019) (lf 95668450983982) (lf 100615985488019) (lf 100615985488019)) (node (lf 65424633258007) (lf 900805692481929244) (lf 65424633258007) (lf 65424633258007)) (node (lf 1108007568553853078) (lf 10402988040) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3211529) (lf 127554355527716) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391773) (lf 129754184122416) (lf 77978150488493595035746308)) (node (lf 31337759285257) (lf 12215148598) (lf 31337759285257) (lf 31337759285257)) (node (lf 35737953558553) (lf 11275583518) (lf 35737953558553) (lf 35737953558553)) (node (lf 1810643) (lf 747682759690207244) (lf 1810643) (lf 1810643))) (node (node (lf 79791760533807327459983364) (lf 3260743) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 125905424130181) (lf 6641530507245635469328) (lf 125905424130181) (lf 125905424130181)) (node (lf 96718788228421268288241712) (lf 963886879764824148) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 7852597349) (lf 13959651408) (lf 7852597349) (lf 7852597349))) (node (node (lf 25840603750407) (lf 734172510832263184) (lf 25840603750407) (lf 25840603750407)) (node (lf 90673421238059478307651596) (lf 117657408552976) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 57729796874249) (lf 963865983540887598) (lf 57729796874249) (lf 57729796874249)) (node (lf 1639370194860736556) (lf 1062977065811017832) (lf 1639370194860736556) (lf 1639370194860736556))) (node (node (lf 83418980732527781374738436) (lf 86866519416862) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 864788446912544936) (lf 6346391615862070296604) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 7718215763) (lf 12885524544) (lf 7718215763) (lf 7718215763)) (node (lf 9372058511608756486326) (lf 134149948997646) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 1089541) (lf 3326245) (lf 130855037943876) (lf 1089541)) (node (lf 1286299) (lf 109956263641155) (lf 1286299) (lf 1286299)) (node (lf 1564843) (lf 100066161770526) (lf 1564843) (lf 1564843)) (node (lf 6241755165) (lf 10403037198) (lf 6241755165) (lf 6241755165))) (node (node (lf 110512261111941) (lf 3293529) (lf 110512261111941) (lf 110512261111941)) (node (lf 100616656707719) (lf 774711504548495376) (lf 100616656707719) (lf 100616656707719)) (node (lf 1630403) (lf 7822230229749414133804) (lf 1630403) (lf 1630403)) (node (lf 16443547845) (lf 1071946881670430756) (lf 16443547845) (lf 16443547845))) (node (node (lf 1187857) (lf 954842291477438480) (lf 1187857) (lf 1187857)) (node (lf 8707709974640019669132) (lf 8264852997332330070040) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1044949476249747592) (lf 9371765743541136310324) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 139654017630382) (lf 108860778528776) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 6641530511650192507012) (lf 13087604812) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 31339638579237) (lf 7822194192156302082076) (lf 31339638579237) (lf 31339638579237)) (node (lf 102762974726246480931749908) (lf 123158724870216) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 134156258083004) (lf 107762072190996) (lf 134156258083004) (lf 134156258083004)))) (node (node (node (lf 11074117765) (lf 3211569) (lf 130857453863016) (lf 11074117765)) (node (lf 8117414155484147122316) (lf 963886874261880899) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1581245) (lf 123155906297886) (lf 1581245) (lf 1581245)) (node (lf 8657838161) (lf 747682760227078164) (lf 8657838161) (lf 8657838161))) (node (node (lf 13624270987) (lf 3178857) (lf 13624270987) (lf 13624270987)) (node (lf 128104447402121) (lf 9371720687753653223440) (lf 128104447402121) (lf 128104447402121)) (node (lf 8412670170696942895236) (lf 900814488574951468) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638257863) (lf 936845489918836784) (lf 15638257863) (lf 15638257863))) (node (node (lf 79724190736521) (lf 900809545872900120) (lf 79724190736521) (lf 79724190736521)) (node (lf 97318524477583) (lf 6641611576436974796824) (lf 97318524477583) (lf 97318524477583)) (node (lf 100344827939109294114947084) (lf 8265096207105371308084) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16443662517) (lf 78074720927756) (lf 16443662517) (lf 16443662517))) (node (node (lf 47832447049751) (lf 107213927055404) (lf 47832447049751) (lf 47832447049751)) (node (lf 1098981675319574676) (lf 98966515908636) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 5839052823) (lf 139653010145376) (lf 5839052823) (lf 5839052823)) (node (lf 3195139) (lf 107762206408726) (lf 3195139) (lf 3195139)))) (node (node (node (lf 9597689991) (lf 3350935) (lf 8707755012281399296048) (lf 9597689991)) (node (lf 1351843) (lf 17046683715) (lf 1351843) (lf 1351843)) (node (lf 8523341871) (lf 864790095776448564) (lf 8523341871) (lf 8523341871)) (node (lf 1925349) (lf 1071941933532561430) (lf 1925349) (lf 1925349))) (node (node (lf 95117487743109) (lf 3309943) (lf 95117487743109) (lf 95117487743109)) (node (lf 11745452171) (lf 8264961079325340647440) (lf 11745452171) (lf 11745452171)) (node (lf 57729259987013) (lf 8264952088618760306734) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638257833) (lf 1071964473856475204) (lf 15638257833) (lf 15638257833))) (node (node (lf 1543675923) (lf 819744752848519196) (lf 1543675923) (lf 1543675923)) (node (lf 26941189365777) (lf 7822284261949826400280) (lf 26941189365777) (lf 26941189365777)) (node (lf 5436448785) (lf 1144014369366573110) (lf 5436448785) (lf 5436448785)) (node (lf 13798732086116386258998) (lf 7305703363693911605260) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 118208171532423) (lf 11677491246) (lf 118208171532423) (lf 118208171532423)) (node (lf 93696104730989123407855654) (lf 963856087936237596) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 5839167513) (lf 85221278416904) (lf 5839167513) (lf 5839167513)) (node (lf 3326217) (lf 135250937036836) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1335429) (lf 3522845) (lf 11812208688) (lf 1335429)) (node (lf 84122774184073) (lf 954868685058244672) (lf 84122774184073) (lf 84122774184073)) (node (lf 1405158271937314840) (lf 7084333437505344225310) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 1827019) (lf 891797947766325260) (lf 1827019) (lf 1827019))) (node (node (lf 9740205143287027277828) (lf 3391821) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 125906229436549) (lf 7822122127965194256400) (lf 125906229436549) (lf 125906229436549)) (node (lf 11806492703664571351088) (lf 15033761888) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 7315693637) (lf 16375832692) (lf 7315693637) (lf 7315693637))) (node (node (lf 96216999387275) (lf 774698305241579536) (lf 96216999387275) (lf 96216999387275)) (node (lf 130303739125925) (lf 5829873772398985314328) (lf 130303739125925) (lf 130303739125925)) (node (lf 110514274869385) (lf 7896161322331974303790) (lf 110514274869385) (lf 110514274869385)) (node (lf 130307833233580) (lf 127551939764328) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 99516339626131) (lf 10940039198) (lf 99516339626131) (lf 99516339626131)) (node (lf 864788446778294416) (lf 86871887822876) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 14295916691) (lf 116561118134336) (lf 14295916691) (lf 14295916691)) (node (lf 2015476) (lf 7674593210272011567118) (lf 2015476) (lf 2015476)))) (node (node (node (lf 4630585349) (lf 3309863) (lf 114362497499206) (lf 4630585349)) (node (lf 1286173) (lf 963880284506996808) (lf 1286173) (lf 1286173)) (node (lf 1400987) (lf 7822284265248361283614) (lf 1400987) (lf 1400987)) (node (lf 1810645) (lf 792718756098211854) (lf 1810645) (lf 1810645))) (node (node (lf 110512261243017) (lf 3490139) (lf 110512261243017) (lf 110512261243017)) (node (lf 127005875364007) (lf 92368641032208) (lf 127005875364007) (lf 127005875364007)) (node (lf 46734412161093) (lf 7084369473998944649260) (lf 46734412161093) (lf 46734412161093)) (node (lf 7449944167) (lf 792724804284579878) (lf 7449944167) (lf 7449944167))) (node (node (lf 26939175854089) (lf 9663963152) (lf 26939175854089) (lf 26939175854089)) (node (lf 61026184060971) (lf 864783497632940056) (lf 61026184060971) (lf 61026184060971)) (node (lf 876619) (lf 8265006135112823734324) (lf 876619) (lf 876619)) (node (lf 7852679251) (lf 135249057988616) (lf 7852679251) (lf 7852679251))) (node (node (lf 7822230220957683957892) (lf 1597608) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 64325255864357) (lf 9371720694350722990108) (lf 64325255864357) (lf 64325255864357)) (node (lf 121510330671253) (lf 14227767372) (lf 121510330671253) (lf 121510330671253)) (node (lf 14093889002893577470014) (lf 135249863294996) (lf 14093889002893577470014) (lf 14093889002893577470014)))) (node (node (node (lf 13221798021) (lf 3424565) (lf 135255768875116) (lf 13221798021)) (node (lf 1288063580369010710) (lf 14228676692) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 12684992669) (lf 810742502201393196) (lf 12684992669) (lf 12684992669)) (node (lf 15101313244) (lf 891797948303196180) (lf 15101313244) (lf 15101313244))) (node (node (lf 42333143932939) (lf 3309929) (lf 42333143932939) (lf 42333143932939)) (node (lf 128104984289417) (lf 7895990169053459496976) (lf 128104984289417) (lf 128104984289417)) (node (lf 98531217821732469624815622) (lf 1008900880974053420) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040911015) (lf 1071953478740197424) (lf 16040911015) (lf 16040911015))) (node (node (lf 114908697059465) (lf 963859940656201752) (lf 114908697059465) (lf 114908697059465)) (node (lf 96218744414351) (lf 7822203197156533583896) (lf 96218744414351) (lf 96218744414351)) (node (lf 5436399631) (lf 9371909858729212428340) (lf 5436399631) (lf 5436399631)) (node (lf 2007253) (lf 96766418878476) (lf 2007253) (lf 2007253))) (node (node (lf 100615582834835) (lf 1008913530458210348) (lf 100615582834835) (lf 100615582834835)) (node (lf 1499191) (lf 8264961085922410414108) (lf 1499191) (lf 1499191)) (node (lf 65426780905495) (lf 107762542403652) (lf 65426780905495) (lf 65426780905495)) (node (lf 3293443) (lf 130851950936086) (lf 3293443) (lf 3293443)))) (node (node (node (lf 10134610055) (lf 3473729) (lf 1071964470836232248) (lf 10134610055)) (node (lf 1351717) (lf 6346364587667236257808) (lf 1351717) (lf 1351717)) (node (lf 12953575583) (lf 963870387090407478) (lf 12953575583) (lf 12953575583)) (node (lf 1925351) (lf 11812429872) (lf 1925351) (lf 1925351))) (node (node (lf 702640716170477700) (lf 3416479) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 26941055131685) (lf 7822284257551779889168) (lf 26941055131685) (lf 26941055131685)) (node (lf 44535120453641) (lf 7896026214343152943150) (lf 44535120453641) (lf 44535120453641)) (node (lf 1049465172316979368) (lf 107760730464324) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 14161191059) (lf 89620667269148) (lf 14161191059) (lf 14161191059)) (node (lf 1369129474381430800) (lf 9371810764144247308312) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 53331750395977) (lf 117659958689846) (lf 53331750395977) (lf 53331750395977)) (node (lf 16577880279) (lf 81373390077966) (lf 16577880279) (lf 16577880279))) (node (node (lf 7895918115861830975622) (lf 864790095440904244) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 135801968418967) (lf 7896161312436369653788) (lf 135801968418967) (lf 135801968418967)) (node (lf 6510256201) (lf 1044920334828765192) (lf 6510256201) (lf 6510256201)) (node (lf 3244301) (lf 107763280150566) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1335431) (lf 3473695) (lf 15570108472) (lf 1335431)) (node (lf 84122707067016) (lf 1008913531800387648) (lf 84122707067016) (lf 84122707067016)) (node (lf 1007679) (lf 9371729702649489375262) (lf 1007679) (lf 1007679)) (node (lf 1663131) (lf 1044920335097200652) (lf 1663131) (lf 1663131))) (node (node (lf 92919001325703) (lf 3457359) (lf 92919001325703) (lf 92919001325703)) (node (lf 8412526040113556504708) (lf 6346391609265000529936) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 106115624304816) (lf 7379481350381815316524) (lf 106115624304816) (lf 106115624304816)) (node (lf 6778560549) (lf 1048699) (lf 6778560549) (lf 6778560549))) (node (node (lf 96217938911371) (lf 864780748316999696) (lf 96217938911371) (lf 96217938911371)) (node (lf 130304007577765) (lf 85772107743256) (lf 130304007577765) (lf 130304007577765)) (node (lf 128107132035269) (lf 117659421818926) (lf 128107132035269) (lf 128107132035269)) (node (lf 69826438291503) (lf 78074452492296) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 117108525703317) (lf 94569275613228) (lf 117108525703317) (lf 117108525703317)) (node (lf 7717953587) (lf 864783497901375516) (lf 7717953587) (lf 7717953587)) (node (lf 1744981) (lf 9371909865326282195008) (lf 1744981) (lf 1744981)) (node (lf 1040507) (lf 1071934784022183950) (lf 1040507) (lf 1040507)))) (node (node (node (lf 2483200005) (lf 3457325) (lf 135253218738246) (lf 2483200005)) (node (lf 10478164998020038606860) (lf 1144024264971190339) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 4362575917) (lf 109961766567966) (lf 4362575917) (lf 4362575917)) (node (lf 17114603743) (lf 936833944174329870) (lf 17114603743) (lf 17114603743))) (node (node (lf 7379454317793297612932) (lf 3408225) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 8486285992611741450374) (lf 6420241635954756255760) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 97926090784102505085681668) (lf 7896026213243641315372) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7986864231) (lf 1044926383417786406) (lf 7986864231) (lf 7986864231))) (node (node (lf 44531361882121) (lf 1143993478645571600) (lf 44531361882121) (lf 44531361882121)) (node (lf 25841409253391) (lf 1144006674530418712) (lf 25841409253391) (lf 25841409253391)) (node (lf 44535388921925) (lf 7896107282434980642868) (lf 44535388921925) (lf 44535388921925)) (node (lf 16443662515) (lf 8781532959386884407304) (lf 16443662515) (lf 16443662515))) (node (node (lf 17044108140551) (lf 810742501865848876) (lf 17044108140551) (lf 17044108140551)) (node (lf 93091568025198314593337364) (lf 7895990175650529263644) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1098999269653364884) (lf 15033172044) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 140204243271870) (lf 7305793440084505690132) (lf 140204243271870) (lf 140204243271870)))) (node (node (node (lf 2617319431) (lf 3178809) (lf 16509829238) (lf 2617319431)) (node (lf 122606218043535) (lf 14362001475) (lf 122606218043535) (lf 122606218043535)) (node (lf 4362592311) (lf 11544100908) (lf 4362592311) (lf 4362592311)) (node (lf 876645) (lf 10403102742) (lf 876645) (lf 876645))) (node (node (lf 42334217805837) (lf 3309933) (lf 42334217805837) (lf 42334217805837)) (node (lf 1044928033423917192) (lf 7084360451406527102992) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1035945575462789314) (lf 116559775957036) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1908841) (lf 108862053597240) (lf 1908841) (lf 1908841))) (node (node (lf 114910844559501) (lf 1143997876692082712) (lf 114910844559501) (lf 114910844559501)) (node (lf 7010555477762724118670) (lf 98966247473176) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 7449665551) (lf 7822284278442500816950) (lf 7449665551) (lf 7449665551)) (node (lf 16443416757) (lf 127552744914956) (lf 16443416757) (lf 16443416757))) (node (node (lf 118208171548823) (lf 810743601377476654) (lf 118208171548823) (lf 118208171548823)) (node (lf 31339772698647) (lf 7896071240443822080028) (lf 31339772698647) (lf 31339772698647)) (node (lf 1108007568553951430) (lf 698134917183275016) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3514795) (lf 91270471270436) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13355901063) (lf 3178821) (lf 8560226106682844512324) (lf 13355901063)) (node (lf 10773348923200854310916) (lf 684626313297985552) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 17114325175) (lf 1008911880922333248) (lf 17114325175) (lf 17114325175)) (node (lf 1990891) (lf 1007672) (lf 1990891) (lf 1990891))) (node (node (lf 774704907479523460) (lf 3441023) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 26941055082509) (lf 7822320286348798918672) (lf 26941055082509) (lf 26941055082509)) (node (lf 5436416069) (lf 864786791067549742) (lf 5436416069) (lf 5436416069)) (node (lf 15906726059) (lf 1071965573368102982) (lf 15906726059) (lf 15906726059))) (node (node (lf 1220629) (lf 963859940924637212) (lf 1220629) (lf 1220629)) (node (lf 97318524526737) (lf 1143997876692156440) (lf 97318524526737) (lf 97318524526737)) (node (lf 123709085524113) (lf 900825483691229248) (lf 123709085524113) (lf 123709085524113)) (node (lf 17114783927) (lf 96766553096206) (lf 17114783927) (lf 17114783927))) (node (node (lf 7896026205551422750854) (lf 963869282075697204) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 855784546461073558) (lf 117658213859356) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1549285556453179416) (lf 1107970729612066824) (lf 1549285556453179416) (lf 1549285556453179416)) (node (lf 3408145) (lf 129753513033766) (lf 3408145) (lf 3408145)))))))
set_option maxRecDepth 524288 in
private def p40899 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1640c7880720163e1c7fd88630dba403488b4807831e04f40438089025e017c02d8059100e218c46a90010daa3ffc8a285131fed235602c86dd22ee445c87e83fd1f123e347c886b9228a1cac28986fb1f0643cc7c5486390c63df41aa900090c70d441a78f8c900f3dfc7f9901106ba43f20c7d03b027a04fc0438089025e017c02d8059001200040c7900b1f0e3fec1a782710dba45dc15f9043058a1adc80e8fe50fab1a4c270c6e711a223543e887d5104e218c13f841505ea12241c9418f810e0224097805f00b601640c784e116c6201c8bb90fd1f112d8e8aa8ffc900f09c436e834f1f1214641668f7b22e113860c784af2076021c044812f00be016c02c8fab100e3df47ff812b1fee144c27081f103be2d8a403c12f00b21b7440390fda22e1b74257900d825607c42734fab831e04f40438089025e017c02d8fab1ffe44d27d5c34f0dba0164403c80722893dee8ab82c0900f09c42898f83229a443c4038f7b0a923ddc1628f8b00a60c7c356829a831f12bc09e80870112017c03080591fe61b748aa84e7228a40342e385130d6e401c8a690fd031e3f842cf85a71f56404c0b98053079206d48b581e5224145e623f87be8b6b16c42da8620a2ef09c436882cd057d45d635b86e8a1fb002c00090fca2e70ea421c5171895e146436784e4a2df0e842004861a2b221828b6c8f3119d22b63ea88ad0bfd455e0f28b38a26f2384431503b827a017402f805b00b20f5c81d91371ef23f247e5834f222d40ee1eb813d0112017c030805b00b200240008f8520123fe41a7827105860aec33686770d6a1b4416290391fc61a4c37388d10fa2209c13f82f5060e1c5c81d5137827a04fc0438089025e017c02d8059095e45b47fd8f7d1fe644dc09380131ffe3fdc28991450cda13327ffc05922aa3ff4257812f1ffe400436a84e70bba455c35c9004a26f45b402f813f1ff6016c7be813d1fe6021c044812f06aa40047ff9135a26a144c2c14fff80b245547fe86b7095e04bc8ab84e70cda19dc36c9005226e15248a68fff1fbe0c7c38b515780b245547fe86910b8e455a8b6c3d7027a04fc02d8059222e45b4805834f1f0d45b602c83d7222e1b7409e805f00b645b489a8513228945b61eb805904e21b7416091170112016c8b58351069e0b341628f8d1f1245347bd516b8dba12bc09e8087011204bc02d80591efe0d748aa84e7202240342e386910d6e455e8ab86e6a2d312b413780570059459e2cf85fea2cb14548a95163a2ba1b9a8b0c2e9064d457e7228620a2bb4564468515b8d66015c26648879176221a0c7c5a9000e00040c7515991ea209a8abc8d50faa1614456864b0c01455628c91538d9e45128a8c1750871453e02983c90369453635b86910012000488786e701ba20be46c827f0fb31f6441740d1846a0342403c5a90016000434886b7100d43f634888078dce43bc261418f8bfe43f445588f501b6201c0c7514b81b603745da50f38a9243ca8a4c8e11159451e25784e0a28b12bc27151438dba0d82899c4af226544a68768e368fc3208c32887e1118d20668948818a2831c641b2513f8ac644f63ee881ea27722f432850bb8d5a1c5a44fd0bb113d44e637d8726a26f1ae487951359f06401c1a78ff6a2671b7427151318db60b02897c271058544b60b981f4a13b18d484e512b88ae092a44dc6290ac6194444d912991f622f2893c1a9033200b2892c195034600b2891c2e906c9448680491171fe5092e31c824aa23f066c016511d8db2446e25784e6a23312bc36e84e6a22f09c436e82c2a22b113424f511388961272888c8830fef23ac3fb510f8d6e43ca882c22f2209443647d889a91bb23ac46e510b91ea2202884c6dd0581441e00580010d2e1c3426088dd11d6220a452c8fb114922a640788be8fbb1f7444f483d91ee20f23f1c7e31136159a3edc7db115143ae11790eaa20b113412651038702126a880c887117620b287fc6f50a6143f60058001097e17fc87dc88111ea22aa87cc85711e2204287bc1df044143ae31d90eaa1eb1bd43cd50f38016000434884c121e31b9c877c88111ea2342876c231046a0492875c45b049943a61748360a1cf19e433f8726a1cb19b43378726a1c7112c24c4409881243862198368a1bf09cc13a8438a1bb0ba419650db96060dcc66850c588be431286cc7dd1002052286bc873101f23dc40750d5850a114419342678242099a0bdc17b04c9434e1df887310ab23dc42a50d1896212cc31050cf8742433617484510871432e229819d092d4326126824908a606d2863c34908420fc2862c39b07e1430e0d28222a18308c40ee8264a17f1abc26750bd904a1cbe47988308e5b1cb433b872e825304a400d812a91932414247887b8fc221ea425c7e110951f363e688c90cd542d685a87b8a177238c48050b9813e42de0f08220a16b2404423c8e3108d210647d8840a16705cc01650b18462099a857c5930b7d42b643890ab91f62062854c9031043231441048f991f623e2853c449093142962288328a14719ac46788f311914286249909f91f223ec438509d88ae09323efc7df1029426e11380d9047e42660a4880f11ee1ffa125c22f033e092a24bc22f0495125624b84190929425e1138629088208f284ac22908c6095a849c0b704454246207845f0929423e38284370c41) (ReplayFast.packedGroup 6 0x222e1d681b4906309b4253883111160a9c26b83d70b8e07ea8c6c26d06764632935c68f0dc104ae321812aa4d3122420b50ef808243f487791eaa4cf462c373513184e20ff489842c384e20b0c13051eb894a1a448f55265a1ae123292ec4a724b9446604091188b6f05dc31045b38b6e16ca261c4a50985498e13682a6a44f09b435e9226a4c304c4048525f80660844049525d8b9e135a8f8c26d23e1496e35e9202a4b3032c310525780f6446a92ac69124a71adc3725251827a0242927c68f2395470e3f791c30dc949368e187eea4971dcc0495249a32202323f6c7ed06ea22ec42952478d9e13a48a252458d9e138e257807509c5490e2458414a4831b2c37b523f85ae1bda46dc8f511b548f61f0885f0d8d1fee47987faa4470c0c34b8549244548ee4268374a47304b41998374a46f008c096486591f62194211480b901623843f5520384da480a917c5cf245d48d63508096a45f129c364922f24670f7c9034661894a084c3305109808e02ea477c4af0d9e147427148af84e24422455c7850809220610b80be8b8b011c05c45c18b82183c2e246618b5201042ff88ab115e23d445d888111de130c3308770a4631e142f244cf895a133a917d1f709ad48b631c82488cdf19bc395484d909a20c2915c42906bd21fe02085a902de130c0e9887f101323cc40452298cca1974913c3df054d4896256805109991b1e13686c6a4471be43865177869e45da910c67b0cfa00b290fc333024d0fae25383eb0bae481c8fbd1f71121487625786a100a21454266521b83ca088290cc7750d11485e03091fca42b145437b48cb91ea232c3355213917623ba160c271058148460638151024d468601180fc8d8f1b1c8d040978df61c5a04ac0950002025a907c4a5006e130a906c6fb0e55482e407881a91d70bc421c477391d622023b7c243036d199e3b986670edd482601b9182a40f09b436482a6a40b122c1bb519384da08241ef91930129480e19c82a4a4030ccc09651ff809a43028fec4a70d8a173426b51fb86a245da8fcc8cf0dc92366242864704c920e646c8838a3ef22ec41b51f5864203e28f9d171119d47c619d82a4a307129434d85a70985179e2578517230517962f286150bcd44ce0409132a3df164c2f151ed8e7a1abc34451eb8b52130a85fc4ad217d477e1f591de91b321bc46c86e28baf1b142eb84d6a3d3472c03088d723cf024c203c8bb0fd91016202842d080d4796022814f2371443e135910ea3bf09b48ef41f5802a00440fa51e3802207da8f0c26d054a464404951df8d7a01a415344df895e137a8eec8e110150f5603d84e287a30f5421383d08cab18f432a5109810244228edc1df0c8a178a8ecc19f0c7216fa3b6c66b0eda232c47a88e8a3af18348eac47f0f8107f610a82111f5907e60fe801d03f145e63bf9178a3a7474c7d6820d1f49474e10982071f9947460b981aea39f18c432a483f91c620fa8e6c56f16f9472e35d86e6a3931acc14f45b38b661882161c47d09020b0a8e3c47b07fd47160b981f6a16b0d243cf90b497e303745f851c390de23628e0c56f1b7d09fe135803b060e09fa8dfc173036920be373826b060e00ec41751bd83560f3a8ddc0c7024d46e606380f882f708c40bd8620a35f06648d751b784e21b6c161465b870e128232cc65b0c1a19628dac90510db108c43e886ca3670fc48d8c8ff10bb23c442e51af8c72125a126c22f049946b63208654a357031c07b51a9846a08bc07b51a78b2a1d0a8d2c0c70249468e13982eb005946861f082a6a33f11d424c519d803e1a228cdc4a700da135a473c8e111cd46661d08438a32f10ac21b8326a32b09c436b8688a3270a9c8c8c72f0fc9463e0488827904e23ae47a87e691a7234c428c8eb10a1463637282a523171cbc467484d91e621328c4c091230f222c47987e4a30b00740118124a307012c267518184d64404141517f88c2123a8bec4410921130625284c0a2f720948b8c8f3111545ae135827ea2af01c405d514d86be1caa89ac4a50d22140426051218fee20a2887c3b50d2600fc14050fd8d221414373485f882620c4479885ea1e71d943d550c182e606c2821c5330c4e153281dc1df0c8a09a207fc647090a1f0a07dc0fb002603fa806c57b02913ffe23e90c09ffb190c3c687c09ff308a423481c104ad3fde114846d022209627d5c7610ea21a227c5c6510926230c462887884cb08c41324f7b88f218fc3e086d3089e18cc3d686fb03713de631f8b3296c718dc3ab87ae966711e43e144a38fb620720dcc7ab0f5a1cf43548688836706cc00a81b88943128c21284a091ab015426547d18fce1f3e00787d10f9d218e380853c831f01fc0c748078eea1f0430a87428bbb19443dc84e791f222f2270c37d21c5063e25785dd0db2139a095c4830f89022635284c8810f1a9c16486f68013017402f806100b604bc0448087027a40ec0c78f851fa240247fc8059069e09c427086b50db61b5c81e800905760fe409547d58d2609fa095c12b04be07743e28b330e422cfa004c05922ee40e40048001058a3f8c3ea901a89c301648bb903904e2002400082bf0586406c16283fd1fc640fc34986b909c1063e09e812f00ba017c02d8059095e063c72f8f791f923f2c1a786dd0256139c88b864508fa09920c7c4af027a04fc097805f00b6)) (q (ReplayFast.packedGroup 6 0x147c912535d80ae4c2a953c055254d4d6e26184c10c5616349acc54f26af2264435535585fe0dd2985c2c926154d4e3529336a3e31b0c8f85351810245929a7c6c311894d261db9348a69b01fc8a9534b8d3e130299dc6cf26754cfe361803102624cfa9a4c69d05014a6634f9298a68f147c37b53458742100a430c86108254c362d4930ca6871b0c1524c75880a0f7c63a53418d86017c09c933f868a4cf6048919105494cee28c83d4a67301f498553378a2a133299ac6dd057d4cce27a86e4a6631514641532fa1e21302996c06f029e031c975532b80760bfc8b5532980820ed4140532780d20f7c93152fba5f62342992c3a108f6100a469c37511a61ba2991c60d0bc54c860d290aea63f07640be531d85aa0124039930aa6371a9c14d53198dba49da98bc0430d3e4c541da88890fb20a0298ac5a909854c4e3af85c0a6231414986530f8d7a4bca986c69f22d644042615163a2c61f52985c6d10d4e4c2616082bf053a433c14d4aa5960229f40e18aa4a60f012c29080bca60b1acc14d5303863a0a6a456c8b10b9e22b44475301a21e4bfe3499162a5fb456446886e2a5f7456414052f980ea147405e52f780ea23ba97ac04b0a4602f263bc40507be31da979c0430d261b94468915922d64bc617a91e4a5df1a4c373488b8086130c140859f11154a5635e9294a5db017c92f52bb8e5e4bac903802325754b5602092d4a5d71b24036872f243e0a9293ec35d0dae44ba92ec17324fa47128c6c35d231944d6468910b0ade44d20e8c16f040a0742458c06b24b9221639a91830ee222c444252e988724b7e18c86ff25bd4b9e41f87f2a5cb1b6c15f52e385e21a22970c5b909a14b7e06482f2a5bb11dc24f52db8ebe16ea96cc6cb2419444634b80c3007a0c0c072911109814b5e2a19134a1f7180c87d84bea5ab16a425f52d388fe10e2968d0e70f1d4b3e31987a6a59b10a4126522780d2489a965c6d522354a5694a925a8dd71bac92d52c9a2164b1e46886e8a58b121432390b0a587233c8e552c18df622ea95fc8d70dd11bae39786eaa57b442c46890fca5770f5c0fd528f807a4a3a95cc69b09854ade0e284d6981b2ce464381c318194ad634888f0a567012c958c6a509994abe2268496a55b11dc13051f3a3e61ba2955c2cf00e602f2954c2cb00e64782375c8cf0dd31bac32e86e8a54f16e485f52a580ea451a951c07521354a8616786d10ded4a7e3238268a53b3aa4310440988f6102294dc7d7106d4a662a284c0a52f1a8437b5295a3164a42431c0cb10c5496e032925aa5271af415252918d221b928fbd1f7240d4a3e2a29134a51b1e7439e879aa5170f1c2dd52898d561332939c47b0801493e073802ca46711f4917c641216148a62a2803d0d2243c489a51ed8c6a09227cac5570aaa3e528f4c6150b7d47861a8918d8dae0afa864c68d0dc5431636e84e4a1371b3c272504382121f3a43fc20710fd3dee037914491f7017c8f048f789fa47a247ac22f219123ce223909a91e31af48c648ed8d1a1b92161c23105852396036922e91c713e492748e180b6496a466c6cb247d231602f9202918701a491448bb895a47b21f5c06d07d5175e25385d6917301b491947d584d61f5245bcf7b1ef122d62b69042847b089c11e42598452096213ec26b04f90a0e135828284f709ac13d428184d60a0211fc227047d090611382408473089c11c423b844e08ea25ec4a5097912fe25284be898b129426248b38816431212dc22904b5095e114825684ab08a412a42a384da0a8a26bc4a709ad0a9613682a484cf120413347bb8f3e1eea3dbc79f0f6d1ed63cf87b48f731e7c3dc487d8a0a49ca0b8c87d02e1031643e80c4904721f4411481790fa205a401c87d1005219e462886690df231446147ef90de1fba3ebc8bb0fad224645d88908ff322ec3fc47d391c61f4a44cc8e311312006471880090af23c442b480591ee20123f8c8f70fe1225e47b889690d323ec434485b91f6216a458c8e111d91fd647a87f48f9723cc3e5473b91ca1cea335c8cd0cd5182e45c860a90d722d430548699162182a433c8b70c152016459860a884721ac21147f390d2108a3f8c867084505c64028170818b1fcc06247d38fe20312007c7d3001d1f2e3e5800e8faf1f5c007522d845e48b2943c6d509bd481e0369206a42f13ec90b43d5895e0f528e4c26f239109fe34c827ea07708c481d48638962218a46ac4ad11a9138623a84e0811312b404440878da2021a84ec22f213905f6119817c85e709cc17942bf84e20afa15ec271057914f6258853c848f08bc1234249845e0922127c22f049d0a7e137829e853b09bc14e429984de0a6214dc26f05350aee13882ba899712b426544d1895a1342272c4af09c90eae13a83aa8b3b12cc2ce42638462098a134c23104d109861188260899b12b426644c9895a1322898c07d226145de03c91769ffb11fc7fe51178102445a8adc4ad22b54a162cf8602a50710cc2178400a503164c2ef527f83aa00b293ec115005949ee28290ee86631cf43c742a78d7a09b493382a686570cac2148330a4f305fc10e52778a2e451293ac075223549b6305842324da22da8f5c50523d549ce02091eaa4e301d48b6c6d5228920c635d883122da472a937c6ab2449484e9098890a19f11ec8674815902a108c936c8c510d5) (q (ReplayFast.packedGroup 6 0x18a4a0f41ad835a4c4aa84d0eb009a530aa83c1e903de00b2a82c79f044e18a4402550387925382a80c2ef06c953fe313854e8ea71d4c3b18688a1471c2c38490a2a16b0b9c08390b4a9fb11f432281f104c953ee29885290d9e446aa7cc62920fd53de23e81dd04c153d632281df04c553ce32281df04c942d61b7846f0e4242d2a78c47d03da0982a77c57529db18a483f908591521942189c61b0c2e178a186c313083a0c3283fc44701b208fa7a4d07f1e9213c484254eb8c721d5ca7350a3a1461b92a74c38302d1539e22d87aaa90b18eca4254c38c76530aa72c38329b9538e0ce83d0a9af10fc1b694d6a9c31ac414f54df8c76432aa6ec2ab05b1536e24183678efa190c3e0436386ce10bc1b154d9833e48b2a55c4532955535e173830ea9ab163443454d385521012a68c19f0b79533e3159358a99b0aa49418360a997168443454c983c60882a63c4830f85531631a90caa987116c24b54c18706054c1b254bf9132207aa5ec479293d52ee31987aca9731b6c15e54b78b3605f2a5ac4750721512e227944aa96711d4a4754b1889e1eb2a4ec4710ed65272a57c63528b952b623887b8a957067412354a98d5a0a6aa53c78f0f35212e1a4884b0ac9521e23a9486a94b057c32c54a385ee0ef2a50c7412781527e224849ca93b073c3dd90a904b545060809140a92f525c1a4549b80fa0aeaa4cc77f0f81525e4108848a92b11349ea549388924f52a48c631280d523e226849ca91b21041a4548b8d621ab43d7548988d61edaa43c385214d521622d87aca907116c1255481907a2154a40511f816208840b1822302e601dc08b911e8a9f14cc2a75481861e10841df547f8d52025aa3ec2b5238d51ee23287b6a8f3112ca2384a0a8ef16040b554758a6621a2a39c1bb24f151c603f8220a8cf03bca33546f85d20dfc2418364a8db17342b0546ba31a1012a34c2850795519e074802ca8cb1164a31c6330f5546c68d887b6a8c314cc2a5545f834a16faa2dc63528b5517631f8656a8b7427424b804d01d60644016545987e2515e42e881ca8ab18d424b545188ae5142a29c59702f9514631a93f0a89f03c4123832d064e066ca26c6ad0539512e23c849ca89311e48895447a1d618ec19087aca88b0a141e654438b261782a20c0f121d550fea088658a87b18cca03543b8a661592a1cc1a5079d50de03c802ca86b160c32c54338222096aa18c479093d50be89e8564a5a31b4c968542d8c823ffa8dac79f0ed60e6c8da542b889e50329ffc48127fd50a623887b721520962a13c6d909bd1756088879f0e42159444e88a10fba2014411890104b617543dd54258a66227aa11c7210f7150860e784d5227e096aa0bd4170ac1507e0c3823c913f1ee444f8564a83b10cc194541b8b2616eaa08d41128330e2c2505417913e1eeaa0ac1ab092d504e3ac87aaa8231284319844f0f561eb435487170d021a0c45b93df0cfe19dca03878f0afe0e3437b879aa81f1d5c3d551b5a36a1eeaa06c385233d502e3b587b6a81318c49fe86150b75501e31e8656a80b4fd42a65403888618ac06f9401831a09029ffc11d245d4ff63188656a7f70e3425053f9823a0d929fbd0e52481212e42588a0a7eb226440953f38a7a18829f8c0f104994fbe2df93ed8b764fae02a9288a7d306ec3b48402a7cf0aa41af53e58fba158a9f1c6a705314f8631a9104a7bf11cc9eec44f09394f6e31a824ca7b301fc8a353d78942058411053d588e61272806c0dd02060dbc12c900d27a7200440f53d180be13ec3648093230e135a9e7c69f26554f3610b91c4a7971a9c9e4c04905354a8e90a851d03ca02fa90ac51d25451fce35292148a734d241db886087d3016c09b808c87cb083c99488270129091602681b7045e091431041cb84d6129c3f387e522b21cbc8b8916b240e135c17e82f707d20f940e587f30f9e14e43e950b380ee42ca9e3c6c905494f16995813d231d4f0e2038094a78305d41d5523780ee48dc0ff53bf8d2600d43f387e522b21cbc3ea82812526110c17393baa77b00d409e918f26fd0026049800901294eee35e805f2526498c1cd8467108f0d2442387f2a773024420388d723954ede31f87c0a76b01ec8b653b38d964ec635386f6a49700dc10a924b23054ebe019925f0ee647aa9d6c16b156d4ae62d692b8a31b01e48c653ab880e235c9d4c6bd0dcd43f635e90fca74f01343b781b721be493a9d2c1c70f9d0cfe34980350d7a016c3f387e522b21cbc3ea828111c24a4c931839b08860cfc1a18865274720ec18753a18066141c98a5043809e0a6a0e8c7e510121cbc3f3826d264e0f7c0b786690546410c0e8539f876a09ea9b8c6b326e14e7634e83bb011a4e6e413828091171a7c44553998c8a42c29cbc2c905391cfe39f83aaa72b013497053938916105a3b7c04d0edd4e46359805726114e3e02986b107920a729c6c56d17154e2e02884caa71302449c3c40711ae4a429c2c69323954e0e0b18586a703176c88d537f8d264caa9bec6b300ae13429bdc095257f101c95f53798d7613f401a93778d264db2179c70305e54dd601b8092a4a71a4c9295373a3864986018805b24c14dc602b84cea6df00c435b813f26db470c048536b869e48429b4c21501294d9e2899224a6cb1a449ad53638d3e4c529b0c69f22d60bd48dc535f8d4a) (ReplayFast.packedGroup 6 0xc0c1ba884f10a6236c2039223011a39541078edc93e3385427889f09c4308d411991691c4202424f4c3331c463bbc181854918b60b24788850911a5272e11a823322d2272c4f480951c431f9c3f4910b10a20dd41818e151c0e326e34b93a093d308d41199169193627a26fcc20f1dbd326e10a86f91c263b741818549220d27a672e820f1dc5272e03084e913e227a44e58efe93e313a44e58e1693d30c0c1ba884f11b6488c77389cb8dba0f5246ec02f0c3e1864309861d2a3e3834757813d11ba0dd4427885311b6101c9118ea700aa39344b58009011a13a403089ca92d7083c752473392d61ccc73949cb87aa4a7246ec6b50dba1b447548eab00c21a3427e936c8e671ccc4b58e952a3e09fc4148851139e08d4118812d1c5d1cce4e5842b086e0cb42a0896b1d2a547c30986190c3e1874847802f1c1a377c34c916b104a1cbc3998e0f0f13017c8f847338df2383434c802f22d620a446e870d22b223444168407104a09ac00b8019085610d44f48e1f0da244bc70987891c2a376c25289f10f9a1ccc34486a31c4a0f341db8cb293e31b0470b933b1c0a270610a83e88f13384c706826b002e0064215843500aa1a9470383cb0d120ed439989c119361f3435f871f1c4e1e2465a49e98d6e144437249cb9396382a4eec2350462549a4e5c541009610ac21b832d12d63a5437c951f046a08c44e5869904fe20a446e885124461c346ed89cf2a4e38ea4e7c33d02660dd24e5c04b046a08c475385491942316c19e80a7024638ca4c4c12d22bd25ae4b58e9492f31b4415f496b846a08cc8b4854100a601242158437065a25e44c48e151bbe381c34b896b1c1e0afc35a86d12a36387a4c4c30318bd25e60298049046a08cc8b4802f051625e418189891be2395409e89cb1d720cec361805f06ea213415249cb846a08cc8b482c91dba3bac10786b70a2223b4926800893130c0c11785490d2e488c6508bad195a237c19d8887098213140c68e4f1bc60b242848e5a92f3014c0248235046645a470a8ddf1c0e1a5c4b58e0f0592387c35b951a92d70cec361805f054a20cc88593a08a8310ac21b832d046610c411a8541131209bc13b916912ce25e4016952b12d60c0ca918e231c1e0d8419d89f092d712bc21b822f0862388478c8eed1dfa272c1b08ec1067627a406f896a93971b0401e82c7059237e4787813d09e201849c449898a8210ac21b832d046610c411a89cf2a3e26241b0827113b92626a8f8233046a08c4a90952913123c64756833b067a00ec7608e4304e2048c016812f13952626a908235046204b411982351da609c401684ad131154a6a9082350462388c19e812d1c09547ea94951f1c4154a617f83031d593b4e769833d06723b0a769c61f0c32184c30e8e350676457a6f6c235046204b24e7c42b086e0cb476989cf1c2115062158437065a15047698e1112f2273e7518307046608d478485470a923b3c76584ad005a09c433a84cd0a42147c16e899e92f33844769842b086e0cb4119822f046a09bc8b48967005a3b2c25785490d2e00f476689cf12f20364495952d1462130405a88891bda1fbca94552d89de13c476882d51bd9453675c83391c75259e11982352a5915062a0842b086e0cb44b38233046a54ac18083031c1a09bc8b4802d229a376c525514d860612bc70b823504660c0470691691c2a383c8a6806d0d9226f46ef803709e254c28a6c6810cf610dc218914caa6308d4118812d21da0ccc097933caa5f4644048552d853609bc339802caa5710ac21b832d046608d44ec89dd93ba00b2a92c46309213c261198235139a273c0164ddb9bb6151c2a18e149bb7386c2a48ee8931308c44e78989022238ec2a48e04937b055c8764541846608d47108541005a09bc75682ff085610dc19689d88a8310ac21b832d12ce3b047108719046a08c425684af1dda3bf401e86c900da150475682ff0d3e45ac4de88248a833b042578efd00da1b242568eed007a19cc11a82310536150478782d51bf204f427880910fca26f63979203054a480472145419d8212bc77e806d0d9212b4776803d1bb610dc112822f086213bc34895251e12221c44884c309824a3c26b862b0a821634402889d0aca040419c835f12d6037c4de4f0980da1b2411a8231106e235c92d82a52666390c1998f092a4f055c09155258dbe0b824b3c233046a09c401684ad095e19cca938e211dda3bf401e89671d5a0a6c16382c91bf23c3c09e850900c21aec9c44967895a3bb401e822f05fe273c4b380db1397272c78784ad1dda1a7c17f803d095e3bf44d082cf1bf213c4a9249cb923212bc77e84ad1dda13bc3ea89cb134220b405a84071bf254a60308090aa4f548c18089dcaa4b01849e255238ce612bc256952306062772a91c233045e385470b8e0d0d2e0a6c16382c91c26377c70f80370a12018435d86e511a2235c88584070986024c2cf8201041e06c47035521846608d44de89bb0059547e1808e0caa3b04bc876551b846a08cc8b48e15005e01240298ddf1c0e142437288d7080e54641078e12aa3308d4118809507d204bc0928e04a1e718dc22a90f2aa2f1b740409390aa2b037c11f5513834a087aa88c56d0c4e037c11f93f529fd543e35586a90b755436322878503e2178a43ac85d10e91c063808620aa1709cc138835ea627)))) (q (q (ReplayFast.packedGroup 6 0x126c4e05547806a00c47065519a9321c9aa81c0532a054b1e0c192c71d21485e0309189242d4b1e36580890df6186421895190856184c3c887aaa2db141c27d8ee68307022421b8233085608d4963818322da45a4193953aa2db13a48b685111be613bc6f85545aa8a14242878ee8aa8b37d42808df083074b1c2888182aa87187c30c86130c3a4a74aa18efe8307060c73b8ddf1bf637a4aa1c6b70d264bf49bf4183a58e08cc11a9169030614146f8514381be2afa0c1c235046645a413784e91cee142427e8e151dce12bc0168183086e10c411a8231025a450c1ea418380a6395409e80311dde10dc117843106ca38ec061805b067a27bc6368bc313d60a2c6788183030e1f3c3f3808caa83157c71d553f8e5e2382a9ed1892a4d54ee3558096aa730ccc6f655379dce4de47535535828604f470d537980c24de2a99c137027a3812a91c16b21d954663e08726a58f39dc11982352a4654646ef8df122d24b1c6f45519aa323854374803111ae101c004952b842a3b72a8cce77046608bc11a91692a56383434980350dd2234446b9159080e0a04a8c83ad0402082c1088e091c0e54b602a91d0aa5754ac963d37f22b24b1aa95c235046645a495f8031001208547525529812a00240a18e1aaa47548c73b4f1d9e3a1b5c3698ec69e3b3c7436d8ec2aa4f018426b55239cfa1a44119822f2a4e1b9c93d88d111ae442c8ac84072a46377c6f1803d279e130c8c18de90b3e37f402983c9036d549e96386bd0d7608cc11a910b22b221f437488d7080e548c6ef8df31bd6378c9e782711bd2014c257802caa4700dc10a80092a31548637d9194aa3f19dc38b551d8d221a4c76580571d45546e1488326a77301849b9c215012548861198235244144be3ba87c0a223157c71b4f198c9e36fa645c5a919153b0676685551d9d202e40581d29bb71d5c2df49f1904e0232417cec104fd02260448e768e6705042a28ac8811302247494541885608bc21a8bad19a606341e58cac811315042158437065a184c30e873301123c6418191110096011c2de912f01524dcc4f8882f1dd2376c0a08ac8905f149428d8eeb105e3b9a9b9c3030a92334c56485a90266050471589bd1cb144be30e86130096011c2de8f1906064dcc2a48cd30b5244bc8b68e56a6e7012c741482f8d321aec27c882ea3d7030c09980e4a25f13b466751118112379a883ce8709de3a42847c0a7159205047464f19805e377c0258049008e3854a8f8e0d1c0e3c6470f908f1bb6381c70a86130c3a16f42d48cd2a11f381c70a86130c3a14948aa8e170b7a13b42d48da89e331f54787c82d110e47aa77ec4ef239537e627486e88113022470546c780c208d4118812d06ba383c0c0c6c92a6102263998541005e10ac21b832d027a02243638df900c206044148e411bda0ccc1ae8ebf0d920a94a98883309e24564775827f00ae3aaa414c0610d1a13f49dc418180c2129c09e8303005e030c77e8f0f1dd6015c02a8eab1cb609ac13f8825105220b43e587f7080e03840c0808c9e1f04f427889e89dfb1a3427e86bb26e537e60178efd027a0c0c77d8f0f0fce213c1ba83331e32015472b8ded1c7a37e41f44f199e323b9a787c68d0c3e08cc30c86130c3a08d4885915904fe4a748b48ee70a9214242604efd860608d411886d5228a13a42898f0f211e04b41ae8f191dd63bf475c508f860638ec78cc54919b13c3e09e89e91dd6245e95f92608d8f022409e8303010a1504017842b086e0cb448b85471bb63c1c02b8fe504d64dfc4128829105a21442038375066637b40b38e3f00b61b1c1f44917827a0c0c042842b086e0cb448b4efd80be1af4a984eed89d2143c9da8efa9d8320b42038008922f05ac56446c7805e08bc5648a8b122e151c6ed80d700aa1f2c0c08e5881131b1c39985410d324cac416840710521fdc09e8303005e0224072800501864f1404684e909f6085476f93b51c71388627d850d1df1022634c802f085610dc19685471c420224274851f0a2a4f140308ef8811302242158b629c431524181842b0862126c77a8edd1383122c66546c7827a0c0c2a0802f085610dc1968233046a27047108ec122d2014c1458eed1dfa152476e8eb91caa083c02f808d0fca1cbc36387911de53bf61178bad195a184c30e8efd031a16f46694efd9caa1bd42838cce9ddb184c21587ae9d83021416c4ead89821dcc0484e21860610ac21b832d18bd2706181842b086e0cb462f8733059227044e5c23504620d7409649c19c4204f418180850a8200bc71989cb018627043f387f501ca1524753851f1d59270601789c09d5b02140b185829c4338841648ea49c431ccc09e8233046a46347529169010e13a471c8edd13d3152488849cb885610dc19681671fca151c56448dd91be221c2604733886e10c4399836506661504215832d046a08c446e89e9005e272c7108ddf0096012470a951f1c1a1a5c1ba916b1c8745644274e2186060dd442788db22b2488c13f89f193e2015c0258de893e337c40248ea69397388c6fd830300963bbc2a48c5b014e2b2246ec43708621ccc1b083650666150401789cb2a3e237434c916b105221441ba8437086254741b249cb886e10c4399836106ca1504215832d046a08c44e589e9825e04924e5c053046a08cc8b48333005e272c4f48e2113e2) (q (ReplayFast.packedGroup 6 0x1cbc3f38e7705fe0bd401880870112060c1bc84bf18fe2e842aa80d51a7b48d47574c8b895a10ac3098b9b232903562aa84a722160bd4018861f046608bc30c86130c3a08d48b492351dde130432e86650d363c6c2ab950322be3974a988ec3059203525d0d10b05fe0bd4119822f046a3aa48b48ee7246a12942608eff0cca1a6c8f88f011d76540c1648e5701ab2e8406a818498ff39dc043953503060de425f806100be3aec75482c9275928b673b82ff05ea021ca9a818306f212fc516806100be3aec75482c912ce014c76f8e57041e0252516ce770062021ca9a8090897f08cc11782351c3e37dc7838efb006254d427b84a700c231fc64582ff1d5609bc8b4852b1dd62f9c5168a3101aa00b40298e5b030a1f9c0484185a2161f3c0c284be9917387c6fb8f071df654d463f806109ee00c4119822f046a322c755826f22d214ac7758be7199e28c401680530522396c69e8187031a023c3b984be991731fc03084f7006208d4118855501224f1478887e70cba1fd48f58e412a6204b41ae8ebe98ff018427b8031046608d411885451dd645a475582ff01221fa44288557247239021bcc18306f23a424d2c503134924763a5874286f3491c1bc46618916193c63f43799cee021c48e95350c264594330842b0c3210c424d865319160de47708edd1dca151478c4379a6d208bc3f488511bc63c3424583789bc71fa442887e722b208bc1bc848b1dea15149e78c8d05923ad21bccbe31b1e037c1bc4c8b8c2618643298e1b1c2638a4245864f1b41247604391651cee377c6fa8df10a8a37bc21584311c02126c2458d8e910b085472946618cc2491c04388851bea377c33080890d4212bc11986130c3a08d448e86fb1bfe09bc8b4802d1be2014c38b85451bc60a1c2de8c8a9bff0224330891d0df61a8421b842b1bd70c9c38b491d910a37ac0438ddf0cc239dc21b8233085610c411a83611bf60cec48e91690a2a0c9c6f482ff193d24766fa8ddf1be2151468948859cee021ca9a86610d9e022435084af086e10ac48e8e0f00be37fc44293831c2a02443f387e522161cbc8f88e230df61c5c193826f23061a243a58e249ddb02448c891f09bff2474043850d1c3524763309247123937f602a8e589bcb4d547534de19cb2083c7704c6380be49248f8491d9cee021ca9a86610d9e022435084af086e10ac3098885123a1bec38b832704de1a245cdc74b0f55247601884af046608d448e826f005a014c5cd805f01221f9c3f2910b0e5e47c47858eef1cba151496a4b9b923a08d411984af04de00b40298ebd1d72393c2a289c10fce442c96a49c18422025248ec031123a3af475c8ea1134b4f3c8809298923b00c402f80910fce1f948ac872f23e23abc9e78eee910b4594330c4d3010e060c73b8437046610ac11a8e1f1bee3c1c75f8031027a017c3308f11110a3bac8b483271d560b7417f8aaf02ce3bb49e2865d2a61221602f813d0062151428180910fce1f94885872f0982197446282a52a723902330c05f027a00c41198235067647c441a883710a2101c1ba809105fe140c75591691dd5021e0c18e91258e39dc0448437085610c435089c1064e021c6ef8dfb123a46246f9866105920d842af8ded1bc119866fd86c1046a08cc8b48df1007a10dc21584310abe37846f6836105820f5c3308dff22621e146f28e01093637bc2e7848b1b39198637b84e90b9a22146fe938f1bde19846f1491d9bf608d41199169086e10c436886cf0d9a48846f5836100a60cec6f18dff1be637c430c86130c3a177c2de85a90b9a345a043ce77010e10dc963843106ca26943688ed3123a31b24d2d54b1cee021ca998437258e10c41b28235046610ac4e0832722d24e0c13780890d4208bc309861d2312247415f8ed3134a00b414880530b7a553c02f8b9b18c6024463487e5031a1cbc72e934f1c55269676989a4aa9f3b0c75d954d8abe38d248ed2c7010e39dca99843708620d9411a823308562704193826f050e0b240168ed3123946261378233046a12bc28c9188aa9708d4119842b086e2704193916904de022435084e922da12bc3679189805a0a1c37b491d82c62472043c42b086e270419392c708624624274808727c70d846f65383806200dc70a5189a67608d4119842b086e27041939169258e39dc7418e871c1600dc030813d2706462474a933b1d0e1b0411982312a4e171c0fb85cf1cbd4e0e99d8e8700c208d411991691d0600dc21b84310462080404787e7221604b41b082c92412088c9c78e96a40b2b6c57c90db86da2b324e0c613085627043d54ddb81224da40308ede938308d411980890d421c5c3408683005a00bc6ed89c1258e39dc21b84310462436c2748519270637b4199836127c6552c09284e9025e4da473987e910a255349028e28aa9b1fa44289354aa97384c76f8edd1d4a0184aa4c69f27894e0e0b186190c26195c2c250db811208d411986a10e2e1a04341802d005e376c4e08e770856186421886130f22126c86d86572705436e99d916d2a92436c6c25549825e3a6c90b8e869bb71a84309861d0a3e4fac6ed84c8938339dc96389c11bbd448689080e4938337ec21b843113824f8c1b093e31bd60cec6f7842b0862380424d848b1a0d4f8e215843505924f8c4b3875900a60f3a4e0cde905fe37bc21584311c02) (ReplayFast.packedGroup 6 0x2344885915909860a04887859f075a381c02381b68a8339dc00280d504e226841bc80a9058e28b4549854115121b1a2a0ce77000a035413889a106f202a42158437058e0c9c5168a93011226242a04a9384e208cc11a84af0dba00b40579144945b386c7748f0b1e0e3f949e789678d6e1a4497e40a99d1a001406a8271046608d40548049005a12bc42940a99cee001406a837912ce09c44d08089086e10ac1938541008e262436e9335066628b40a08a930e6602a48a24a939dd63a9c6f28e4326fd28b670f8e150a022e824c4c989145a151439980a9199e13ac2808efa945b28b47734541846608d42a0802c92cf0bd44b38a9313e1259e0248966952709c44d084bf15261404633ce1f05fe3aaa549c271134212fc119823515261b1c257802d008e2e8417f8eab1d5e1adc9144ba19c3e388c7038ab78d6e43ba549c4d313122a2617f85551d5d27c670d82ff1fc912fe25f8e1492571b4494b4379886e10c406a86d1000a0b3c15f836506f2214e7468e87109f155474a43798a3a3dea06ac37901aa1fb20c1c8531c1503561bc8183000a035474380e18a2e4ed206ace77000a3a34070842b086e0c9c0c1884f01aa382c7418e910a0224aa363c61f0c32184c30e8e1705fe4a721bcc42b086e03841938e8d000a39dc044843106be1b1c1bc8ed325b225a417f89e726fe20b444389f1251e45324f8c1410d56012c4d08915010e02d426649e79c820ce475f49699d420ce471943798d8e10c421b835f08560384193822f06f226ec4b480df13cd271e750925b1d550de67468e770d8e0504218843706be060c0028233046a03541bc802c934308cc11a84ad009600b2363c431086e0d7c0c18e8d000a39dc70b8e0f1c0a04ec19c84af046608d41bc9221005a45144d180b512350de61bc8ad3156215ac0578ad086f302a40538c650ad6319a0c1ce8d1342060c218843713420d7c363842b01c20c9c74680051cee271c4f883790a8a2a4c54482ff199e02a43994a9395263c224f8c431086e0d7c4e38141046608d40259221005a1a0c4f8872b1da52a4e17f8a898aae38ca4f8c91b13c602d44d149c7846608d427583790096488401686830e563b4c4dd82ff1f292686363842b086e03841938e8d000a39dc70587ed109e268449584f509d63baa495c141045e24ac4d289af014e4cc474149af95fa2a4c06f8ac6934b02bc0548a89156e037c557492b828208cc11a892b005926860a08233046a012c01684f3125724ac73982ff010e02d448a492b938e214e17f8e72909f0224215843701c20c9c91a47ed886e10c49f146c7885610dc07083270112150633986810e2d12fe17f8ea686f3155c71d41838aae3812070ce8d046a08cc1378005009200b406a8e771c1608d4119826f009200b48b48e8302821514275892b146202d44d740d5895e3a1a043c233046a267c4d0802c800b10dc21882350462021c1bc80051df24b1c78580d506c204b42af8e3e81ab021c0028df506f23be40308ba11cee54d470d8233046a09c406a8fe505fe3b840c180e1005a12b477484f12a91038603080e100aa13c477441839dc239646f089f1273d06061db8c5681c30bfc04893c50fce1a7c8ac8ee9273e37f206ace77010e060c1bc84bf0da24b1c21b843105920afca918364800b26945d080d51cee060c0438379097e02242b5800501c2151470b86c71311038677380610aaa155c7778e3b0df61b2c395835d03023ae2002c0d5134a2e842b58e77010e54d40c18379097e022430f8437046610ac30c84310c26187411a8231095a45a4193923513121fb494e8eff05fe15042ac884f10a638f43fa9159080e04b413d80912a520d84002827101c200b40c380551cad1fb630f86190c26187411a823100c215542ab8eaf22be0bfc096809106661fb24c4c9891c2d2e8611982352a8e45a49c149a581aa39dc0c1808706f212fc0448437046610ac11a8ddf1be615146f89169064e48d45d040d5811239dc0c1808706f212fc06a89a51bd231fc91a826f046608d4525802d050e32324d2c0d5134931fe5d08df2934b0de46f989a5174315546fd49a5885610dc13b83271cee02240c1808706f248d425f40d5810e0de471080d48a8308d411889cf06ea480471e40d59cee021ca9a818306f212fc06a85411c2d26262aa8e228a8308cc11a85411c1a45a49c185551c461b1e2ab86c71c09150603080890d4200d404887e722164d2c70a85551c461bec6458e0f0aae1b24a988e0481ab39dc0c1808706f212fc0448437085600c44c48277134a0c9c06a8ee7246a28b206ac08701aa39dc4c4842b086e09dc1938c5b2a6a0de41178bad15923c24667816700aa131c66985411cae00c411a823100c215549e280910cba1f9c8ac827b025a54c40c68e4f1cba0aa493e49899cee021c0c18379097e022430f843708561864309861d13120c9c94e85551a79262606a80311cee021ca9a808903060de425f8ba118fe0b2475d805f01221f9c3f287f50e5e47ac8f8898898ff08d411991690a52320a5d0c061010e03540188e772a6a060c1bc84bf011202442aa87e70fd21fd442891eb17422626164826f046608d44c49235050e00b437a8a309743021c73b823504622adc91c81669313187c21b86190862184c30e823504620d844c44a2d8aaa3bba06aca2d0fca))) (q (ReplayFast.packedGroup 6 0x2aea25fc087000a0214040807b11760b7425f8167157512fe0428005010222ec16e843100f610dc1af805900223a4c0c18c67097e3afc7508eb71c1e2a8475c4c678a264a2225fc00500b212fc76b8f111d5e388c7778aa18a124ef225fd547232e001402c80871c8a20dc203809115420d1462a8e47097e14246334e479da214247654e458d8647c415283451c6d22ee218800500f610dc040835f00b23a4c45d81831db2391476b8ecb1d6e38dc7688e110a124cfa722ce471e0239147208e35256a38ea780ce7d0fca101c39788d71dca23849a78f109dcb3afc76192551d713b66289915a9c8f13a48ad85111bcb141c7754aa19c82142471d48bb810a0014040843100f610dc1af808702ce22ec55085110a1a3c1a550c07b00fe020402c8aa11c3e39b47208ebf13ce3792550c059010201fc03d81c70462391c7698aa115a2136c56b8ed91c6a38b47228e05038600c46314ed99cfa15643f2953f1d85071e71f8e6b1c363af473e803101860ce40e34e47803e3a4c37d86ad00421b54344807b00fe020402c8ed91c6a38b470286bd006202443f284070e5e235c8ef86e51c921a3c39e8e469db3020473e87e50e5e496c73a4e7da4c2382a45dc00500f6020403f801f1d263adc71b8ed11c22399476786bd0062143c9a092611dae1f9c3f284070df61b54885872f11ae4a3c8ef8ecb1db622ec9358ed89cb73af419c8e3e9bf7013c6fd4e5380a637aa721c6ab095a1444138861f04661864309861d046a015462e802d253a01f435d8e610416173c458888f2292459c2684e25809a05926ffcdff1dc5385636b8351241938060f2821c9bff157c71c4dfd842e02e26fdc6ad064a0a6a48cc90d1232157c7854df7829e05540024df58e4e0da26f9c5571c5d0f4e3ac83d29be310ac30987170d521eaa6f7c233046a1a04341802c9bdb1b4c3954deb863e52a2129c25324d937a61998de88fe71b3c3f94de98e5e0a926f2c03124c2030c0e3c1c70fc9378e19c820907be0fa48c882a29bc31a9c16986f69bbf05842c14d3d80a246a2645c437085608bc11a80f701f6013c1944c83809a03d263fc15d008a02f262ec233046a09c4040802c98b31a7c021918f22d52ea61aa8128838f09b43fd872f054a0a8c0898669038e1f2a5d0c50f0d7a4dda549c5571d0d2a2619c8ad293e301ec6f649e5802204b24eed54527123ba24e7cecf1e1647c475e49bd9dfe26de73780891d8526b6856849093573b4427e8ecc934b246448649a181024cd24c4c8730919248e287869326dd21de41f887692331564488c5571dfd243630f86190c26187471f915f0aaa38f2426d37f1c860dd22e1c48b1c51150619d923b23e1060e36a920c815f1df42ef40a989f62392044c20b0b9e4f42043c0051cee382c099813d1c5e01bc6f34005811200140438e771c1604cc2e140898112001404383790152150405a80af1cee10dc119842b046a2134016826f064e060c48a484d810e00142a0851b01120de405480b7016a14942748e77086e10ac117890d1222382c7418e911d0e1a444918327109a037c48c4923885610c41638e75093239f40368923081e0a9a426ce731d061f66021869f13124f3a2e1c9bd1c5d150604480050a82021c1bc80a9014e160a2a0c233046a15043398675005915060448005010e0de40548437046610ac11a8541005a1a042e182d51bd5170e11a82330a8200b434080890b861c5a399ceaf0abe38ca2e1ce0b046a08cc2a0802d095e48840448005010e0de40548e77086e10ac21882f5064e0b1c2e187d91dce1ccc1b08eef13ba55022e1c4370862170c2578efb086e10c41b08f1113ba157c72047d9895e10dc21887d906c2277476989e509de3aec71e8eff24b621344e747d9a4421cce21b84310b8726f41af920c8a83022421b842b04de1a0c6f543798d56012c29084cc8153021c0028e77086e10ac054826f064e267c1bc82ff137a09c470784312a16381419c89a286f308bc4b1826f1c1a037c4d640a9800a0de4023802f015239dc2a08e0b1d06392c787937e8a8301247394379846a08cc4db802c81ab441c74140a99d22021c0028e77011210dc21886a10a4a1bdc36586d106c227747698c6c810f001404480d501521b5c2a080871e0e0b3c1bc4087800a035413889a10a823ba411982350dbe1ccc0438049005a12bc77c84ef095e149c4d540878a82386c73b80d501521ccc8c68e3f0266001413889a11dd2022437d8613086e10ac117861d064e27c40438c5b008e269462c84b70e2e317435485c28e67001406a82710a82386c04480a90df639dc21b8233085608d4163832713e21ccc01686730e2d1cce7f28ee1085608bc21a8047014e39641e5908f076a2ea406d8ac08a83001406a8271134239dc21b8233085608bc21a82351c1605042a082cf058e0c9c3ec84af005a011c05380af01560f2c4d787330a0212fc72a8a8b14ee061c56047339dd63aac17f87328fb31f647758eab1df6151401e82ff0d3e45ac2758989a20213023ecc61f0c32184c30e898915124a3c91488890d761f649bf929c95133b9c75386bb145b4bfc9bf498989ea140477345418112035405486d706f30b0436b86fb0c3210c4a8c40a9800a035413889a11cee08cc117837901520b1c51685411c1a387c7118e151c26010c349850124aa) (q (ReplayFast.packedGroup 6 0x3f41928ea71c9a1aac26885b91c863ac44e3918b11c51e8e1178235110e1e8c09780f68f4726f44438e93045e08d469e806101221f9c8ac80fd0f460bd43ea8c068f47018404887e50e5e1f9c8ac910b1d261bec069822f0c26187411a80fd05ea0c943ea87a3138e3a9c13886d7095a1aac2688e431f5616fa69ece93045e08d477c91a902a603f471e82f5064a016c7548091104e1f524dec887028626f43f38dda937b050c0698e930c3e08bc30c86130c3a08d48859159137a3a0c07e82f5064a1f543d1929c937b15a40428e93118b14bc93748879d261bec443804f009a004417a80ef118a45643ea8e72918b231411982310fce22340488093026e080474386bb09ae171c87681f71c56080c71648c5846a08c4030805f00b63aec71e835d0245221e027804d00a2034c11780fb025e221c3f3809100c23b9c72b8ea90d220f9476f48879d2645644438e551d4e1a4c140871707761aa47784887a2161e8c43e8e568f471a44252822500c21aec04887e5080e45c446b84d71c221e843d18dd304d61f322adce93045e08d476680610ab61fec04887e7080e456446b888701fa54748e548879d260bd419287d51d451fee11782350ff5156e030822f046a04bc2ad802f01ed156e097822f046a03dc09786bb1baa034c112822f00a2013ca8e8ecb1d4603ec17a87d5104a20b48b8888709ae1304299856f26c9072608981c9025e23147668ed700c246a401786bb1baa034c112822f00a2013c7658ea30aaa03ec17a87d5104a20b48b8888709ae156c9b248c5825e187c30c86130c3a04dc0a188c5137a457c8d4801121d926f635d822f137a46a407d802f00a2013c17a8ea70d26458a4dec6bb00c2034c1128231006e495446888cf221645c426b855b23524d9400891a51ba123161178eff235234f407d802f009e3b9c17a8ea924aa45743ea41c9822608bc0e48271137a231477f86b71bba495434888d111ae442c20384c3012202542cf805d040239a476f820f23fe395a6eece93046608d477384ad00a200b44d5805926ed2316749822f046a018435d80910fce1f94203910b22b245c446b84d71bd2377446287d51c3f0bd407e4e118d761a449998e0d098137766ee86bb01a60894028804f1dde3abc348934b26663836299935a9bd33a4c2af855524aa4de46038051009e54da603c22f046a22ec07b80fd02a62a861928fe4937b09c47498233045e08d40178037006a23144d5855f117601e401684ad0f9654da4d5c61f045e1864309861d046a1f2c94e48c5845e08d43e58eae917708bc11a87cb1c651fee01787fa897f054c87641c9822610dc218836103923b3476b855f097e38da3fdc0351d461f2e19280fc897f08c47608153025107260e481131d2a017c117823523e2150441b82f5080e024401780fc8393044c749822f046a3aec9bc8ea1064a013c07e41139d2600140438059097e044c03c807703921f2c45d88c51c1e3aec73180310d761fec04848c5800a044c03c81c91d2612fc3e588bb00ee016404386bd118a00c470491931c252316002807700b2021c04887e50e5e4a4c462833b1d9a022473248c5800a01e403b89bc9177001402c80871da2387c75f8f1100623bb20e4c4bf1d2607243e5c9ab09f61f2c77d41c982263a4c37d800500ee01e425f8059010e072445d8e171d7639a401880910fca1cbc94991df066637b478148bb810e001402c84bf022601e403b8e930df607247058e930df600c404887e50e5e45c44628e6325260ccc6f692171ce1072677d8e1f1d7e39b401886c907d6024478a87e51bd237b2089c4bf0226072445d8efa922f186421887c09177385c71e89170f9713a4284915b1dcd072608984bf000a016404381c909fa1aec3e5807d117600c404887e50fd245c44288aa1116238b2550c00500fa3a4c3568011010e157c4628e651cde1bec36b872b06660aac14d89a985ea0dd2462c6bb116122ee35d84fd1c0a382473e87fb8fca45c445847cb8d7613f400280591d2610dc218835f0f9600c47088e051c1e23842af88371c46224437d84d71bda173471347cb886210dc1af800509fa01640438e930c3e1864309861d01221f9439787cb1c6e38d48f8915f0df6485c6f68e488f9713f40028059010e02443f2872f086210dc1af8e930abe1f2c76b86fb1bda485c76d47cb89fa3a4c92d954f0df61cac90b8f1c8baf1a4426041c9800a01640438ed11c3e390401884fb01221f9439781c91cda01f475f82b38d9223120e4ce411c3e001404384bf010a06ec04184fb0abe3c4436b8059003e008474986fb006210ac30980910fca45c42eb81b91e29044e25f800500b2021c7498437086208c48cb9547135602443f387e522b245c445d84a705660ccc1af82b500fa0aac0898ed11d56387c7208e6d04d64f1417f80c30f9e197460381c909ad044e2538087000a0164aa380910fca1fec8b886bb09ae2a847198e0d1cc2030c08981c9039e26a43e54aa1810e4de245dcefb1d9a1b1c3ea8ea88567001445d808505ba0acc0438aa11c8a4de43994e45a41a3a4a550c005010a0b74159807d010e0164aa38e93097e26ac04887e522e21f9c8ac801f1da23aac70f8e411cda4f3c9e2855f0bae3bac34e8f111e2a4b0478949aba32e26ac27d8efb1c2e1424773953b2a8522ee043808502c6) (ReplayFast.packedGroup 6 0x10dc218823106c207d4094812f01221f94397885283eb134c48689a503ea3af245dc14311751ae608986cb1d261bec209806103921a8421b822f086208d435c91a9025e02443f2872f0e560ccc9e388e106be465407e84ad00c23a4c0e48413235204bc17a83251d06316473948e186ba39d2462c02123391ae636586fb0d71104e7498113082622163d180048827018404380910fd644dc3f2872f000a39dc0e48e9302261a8421b8431118a0d9444286d100fa238432e86c11c4639bc9e2873305924e5c15e83ad1dc60f5c104841291c3018404887e522e2135c47085cf1cdd23862af85cf1c592316030808701221f948b8872f000a01e403b88c509ae23848f885cf1cc52386002807900ee26da462c6c10d923b0a442c4d32a9e3b4c9e348539d2a47c473a47a3803e008435086eb8df61b2c34486b98e4e1864218912e87cb1304880916a867f147c94441c98022001402881c91d96141c0088005009a0724728804f1d46014476593171d9107260088005009e0134028802f03920cfc35c86eb07ca01846ff87a30fda1cf439947edaa823bba3d1c011000a013472e855f1c551cf62ad820f23ce20b21f2cee71cae3aa471e8edf0d3e04dc1f246eb802200140e4833f0dd608c48d246eb82a6214a35cc011000a01448b6433f82261ae4368833f1d251ae637581c91d26044c35c80111d763b0c3f6954c8dd70724008800500a2044c74982a100be45b435c87ed1da61bac3f2872f23e20a943648efe8dd700bc04881371c5d1ae6365833f8df6005c00c842b0c261c9c0dc891683eb017c150813701221f9439791f11222273a0e4c113002245540e48011000a013c0268051067e050c0fa433f8022001402781c900a200bc19f8211012a1f9c3f5910b22b244dc35c8edd26c63a9235cc011000a0144026804f03ea187430985bd0d723a9c2d4842b0c3210c4309849b0ca63ad4245864f1b291ae61da855b27263bd230fc69f07c9156e34f9328897f12fc53d8189151d12fe0c6818b14e50cfe0088005009a392a0facee91cb23f9498b8ee0839300449238113839214440e481131d2613a49378de483933a4408980851d2608bc11a81c9095e07d419f802f006e00d462e855b01fa2314550433f83ea07240898e930c3e0cfc35c84bf067e3a4c2578c5d13960144026804f1c763b2c72a8ea700b604dc04882110fce4e748ac86eb1de11ae608981c90c3e12bc39e8c5d00a2013402786b88e7b044c0e481f50c3e0cfc7498233046a1cf48b488c51fca3c2c7678ebd0d26221239eceb90f46017c7658e3b026e1cf404848c58d564d9a39ececb1da6231219fce9301a60894117823500220164040807b01fa46a44708325025e319c75380911bae3ae419f8e3a8c3f07240898e93086e08bc2188235096a1cf430f801100b201ec1af8183235203f409782f5064a024462c8ea312d22312470cecf11c23af230fc73d03ea07240898e930c3e12fe25f8ebd00be238a25fc4370862060c25f835e91c71af447148e19c7e04dca9788e091c73a4c21b8431030654c41af461f8e7a1a4425a81f5039212bc089861f1d6e017c471804d275e3942471c233045e08d48d4802d01fa04bc13782f518b23a8a30fc7a31da6187c02d88c511a704dc04848c58fca101c39788d725263b9230fce350c3e221602f88f08f47021408090ed0c3e04bc0a986b71d7a017c4ee473d83ea0724257811301023174026873d025e39dc09b87a321da38aa3d1c7a3010204dc55b861e8f4712bc62e804f009a02044e588850f4522ee09b8e3e910b04bc11780fb05ea221402d93ae910b4c3471947a39ca204dc715473d822607242578c5d009e013404086911d261cf43d18e4d24aa397437d89cb1c56016c62c82f51be11e8e4e087e7221621f2375c7d50d520bd404b461f8c3e1864309861d22be12fc78541f58392044c37587a300220144026804f117623140fa89cb0d721a44374873d91a2235c8859159080e130c04a888511c625aa35ccea71caa1a4c77786b70dca23448ac910f1db907d60088051118a013c02684af1d2607d47538e551c761a4c02d80910fce101c8ac88d705021b941dd86b90d6e3bc4779873d1ddd07d600888c5009e01342b484af010a3a4c11781f502d203ec17a89ab0fce101c8ac88d70faa49549488e4d0d724ae446949ab8122016c71741f58462222488587ef11a2024404a929100b6017410086b91c5a39241fe81f491c7062c14048d39d5e3acc758873d8df61cf43549194918b08c409781430272469471b48bb8f46004445d812f028604e489448bb82261e8c02686eb1176024404a805f0422393a45dc1130f46013c0268051002e1bac0e4840711ae22ec462805f1741231620388d70fce442c2578e931d723b9472786fb0daa4ae49488ec50d721aa4763873d0d1122ee7538ea1110f1a449d447a3839212bc62e86eb022608bc11a80fd23520bd409787a30faa20b420380910ff7017c73a47a3a35204bc7498235045e03f419284af18ba3a8c750805f01221f9439788e10f464a4a375c1c9095e044c749822f046a00bc01a87fb18ba050c07e82f5064a3a8437588d30f4722ec19989f08ab73a9c1708dfa8393044c0428e930392156c3d1802f006e00d401989ab110e15a4117823501fa0c944628ea6910f3a4c1178235180e))))) (q (q (q (ReplayFast.packedGroup 6 0x1c49e64dd988ae4fc26ebc63928293756319945c9ba711dc91742678462099a35cc44d0495105e35686b887870f0c20b42258d5e089262ec4af18b9374602b93049a7b113ca5d4c6b8c76539a632c2d52795318e29192b2981b02048624c0780ae4722580c471215623e45804ba188ee53ca580ca7904ae1da40dd85e295af120c39282ad21d12ae63179514956f18bc93295149563190432b4aa58c5e124486b95149543456c937832695270934a8480f8951f125c12680c7224d2a260d4824e94f70e848de4a7988e21eda4f8c45513cf06943b283ce93c70aa48e349dd8c7e47524e7c43f06e612324e5c62d20fd271e85588f904ae0f8c3db47cb8c5e1f2a4dec45728b526de07894aa9357070484a49a98efe100a4d2c647090a1f140ee946b0e6525ae12c93d3029525a60e1825692530e2c24f44e789ce1eda48cc47b27cd245e32384850f812446299862b0c15243630686150ebe517a471c1dd08fa0ffa470c7590f5122ee227888588ee1272427c36106ca031ca1b47fb88a250741e647ed8efa1e5a3e5c0db047d1e8e3e087bd08ba1c64a1782588edf1dec90c4733890a4a7a375c45f06da0b9c246842307b20d1a363c04905a237aa35cc04f064a0a7a301c6a92a41170e01b869111ee1aec34891cb006e2344467910b22e2130c2f795268a8300d434988f6886b013412191a10edd105e0ba873e8827017c94943bb8a3631fa153d10b22b2222a112c05525c107d629192448393010c34f84c2822701c40b9821703f5035637d86d50e4d028e1dd8280813b499c152409b87be0a9a043c07702590166348850511e1001602c8de7010e00140378df6800b3a4c043809d000a01cc04d807100ea03541bc80a281ab186430e85e1086210dc1af80d51df2105c73585cf18d5035674984f30a1638f477d87a30ab23bfa002c4e9086a001491081c924de451406a8ef909fe3b9a06ac4ed09e63ba2051ce8309da3a1a04ec087086a08cc11a809d000a07240518e2f1d1a035401684af1525035673b8e2f086209c4a8589e3067239d2051c435046608d405a80a3005a12bc20940a3886209c4a8589a31cea38bc19c8e76813b10dc30c84310c3a08c403a809d00e601c404d809906be17846328c0d01a9021e21a808723520012043c087086a186430e807500e6028c050806f00e217840fa8431086e0d7c1188ab114ea2a7455c81c301ab170c73240879d2610dc30c84310c3a1504002808700ea01cc037807106be178408982250c063b447668e6501aa173c58046038a820014043843100e610dc037835f044a044c03a86190c3a01c42f08e930462279c06a85c3156a027c55245c39cc60ce471640d581aa0de42858416844b01d430c861d00e217845688ab115ae027c2fa8a788227150400280750c32187403885e1086201cc21b806f06be021c74987a302263b4c11282d51561044e03a8112844b001403a806f086201cc21b835f010e3b4c1128ad115ae135436343e58d3e0f922a0d1a9086b0044022800487cb010c1f244179cb63b3a209ce8d1be63a1a112c087086e10ac55f8ab105aa0c9a0e4c15d2351071e021869f22d5044e7668ed700de444202cce93039201640e3811322da0cfc71041f5a352021a0e3ce770392044c0428e93086e10c42578c5d038e0014043807b06be105c0fa81671da62b6a0fac4af03923174749811300b20cfc0fa85071d7107d60898e7700b212bc0e48c5d038e021c002807b1d2610c421b835f082e0cfc11285071dde54ac63141c780b213a4749926f0a0e3a0a02cce7703923a4c0898437086201640e384af18ba146499d835f03063b4c686405980b2071e0fa8e8680b3071c73b81c902263a4c2578c5d243a016420990ed025e1fec7418235045e00dc04887e910a227c419989a901f9104e25781c918ba104c02f805b1c69104e21884af0392317421b835f1cee08d41198059005a09bc6f781c702263a4c90e86cf0e56104a02cc1c702263a4c90e84af0392317473b8437045e10c411a805900f60d7c20b87cb0825105e367920c882722ec209822f046a3abc7778e1f18b1104e11782351c3e15047508c591d71071e20981c91cee07d40028087038e016400f80211d26044c3508e17006202443f2872f082e01e475d91f10dd63bfa20bc8851349104e0e48e7703ea001404381c700b2008474981130d42021421b843118ba01fc03d933706be059c9c180910fce104c7078e091c0a378c7094413886a10c41ff823108263ae47318e35094a15140618929154e4e9457544138b86104c73384171c59170e76e8e39082f15145444413886210d41ef8de307fe38ec2a28aea838f01640108ef918ba01fc03d81c683eb39dc0e48233045e07d401880330826021c7038e13042a02543f591370c0606dc1d685c3082d180e089841303ea00c40438e13042a02543f591491d2607241128e1b0b3e180c3278e28882707d401a8e731d26072411782350f95089601a8037045e08d419f93830f963a9a0fac0610392044c749822f046a104c35c81f5067e46a40a980fd025e0bd4192873318b21fb20fac6b90826134c73b81c9022607d448c8e9310a609c40698233046a08c403c91a5005a04bc256884f00c202443f291710fce442c1128f0b1bb23ba47f286c126961a7c70684d690a70b246fd41f580c2) (q (ReplayFast.packedGroup 6 0x212a72ac3a11ca9396e2b78e5aa67f05fca6141ab835642ba98ac82108453ace1e686ad1d81346648187ba9a23011c0d84ca598060cbc65284550eb243cc3d48707262a339a652c32f194a036422a875921e61ea43d58d190e0e188c4e58eb31a214c5622380d906de0b9c98a8ee99dd20c3a880c1a122014ce61738308a66f191413453358a8637a2999c2df0dea36ba998c64503e209a2994c46d2156096298ac447139636d2988c7df12051f463e88092a61b3ba41845221a442100a628c46d08de3142982c7911f210cbe19792ed8eb231aa950ce0f202d49f62b792ec865f43cc19787130e2a1d649508c97050a38241e88275074a0e8c93e81b10d12011c37782df0db61e52197c7592542325c22887af0c6e0a142288e0907a23b2c1d1832f009a06c2981d0d709214bfe2c4904aa5db041c0a452e385d20dec19452e18e0e153a960c62d25814b1e31684412583062411e52b9a19e184c00287070eb21eba95ac06f00e60d7a959c58520154a8693a918ba316368294fc1e128f94a7648b80ff0c8e1b4c868529982063bd2949c4d126fa0144193529188a20a448ce527f8cf61a04393520188a20a44900527d803200ac0d8476388a21d8c38a87a8a4eb1284228849d085a11443ac88e1063e0f3278dc76903763c6a932c61701d60342761c5990eee1d3c76152618db61e6a7a1c4ef1e8546a623891a8a493099403b90b0a48f11440d380f3048d48ee47c8df29fe73fcc7bf8345202148e619d9058a453011405d52218db601e415f521d9042240c53c4f1988e237cc0e78f1887830f0421c521990b6203290bc3a10efe1002904c6f505bd480e03881faa403011419351e180fa47828d4c2e906be43a40808719235209628ffc2930ff5479e03992e4a3bf0d941af86d723ab01cc16051c9a8ae0fca8dec04707a146a685494ac9d6f120c75b51a18efe245a8cec0f3064d465e3c281f108054656a5c9117057601f42f250c78c8e03fc48b826521621c643b481bb0202431a8c5d4df2315464e22a9412a31f1da453c518b88aa1d6447087ab180636fc383862323131104388c0db1d661f2a387d2650471197e388865f0e1d43be8778c02a2db077c10e51698ebe459e0d283d09d673acc4094eb78e4a1c8c75b515f8efe475c3d5515d8e0e0c3a8a6d2350f3945063ae828d07a144c643b94d6a25f3b7c3e551299a46313c6df8eed2247482c3e550d1a1a206e2888d20b1cc9441e14583caa2030a2c1e850ef888235ec6df845f24ca1f2a876c1051e9d436e22087caa1b31bd43ce50c585de10e272cce591209423e45785e4a01b078c26d85e49f2b21c47bdd0ab1cc93c762318e649e3729e478cd0a904ad3c5653c93e904ad3c4e40783731e1d3c460d283a31df13c3e43984929e1b09d475c4f0ba95a450412c4f0985da10e2783c45105261d741e64f0383b649fa780c06f01793bfe2b98dae9df7436440f4ef983aa514a77ac1291efd3bce2c991d89de308cc1d190cc9d9304847644eef852206841e84eed820611b412c4eeba9ae3ba641f88129dcf04043994ee597821f2c6884ee380fa0afa770c6471ffd065e0cb81a700593b7e86b84929dbb42b412c4edb90463b5e2c689109da7009c0924ed18dea4c6a767d0ab1fed3b361b88d228cdf19b43374b85886610a421b8eae965f2e140e78b2e9d9710cc21483cc9d93047c0164ec7832600b2762c26502f607ea761c3a50e853b061e683cf00a60a6a75fc2a9192d3af65c5840f1af53aee5358a670d11201e1d2874f100d04ae3be812a9d730e8c0164eb788a2433486f83a50d113ad67fb846d292d3ace44c854e9d630aac09083629d5f437c971843892d704144b54c2d820a30b2755c46308be30b2754c04f26353a862308ea09d4f01e41604ea5849a125c02691b89d4704147c34ea188be33e2749c48322453a461d284389d1b040c12c4e87839e096a6dacbf90f9636d2741c1291efe39f60838105183539de4d68ff89ceb09948588077024d39ce856848c9ce301442684e6f804607ea736c13f1e7139ae2c2904a9cd314c493a85269ccf01cc15d4e65820a0962731c37319cd398648b8ded01fd1f1632384850f8939763928688951f18e4547454f8ade153a72dc0dd0291396643d84909caf21ec2494e5588fa10e2728c8231221393e02793029baf114c6eb4e4d839e095a725c1a50b81392614682e29c8f034c1264e458d1238fc15b84009c870e847044e4187820cba71fc7790f061a220e8c06903a138f623494209c7711b48064e39807e4e7271bc6af272917763cf85dc8b8713bc2e14e358a4a4a826f1c05f1bc523b635e88ec9c67111ca884e2f80be4dca716c4fb277120be01d882e9c53010c9884e278d764cca711c2c92671388628092289c3f140494a4a7b8ebe29ea70dc6af099124a623b892881471a740514e1786e2436a709c59329a138462b694fe93d304cc4f44e0f88b2511a706c445283d002601880089c131144a224e078a224bb2702c03f273d37fe35293469bef00ec94c47a180824c5239dc05123e908ae032920282e308ac0b8422d8f421cea062c22d01891f4e11687d295af0dec56b4ab9888e2ae26f9c46b2815238622a88e09be301e49b543bb80ea0eea6f7c159175137a6021934a92570b344954de780da4f1a6f2c5072411377636a93809bb7) (ReplayFast.packedGroup 6 0x46847508ecd19f12f5e2228bd697832f046014bd7994a51125e0c2f31ab22f0422291288247009400f812297830dac9f880d505e634145e68bc117c254ac8d08bd7087a1184246887110b6210424290c69a0b0dac9f882f31a0a33bc69b84412a82351c877c4990f95341606a836b1a0a4684877512f890a08c486f929d0f593636011801d024d34169f88445225e4fc41b58d05102620046c6927d81b649f2aa9c77d23dd55469f88da0a89310341f8529d8e264a729f8c0d52892462a24cc813100249f2157c78d23dd03566e78c97055e462c24c80d527e1553e2388e76a8fb0ea420051a986f60aa423d91a8a7e30dec17482f31ab21164a07947d020224646bd93f1081630e2a3ecc4f180651f46da554786f60aa423d90e89cb3119472c43318f360cc43ce5541979a036c6a3527f8b7a16fc3ad84cc81ab462c22c82af01aa462a888c67d0d061c9a06acc03025e4444240823106f60ba4179940f0872437c93f954121ba0c9c6ac8d7b1b6a203447c80d4aa83503c097911105e635646da88131132550293fc68500560eaa06ac2870e2a1c4c235848106f60ba493f90e906be1c6406a87271d924ddc36981790bca372a93fc2ad05921a243a5927eaa8308c424082e9087204bc06995410e0e551c1d5954d8046005407b55478e961eac311854f1b7d550697187a9050e1cfc01180f6a4ff1d043ca5111890208c41bd82e905522464874811f0872437c1d39111050e49fc7645111864e550416c4c1ba15623e47854499855e12648c547b58e321ed224cc47508960dec24c42af9b9e300c5f8918b055e551c60d847122221114772554788b231446278e8d1036203ca078db4a25f1f2c6c64db5888a51146da42af855e325a871c441225d0abe69190e3055e0bcc6ac837121df35ec20590ee97f3062c5fc50e3a1c63682157c2af1b9d545686b9444855f462c22c940f21c63684a8a81dd2a9a1e1445595470bca0abc37a9152aa9b0bcc6ac843d180636fc6e38dcb044e1f2c40b879f1dad545687182f30366356460195151b8e06347d6554b88224c0c706554984de09c416d55478f0a1e6aaa2cecd1b41503e31b940ea1c7438c64b55438a6615bc2b24ca5831a3292aa0c04501ed438e8c5838708ee438a8c5d18b19cd54fe3b588b2a537129c94d518b980604bc07d80d9025e462aa9cc5851eb9539e16d94e705c130e60828c38aa6f1d5c3cb5515aa2a3682a9ac0ff06aa4b12a99c62f0a9d440e23a9102aa631d5c3ce552f8eae1e9aa95c40b23422f5a67cc48d0816468467c533188fa4cc2973c3b507624b9c18454ff888653fa94dc06d2536379aa94c6f505c15476a8e8918aa47313c8838d7aaa3b10cc4f15519874e278a1acc40b1af503361ac80ccaa2b10445c55511901a20444328857294553fe406881310ca20fca6854e780925382a68c421075e0c228d9c46b0ed646cc6f9522185ee108a4d2c77f1349238ea7b81dd2442238aa5dc4711cc9525e19386ad292d52e61fa835ea9530e9c21c51a78d4e0a723a6c74d234d0d2e1a59282a9331dfc8bc835d0801525e024829ca8fb482c9d6546ba15623e478a84331e15517e3c281e5115626842f2545b8d4e0caa43ac8751165515e3ad874d1cb9511e024821e90eb21d42465445888a18b40c6823ca86f117c2484f0b88e23c2aa10c047035d39362348e4ca83f164c8ed4b0196022032a0ec6cd0f1d4e7e4088857077943e60e783f128ae095a75ec8571039329687c83be9907005400e80b897e30bcc6ac432f804a005c07b42f388aa0bcc6528ebd08f60e8411788eb065e0aa42008759079a0a343bc939e865f0cbc179863b1d7a0e843ac93d285e711546528ebd08f604bc19783a105e6507407a8bf1046a320aa0ec04f009a0f2a9f8c12f27e10bce197812f05e55056240949ea7d31da41f853e3a4162ae2179c2f3231716148e08f5c9d7b0cbc9f490eb23160bcc7ac8ebd27c53ca609c8f28a7d34bb49f4540b9ff22e2a9f1d3e31b414fc62c291c120394fa6097832f01f54f9e23a949ea317462c9f1cca5218b11d49ee4c83a18a320a185c43f061539763918e5ca7a7115475987aea70343049c05043879e014c1e64c839906410a9e6c04705b14f2e00d801101f12fc65f880f5046a10e21f3c3e71019271e23589c710194f1e2388256a77311543b286370f5d4ebe23889c6a75b11c412c53a5833a432ca55860d21624794111539f88f629ac5338e44a73b117c246424f81f2093a731ce631b4131260e281c118914e5e38c810106c50a5e0d3829707a14e5603e83629cb339643dc539384e609c41b05389a8ae0fb29c1c1252a154e061e5934b05354de603791a4a6ef1dac3dd537387421d743a78e4487cf23e41f3871929590f9e3cf8469045242ac47c825907ce040443282e506c94dbe0f681e700594dae5d9807d06bd441e2348e6487cf11ac53c83e704ad335e026804f07a12fc621982ef01ea01348834bb386ca0d7c36b82c085e72fc45d980db19ad033606682f2a6cf44c49ad53658c7608bca42929d0df603fa5f8c0d917e13b9e0dd8ee6a6c7114c0d39106a6b710fc249519788fa465a9aad09f1be506ae3af86390355410e9a5904307953c5623890ab11f23c52652d2ed19493a0e0978e82a69f11fca4c534b87961ac41e7534788de041c390856f0a66))) (q (ReplayFast.packedGroup 6 0x3776328881904b1351e063804501f133e6307817c95ff17e457f4cef803639ba624c8f921560ba41bf847b1e1530e631c8dd8985b51145f8d20b1c992ea600e8011036d2cbe55c90d726b5296e05894e8947318dca974a1f844e0634a889444940308c46ee826893af31aca3f9484932b1aa438b48c5a24a088a422c18d273e51121f7c85d07dd1d061cd8d6a81ab035464b424f83c20ad420241458d421aa43ca40d585e6051412788452a8a120c06a9347189e23143a087bf0e32548c40f81050fba550c6df4741aa8a120c1178e6308ae0ba421c812f189e1d048c2810518912316127836b268e03540a2812f08fe4454aa28cef1cc521d631c8e128e7b00dc39e48278126209c8b543e18c720932127c9d7028a280406a824f10ea0f8442390f5268e04bc4ca85871dfe30b461c906b08162fc2423c2a9250624621f0c2f3028a275c2418a010f7e093c9a3812f06ba2314423879b0dea161c77f907320d6419c1f08d7a908f120c3df835d1a8e33bca4c84050752078442381250de6009c72e48c593ae05142418a010f7e0d741b3824f268e2314a4c8405074e283603b81f6940305143bf876913ae120c1b380d5049e21d49a38cf8918b4d1c4628d7a93af093c9a38e82932b04bc2c38eff1f3123160fc8b2f1f9521d62269430849f28e40a28483049e1efc1aa8351118a4d1c6bd929321ea04bc2c38eff1751093e17981451472120c1b3837b118a21149a380d5025e1da43ba877b10ea08bc22d863b18d61d5475787410786008c00a824e90eb26544eb8a1f141a296c5008463039e110c43a4ba99f462ea47ce4ddd908610e25d4c3e11f2d28e69a3812f025239f462448c5828a1dfc5d494d322f24d3c09780d5268e3ff48eb847f06a2485c200817904ea109c1d488c503c2377424b824b1bb61e6c3cb86f50de6386c2c38eff1cba40ac81b8f3109e228e2462c7250e4607dc24b8021002223140da86f328ae1e525d4c12f268e051473e91791752312609791c0965f31245975347828a4ccc06a519d850e467299fc6390b794cce242822f08b6437c9b252e781e6066c1234d8d9b1a1d02421c3f710854b8e22f8874a53b3c246f651c18b0a47047c34d4f8312353a949c105189d33e667c8da0a4fb1c543aa87a8a3df0a7c0298222908f539c3ce4845a8960512421c1790e831d041d54607aa6a1282184c39b088a089c17384670692211c42188450c0e203c41e885d04820c241da83f0a3170e6c87cc46921f131460838c50857307845cd8e3f0d120ae42025129888a44a2766d4c303223b34a7b51298c5a5002733c2bb1cce01f410c50ef8c6e16ea863c1d72a3123264648df29e37078c03782209da7089ca7f92e704812a2631c845701e62a22746c46b26ed34162378e8c97f3061c5fc4bd78c8a47ba533c47b28d505160a28c968cb752d424e457981a643aa1dfc39b17ad0d66227940e861b10f41df41459b9e196c0a2830d05e60d62186c0d5028a299c32d830d18d61d2c3aa874508b6503ca42848905e604bc6ac8d7b1b8e10f42bc8e6305d21c4c9498dbf1d761bbc1568d05189e3b4c17080b71b5e162478d4ed387362e2ca05818b1da53416174845b045e120421c83c3298515e61798d59073610f4635874508ca43ba186cc6b0e8a0dec23282f31ab235ec673843d0736431c4e742b180a60c9a0a2ca6701aa31ac3a5875508f608bc22d90df290a0bcc53581451a0a11ec15482b129ce2e1491a8360828b36fc535870708f608bc22d90df05520dac1bd8ce70e2e037437d82f111d60da41d381011d9a313c9d6881b103e20f4400830d0292051413b8579010a4cca766d5091d91299e32d82f314ce0d6406a8c6b0e8a299c766865aa2470c841c94ecd9d9a11941798d591af610f41cd90ef891a431e4398855267e0efa1acc3591ab1299e32d80d518d61d2c3aa94851d9a29ac5338d23218e34163898ebb1c7e3412863cce705ce4d1c6df5075a1d6542454991b92a010fb619a83ec9e3715e425b90749dcb0b9c1b793469ad70b9c22187f098a31c84aa1465b9ad6368406a865b08b6440ca4a8c511b9d3b4e40d8855077d3aae0098023036931461798d591af60e6c6284ea18c921882628c79f05e6339c6918e7d1ab2313c22182e718a24eb411493149d27530ca8481b49ad703545e08da09a0b1bbc3cd42b18dde0ac417082db00920a7a5f0c47b055211c44f18f1b08012f06226888481ab325c5e0918b01aa2f846824d37a2463992682c483025e0dec6a38d051ad61f043068a6b1a6e2e6e22c8b9a9b6b102c7394d6b94d61dd469b4d0589061efc3ba8d049a8f009400f93829a6f397414484590e2a4b8a682c12f19de120c1bd82e905e63a4ca6390e90c320aac092802307563292677c37b09060ba415489192a8e1dfc200840504ea01dc7698cee99f33aac1798d59189e372c6bd8e650736102c0e7945899df0dec24182e9055224642008405084e0ea403b8e5d234a0a241934ca588b210e25f0d18b01aa2f0407f891714ce29ac391837b0ede0a2437992c506ba0b6a5e0d18b08b22f0243ac40b10e92f06601955117c22f047668e8297c3554422080d523160bcc5f08cef2a82351c1b890ee97c311046528ee5101e21cc2208be0994b0dc42308441225e18dc6da8813101e2004439848d0816468493e8d6a97c3) (q (ReplayFast.packedGroup 6 0xc1c7b755e185aa1bda803d007144d577e87781b6abbb122c8045007a00e12bc82084ad09da40d2aedc6412bb318d432b5007abae57242579007203612b42769018a00f122c80395cdabb212bcae685052071576625684ed09f240b2803c67b0ce612b491f95d909da401aaecc4af2011575eaeb84af09da13fc81b55d7895e12b481584f32051575618081c6aba7190431055d1890253caae7c60d092d573625784ad205143be3ab90ee898b010c26250ef895a12cc87740af8c8602baae4c4ad2b9213ecae5c4ed1e5957262578f2f095a12bc28390289e3f11a478f55c7890242c2ae2c55520b13d0e2848f42a8d30e8422894689f673ecc109901cab87120413240af895e12cc05755c1816614a2a02c0db280956fe25784ad0dea02dc29655bd88ca1242addc5eb14ad56e640b8910904f1a6441350f1a51e140487855b78df61bfc1b2551f8cda547aadac131011956ce02d81390a1e0242ad8c05d2b614ade3979171256e498aad8c0350412024aad7c76528711f662a287d8ab1f1a5cac750319f0e3f463278f929f5f3ebc7e885d1207d3ebe2e785cd1fb116ae2d58faf0b4e3ed22d5c5ab0b5240c2ad6c5571f21562634c9588ab1718ccac555ab80ae3174a8b55a98a2e4a92ab9c6bd028655ca6fec0711bf9569e02f809cab4b0ccc209533d827a017c99e52bda57a460aad1c51b02c23dfaac7c03d2b1d56863908c98915b0834456559f87ae171c089559d80c200cc1078092ab37320c0da55998e4236c294dc0c304da0ce494d559780ba08249ba524d8dd249349ba4d9f9b3e1c8468155958792105aab9c6e5249a55ca8fbd1f72335564e0a891b8a4d349a41c948f78d1a23daac8c031027e0242ac7c54909814dd62849374ab1b1e042ef45ff842617fa34ac6950b4e150c25e50bd8d9208ac85e81c6ab17113c3d55589860245aa41cc83924b5561e0328339013939d66778e74ab0b1f1ca3d4efd8d223bf2386c2d31bd50a6635382d3063e0a6237cc6f9060e1c3204ec6bd013938960238e24ab0711bc7fb87211a33208468c54b9886652e2ac0c4631f1555fe08285751c25504e22a8633282555f6320847704c941f601b86970985131634f84c4904f0c044134f478b82164c44085bb0c1a510a440c071008e22027a0cf4120fa3d1aabdc1570b05217e42f9206aaf355b436686f6a0fb141c83e4f4189da13ec7a0525180624942754c2d31d5155de01a8090aaeb082c2e785feaae7017c0484ea9863a3aa291fc525247d466e364919a91bb152401e88dd244555c6899835e9dbf3b7c84b556d8de61a8437887912ad9386e70d947aaadf421484b556d94721e9c3198c89192217dc64b556b8f8e356aa8ad515091955a631e9442aacf18c42dd95658c2a194a2bbd565160615dc58355658afa15ec6d3449b889251ac24d556396fa2d2c06f8b1ea3032e045c585f716f513168c084c4aac301cc15f555f82c21282aaec44f0f51556e31890aeaab3482c12b55579c1a482c4b45439874250e2aaac4810c8e4b1413281d51d9151fe3ac947eaaa3120c3df55458c522a62a11c44504794e4e03c897884b711c412d536588b64d92716c0351c5949f622c927c9d0f11a47434ef9832a3be2989c46f284529ee2298a7a814700fc0514929889624a2424c445262510de21b80050e0e10ac19641cb80da072a375c8490dd520c6036883084a708a41294185894a061295dc07725754d860219360909f4e4c4275481888652028dac46b2369175623885d4a89f115ca274c77837631da92ec07724b921fe252887e956f111c55b554188d633caa88c4412a2147fe35191feaa5f1194230845f19f954ae223823eaa470794918551988ba10e2988c80f273d29469889096946f294451b85eb146529462f885f714a15446981823ea0cf064c83354ff8d5e1342a74c46312d145f6231917ca68f121c21c4f9d917e1942794c07f09c93c7e79486509e17203440790ab117e096409d865095ff4d1c57f4c8f9e163e7478f81431f0d32166478c850bd6321a647c5f70be2323aa71c4411f1552d633684e4a933111c11e547f88aa1eba70dce1b1205139e2738650a8d710b421283cca8b311947c554318046005407c538384de4e0aa05c63b0f5d46ae23285dc99af335c8d5519f8892467a72ac2311ca92a962238aa495ff2bfc53e5401864a538a9f8c197092d4e7e220823ea70709cc19453778c4e18946c453478bfa17dc540531f99ae46e2969c7070009419e2cd9066a5274a4c5d58371174d4a4e1b9836f1775485e3138625160923568ad84c911aa1abc1e851b18c763a92267c6a5099d0fce23591b107e5475e856935a96df475c5b785f31b25475e2fc85eb16e12bee5678add06da2bea5f6c6290c4e18945f64a438c4e189452151c188aa1d4c3d74f0d88a63c341e783cd04de065a839c26f04e20b7a54fc1a521252a1e5438a9e9f3309bc7cc4a87950e2ae45534b8f81b62e3a48dc7e104a92456839891b06da2452839c37306e226ea833c3a3263d3e8e23184929f3b3c2c09b813b1e613b1e0268ec69f3309c416c4f978d561322738c6ab1ce13dfe03a804901793ca640c82569e173dfc794900a9dff037406c8b929d730e84969409b80d2026a741c1df0bc139f6229822f1cdf437c75c84389cc70cf419c90009c3721bc3284e1388c6) (ReplayFast.packedGroup 6 0x35ec6b296158afe1962b09c5030ee50c8e18b83230871559e31895670ca61854a9685beaa7b00d40a184f72a79584631f872c926b035449a40ad815a0284016560f8f56183430987c121be1dbab06c03d09854eae348805f27564dd2756c0370a06017c756560b818e013400c55cb8a0e4da2722d0b1084a093233cc677074219e43368e44ab8311645cd927d0f5a1c4c34441b98da61eb437d81b893bb1dfc4ee55bf80ca47c2ad1c7510c05234e02d88d2ab3301ec8a35593a4b646441f455918df61b54344557780b600c4ada4139a0923e4409c8f36aaab1dfc3cd52818c7a4a028f4d1e927f91d1e34d84a5038e0a043a390a2a167054c8dc453d80a239c426886af0f5d032e37e80cb0a79006600c90b2aa9f0064aaa53f180324fc2786c0191e19470600c91c0918b00644624e6f803239ba73ec0191cf93b1e00c8ec6832f00640cb42b980320ae29b7c01926dd3c0e00c8f029d9b0064766537380324dca72ec0191cb9515e00c94569d9300647644eb780323ada757c0191d5d2e1600c8b84951f0064547484f8032213a3b7c0190edd548600c95208c07006430149bd803226f2722c0191c8938fe00c8e3eaa0f0064a835125803244923a9c0190ea5449e00c9126a74f00649d354678032519a88fc019223d497600c925ca34700648d14fab80323eaa45bc019116d06e600c81b88d130064344402d803200b299ac50326694bee35e805f0d2600d4aa792632aee024c20692fb275155de34991c2aa9f1af4a8bc69324cd176e19095928b6b45148a386770bb613347cb80130a7a16d29dfc05f277e2dcaa67c6430efa1ef29bdc1571e0149de03a9276a67f014c98552e5858a545a927c14326f5478e16895a28d0b012434251358d9244d49775163a2c6572c79751638a0e13ec81450ef8982533c26150a98096132a15dd2e508060aea803c173042e011c1534d9b8d6e366a785c04d26c13a0e43d8e25881650da6cdd15911a243226cac40f2a9d1dce6fb87732b212dce02f957696df35ac4394a718d2e010c180916294d7347c3908dcc94c356646864a3382ba48a20bdc133109905de0bb817b084a125a518c5750ca126c623184410c5208fc4078f0b1e1d266e21984290795213617f884c92eb0064076924e92bb0064712802d01ce06ba057cb6f015d19ee00c86ad2a4112c600a91e2895f15c46d340af9b2a366c2f78b72803312c453580af003112b698990a91fed00662588a6b0cf625744ba899b117a12c4535801914e21f1c25784ad2b8219424bac99b117a401c2588a6b003229c43e3895d146225d499f8a330c4a26c2518c99b117a006453884b114d61f1c31489b1946219424cdc4b114d600642578a7111f256143b490ab133642540dd85e514c1266e4d8899a946f0dcc9ad49b1a1de26c24d9c5751f1526c64ae84b114d63a0c51b89b12b7e26ca4d8c95d096229ac7418a370bd656fc4d8560985d2295ab03c11d29ed56f606d953892bb2574b03555d91f24c4a4aed0ef12b94fe608e848127330ba41bf83649d8310f4760513ba15623e484a93992b093b06208849094af12049fc4a438f0a534a513c6452b8d24f631f87bc8cf743bc5214027888256f200cc019144d00860808a5680330064a0c88bb0cf6009c0108125096229ac49e84af0b0a3e1c822855f206d398e3838e10868b401482c83451f21295e7318ff2947b03c41934019896229ac00c835912b912ce2388968803312cc00c844f0cb7196c250449f889e127a259d5bf003212cc25885868ce7306c89d4019803256fc51e4019896612840af81610ce6113c87593dd085a088c00c87591d811a0623c87be896728f425684af0a4e12c453586f5095e1a04339871709660d64a58955d0c1a1e4452b85df0bd626ca46ec69711b9227e2378721020e227ab03c4b114d55816299942ea3571f1c8d54a318ada15c45184e739ce653a21f2c30107c9571e08e95c6ac0715142a18f60ac031184249423b82fe034c11d55ff9df6096233dc6810cf61c9c25880af14d557f608e92c492bb25742fc8a56ab7718a42209580815f02bc530ca6121de56eaae0c5692b8224f2afdc479291d3cf627e8f3cabf311643d655f78ada1942afac48506cd57ce31488f2abe33fdc29981110ada50ba725c75f1c954cfe0cf933e9d0712bc2598e8294974b1452580feabdf0db4aefc2e71d6b044475a402ba8821c5a00cc02b0032577aaf6c3a12bd13946114858d1ca253a299fc4ad09664cfaaf5c48529e557a63ac8455079d26a61d0847f1351579e2788f329d07191474155e58166088aaf1c6370b79435e86b823cabaf22fc44b8e10aba70a141e855cd82020952a53d543221a20329ccc1bb0ed2179249ec57512794c162bd86509f2706ec84a4edb8ed25612525c11d0e551a1616a829c896319649cc893d0d0a18cc25884b3294d1a165258021004e04944cd81050d0a1a0433d8dd51f261c9c5388edb1f1a289c3d993052b155726299856f0ba94e662bf8a3c8d0b4e643428a27127a3b6c52554a78462574a76dcdd514e21e7c23286330cae18f432090ef14c2266c52b82291db639929ccc4af095a28f42bf8526a0c318cc32b46858c66195c31f863d0cf61a14227849d08e6529a51eca3d200f401caeb95c90cf619cc83095cca0df11dc9cc5061a47e12827b7d06f20c2)))) (q (q (ReplayFast.packedGroup 6 0x217c206840b1299217e4a4840f13ed0f2e00b802904ea09bc1e683cb0ebe06c2272d0270c9e40721e3c27504de0f1c3a284e508aa0f32272ca03078e403c097801704de009407c8f55076e3d621e3c9b5025e09c413783c708e611ec74b89b5137e0f1c239847b025e09c427284050f223d92272cf8f025e005c00f80bb04020f5c80783c708fa11ec212867d04ea09bc10b81e5079613944c5938d1eb23d447ad8f55076a217a4c5c12f024609c41378ff51fbe3df44c58fa89f1f04bc1e3847308f626d437a8f658726552274bc39305b1262e1da898a878f26fc4da900f025e09c400b827304ea00941eb840107fe277c07a8e0b08723d641378f55002e1e448398f5f10c23d441e3821723a121861da910f042621824efc27504e608bc22d8438937f403c097801704e6007c13a826f004a3d9474b90231fda03d49908f0d13be404c7c7843904863ed41da89bf06e627da7c7c271200611f423d81232c3a3e3a4efc025002e007c097900f1eca03d4786932120460e4c1378fed1d2e09cc13a847b0872090c7da83b51405262e4c5810313bd587648a833913c125164df8945030e25929c6c017004a03e24d3c26f1eaa005c01489a7076e0ed47b2938d1ea14c861179320a41302dc904561b841a3c92807d61713b13fa67f08fe905fe403a7f0c30706063f82b0bc0d90af2260aa24c79108014e363ab81b6a64311cc22690de92c7267c06c8962a317250406c8944a2df0e6ca244fdd8816462a3c5c78b2c450efe20583be815702ac14382d89f771d949904fa7855245ba79dc0dd01b62eda793c57515053c8e325938d16f9080e1018f271fba083c7d3420384063c8c1048fba840708141018f3aaa430d94a90835eaab715b455354a78ada2c42a3ac01b002203daa2cc785108d26b64d68256a813392c8ad9168a7d718c43ab87a723d24faca04541b88c20db459753a3890248ba9b2d4a70f954ca62b984d50acd45fe767880c9ca311942308d7d2bfa33ea0e6c1cd21d5241e313857b2b011f26240811d04c107364838c2f26ca1f246bd81cd1ac2394467d917f2652330421f93a32bfa35b46be86270ada51629d1d32922fe241c6178e5119f64e8c6b653658f9235ec0e68d61141e1f1c9b28d7ca7471f246bd8af10aea07346b0858520164e8c3e395351af94e8e3e48d7b0c4e07346b08cc1087e3e2c232863b08b635f475292c4a65345fc7288cfb0f9235ec0788af10b0a15d4805837b18f145fe4838c2f1ca233ec24080d30f9235ec0e68d61045e45fc57883731982115c174961d1ada189c5188439117e225c70887070c76530c1e187aea2ff0dac4838c2f1ca233ec24087c91af607346b08a0f2bfa0474ae38d6d1afa098430686270ada31e48d5871906ca3ac4214897502e6125a728c1cd1ac239441b8836d15e203c46604e518f9235ec6b68627039a35842308e5115e203c4660843f22fe35f43e3856d1f1545fe4838c2f0f9235ec962815302a215b48054e519ada241c6178a0f1ca2191c24292c504ca582ca614e518f920734b148d60920f034c3e48d7b039a35844838e5115e20dc40818eed103e20040a4857b1ad9394648381cd1ac2034c0788cc1290a1c1ca6b8ecf1075241e22d8cfb0f9235ec0e68d61120e1f1c6be84832c35241e6b687c92c5e521245bc77b0e4a5542420c4812ab51f260e68d610f922da4a578d7d0f3e39423e4c45b0f92092c6b98659290a506c2c1481986da45fa3e4c6350f9251746be47c98c6a1f240e68d610cae190431e961e8f931f24a418d728f9318d4b0b94071aed0d262c69474868f189412dd4bb103228c20e6cc79089a127423c8d7d08ea33ec25081cd071a0e1c57890b5198107369948d7b2826113424e84a108ea33eca4293291af64f8469680d30e0e0dac7078cc108860b9c187883b2156210467d93291af6383c66082e706d62f046178a0f116e35f4238863b0912501c3e48d77120e1cbc9d18af10206096c1a48347039a1c7c93153a3ac764ca69948af127f631e2994d0eb01a65214383863b178230bcb1e8b69219634b49ee84a108ea0dac7078cfb19820b9c9948443274558f6226940f0bf235caae4c2292b9158eea1f8d7a9cc7398ca425635889a18d49ed9635092d58e62cd81e90bc558de011801d1e191e1e3c587870d1158d6abe960b1ba54ca60819328ac67036477494f89e27110406c8f132a5558c63e38ec0ac5b044467d561d8f8e35f45079365185e5214383961d090635b467d8ff72c5a206ab17c7071af6189c2b68651117e58b644b85791c2119ee174867aac570ba49cc837f0cf70d7c86e867b064d435e22090d7004d54b62df952d0b7558a66be84651af61f1c313857b2c4f1c842ee555daaba21c2b12d0ab2129588e32187bcac3f30bc5b48d770386587a728d4eb1ae618ec32b94070c8235dc6b68e51185d556e320922f003209924cac63b290a31acae08994a83719646b6862b0e0e15a42bf8af10a66418431f86410c7a35f46178d770f3e08a42c6935901a6036c8758bd898cf18cc31e865314721d5caad941b28860154633561f88e2095c40d880f2c3e35cc2f792c71aee2f64b10c63d2bb1587e23882571036203ca0994eb1a5a2f64706862f1ad9587622c8a0f2c3235ecb0dd40f06ce35cc2f58d76ac3318fc31987c103721f0ab0bc5eb0bda) (q (ReplayFast.packedGroup 6 0x27b40968ff7022242ac4108e311efa3e34438833b136a3fcc1c489d9087e1baa197c4830256277c52e89830c520cba1e3c0f5061a1a0c33e872b0906277c1b3898314ba18a4197877f12d90cbe4ef89830882265c139801f005209d413781ff141e39340e7881b1cbe3f1c4078439047e116422a89d914060bfc07b430d8d0619f452540f788c636d4726402b805603d649c87310e5203d44ef80f7061a1214714430d825e1cc407a90eb126a034c4ef8729061a120c5318e2a861b03dc39487311c5103de07b832e8247102c1cd830c81ef252407a89df08ba09c407b836b06e227b4241848114c6291c53689970c4e384c9cb85dc81ef25fc07ac9830e5209cc091892d090209d4118843908b20f1c097843b129203dc31480f512e225bc11f899f901e22fc518496f8c5225bc2ba898788be3e2a07ac12f002e00941398123125a120413a82310872116407a87290e6203dc71495351dbe3d5a496c32f132e260c23184411a6e291a48ac44108c656ec24981351db90cbe3948a22824704bc48a8123065e24b477d898292cb18a4220894e922b260c4a4812f0e521cc407b8a6312ca254c9628459020257cc48a496593062524097872901ee25944f98a2292cb25ec5318a230c5211044a7898692931cc44a4496388162ada48ac91513aa26ec4b289cd138a15ec1b8909921b51ca64b189df08ea1ca44f6497fa1d604bc34186751d2e4a8438b47298e6225fc4b189df129204bc23a81230d0619f423c872921d6034c13889971dda040c40f8f7d1f1a200419d8fd10291258e7a6899f09420e040978017004a03d4227847521be258c705499f88ea0df44cf4f4d92fe265c4bf89ed025e048c0818983065e3bee7a78edf81b6291a526c0db14a5261e52690e3130d3ad62208ede9d2f52141974e2b9446265c4f6837114a538a64bd80d493870dbc08395f292e325c4a7789c492f725ec511496f92de03644e1492d925a265a4a7c465129d37d622287ca929f1f1c7c54915929e24524f9c46508c227ca4a5c1871ea503de00b802501ee252a398d4130e61252e139826f06d612844a58459064d25fe118897e94c715ec5234a539dda040c77d4a35888218bc11e4a1b8c6646b24a7c0d901b627324a2d2d32705217e38c8eb4879712841e5894f1296405a1e5c85f002e00a41378025079606bc7f890171f72251417f80fd1ed10f2e42f8455079527867f48a291ec1217e00b801f004a217c3ac8f0c90bf217c4f08639143528a67f08f5506023d5a50dc6830cea116c38b87ae93c300a4749485f894255243c89017204e27844b6885e942f0bfc7144a1386da12324a9c23112a5281e2209303258d27f69d69397295927d612c810102cd25ee3e38a6c92a7121486f494190f221bc518490f921e25044a9490f921e25ec4fe49778c7609224a5ca2312ee24e242fc85f13ea281c208894a93c327b44ec836d14450cde47c8865066e1ee24dfc721022252724dcc8fd2625269e40a940293471404997499f84e609d4225938325a610e24bfc477089e437a4a4c6830cfa19d43438eba928325240c6894092f7061c4bd497786e627624b6c27104ea49ca4abc9b5129f02c47cc49318c625172496c939020627b2492c76b21f1247e37a8798921f06240c5896c8e6318cc00f80250e62116ca758ab128ba00ac0928a931c1e12844cb890f125a247c50b402ba90a1a0c33a802a921f116c319940704e2007c01281251526444470783630942243c49c891f84e244441b189ed06e23fca487c91f143628a45098fa913c124261148f588e63280c00b80290e6206bc49289771212243c5294909888a253c498832f031a094400f80251212511440690ab024a255c082845923163d32498d2c10bde2034855893092af09cc13a81051cca38aca8c49318c66501ca2e89312976298a4a7c633129e17ec2f794070cb215fc51a494f8c66501c32c89570afe17b44a749778e6225043198e9712f617bca03897e922b259406e8976921f1a0c33a940f1472116438b47318c662ac4487827304ea517432b8619124a267c9ef89150e6211ec4d18439123e11641e3473194521a0c33e801f004a2784398812d0e4204447cf4915924a118c501843d0c662ac4487899f134e007ca03867d0cae446c30c827304ea009480d85cf0b9a3f3412b902521560fec43889a308721234092845906d6542c48a499f933e269e319940714b9267e31994071562517433e86870f1e00a400f81ff22363eba492c6331562265a487c90f132d244e0dd93c6921f3ed44d18a030c6619f4138801704e6007c13a8025280e517432b93dd0c3210e4092911b08b2244c4cf80b7134e0ffc1e38217121e24c449289bf09aa24b40c68fb0934f19f400b801f00521a1c0ff878f043a54dc0db499f8d0619f413882731f3237d41c94913802e009407a89a71226585c4cf49a38c661a0c33e8271002e09cc00f802904ea501ca2e86590e4e15fc9f581b7043a088c0ff80b102ae10041b487691346560c4dc4fb58c6619f400b801f00521094a0787ad036e50f432c821d044607fc1fd879b0a4a4a5c05894349f5318acae44f8f83ca22aa7b2c62b1eb314cc9ac4e978c66005c014875729d606bc8f449f78eae42ba4dfc63314721d5c2e0879d0b7e0cfcab249898fe226224c5c4452a952536321955290bf) (ReplayFast.packedGroup 6 0xdac13b82a105b64dea015c1831e6e00ac7c8822b2092055c02c422b80563e440c18f3700da40fc1159059276a13a428e87d920a64c3c7b3422b80563e440c18f3700da40fc361822b0fb23d9c022814f25e6414c28e8f98845701b481f81831e6e01d4274850122a6414a02cc02b1f22010c0c18f3700da40fc99d897f20a6416402c89670fa9016617a82ff1a8e3d9a015c06d207e060c79b807500ca00ac09d904912fe41648aa805920a500ae0c18f3700da40fc03a802b2092387c47790528057060c79b802b1ece019419c8101096a01b481f807506d60a8428d897f1466057482c836323e22b444199159038e0bd456980fb096e2b5443a92a48057019434f81831e6e01b481f82ff279e04cc061882500561cbc2a291f12092072e4bf9058830708ac81985070306414c11590330d3e00d402f806d207e072c7c8933b2092050c1358ead18b241642a182f5246a415a0e5c1370395060e11590330d3e017c036903f0d7a1424538827d11e2415c199818320b108ae01a805f00da40fc11590530d261af457491f124b641647c893b509d2144cab9904895d300d4419872f22b23f449bf958909d23d9c514d26f20ad08ae01a805f00da40fc28a822b14523e4419c88d30fce1f948ac872f2b120a9482b865d24de4cac7b34a2980da40fc99d93b5209209ac82c422b80da40fc1158f912676104e2869048845701b481f85150d9e02141b582770542040409b850d20924d7c7b3816305b20bfc94b832b155d072e19c81cb2b12071c82b82f504fa08ac829427d8d7a1424a8b8412845748d482c85071eb1072e41684070a0e234a036c06d039613ec79b41cb80da072c27690328397318c0e5406d83960dac13b806d1e6e09f48248525045640cc1bc935f20ae0cac5148cd08457072c0368f3704fa41242928fb509a62ba47b0902480db072c364806d006a3f1c824822b1ece24d409e933d0d323d64199905725b241627e3c03503961b240368555028641645b986cb0fce1f948ac872f2b120a9482b8333241908ae01a81cb26be40cc34f822b0fca2094469916b1f220bd47aa422b8d9201b439791f1054a08ac82c83331f221cb40a980c702524bac03b88d8839701b482986931fbe3f1c79b80352ae624d40e590489f8f414c7ef86c904fa41245168fc69fbf13e48294fc7a0a613e40e5cf670d261b240368e991d3a3f1c79b80351fa21cbc15984131f220ccc0a980c7024e01dc7ec92b70396024a7e8c69323f13f1e34992c31f731cbc996925b1f2109f636485571f2209f482986931c4e28b4467932d1ecd09f62ab8f911f723d9c022932d029e20949b090330a4649bc82b86992b120c04812803f04fa3edc1db92a720b93ee63ec90330a460dac72f4fb58d9205740ab8f671f220bfc01d822b217a20cc819915918c61f548294fa98aaa157c82481571f213d867b08f9f8d9201b48038833111a498cacf919a9f33491457480710176085c7b0902495d32ba481f4f7d8bca3ebc6434ae99fb21a7c1508e991d3a409420288b907be20cc8fb8ae9221645642e981c91bd25754995856f1ec93d8698b8fb68a6b01d41b58277054207d428b82db017909ae0a18f58818b00d41358f91018e034c74c8e9d04e201e401691272c1605b47388fd92066017425285030d3e024462c87e705ee442c3e7920f1bd214d4062862b0b42182a7accb7323221e227aad0b302a6542407d4f4f8d6e09c40a1850f26da1b9402e88d71fb2101cb0580951e9b08447db4f4385a20b1c1929015200a4794adf8f909df715647c84edf82aa3b767628ed38d763bf493d88cf1f6e45c45018ecf91623f62762c69105a20b2c8128fef200a026c98b90fd1fb23edc80388d09d7701dc03d8fae9d2f08441058fb72c163f6272fd025202a417c250848b1b09395e3bc83a908050a9e22d940a800f00dc0b68007054e1f9c0494e318a0e492a715c015002207ea714c16f07c608140e94e0b8466519c21b4dfd88f60ba41af82b508b237f4a338233295137f622c847b05d210dc8b9962a9b6b02cc1104c77885a57a2157c643055d2f6620590d6970b110443888732156203c84a82070479255e1b6895694c726dca2749c38aea270a257c56d095d29762248884949714047a14a3d885a52e234ac4ff0d29287e02f9250855f07941574a0f8d6e43224fbc63713ed280e0238dfc93e71914b1c49d5802a58da4e6c4552b5d27162178b84937707345ec46858d4e1a124bfc51b24e10ae62238a1e803f007c15c497b888e3b4a4b8d2491d890616020818492df0e0c88f496d88f64dca4abc46126cd175611485d492930a8463b494588a64fc249cc43d25c5106e20d94d0926b00ec9e2492d8d4247fa487c459225d212e32187870f811cc63ab8ef28e57118c51b447988f20d9a394c5970b791bae23086050aca212c450841d1cad09d68b48dd11c9509ce76788bc802f11644a2827304ea005c65243d388ae28f21e3d3ad067a52b21a9c6830cfa005c1e383530e550f1e012905a805700ec890916a804300847f98f8d06763df2014c62f2a21005e21280f512ae503c0158025002e00a413a826f03623ee41e9890e865f0cbc07a402581ea0094511832fa7f626d2012c6830cfa19d43438025061b1cc475d4025891225ec07a830d132e08a4138801f004a0f1c8bc8a0f065e))) (q (ReplayFast.packedGroup 6 0xac802905301064564468812d04ba40fa096c0792631020e9bf87d525e23d9a019c08300663cdc28b8521025900ce04184e900663fbc015900500da414c7db803f00b6234c9de817b0fce101c7b3905722b2235c73880a320ba568c13dd25320b1020e0198fef005640147db803f0106415cac4915911a201b4829808d04bb1a4c35d86e282f701b482980331fde3edc01f9589105a101c28888d2810700cc7f7802b200a01b48298fb7007e020c19e90590dae0ccc1b586ab099a004402582e3057d020e015900502f63d9c041808da26640fa041c6bb0d2649bc82b92fd2b1100ce080806d20a63edc3598083007200cc7b38f37011a401419c925b0e5e233c12e903f0aae41242909224811b1acc02b8e9b0119020e35980571d36020c79b827b011b0b1c03995ab011a4c2213dc0831e6e04040369053200a0ce492d872f119e097481f855704d74124290915a84bb01b482990050d7a1acc1b58e9b24ee01d428b86d520b20d8c12e86e3141e1a3c82b85b520b9097681290051f6e3f64202820507be08745a8408380da414c7db82110105023681f86d703a1020e8ad84e9010640fc289924f2091020eac99005026e0214080836b1052157c2ab905720b24124a9d86fb0dae0c9439381631baa1612036cfb700da3e440419015011a40fc0fa8f3700664d44802916500fe3f646f19024811b020c80a8fb7011a41249af851f1ece318c8ad8f3704fa3fba046c06d2b59020e0368f910d4a020c79b81f50a46233412e408380da3e447db808500b600cc1088083011a0b4c166902504463fbc1da826b209204e4286808f0aae1f9c81f91590a2a0a0453e869914520592135d0051f22016c9af8f672b6a1f9c3f291590e5e09ec140827f05ea197482b82a52a760d12046cf910d4a023428f92410fe6097682c822b8abe40fa046cf912092155c13540839f6e01b47c8801101063f6403f903f011a0224352851f248207462af9058811b13ec02d82d324be155c8128fef0fce41248ac935f067e38147b3830720ad020e7db8211006601b47c8805b010a06ec10d8083059a409480281d12aee02347b3935f0271020e042822b01061b3c28a8b391bfe104a115cf910da202046ff812da07e02262ab904880db3edc036806f00f601e479b903f200a00cc75d84fb060a461c8cd406d9d3601b47f79165207e4d7480280571f6e08ac79b8033042213ec044901505a637ac754931b234e415c7b382f506360c5418287e70fca1fac3fa91712292466c7d78335209204fc2aa854720b203941aa80c1025a0974737433582b2147c2c393710c964a12182ce2f204902260368fef04563cdc74d935d200a3edc108803300be3a6474e808927a213ec7ec85c70b92024c3f2872f0f12416418290490a3e456a182c05f01261f94397920707ae379c199923704be097419a84a706d609b408085690aa2088c0fd92bb02da05ac3e880d310c61f4c4b8862310d508ae02b82d50a463c040fa903f0a461a947d4924120b101b67db806d200a45dc80a822b20924d7c99d851f1ece40fc13e8f37059e012c9bd427d85fe00fc09e821100c202343f391591c0a4092115cfb700da40141159177202a09f41828f37059e012c05e4305810a050c2868211044629f213ecfb7045645dc80a85230a2a3cdc81f81430422155482c918d21262a0a115c56922ee40543688271007e04bc11584e90a46145479b816b207e08440308555104e38e482c905720ba1bec7d58e70845745dc80a822b1e6e0b3c0fa918d2b8a40fa115c12f0ad200fc042850d042205ac04a926f0fce415c8ac958880db00ac80a806d1e6e08ac81f851521364cec82490250a1a09f2115c02b202a01b479b803f045641240ac935f1ece084427d805f012620bc3f2905725d6004c19f422b805640540368f37045613dc097815116e615547b387e720b245641aa92d904fe415a115c02b202a0164829806d1e6e143402c9053005640540368f37204a085401a805f01261f9c3f291590e5e4d2482e83051f6e4a9c28a903f25d6379c063822a860b0164829802b202a40940368f37006a017c10a80930fd644dc3f39159076a381414082f50cba23ec199926884fb00ac80a806d1e6e00d402f821501261f948b885c7233609ae8b2903e84570ccc2aa8f6720b220bc96c905680db01bc0aa82d725e901660368f6704563cdc285806f005640540a880510d7a1a4c37288d1119e4564397932d207e145c05d9025221e4c9c02c422b80da3d9c015901502a2031c39d90570d26040474c8e9d006a143c47695a711a2233c19991590e5e1f54140830505f64eec2aa903f00f646ea036c10100563a6474e806d1e6e017c287813f12464efa036c6bd0d2601bc036903f09ea08ac81288e526023f647db8173106108ae81f84f5204a1af4472930100b1060e10b8fb680db012c015901502aa01bc35e86930a2e02ec812850b2602026c02ccfb7042e3f62015c06d207e060c79b802b206607d482980591f22038482c833b045604bc0a7884d1ecd08ae015903303063cdc036903f009614d202cc1831e6e01b481f802b206607d482980592092145c19c925b02f604ec41a8f6710a249bc1ba830120ad01660c18f3700da40fc015903303ea414c35e869300b220e47c8405983063cdc036903f005640cc0fa804b0a2e) (q (ReplayFast.packedGroup 6 0x3cdc81286d109a600fc9c989791dc60af47c88fd929e2082411085e516b20444596403f80663cdc03084e9006240cc74d803f00f245dc8c6933f202a41647f786c10d3e135ca9e8935111a41247b3915902a63c2a01fcf9102f600cc79b84e9204a15a410a8061006240cc01b8e991d3a157c2ae905906a2405409b95cb1c621f9c3f2905d221645648b8938f2a4e3fbc32e882703924f3c2d090ee806709c4039804712f200cc44081731406149428e802d022e4124ad6903e806701cc4bc86d123aa11ec74d931d1fde011c13880312066100c1d3802d006613a4292851d209240fc2ab8f9122ee031c80a80358fb23d9a019c0312066023426984ed0bca321a018ce9b006601540188f37006a40fc01f90530d4a148c953905d00da4014368931d1c6a01cc16782bf23aa3fbc8249025017e22049929523076e13cc7d78d3e80db00d4019803f20a600c479b852300da22047d785e51fb22524812406d807e414c0188f3700b30b5c16a901500563fba01fc06d006a40fc01f8fef00b2224446b869309d2472a02cc059007e3fbc0188f3700da148482484e9006a40fc35d80331162155c7ec8f91140605540a7808880b300fc7f780311e6e01b4290904909d200d481f86bb0066020c46791711162155c7ec8f9100b2401413882cb2c16022680a8a2d1ecd020e01f8fef0d2601b42748035239640fa01fc033066a01b42748035207e1aec01f8fd91162224446b926a807f00c479b806d0a42412401a903f1d3601c401f9005058e4e4436b95c4807f00c479b806d006605cc10b803f20ba1a3c03884e9006a20c481f403f8b72453a01ac0311e6e07d428b803e8063020c82980951fb200c481f807f22c900c6019808320a600d47f790251d36015404a8fd91c4640140b9821504de13ec0448f9100ee582c00c8f67019e00c400493d10fca171c397920707ae07fc12f85b326f9022601a8fef0106414c74d803300aa02547ec8e23200a13ec81282150abe4164365809b202a0b4c044409b856604dc9e18836812b020c82980351fde409410a80850376088404a903f0bca3ebc054900505922cea04ac0330106414c02a9352811337fc04440358066020c829805526a640fc112905d204a1a7401a8e2d076e4e6a041c095200a020c81f809b1fde04b42a0409b812a0974802409580da13a40199025012a4bec80a8fef04de0a6c13f8f67063a301ca81905d0d1e026c7ec960b060a057c9be8dd701f50c16274808502724da214dc6bd00da13a414d803284ff00c42748e2e812b01b427490250dbe0214019836b012a3d9c182900505c21af497d8a1f1fde101c9c7827e860b01b42748083207e01849de825d1fdd025603684e900660c140418094860b0dac36f8085204a401417092fb1fde09bc9c7905d0d1e026cac3827d9fb2582c7c8409584ba40fc812827104fa41641b586df010a0b8c8c6809484bb097480a8083207e018435d827100da13a40199025060a3d9c018813d0536024219ac22520b90c1681f86bb00da13a41828fd9115a167c9be43058066582c04acf91026e40fc35d806d09d200cc10a80950537101c112827f91ae49ac82e427d8d7601b42748033042a45d446788d722e2101c458855f00123f641358f9084bb020c81f825d204909ee2af8f9084bb00cc10a85411fde1acc1628e4f1ca63d9c82b803111ed020e138806d09d200cc74d85132092020c82c86b704ba40549728fef006a4bbc46b84072b663e4481282152b6200247ec826bac163d9a12ec06d0a264124274924f025b08548124083a04a01b4289904909d200cc74d8215249e405497283511fde445c01a83d70a72417470a9057105e38dc7b3406d8dbe00fe01992a70f3100ce8128083207e01b4829803f1e6e144401990151f6e04b47f792fb2602218480286b707ae41641a89116825b01b4829803f1e6e020c81f8511006640547db8e9b25ca401495f8e0681073edc01f8f3700da414c2889025257e567201fc03f1fde04b481f806d20a61aec0418fb7260240920bdd5ad209104b601f8fef1f6e01b48298083204a4c0435a9276814744cc802408380da414c7db84f90a1640fc824837912fe415c82c90251b36443a01fc033202a01b4829803f09f2142c81f91e3209100fe01f80a3207d00fe01990150d8e415c35982d11c9e3d9c01f804b05360bd403690530d761a3437088d111b6197a01fc54704d500ce036905300663e4401f8fef010604b481f825d0b8e05ec290904904fa09ec802918d2b8909ee27c827a84fb13e4163900504f747cc8cd425d825a40fc041803f1fde1acc02b80331f2201b482984f902f609ec1639025200a23943748fd904ba233a13dc29d0eb21e6212ec0b5058e02dc95d900482f700fc8ad8fee825b020c01f8fef0147145c8ad40839e6e01b4829803f1fde020c20388d71bf2456a041c06d20a600fc7f78fb70106412476c915b207e13a4030925e8107143c0a189c0807f00cc7c8806d20a63edc01f802b0d2640140418f3704ba415c09688d122b24dfc3ea80a31ece0bd482e80511ce242ccad190491e9e4162096cf3720a605ec096903e82f700ac80290530dba05ec13d86dd06ba483212ecf3700564014829803f04ee0dacac4915911a204b481f86dd02f64bbc35b905905c646320bdc4e907a904b627e93848107) (ReplayFast.packedGroup 6 0x18ac17a83af076601748248083267640fc6f3920723360b9c1ee858d0a6649b2041d05d0d460bd401890331bd207248b8872f000e401401590150d3e09b42528e991d3a3e44035809720ae563c17d87091ece057c9e59155207e1b246f3919b0f9a0d0c2c6886d045901b62c88171122101ae8029059068a4d0a02ec0312066001c802802b202a017c01b8773266a3d9c82b804d246a176c82c93411f2100fe0039005006240cc01a80371c5d00d601885072065001e0189033000e0b3c79b8507007e3edc0189033000e0b247f7869f059e3cdc01b9025059a40541388035207e018449a8f6700d61f9c8ac9589038e017482b82f5209248d4ae2406b806240cc01b88d32b6209f202ec0312066001c1648fef0d3e0b3480a82cf1e6e00d481f8061126a3d9c01b9589038e415c17a92351eaa020a01ac0312066001c1678f37006e4094166901505923fbc01a87e70fd2442c8ac88512b12071c82b82f5246a417c82c848b00ba146472f405d800e0b3480a82c91fde00c481993cf1ece00fc7db82cf1e6e4124035806d067a0dda01ac03f1f6e00c48198007059e3cdc01b9025059a40541648fef04e2234cad88f911fb24cecb058035209100fe0189033000e0b3c79b8037204a0b3480a82c91fde083c2ad882d080e0fa47c8803f207e4cec824806b0a06187a01fc4f12b39001e0189033000e3edc01f8f37011a3fbc02e901522ee3e4402d90250a0e1cf202ec08d1fde0174044803f1e6e00c481980071f6e04dc7c8933b207e13c4030873d2049023602e803f1e6e3a6c0469015027a04dc7b38f91009e01e4985408d80ba00fc79b91771d523e440988f6680bb022402e803f1e6e00c481980071f6e0104368808d22ee3e4402d80950fce1fac8ac9149204a156c7f78de109d2146481f85a92aea157c7ec91e120b10256018809b2065023602e803f1e6e00c481980071f6e010480a808d1f22016c04a88890fde026e283808e812b4054046805d007e3cdc0038fb70da200c4819809520ae4a5c27490250446187c53a8fef10a6058a04ac03f1e6e001c7db8031193640ca049c08126150236044805d007e3cdc0189033000e3edc02086d11d4e4cec1eb903f09e2018404787eb226e0174812924320bd022602e803f1e6e00c481980071f6e3a6c824850300d6409430f8fef0112024c03c930b009e05ac0464093807e01ac044800700ba05a4046c22314e902260038fb7006240cc01f8f372092140c03590250c3e3fbc02e804122ee3aa47c88f6700b6030c2a2808f0fce442c3fa84c101c619940c2406ba0923cdc0a1813922ee405202ec03f1e6e001c7a6403f806240cc0038fb700821b4474d931d1fde00fc7b3805d1f22030c03590490a8a04d404490152552416404680e5060e415c495851d045502362a2869f0ff21fdc46f88830df237dc82b84e9125502267c88f67209200c4819854505fe47ac3fb888309fe37da035c03120660104292929720ae15241838089202a47ac03587f9207e237c4bf922320b102260189033247e1a8c812905d076a16b4262406b806240cc27689e880bb00fc7b38031206601cc3689177231a405482c805d2092149499d9297207e415c27688dc80bb1554046403f806240cc74d931d1fde1a7c03989790da2475423d83d7000e3edc0228089007e45dc8c68357029e213c97c92ab017240fc27481d71fb201ac02e40898a4a31fa01fcf9100e6412401f8089011b23bc81f40899fb2018c01890331d364c747f7869f0da247541eb80071f6e134c275805d9f5e21fa01fc045006240cc74d931d1fde1b448ea8073000e3edc81292a3207e13ac98b4033a5524162003c6d104e200c474d80070b8e00fc0198f3700e64754023921512f211ec7d78173042e280c6ed83f5005a497485882ef0c2a183430b843901a2090c4ae928b218100ce01f9049006240cc74d8085006e140c0198fd900ba02247f7933f271e409403c905d041204e434d808f0fce442c26085430a8a415c4298f66811300cc7ec803f2092409401890330d3e017428180372b62584c3f38f672216456499a916b20ae0bd491a90590ab201b60189033006e1a7c8b582f5266a415c0268f9122ee4d840639015025e031407e4033800e171c368807d0066446c81f4033806200fc04284d30a5200ca01fc0070da200c4819803f1e6e00dc03684e90a3240fc7d7806100fa4094160821507ae024c3f59137082a417c245901522ee47ec041c1d11f2101b601f8f37006240cc00385c7181a40fc27886d1252e415c1388e9b1f5e01f47719025267e01b410a8fef1f2220bc135403f800e171c292921511023eba019d049006240cc2818c88800f00fc7c8800700663cdc81286d100da268477182bd207e3f641048031206613c4643945f167101b604686d1252e415c036901506a20742036c031206613c401b88d30fce4564aea855f1fde4ecc82c403f800e00cc79b86d1006240cc74d807922ee463499f901520b23fbc01f904926764a5c81f905709e2018436095d522f6135a01fd18d20b21554046400780663cdc8128271006240cc74d84e9007e40fc28c8081115e412499f83d7042a3fbc0369177202a1f640a18f672b96582c02687e51fb20884404805d000e074a036c03120663cdc10a90490272572c3f5914920be193c300403f8066)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4bcc17a82fd05ee0eb47ec8f91058610d409d805d016602dc54e9025075e094a02ec1c705ea1aa436e8045111650c40ba80b5115e268423d874b1d5d01060189033000e414c34888d12216130c2cf88cf22e2006428d903f257a1e84458905d1f6e3f6410b900702e6453c7f7403f8032001c8298031206600f40218f671fde0b1c6fd9057007e150c824851b02ba3b4c81f403f806240cc00390530d22010c7f782c70dca234488580411f6e4e3c82e85a7097900ce0189033000e414c348803f20ae0174824854300661b944d18e2111a201040218f6722163edc7f7831d097a540c2d3905c8067001c82986bd0d6e00cc802405d8032001c829803100ba40ca01fc00720a600c4819806520b201a4824816112fe00fa034c6c71fde019482c92a9200a001c82986bd006240cc0218069257a4172034c6fb0d5200c4819800720a638847b383210e2d019601890330d8e3fbc00390530d6e01948248e211ece4bcc77d40658032001c82980312066146c81f8edf04f501760b0851b007f3b7481f401980323cdc0039053006240cc02e803f0b8640fa02ec007257e414a01fc03f20924094018903300323cdc01b800720a61a44ad995971f223f649da90590d6e1b9c87888d11ece442c9d08e2f1f6e4014138960a807f4094018903300323cdc0039053007e235c203805d1ece01947c8805b042a4dd2032c1530b05017600c8f37007e235c2038215001100fe0189033000e414c34891cb0dce40fc00390530d7a028a00cc00720a600fc81f86bb00324014018903300ba0b1c7f79025262e3bf47db88d1119e401c8b88ece80bb001c829803f207e1aec01890331efa220493d8fb680b3001c82980312066011402380491ece3edc7f785a9142d00fe051801980323fbc0189033000e414c01f90570d8e405402c92951f21016601f905700323fbc363901500b240fc02e957b2091017600390530d7a00c481986911c4e233c7108fb91ecd016600c8fef007e415c36390150092001c82986bd006240cc0328f9100ba01649bd8f671c424122032c0312066001c82986911c3e019482488f10395017603a80191fde00fc82b86c7202a012400390530d7a00c48198691276a4164478925500d223444678fd922161cbc7a18f671c4241240ab87a1030602ea01fc0191fde09bc00390530d7a00c481986910dca2344467910b0e5e563c7b3803f207e01641689015204a496c9138f911fb2582c43e8fb680b3001c829803120663dfc1dd815b029e412480a8e1f1f2100fe0189033000e414c35e86910dca2344885958f1ece233c39780191fde379c9968fb91f22405408382d102b62ad200cc00720a60064468803e8033006481f80750056405401890330086001c829910b22b21f5417a8059119e1cbc02e90572a3e01ac824928f1ece01140ad8ec5017901ae150897f07aa3e44032806a80bb001c829803120661a44021915905021f5488581c90bae00ac80a86bd04da021425292d7214615243a390490b1e0e7c1168161100605345814059800e414c01fc031110e40ca01ac67f0e2d006600390530056405401890331d8a00ac80a80191bbe412200cc02b202a00c48198043000e414c89a8ab502aa56b2003c05d1f6e01647f7803f00323cdc0039005006240cc81280350a3a40fc4728f9f1fb100d60039005204a01747db803f006a006479b888118ea3f6202ec0591fde00fc0189033262e409202cc0191e6e00d497b903f18ca09bc01f8007200a00c481980591f6e4e3c036905d0b8e179434d85a7233601c40b98a03111a519c885809a80b30164365905900323cdc01a92f7207e0124041852526f609ea02cc05900ba006479b803525ee40fc632826f007e001c80280312066409404685c70bca466c446888f2216452404a8fb7271e05cc501905d28ce1a6c2d3809bac1a3d9a04ac5a90bfd023600c8f370a4a01b47db8083a04a084c82480350106405482f84a10cb21982041c031206616a402080191e6e00fc75486c72c0643ec327905e80db4094003900500323cdc01a92f7207e1b24632868508a200fc0189033271e41742d388ad1fb2044c6ed92831ca9017600c8f370a4a412497b903f00de56b202cc035276100fe00c8f37006240cc27484ed248a40fa01ac0191e6e001c02c9004803340940039005006240cc01b8035003220dc2038e2e8033001c8028031206600dc00c806d1111006601f8fef000e401402f8031206600dc00c903f01063f6403f91551bca412482e80890cba1a5c152905706664b6402e905907921e247db901525aa3aa42a28f66811300c481984c10f42150c2a28fb720ae56547b34083803240fc01f8fef000e401402f8031206600dc1ef932711860a8c36184c10666416496c90572b1e150c7b390491d524cec80a8de31f2100660039005006240cc01b8019112601b63f78e2e8033001c802920707b20f5c6f3833311723f6401f8fef2336171c00c905725b241641a287890e4248dc80a87c505a6326200cc05f006240cc01b826d0d2e41f426080190fce38ba02ec333000e401414c92d92472405200ccfd904de00c481984a51d323a7425c87a11f6e01b402987cf0182043400c8f90807f001c802805f006240cc01b8e991d3a1a7c01a873d1f6e00fc3f387e52216456439791711bd207240e382812692) (q (ReplayFast.packedGroup 6 0x50fc49944d789ae130432c8999098711c42b483e50985135e2608dd30c821e7c32c84a127fa15a40ac892f09ae2902278d13d0ac10d1625584a709520f94082841f0689135e31784d689d715649d644d7894a12ac254822701b60f72262c999127611c41f244c3a87e24ea260c3e9144912f62e88a78886b1d5ca9643e987d22922218c4df228e19b400884cc87d337545378659086219049fe83e8886315a43cf83e9095612a44cc8229281e53ac51c8459130a1c1c4ed862f01be4d620a6c457213a03ac24b80f302990fa61f4841d8c82418220ad1db0bc21e041ea43e994de29541f4863506ee28ec2f6940714bd0fa631584650f3e0ddc25584a9147626644c285fb0452256c43483c7101a06ec93c8a3487cb04141f243e182220f920a1c48302850f6605990f686ef0f6420a856906ee0f8452483e92bb6261220aca1b06ed104e1d0919686ef0ddc4cc43d987b20f8432c43d98cb20ddc2b48413144a34f438388bb131e26743cf8415044e0f6220ac377130a04ec4cc4413a89628921f4c4a50952436c317940487cb129c254913f04b1072e1bf81ca86ef0ddc6ea8a6e86ef19641bb83e18afe24ea1bbc12f094e12a41bb81050ac6228441193ac87bb4d5c2a643d9895612a431780db26b10f2e55c89d2879312ac253876b0bb10f1e11484ab0952182c411825687774f1c12b846314550ece1b890e286ef29242b7893a86eb05fc111435788c60d4e2208d36826b08a425584a90c16208c40b8259026a08fa1a8c0b3043d0d169f2886a868711fc0a1433f8ad2196219ac64528850cbe2249198861b11543ac915e860f041c0828c1c860b041c23085750dd63e2c518841d291a22f217ec0bb04d10bee232879f05ce10fc4c442f788f60aa41b0843317c10b4685588f9078d0b3613f8605113d0b2613e88a91be90b0e706921922dd0afe25484ab10090af623d94cc8567116c31d9074854b18cc3d742a382724b34068429b832204e214cc37b12310a063778285214a24b43fd82ed0e9e01720bbc22f02ee188213fc46f0aea589a13ec627260909ee98888be84e3116c8d8426f8e0e5212135c43f129d097e31788f284bb056c129c2ef01a108b601681af036a03ac1f0422b88ae09320fac42d21c1074e241837f21d10746a20951f2909005e35486fd00b9002600b80088397005c6fe41c9802e382a0e3c017109506e600b960a815b005c0564197802e56420c2c0170f0d060e00b81b882f7005cae04171802e26520a6c0171081050e00b9618827b005c33c413b802e58d209cc01712e904de00b954e8263005c4a2412d802e4702086c017118903f600b8ec681ef005c0cb40f5802e4dba071c0171e05033e00b8ecc818b005c4b640c1802e397205ec01728ad02ee00b8ec88153005c86840a3802e2a3a04ec0170edd026e00b8e3e812b005ca83408d802e4492044c0170ea5020e00b912680db005ca33406b802e25ba034c0171379019600b925c80bb005c344402d802e00b202cc247049210943068264804b1c84aef4017936a016401280170795016619786830cfa19d4343830d144600941b5805913061104314805d13da11847c5856d148d017602e80f480b303d402c89ed00bb0e0c4da405981ea277c22d8059132e117431d8a23004a0dac7fb90ab10e24d6c6ec89d880b3254c240835314da1c844f64043887a03da020c4310c321f0a018c0df1dd62ae2015c575209500662408ca4801318e489390ae800f0fe41fa84388003001c8298031206614140038031000200642988001001200c4003852d003100260159015006240cc0008f37000e414c00486b50d7a1adc8029059204a0d440408215222e446ca7e8def1f22016c9264009806240cc00390530d22499c0008f3700823e4403d804300b23d9c096800880b300ac80a80011e6e001c8298df1242256948024043806240cc003938720a501060039053006240cc34891c300023cdc0039053006240cc02d812d26e900fea188e92805700040188019000e00ac2984033ab9e0992015c02b200a000479b8031206600dc01988d7080e234c7c88079000e414c468910b04e21a443d08fb7007e04bc09e85851ece031c8d2804d1082049a01fc033006240cc0008f3711ae101cae590248067001c3749052805700c4819800720a61a449d480011e6e00c4819800720a600ac7f7826f00be233c46b872f080e496c9ba8a1f1f223a5c7b34001800e414c0189033007e401487e80190002412428d903f000e414c01f90050d7a00cc80a80312066233c0208fb9007a3d9a000c00120ae00cc80a803f200a00ac7f7800720a61af401890331c42387c7b38f91064a4792000c00720a600fc80286bd0066405400c803120661a44372958711a2233c7c8910b00de563c7b3932d029e031c81f851b20924b5c000921f013900fe01990150032001c829803120663a6c039803f0d6a1aec81f851b2092016402190570a860f947f782c726121ac482e92c90d29010e0039053003200fc35d903f0a36412435b9059006240cc37488d122164a3c7b3805d1fde010c8c1905d0e96180a02ec2c71bf500fe0189033000e414c01f86910dca01048248e211ece4cbc2a190570a7e234488584c30c56167c8ac80730066405400c8e9b1d3a149c95e85a10f421b7482e8fb701123fbc0e38281200e) (ReplayFast.packedGroup 6 0x101c28b837707c204ec31482270b720afc45f86510ad212a4255860b102e21ec411823f047a034c0018463026a1452001c13b06ee18a425484ab044e16e43058817047e034c11e84070a2e13a41f082bf117e19442b488230776171c001837707c204ec31482270b720afc45f8651077639b41a24003825e05941f0800d0016000c080825904aa3ce423482071016023a1a2c34508f2248228ac17f07c2118c24890950a2a096410981bb06d6040410f81671215101e09d83770c5212a425582270b72182c40b850d080e2ae41bb8a2f0bee290228ac3e11f45143622c84c91f2e1abc3d4440786ee27442fb89c8868b128c1a2893e87770f8474f83ba87cb0ddc1f0851d094a3bdc2538f0507ca380c09782010016000c286808f080e235c25383e11e0a129477b86690cc61b8478b86cf0a2a137a1f2c0b307c90eee302860106ee0eec28e83e1027618a411384ab0952182c15f8823117e19442ae8463212a04d40dd8555043e02cc0588c848abb0ddc1dd86030ab918161bb83bb0aba181409d460186ee0eec2ae813b0c0218162208603a896151a300c17f06ee0f8409d8629044e12ac254823d101a3a7c434455d894615741bb43bb86ee128c1f0813b0c52089c25584a906b216e430582bf1046205c45f86510bfe28ac53283bb0882118ca7490970be206ec09a895f02fe28fc1a8893e8bff1d5c31b813b06ee18a4a078a39084a10ec11e817f0b8216fc35586150f821f0c37d809c8b730f8474f434582760ddc31482270aea0d12251ca4906ee0f8409d8629095612a4a8288bf2bed0f8625183e1102e29bc09d83770c52089c25584a90f3e182a1f0c3e106b229542518a6f027651141f083770c52089c25284ab09521e7c4348895140a23843838a491572152c2bd89db283224ea1e5c13b079629121f0c4a307c20ddc2dc8a2a8ab305fca1144f1a236063c03d8732894715641f08a2508f2297c27887690946179e45d8998894712ac25384a289e30ddc1f08a2508f2297c2ac84a70952245c34089990e32393432784f08ab30f845088ffd06ee297c51283590ab10ea61d4891c87c30ddc3e383e108be118c5378a11234226621f0c3770f8e0f8453745db8f021e5a2ebc7590f2d0f862eb837706ce120c4f795f51332193c1f045d78bae156e2ad83768baf0ddc09d940f1472116438389db1c6629222e1c7810eee01722d4c5f906ed163e0bf89f68aa3547c906453f8a1e42c2054c441039e26b2020c7c30082109405486210dfa1eb21d9c7150f5d0cd623083b28487090c0d4853f0372028c03d8334898b191404a8268827704ec2628a688947073c72684a30bb1150e05d90b0898b2614a7584c50a85147628e85f90b1d14764aa85f3149d1316a75855b0aa214742d48575098916e63e38a24898b04bc26245a9a98643aca8494f50322031c78d802c8a3b53ac2a194eb298643ac28e855505360264a3885a88a3b147422d863b29d643ac86585b5125e24842fb94b127ba1284493841708e611d419085a90cb6445c90445b5a1d6530c14d8099299114762a894eb0f8e16d42dc879f1276147487594c3094a0a6c1f484db1d020afc2578f9c8b731554a6190eb053601d4a3845b5a9d616a22a8ca6f29d616a42a885ada99e521436a85ae8aa34ccc2a8822921d65214738870718d61d1406994c302fe129425584a91d0a40d4326864f10d24d6445185ad148116bea6786fb02e116b625284ab0c4a16ba2d4d485094a129c8758e712051169e09c90ea8b2316442fc85f314b211e4527459192be255423c858f8bd625622a1c54312b5161e05694c90059157653285eb14b1156e52f85598bd62952291c24b29b2109c21280ed01ce148a2aac9330bd624ba2a8c9930bd626422a3ca1d0bd6286202cc05929ea066c0c8850e8a8717e452a454189d6194229fc6450b2618e411782631c8a496404a44eb89d61ee202cc1df29e653d402c842d084a046424b8cf9027114e6322850f04c614e4722453d8c8a41bc23b90eb298606e4132453981ce025229ac71906e20c12298c1d703c204e2291cef90a1e038c130451d8c4a189c520450f8232143a289d4f70986143e08a802c8a173dec45e450186e6118c7ca935a89ef120405d826089eb0aa41cb44d7898611f431c82612162079c30b813905461302261c11929e11306041922c87d3116c31d853d21d50f9603a94b50bcd0f263e3849086ef29a409dc3c902760f941bb84c30bda28fca578972879304ec260943d0792512c53243c982760f2426083e506ee17b451f94bd13ba27e46168a08879313041bb84d7131a374c32c84a102b2160a09dc3e5098604ec113862d07d217b43cf82bf114e13041f28377131a55f40dd83c90bde2824a16895087d3130c3cf83e5027618b411382bf10360fa440684c106ee13d472694451412524c4fc44f58986135e2f683e48277130c1f28377027617b4517413b898613041f2837709ae08a427a813b0bda263227ac3e506ee17b44b944d789ae0cfc26084a509520fa444a854d01a64f844c244d787ca18ac52444c3a87a297a1f4c4ab09521e7c43443e589860fa41f28a2b12622862261c35914a90f9626084d707ca190409d93fd12f90f961f284d706ee130c4c6899112c21ae42fa89428987130c32c43e589ae50f44c0813b13261964238856907ca))) (q (ReplayFast.packedGroup 6 0x12ac34b8bff18960d643028dc31a3e0dac64a8eed1036203ca228d55050a04ea34bc8bb011519f63b487b506c512ae0458c6b0e96128470795fb0c7652c422793d50cb6547c3c784ab0cb243d42c144ab961e19f404593dd08ea312c250836b0c76441406984ab0d2d1a6621c803587864f04153867100691a5e5298d1e8d2b0c84250469381963a82348c01d002206d2347c17519491a36023959a875718ec1d54689971217e46e24687970e1a162fc8dc28d0715f46d544ab8956372a340d4e1082e0a9a33ecbc101150afe37682be8cf30aa4a3e461f8e8a048a2bcc411030e1c3a045cd9d011618cc5878dbb0ade15e45ff80db21b618bc40988011132153c38387ad08b2187c0a481051562312a2bccdbb29d6576ca428dc318961c1c31584631cca206c44b85790a9d19d60c581228cd7103c2088d2a8cd31164a07466387c20d7a32fd27d0139197608393648c5b18a4abf4619813a55422f3c6250c4e36ca2c8c0fb0bce3da2045c08b1b95156e23d824f0ab50d5e079802c81172c3c1ab8499011636745ff85750c52194445f880f21b636ea24cc6631b39022e58783571b9a3674232808b0c3e338c9ad887910de09f46dd408b89320d5c0458b0f0c5a36746e6855d093636ec13e88c710f6312c6ce8d55087a325424891a9081635da2add0eb080603cc1d3802c893718ec0ce875928fe50044bb4499961e197c1abcb0f093612642ba8d9d17fe0d5c30f8ce32be6040408292c518950d5e1f58356893318646ce8d1f17fe12646dd43eba4fa03fc1f5891689372c3c2ba863b161e126c1d5c2670755126e9998c4b0c32347c2bc8a528757120c22d822f25da31aca42874b0eaa547c0608eaf22f20f0c1d5943112ed099e93e817b173603043bd955080074774001408b9b96099c04543eb8eea0302045cb0f011603ec2f384ab2a71099e04581fba98643aca84943108b64bb4a0781b48117372c58782670c320ba464a836b08b2022c6ce8663170e373423281fb17fe1104314898b0b22355472a90d51aee034c207951083f73734232866305d22c3c2ba8dbb0c4e09f48d588c70e3221ecb188d550eb24a4414290d513aa51ac427408b961e099c04581fb06ae36720fdc1fb0c31022e58782670c32120c174836b045e15d4652808b1b764ccc62594c321d654242318175109e1c642ad81052c09022e58782670c32120c174822f194a15d431d8c9506d611645b894c321d654240ba80eb109e00b40c182ab256a00042c2835f1ff63cc424d807b01163f4c1f5903684cf099c3348d9d161e0d5e5ff8c4b06ae36ea133cb0f01aa19a432e8b0f0aea36740fd8bff12ca37320fdc23105d21204652864711b2099c0bc91a103f519a66e58b0f0aea383c95946618e2a1c4c02e465d9b962c3c2ba865d2565197e32f8d9c8cbb372c32e8d9d0cc6198232fc6630cbd19963ac8e428cc71f1c6e646618cba2c3c32fcd1f059a373232ecb0f0cba383c06a8b0f0c0b347c5ff8dbb0c0a312a32ed1a10c8e121473a82648c9b231c21e8e828c3f187c671462d89020ba422b8527006613dc05d80e324ca42c2019c1d5032200ca30fc3731b39186668f83711b39182e222823e8c0b15ec52646038f8e0b32300c99f21b517fe02582228a9b12dc2a6455583ba26943bf94d289d71184275452788ae4b9a18dc5270aa90c5618a831b0871179e2f380dd01b62ec22f3ccd501b22fba24cd0db01b612622dccd05103e1f7462845a988ca117c6bc45919b9a312c64a8d95235235da2aec46508c63132252c4630949156e7328c4a829b18d40a6400fa6263732001c003001d1556001866a8a8f000c465452780061f5a28ec0030ed9145e2078d768a2b11248814189830e06246a644f18a4e1b6473444eb88be33da135c37304d513763968a6b20b512ae2bd8dba895335544248bfe859b15d416644a7881e39da252c45f185505061b9857504d504ce4d889150266050470944a391f2463a24dd4c3037243aa21dc7210ada5092215c70700610fb640d881d0fe221741f6440786da0092188c707079a09dc18843e58ada14cc7fb81110e4250ba1f0c179078d0f2e232843f26260db485043c780fa07ea1ddc7631d6e0df6369920d11c10dde2b683458e4246aa15fc4dd0a59071e231836d23ae3fda09fcab9115257da09dc759093504d631395f681c342ac47c84ea811f0df48cf40298c5e11c401489c7273d003636c84f0800700340478a550b52256c00195eb0ab6023e09a80e10006023c1f0940f234243cc21d8a0b142a38944fd413580060f8409d8377094e12a42b692c50202226a070c87910de21cc4078871114a000c04783e102760ddc3148227094a12ac25384a9026a03fc48b95f50ed2071c2ec88690ca20f942a3855503763c1477b939f027e1ccc0708e02838f000cafa80ff090a023c1bb813b149e2874a22909713fe05fc3ac88e108aa0f4437d960f05260f2a09ac873101e17fa001c0031331023e00185e6808306ec4a640038776000c2c98637001a190c09a950f011e1eac3a881c72c461e2c02041c78306065c2ef408f8c86023a09ac6430b2618dc3d387ad0ec2023e212842b038e1c043e1400d894629ba005c0b1043d000e1f084a720820f84252903506ee04ec31485b9080e145c001841908820f1c51281bb0442128c2c883768007) (q (ReplayFast.packedGroup 6 0x3b6c3cc40f38af62fca020c04115f200ac020954501e613f43b188bf101e163c84b4763abee2c1a27ec02b00822a6212ac5330ada158a079c2550056010454c84fd117e231c407887b212e51142c3817f01e6380457644fd8056010412a8a992a8a57dc3288b0b0bf25114406880f11f221cc2c3876309fa3c9a3b1cffd15d513f658a8af126263e3c56d82a9157513be0888e1284ab2b94020c02b09de1d8c3b784fd008218a451888bd117e42ac4078df5109230d45b6825b220e36441578d5c80832e44082876d117a42aca5d825500822f923b6ca310c4e2f6a27ec76f0b261d8c277802b0aea1db43148a31117a22fc47c910d101e37d44248b6d23b61da4a8685371aba522427e476f89de1d8c3b68629146222fc40785e28edb00ac2778be28ec713bc69c456786e25802277c02b0ace13bc3b18629026628c445f88c7101e21ec86d90971092161c0bf8b291c02309a3b1c7630d8b55fc5cb44ef8ace00ac362862909de28c445f88c7101e21eca7e90db288a161c6b346c580561b143b1c62717e51b1636285668e0b1c6438246c59462231c43d858729fa26ea2b3c76d0c5228c445f8565901e436c6a44537a58a04043b1451d8b8e1ec43be92c50f8a000408087190e6a15942b385370d8a14723b6c02b179d1d8e0ef877d0f8a179438c84d30acd1d4e2c9863708b21d5c4fb93ed16c51d46314862517b91d1e094822a8de3366469d944517c91b665d4821e882b077c322841480330ba400c46b586e2346a2f1cdf5284606346c444fd9b2234ec6fa8be489df13bc0ef84fc89df164c27784fd88b21b62277c7570c6e54b226dc57725fd12fe25f84db09de579a26dd0390a123cba25fd029205a13f479643b388b21d541d9434f966208b62fc8c4681e712fc54b8a81030e2b8a04ac56d160d00ae01586b5012900ae04a822d069e00ac04a86430efa03cc57f434f805602542f194c30c96161457f8747034e0d3c89684db00e214a429786f109a11d1e3488ffd2259178e9998094845b25343be86430b26177c03f863903562a2422b8319033208b218cc457092d00ae3258585005508ae1838f8681e7178c11580f283b3078c0ec83188d871b0c749473b86e22d6a2adc2df26fa14b223fc7c10f86528494e434f88fe1e3422b822f248e3ae49a282eb03e607ac01643138af6363a04ac095162a025439d831303561d5c77987530c4e2c1a18cc31921d50c4e04a92170c962c1c3b680950e76485c583876f0eea1dcc3b18457046e1d44174874703ca548c7c7847b0ab60c4c36e8e5701d60344330834f06591dbe04a876f0e751dd63b9869b0edd1dce31d878102f51dbe3b192170ea7192c583875310f221bc3b6d4a70ca11d8e31d947f0eb2126c76187150e262bfc33085c30ec31bb43cc474793762aac3a38ae48ea711945418ec115c91d461bb8ada8e8f10f4387473d81a622d239dc09515f11cbea9191331f1d1c3e23288bd118e4ebc43d83c88a8342ac47c886f0a811a7e2b68b048457179438484db0d3e08aa384c60f26451c062b68e128df310cc72046eb88ca58c229dc0d1062614ec2e146e99e92292c79e90788dcf119423795408dcb468c06846e18dc22dac2058b608dc71bb4378805c85fb120417e46e1881e104469746d997ae1b645b146df8eee198236cc7150e26170a364c1b5005a03ac4bb46c38046166c9f946bb88ae467204fc37b050a027ca6e46b7881626ea347c78503ca534a2c3c43d1c490d5e0f186ba863303ac1ab419d8c4a0672093c3a71949025604a81270632161cabf85dd8c4e37022c3c457045e2ddc6c8857b0c4e194445e90ab221a3bb47fc8d091ac60ba43c2847b219e161c31c91af1512125c11681f3020a14cc2b184d30bc9161e11794c30d1e3a4a18cc127012a115c23885870bba164c31c8dd7235e2a241158497045a2d8c3ab8319064216ec55084db227621c445e827d16fa58c46a445dd8b0e0254285957e81e7115c307859b0456125c07981b48b0f025412d86271b1d049e22b824b0a4e049ca6190eb032203ac2c382439b9217dc6d841278a4e115c1258095024e530c8758e0f07d20644075802d0d6e090c285c6250c4e36da121c64b0ca2384c45e8101227601d42c28c8e824f149c22b824b012a4ddca6190eb07d20644075802d0d6e11c4063c50b0ca1025609380c7012a314c23282431bae310c5988627260a231c43d8ec11845090e35e863b21d6310c0698b31260a090c45f8c23112e4b84a3f424388ca3b0443c886f0bf21772093c0c718760256a8482430c8a1b0431d94c321d603ac04a826504c6049c348875928fe0c94a3546c18c8a1204858826503d202ea35ec6250c4e31022eec27d188106763138db8818f067406386bd1876310c629857b0c4e4c14463887b184611942ee8719087a0f242058c0f2a8e073235ecc3b188615ec3138c1d06e2314c4a7843d1845152e44c85332996152a35dc1d900591ade2b48577015a136c294443b88da044421d419da48e067235ac5270d6906760ce9067295603ac01681e304391ad6a6190eb032203ac01681e30b5b1df42d685e48d6311bc21d424388ae18e41158243092d1a7e0758130818f149ca7a916d1e36064401680c721d51a6e29394f503be17944f991db00f6183c01680c7045518163f08eec8277022c2708b0f0116) (ReplayFast.packedGroup 6 0x21ec7608cf108c6194445e90ab04ae06f47098063117e18ec0d5947f0e0e34948d58e1b1a261afc3cf8897045214cc08594610e3627ac68d88050e7212e2001c4bb09de118c1a281c10b8e00e432888bd117e231c855880f10f6095c06b8003040a2f0a06bcb5d040a2f1201cc6290c4e2ef2001c46316aa251c58d86271c36194470988bd117e231c855880f10f6095c84b939f004e05bc0318e290072035c00144ef868a1b8460e44bb9a0e0d160e086e1068a17742568627188508162209097040a54921a2c80b03821b84277834518a512e625d84b906350dde3138376838317a44128ffd06ce1094a078b7d1ada36dc0e086251e3d17a640c882508c6189c32888bd117e231c855880f10f6095c0dd85e913563b044138ffd129a33ac67a92ed258e2ee22f4c8271032209423186270ca222f485582570376231c43d910d0c861df47fe94cf16a21c642c38533169e15848c984d30bd1209e412862709de2062412c6e118861b8460e88190dc2209431395f7118e21ec3f98c14904b206437086270ca2231c43d846116623b041b3842d181e308c3ac8e0890331b844058cff182e2d4c3138651117a42ac7fc8ffd19e5202e3708d8f0c4e194445e90ab1fee30ea300c46d0c011fbe1c486c28fd30db45a546e18fd257d43f787c71a4a1fa43f787c72bea37043f487ef2bea032c3e387fb0dc2301467487f5101338cc401c70714711b862308b21169a38cc1b68707156e2384a7e86e08ff71f1c33487f9971a1fd62fc8dc88fdf032c3f747f388c21fca3f7d5f50fd219143f78d130fea1fe45d683cb17e91fe6220862908c219447c588bd06da23e49898cda8feb1fd423087f917ea1c8498991ab120a2fb443d8ec1005e2f1a3fcc6290ca222f447c93131b811fd658e8b7f0c520d123f9c36d26b51fbeafa87e90c4e57dc45f880f0fde2d6c5e19097258e05fc4fb8d1a8fdf189cafb88bf101e0ddc5c68c05212e4b1c0bf89f71b911fae22094368fd3032c6c78be316ea1f946658e330e0e17e451c8d968fcb1164a07858e8fc310fc40c453980da4352065d0eb08b618ec0659193281e00ac01f41a7888e089c1cd89a682ef114c0d3824681971914a42863b21d6542406581770a711f66683836f19951f5e2b68af48fab1d5c2dd47d39c2e0dcc65340f781ee25da14fc29f00a6013c4bb47cd81b63362284c509275501e600287cd086d00ae01584e100f11f463e98adc80f300ac23c8079089622143e847d39fee2ab23e8caab15b62c541f28b068f9f456c55083288f9b1c1c64547b58b26578a3d1c6a128b517a630785e88f430a144cd90d48f1b0bac068478ba5124a9c3d747898096011c2de40798056138403c4787967a1dd62fc8c908ee7482ca1140798c9601e43b1c1290b0a1d8a36fc7a90dbe1e5a3b7c2230edb089429646e38e261b8a3b1c30720611d261668d1a80f300ac23b911280df01e403782e083fb07f479082131e551d1e2c290fe8e6f17e46d44735a03a0854798435786ae0882362c23322a11b0e1428ecb21a91ab619686ad064d07ce15a81f311551ad62bd8d128d1742ac7768c468bc745fca22419d96d62e0c1df8b20805700ac0ce8af90f8e2c1c58a86432bea536c3be8aab15b60254107c53302221e8a0cec669033a076676187590bb6083a0cec5750c9616140ce868b03b24ddc6cb8d8f1a72368c5f185330f3e089c2f180db0d3b2034409886911321a6e2d088b483b306742ba864b0b0a1a2c34d87731b1e30ec6d1858f020a52ec0ec881f0bca1f7426982548d375214389863b0ee608bc322869b0d851a2eafa94db0609067601587c70d3a06746e0868b0eb22384635870723123012345c02b0f8e1a7422c8dc1033a356c21e868b18a6118c7328d371036301444b863b290a1c1c723854e8d1700ac3e3869d1b921ad434585f92ba22e3235ac7730d3617e45c6469d8c9616142ba95f529b61d1a345cd5b1b9237046028d25087a51142bd80db06e21184409880f100221cc0a4848d0202102c9988d7c8a6f192c735402b805614dc57c4601822237722c7cd970bf22dd229bc64b00560c4c735451d8c8a077c17e44958c6e3eea182c12906090d7640088c114610c167c38291820a041c60b41ad8eb209fa015c02b03590a0e330947e84ff0f3c82190c0841f198447041ad8c96161404a904a80830dc4636402b805643cc0204133898e06b2017cec30b264ee43a9866109b25632015c02f005618a4099820f188509b6232845f1861083e31486008297267c9cf402f805615d43148a3111822004463887b117e203c84b939f01a600bc24082e90c8a1104314804108a2104c1ae86c121620a44080832706d60d542498495129e052c095845f041e2daa017c02b0c5228c445f880f21b6231c43d84410082104c017952f09260dc4689402f8c5228c4463887b117e203c45e910d0aea11043be85370f8a1c6401792c70e76124c182845f16a100be35a8493060a117c67a402b80562fb4362802b17da28c445e910d11f215d402083ad00560bd4325858504fe09b47458e8f0d8200bc14887591fca411c34e82831056239c3a487350e6e5614434853317e90d7624082e920ce077c81d80bb0202068410f808524020dac0a5426d9d864b14095835d01823fec345875d04da1474823427fabea2f0c13f8c0489fb)))) (q (q (ReplayFast.packedGroup 6 0x16662cc891c8a6f2c7c5ba8b69275e009a0fdc06303f61fac031853703f72e3432188bd000611d41c28c1b05d210cc45f880f06b23c5488a90a703f61dd655c8b1e8c87189c791865087cf0dcc21f890686b742ac47c8c1b13fa0d6c0b382c70b1d07ee58c8b41168e2d0c22283e72889018e00194db0c86018c015864b104a15ec3ba884d01ba07ec428c0fb2a712136674884b8f8e332a3bac00306b2113c88187749057482c83f48258c86018c3c3880b95f21fee3e38b148ff31fe440580df0f8e2a423fccac50f8e2b3a3c3d0c500051cdea6d80028c87018c04a80630a6d100615494d3080206ecae68a3c8b1f23e485593c713fa06ec847420588f64662031c00329b6018c102878708b6503c2c787c70ff1018e09a86430e6e018c102800329b6231c43d826d1d821f969768c2287a70ba41e94737826a190c463887b00c6081400187850c7651047fe8c530dd6308c3ac83a10ee24f4a321c0630c8506a60d48199037b045c08d802c80c704d40318205117a42ac4154063826a018c2318003117a231c855887b212a3b040dd878529a64c946394063826a0814a2087871ffa116c31d86270b8e035c39b80631b4502d61c182a9016a54a2031c8bf117a23e485583d70c4e4f1c9d694ad14f206fc0de8a211b2e018c6654737917e225c2c9875716c616ec38384b528c1124625b9460840b1e1c001820529b612442efcc3b0f8e314a248c00329b612442ef87c719d2301455c880d21563fe484a8d7d03761e14a698c988bbf536c6d18ccb17c62ae440690ab1ff24f1c6b081bb0f0a534c6404491a9b61fec3f242058f0e000c2488205104a04d2102c5df026a22f445f88c72156203c43d90950376081442587370f0a4c922efc13517c622fc4078ab91995124609a800329b6177c426885104da2e5c463887b117e203c22092c7212e12440bf840f13ee30a2428c00306fe0ba423d84590396040408d882d03921c64652917321d20e9c15b8294909b177c321c7871875177e3c38003109a04d43be800302561c6432188bd117e231c855880f10f63fe42ef8463212a3b040dd8205137626a45e745df81ae189c2ef484d90a204d23e9c441109a1f4ca92880d041a5892428c8bd117e231c855880f10f63fe44288463212a09641028101039626ea428c8bd21563fe43138d61117e203c45e837f18922f940e58e0d023634ec0e490ce909b425c22087d304265492425c4631d822f3a0b7c16f17c91e1ea158002878b04041e24737917a22fc855880f1ff20bb2356c06d0d5908b608086b0834f216444c8e108007069c0018359045910361ac8db6834f000c23c8003034e0d643fc434f9572037c77441a7834e000c5be8359040717e46db41a788de1e7c001884b00561e1c1a784770a7a0d6424f809506d6080c5418b8116962c7c17395f30e360404383933111c22da40d38b5e8407000c23b849f06b20254015853d01f6192c101873721b21d640d9884d17f62f3c4dd8bb5153210340c580dd1ea52136165914b0bf235cc6a8840d12950b2e2fc8b0a84071e1420981f121ea06cc45585890596080a1a7c84b00562144001884b00560d64426834e90a32a0c5988e3b169521362fc8b0b1c76337a425c00327f61e1a424c80d28891e1e00183590f0d1d06237879f0e8121065f38afd29de333a41ccf35042a408241bc35917d920d60158ce8906703745c74831915204d2417c72118a520b645e910d078920ae7fc81cc8bbf443485582290a66158426985df0bca162c0dd8869083e095a414c42d1d651cde32591810bfa1cda196c58120950bb64dd8ab919810a560368661065a0cac17691a3052a0172413ca9915722b32412c8bf101e305455c8b969033206406d80dd174d20668a18a8c90173cec54d80df159d1fd645e81348fd715ec54147d78aea1f5a3c5c0550f151f663e38e1a879311941e440a988d202a212fc37304bd1f4e3148b848ef31f64340c12f0fa50f162b6943a812b15d404a43c1878a0f02027c04f0d011be622886f88cf311ec33c432f88e60cba136c46304d904ee015813a87531de41d4429985d20a62049cc5d01251dc623d8fa6827b11ec09e401fa4fa007a39cc46313591c6e22396328dc3114495c46bfa12e084c01345e988c211942318c1e8bbb11842318c1c89df11842328adc868b117c728410b80562b22001c10b0c9e000a085c3450216000c7918c431a2612b46e083670bf21094a078db682170d140858003019657d427785478f8e3702277cf232bea19146e08d1317e6119439083cb0c5211044c58e5919b235242fc840f005e104c6b344bb881e1faa25cc56d0ae235fa1a2c56d0005042e00180d78ada363a001c00302161f1c06b8d2501ae0d9c212940f045b2d6c2fc8d1a8217341c06bc0030dc2035c3e3810b171a37043fa87570cd228e46358ce90e0e07060188c048217042c0e08367084a503c3be86430bf2083c6db41c18efa190c1078b7c82172cc41b38425281e08b206bcd8f0216035c1f28da282df2ae466640d782161b8406b8367084a503c0b785f91b1105be3be8643041d042e3708c3a81af2c9c5b680d707ca2dda06bc643164e1df410740638d7e1e7c44b82290a66042c38d88050e721dc425c88e928c21c2c2a3400389760d140e084ef0006018c3138d1280c72d6c2318651118e) (q (ReplayFast.packedGroup 6 0xd6c6ce428f851e03020c4c1891796062c5fb406591b24b147158065048d114e1c48c80879311443ac88e124fa1c4cb0743c18ada18021aec37f0dc10d6ea25810a84e709cc09a42eb85de08120f7c63b08a60d720d4ccc30fe633f2098c11d2b8e130c3e4860d0c2e079c15181308217042c0d441ab874211f41188ca505d6114478481aa8217042c244835b025e000c0f7435b8be60d6a1aec759056a51fa1adc35d06b6042c00183c10792375c34343c986aa106c21f85170791106e65f84bb17610f061ad810b00060f041ad800314f61a1a1e0c3c110e6203c5ff8ab919c50f061e08d1f08361afc5ff441b901a23e4ac287690ee232521e0c7f319c50d76085800306ba17cc1e041e9871207a21e0cb0f28820d546bb84bb17fd0d761ad80030be6199464a435b8216000c2f98d550dd60d5643c886f02690ad672a86ff21763b2a14bc41b1ad508ee5628ab9152107be2f9808a8217042c0f780030be612aa101c3692a3e44e20f7c10b0be607ba0f9c3591aa107be0018b0f027616420d4c003035104ce001813283d70e0c154867d108d07a614286c304760f420d5c7591e0e410c04d80f5268906a62f98dcc83330d6468b410b8006042c099c5f31b39042e2f9800328561372062c2630226058a017c11d26d61f22004d509237e530a003c8311571000e001806316f9000e031800303d2000ca6d8007005614f40178063018a080c22d863b045e164c0d5875713ee2d8c07b85bb2a1e1c5c37e85b30c8a002409940c5800e00ac01787870006116c31d80c50f0a11ec1178271298643ac549943105de3a4c8b985930eae2d8c2dd950f0f16548448f8396800f000ca6d810b000600bc513853d00c6001c0cc8cdb087e04ca0ccc063005e14f40858199087e03dc0d585f919a50666031802f0a7a000c513810b000e00260e68d951885001e101845b0c7611ec11785930eae27dc5b183a90332547ca878717138a1bec0d48369056a001c00481390a7504ce0998c45094e35ba099c46508c63112062c78508f608bc229813d07423b0c99281f311d601740f580c526960a5c01683cd05de0f02085d441005d03de21f843d195900be031800303de03dc01787c729b62fd2017c1ef005e018c07b8a9500562eb41b9835d000614045c984810c8a53f41328bd308be15d47c5835b17d903de03181ef000603dc3e394db1b8103de031802f005607bc32580030fa6131424086452162042c07b812b012a16141aa900b160e0dcc66c40f781ee2c22085c02f0006018c0f787d3098a120432282650d8253f4015810b06b614da085c02b0c5211944c586510bf217f4420810b1e262b84099869e821728c408544c580562a9ca778c1083df1e1c325802f005603ec0318bdb15ea331406c87d72a7100be0318003005e07a6a6d85470a7900be0318bf300061884240811d266e4cc4322853d00c618a40f494db1ade103c22f8a07131636e46a5802f06b507a629e84410c5218840018481023a4cdc0f781e92662018c232898b098a0d6c10144c586fe1312310c53d00c62fcc3e98c428a7b018c3c38d8e8a6f22fc463880f10f64b1c013840f1acd1316174939900da2ecc38c90d51cb2103c693435d887e11045d6426b960e41fc66c40f7a9de336a065cb4514fe53b458e40638196018c32280032b8e0252065c0f700c6032c13595f505972e343e38b7484d7032c00180630c8a571c015853d08f20d64325858501f6189c5c6956307a62e04299879f1c321a72065c64b00c603dc13585370056000c2c294db109a032c07d8f5d01ba1fe2164c37f273201b422c90e70cf509ae00180630c8a571c015864b0b0a14f41ac80fb0596052439b40f780c603dc29b800304d61b0454194ef2a122c7a135c02b1695052606e8f5c81ef03dc001806302561c649628101105a04d207bc56d059214dc031862701ee052441a843f162a0dcc4c38d7c8293189c9988101106a2c541b980dd06ba052207bc2c90a6e189c32888c710f6188407b843f04d60f242078af081ef188416486270ca2231c43d86eb117e203c8d587190a6e00ac03180030c9a436c5da89bb21220dac62f8eb119661d64262931f023e03da2ebc43f087a2b02164c537012a018c29b82c90bae190c06e827d117e225c73141f183e2290a321c53d15f1175e29e802b19950b2629b802b0c9603ec39582c901ba54e2164c72b0a6e00ac07d864b059256f45d542c98a6e00ac1ac8643089e000c881802b173209f445f880f06b200ac31382c90f9617e420c8caf09ce1da42eb47378bf2337a395c5370056189c32888bf101e209a326c02b1599131624083652a0210cc9b184c48c8717e46704621a9fa018a29bc0630c8a571c001435b8c8a08c42c986370eae1884a9685bb28fe1aac37e871683f7193409a41a7834e048a031c1fb00c62cc20fdc73700c62e340fd806300061f1c5ba844f22062cf20fdc0630c4e07ec1ad802b0fd61944463887b0a6e2ddc542872b169914de328802b0a6e000a1adc063171a018c32181fb00060d6c29bc8bd21564eb408088c710f611c45a58b7526b610fc1b5870f167a51645b443d38eea2d2a1adc0630c8622f447c8a790ed252b438c90ab275a04049e381bb118e21ec0fd80030c960ba41bf8c49273210b421285990a6e03c41e990dd06b619842c084d90bc9) (ReplayFast.packedGroup 6 0x93c0588383108e0aa486382d90cf20af408b828f0059049e184944108b2373c60182c92bfa120c0938c4f1af6536ca0783c91b96371c6168d58859351046018dcf08b2348ca07837d1b8e313c7fb881b101e28d4a22817f1ab231dc1e4411b8f92120408e81d503b60b22055c11b022e02ac01642958bb61b7a133d4090166430a0e9c48304cd07261bf82e90a71049e241837f05d211640e5811b0392049c8b98295056e1c940e941978bca1c240cb87ac86fb1164118837c861301bc6738dcf061257f42418c4f08c6536c34a86c91b9635ec60181cf27c6095a184cce71a460db417386bf1806037c3958d7b0776313c96288d9122e03fc08081bb0ed21dec38c920d06121cde4708d588e5746848bc885f189d1afe6738d2306da18ec99990eb2986432c35f81d1290a31ac62780d302fe35646bd85af0e0e1d14088840b1b96520440d8e868dfb02c41c181628d9308bc31d94c32196116c0e88c6b02e2064436446eb81325392364c73f11d51b060dd82208327064c0d0802c8d7f0744a4286bba41a45e2356d1790efe02f43cb465f8efe120c1bf82e91cae100c0608427074e1ab2133c2670c1a531c3e087230cbd14e604f85388d3f0304a634695a69e1dfc8bc86150c1a1c9439183a900ba1d540a287a68d0f0e243d04685a46a1e4a33ec60f0e2619843d2865f0e8519ae5f88ab88ad756e4894454d8c5614cc2b5854c8ccf1fa45ba4665844e500c2c695b88cc7111469b464d8c6216fa23fc47f1c99190e232880d101e0b44787462188520bbc54945b38b66137a300cab914ce20322fec39b1249093609c824c8bf31dac7ee45b981be4c3455c45a588c2102c1cd8b6f07d5153e31780df12f62ada17dc36d08160e6c17d43bba2fe2ae21bdc66319490b9607f891704620eea0a1c37f21b901be5c5806f02862c7c1ac8b8128262d7c227863327aa501c5b48b8711760ae66168b30828734f40a1869527c1050ea258b8d218a2d6c5a58b7d1dca50fc541406f80de2df45ba8b4b0572504c4ee8b5f16d2117c2058143163e0f4c55b880d06e60db48558a8316b64ffca6d8b311c9a2e1a0a1c9dd16d2504c5af8b4b08b6576ca4281431662547c2d78b5b170e0db402142b996962dd45be8b8d0f3e1194a098b5f06f62c7c1e995630c5e2034409880f113221cc15c8b5b05ce0db44bd83ea857342ac317822728262d7c232879f0c660ae45418373139e25ec20582e516d22cf42d28b3103e22e1c299854f10d21c1c2c68a3917011696154847b278e4eb40dd810129a6278c1b4842703050ae6a098b5f08ca1e7c9ff8b31278e4eb40dd81010b4a0dac59e82b92a3a2da215cd41316be3934205839b170e0ae46338b808b4b18bc55b897b08160b945b48b3d08030e0c48c437b8f3e2d2c5be95db18d6521459887550e2e1bfc1bd840716b50deeaed8b31045253ac5c0845b282618cca6194071d262e1c362858d08f624440e688231c9902a620580a8829b18bc9cf406f967a01bc22c863316fa2dd45ad9413076651943ab8b5f0f5a05ec3a28b810e261bbc0a68b1f28a2576c5418b3106f616e45c6437babb62cc4a288a8308b218cc3d6871307662df431f809d239a083a0a6c3bf16d201e604d879a80df2cf420082e908b2050c319837b00f22df45ba8b8d15061e7ca0994650eae2d7c3d6817b0e8a2e0438386ef0bf22c7c0a686bb166216945b48127053201bc36445a584522df431591cd0a663c7440d8855112e201409185a528c117e6315918888032cf422c86330f5a1c4c3d586a90e8a0dfc9ff945116ea2c7c5989413281e2d7c5c09445077e20345b490ab013611ec20045b3ab32151a093c2e908f6049a2c8c6ef24c1151e36a913306c514f629e80dd01b62c6229eca7301be29da066d0f31b6d0196242864700ca236492492c519de38ac73e80cd01fd05de46c84c3258a079c09c81770a1d14eea1893cb03ed14de05180090f9112a63e38d8e858717cc1614323a7721d9437f83cd064642ea1e2c5ef1b6d0b0e07a80031b7506fe177802c81eb03d400185f308b6503c34240f58be603d2085ccfb0062330207ac10b000603d429b81bf122e1da407f87190912022c8d08d77068a14ec5ff86270952355440682c3221a06ec1e28732837f03d408580030a6e1f1c2f98c4b037e14ee8798686837f12a440690ab221a42547fc81bf1aee45e43bf856d0e32000429985fd0ac2199c90991fc8a6f12242f984988a2f104421e848c89d7103c1f544dda15a0fae21f846114250df61f5848501fe245c46c837d1bda210c78444d7889a5032099c30715b503d607a944b026513069fd8c9481eb000c08585f30bf212641ac8dc28147130c26b811501461304041842701da04e407a9452894f20a4470447f9042240c746441b8ebe1e72085c003021617cc22d940f0d0d05460a890ea86b71de4902406588ae03c4032410b8006042c2f98bfe821711fc1ad810b0006129c8d085f3000e0d5420d44a78fa617cc41884a688ff000c085835b0be611fa262c4850cc61cca23fc62708fe131424291a107d60f242758bbf131633b223fc66908b20ccc2628231090a191c8d083c90cd611fc0c48fbc878f121411882e91de20dfc08e90cf0e660f1c1af44c597fe1f4c625441988321f2a25dca9715722b2a253cb951572304a1adc5f30006))) (q (ReplayFast.packedGroup 6 0x432ca5580ed01ce03f20bec17d034205f40ef80a5043503ce5a584610e4239643dc821314a100e633a841300722b943ac813b0bd62c2c0d295d3157500e6209813b0cea03cc678849b03560b9435a80392a5e33ec692876b0f8e139a079c0f3066a2f3c99985679ab60ddc6a443358882180c6ad80ff0e3219746a440f388c204ec24d81ab05ca0cd46028bf301e626ec3e386270c310cd619a90f3085717ac6e4433588821f1c19a856726aa35b2209c41315b6104c33a8ae529be2a6456688e108562c1a30cc76b09cd104e33a8619082633c237ec6290f8e11947894413a9be2f0c2448413011643cc364c5eb1a35104e31495f50826329c692952f0f8e3c4a30cc6750dfa18643e386c9179e4ccc6ad46c98cea1bf44e18cb28c331224364861901162f3ca61819f0e1717ac6a84619abea186237ec3710912537c07d86fd07262ed45f980dd1ead1bf6a6f80fb11c21c1c1b884890dbe0e4c66c914b1ead1b7e173871a8d9318a422086bf9282159a33cc75f13ce50e43ce8797074a507233ac48905862d7c5418b5b0e761d6433a82cb11c231ac24283c90e0e2c7c5be8031169519d62308a8309122df400187eb0c4e438c0458b1f26663e2c5c6843f0fb22d2c3b581ab16d118661668d5a8bb728c45794513aaba1f82201c04d008e058a1cfc11d0162296c2c086f50ede1e621cec1db25590cf62318e7285b30b8416c86f323dd04263cf846d05ce110c55c880d215623e443293c7275a0e641cf839d0376100c3b487bb0e3e1c7419e8108843302c40ee82190322066c28945b988da50ca2d7c2232a061e72017c4772c0e4b74214802e8a8f073c9c48e868843005400881fe8787056496243a382aa4b12078cfa504163c82027c0550999004e00989e4804b325c1e1804f040200941c487592ba6382436183a301e203bc87981b087870094a0c83c2835f00440d743c39b4235641e1804f082200943348201036610847d68d4f179913ae0f084ea8a73075c1b044eb83ae01b2132d38f053a0294111404f804a5064027417da9ea419c28740fd81c6183c306826504c610b408c850f01fa05f21e1d44100490c6e1e192e8861f110c173830e84f30294944410f8a8e4512084c2e708860d3c2dc93ad0e1609e408781090635129e221885529461fc2210c1b317f23eb2012c0251b424fec64b437586ea09021f8c44f293e1d6425343bd8ad205921b0c0b104410c467f592411fcd0c260e791c91c9900960128dbe856b0be443241458cee1c9430c40258912013c673843f004a300c55c80df101a204c407885b107e21cc18483611b9e1e7c23282b51af6103c55b83eb06d6348c08e8481077a35643ac919311c21834adb831104d21c5c0dd93e902890ef6113843f030e0ef215acce7004a300c244804f06120fc46ac84550eb20ad447043f18912013c55c880f10e610441f58c971a4602d40f88daf0bea372a1b0c489009e2ae44078873102620fc406885b01be10fc8d08361122e35ec1a28dcb0ed2103c0e283f122de35643ac83108613339c6018ab9101e21cc40690ab189e118c4b48dcb06c2373c1848ff9278e35ec0dd878529a6325a1b0cffd29b635ec2758d22804b339c21f8489009e080431d845b004a313ca6190eb2a1205fc06983611af631ac8c9940f0e8a35648df81230f9209bc6914361804a313c244804f014653f429c8dc6804b116c31d8489009e00946bd8ff9103631ac8c9940f10aa1d146ac86751b8d0096244804f08c6116c31d822f19ce10fca428c6b13ae464ca07951f0e8a35646e3817103161bfc0128d2308f623ac1cc84dd06d63afc1b040258912013c2d78dcf19ce1084012430b85ce1fcc43b830a8b5f116ca0794851b8e547c2d785398bde372a28bc60d04d1137620890d30a2d0a7e22d863b29160a7a210c36d19cd105620a94f4865310b421983a52a410c461cc842108aa0c443d4430f8e4246d2164c12304df0b9c1b68859107e09bc18742bd89ba3fda0a6c37f05d20534531404f809e36fa149c3832a39091e1bf82e90591053622b852701e2091c37e81910379049e0cd8248809f36840278c968237119446440ab81c60882027c1270f6201bc0a6804f0156046c62740ab8156510404f8c031af60ca46ac404f8526013c6278ce718065744ae387c92c0e2ae46e5860d037635ec406876b2326216c4598d58852702c40278ce718062ae440690ab0d824f1a027d0eb2986537c02786eb05350536037812708ca1ec43cf814d1a460a4c1c4872d0e42408424590108527348c673843f05ce0db415e8c0305260d3a15ed4df0b1e356429c8d7b081639ea0a6c0b10bb651041c48d23180618bc220931311fa203c0a682bd0479176e69183cb19cd163e29890ea8a73348c6738d590b4a35ea298c0b1094714c4110429588b20a520e4c4a30b1d027e3ac809f039214e4ae9454fa0ce072229cc02303250ef631780df2a56204442b87df08160e6c1de9221156d0ca63348dc708b230b41df8dcb0e8a0a52184c4650f3e339c6018d2305ce0db401882938a9e1c1c39b4127824e3682144c6f305120b8a096c45905d20ca486e84831de20a4c42787250e463adc309812c85931f24b038481023a07540ed802f00da1bf2055c37f0552431c0558298857b05fc069909328ed0a3e0c98222849f026401641178efe) (q (ReplayFast.packedGroup 6 0xb0c36182e30dea1454262808a85c70eb401886c30d8e000c36f92570c96161416182e326fa14242958b7a8dbf192c2c282c3191e2a0a363c2ad0dde0b82361c2c3167907b61c181ec8d6b12049b582608d430dcc62f467d8aea2aea2b8d1411c92011c860453da0864e02284c5710dd113162f585f116f10a2e14591bc8803047c0908f0c83db07b4a8e43d381f6032e065853d1eb906fe0df8bb2879f111c314823c83db0aa420081ed03ce0bbc1e7802c858b44641628362864719441e988be84ff1154191827e88e710cc1d084c4879f0a2c9e6899a8113120411888eb01120f3a162c35f21ce439436a89c484d70dfc17484512a35003603f800c835b2c5460294ef19d100c602e803900620b0c598835911c24bb43ac8449293e1284216847328d6410c0d6870d1bd64df4363826b1faa0b147928fc90a123f3a338c6710cda1e3a186c30d165503b637a82e28063017401882c301da024e2f58b8080630174085803908aa00c49768759092a11b416182cb0cce19f41d095ed079a05fc13b85eb1702024c9dc8eb50e0e0c2c58c467d8cce0b2c2368b1f0126110424988710c8742ac7268b6881270b2c049449585862cc2186cb651e322e0a018c45500ba042c01c92ed0eb20c3416187a90e0e00c4236826b04ae206c1e9c80f02f909ae0e78b6880632ca45938b2300622c5a127c1cf0399017602e824f283204ea127c10b007201740318c4b049e338c71d83d3161d093e6dd806380ba09ac085864300c650640154063849e018c24a94df0cfa23843ac87071c66337c2fb8cd121b2317a33eca991c762ed2321c26b00ba042c01c806329be093c47081d915561c1c5cb86b518290a560dd8db484d7000c14a805d021609ac256c4a107160f4a135c02b160e537c41b8bf31dda09ac40d43f1895a3012135c80f04d50a5601c8c42849f1d6414a83d28383029412741b983720882049c4ad16ed0176085803907e2017424c8d9d11c24bb46dd870717fe00c404e8ce280bb000c321846d1d8611543ac919311c2076404987ed18d61e7430986230e0e547c243884d0d42017417386ff08720e6433e87c70382370233ec2291b1e368c5f180df0f3e111c40a823e8c87177c3ac87ec87e3042c01c83f1011636746258dbb0c4e19f43ac94df17fe1104a0d8ce3013a3734321823f192a034c3f7467d85862e1a1f8c10b00720fc22d1c56d1919126e2b68bf287e30fc424d80030eb212543f6850b095a370408887008aa3110475a95bb092605fc2578871016642ac7c9821e8937310c9768b972836305404e837718a50fc661d8d8f0eb21fb421d8da285cb30ec1b68c14821733c4014c0390052042c93a82e507a74fec1f842e5983a0b9456d83070c523494653882b27590b969768bc2821752f4014c67500720f4c014809d02160b94683410b813a26dc60e8d0702162f0c692849b2bda05fc84b880d215623e484a8a790ba2347a24dccfb1e32347a085c09d136e024c5e184411a4a344c67d870f026902763ac91930792238493e860d085a1c4c33e809d0f2a1b2c3de4029a1e600e433a849b183a00a447087070eb2341c1728ca71786344c18687ed1572042c5f88d1e8053341c2a886c91a3e2f0c0498ca71a2633ec69280df0051024e3ac84550742548c3c28f8f20860f3404987988aa31d643f685508937537c33a43d380720f4c60e8d0708c62b6c5e183531a250f4e1e9849b0ce916868b48e4b1ba22a7ca0443d3a5da0d6c1c980fb1eae20645f98ca101b22b4a076c451281d00e601c80ed06df22ec683422d845a53d2076c03901da22ec69c42cd8aea2b920bbc36f1965003600692cb0f8903b60bb80ec82fb0f4c5be40ed80721b0c1668a5d01da368a07ecdf31ac103b639680d702fa03f40768be30c52089c2b387210f3e192c24c8d8b1b264c4c84585331206160443395e50b4616840d0908d29fe420a166c8bb0d8600e46d182cd0056022c87985678bd6365a166c6df06b60b3442588e10ace2be236fc8bb29be2f8a166c2cd15f11b0e01c82c314ba2dd22e4c5332a0a17242b046b586de1b7a33cc57b29d9159e17387070e35099e2f985eb170500e601c8cf10072099c2b395eb01fe245c6aa86d3241a28e438545678072159a30cc17f02aa086a133c03901d30b0c5af403981d200e430c867504ce154233ac2c316b518660be80028aa3346c2f58d1e81fb03f4228867885cb1f1c69241ababee36ea074c0e902ef0b9422a87590f52154407f406582ee0192079c36d176903a601c848901e603a43e390f31b9207642f5849881d303a40f7817d04ce37242f58dcc81d303cc0d580e9288205f4133833481d306ac23080e90eb218641b586c306ee323230cc4410c523ad44a7817f2bca12ba0d5d441035607a61618b1e835718a40d587590586000c5b48b871be623f459e880f03d103ce24480f329be18643e3884d11c230141a7c43f06da0b9c383834f1b811866a6f8619180a18640be80fd19d2506c6dc85eb1b79197621f836d267118660be80fd0796337c301c5eb19c503ce24480f308270b0c16540f381e607be1618b8c81e703cc3ac82c300062c7c0f782a721d61c1c0698b4b29ae2e1c4dd923b107503ce22083cb01e50cd65ff81a58bd62fea074c0e901de038c10e82210132064a07ece4b22d2430c0588dd081db) (ReplayFast.packedGroup 6 0xb043dc400f9b46341c113800f058323f466587411ac103f666387411abd003e07e800e84ef2f8c01c952f180a031c482887b04ee03ce0798bc284ef10f435b848e818f4c4c5e140899be63672014c3ad0112017403282c105c6031c2e3803900520b941469169277209dc383830b18750a3e8498ac6818f0eb403294df018e188c8c940c7818e0eb4044805d04eb17ac8798bfa818f0eb4044805d00520b0417185eb0be2019413a80c7139a57b40bf9499101e21cc3f98d9684eb1d6422a90f3232623843ce860d246a1f0c216946b20863b446c0941b1b49031e1718447075a022402e8029058217ac17382c708da08a403280c704ea27c414783990376095c40d90ab0fe221c43cf87f31b45031e0e380c71abd0b8e1d6808900ba17ac8798cde858f0224160835b0726405a160c3ad011201742e382ada326184c30688e10eb21e5c3ce956d246a2ccca8f87170cfe1bfc197878e851f02c4a89428b84ae11a46b04089875a01942d08088837f28dc55540c79e3217ac6cc4089875a0194a6f8089018e305413380c7037e2ed2142ccc70bd633220dfc3ad00ca06fc06390c519960a146748cc10c5211043168759075a019406380e1101a425c0bf83d10ca215a49be8cdf159a317c2fb80b121fe3342142c463075a019445e88bf2156203c12b826da8e6425a063c089018e2e5c04480c704ce09b4142828a851b311c2f58c4a85171d646298c43187e2ae44068c0f11f21bd427e42858bee311a136c0c70112431461d40c784ce031c1368bfb075a01940df843f0c4a30144dd870f0507126c328426d818e099c1d68065037e09b46b982831b9109b61d68065037e17dc1368283050906fe22a81bf2bd90a163ac8d651ada2ae463c880d0dea23e48c7879885071e7c3148463087e08a4070880d10e254aca4c952509260be40bf95e9073221b42118905104229e41f1909481c318a4387865108c60382136c0071b81031e1368bfb04da099c3128be3180a521c23880c7153109b61368d97290e2c2c33c8db684db18a413385eb29de09b4a43813f827e363a136cb15160e2c3c8c98ab90c1e1834580426789061d648c988e10c1a45343e14261895e0cb212ec25b19d108ee1368492846b20cc77f8c10818f15d40634203839e1ce20dfc3a1253e06fc0c9407780ee4e520dfc23505d5068616083628113022410195c681831f240ed81d52b8e185cb03811d0902029405880e304ba06fa044c3ad00ca02240d092c5023e04840c983d1018231943ce40c1875a019404480c1258906863a782848183047c090828e811312041d68065274a0eb4032845501820e840ee929f1caa471c17782b703260222060c0c1075a0194325875903420984880828b0b0a0a0c2bb83ad00ca440407d808b1eba0a0c2f885eb047626ba130c09501160eb403282750bd62fb432888bf101e0984133428b89023c444868542850702dc37a90ff0f3219c4268423b97da194445e88bf11f2203c11d8df302de36e486d8bfc84cf12ec582426197da194445e88bf11f2203c11d8df31925068632281df20ce0bf40d0944707a105be0b78d908477359c5ea90db1abd07b611d8af4818312049ee4065806207b4161826103da0eb4018813d06fe1b840f683ad00620b0c03281d301960304598413d827a0b0c0f683ad0062098627082cb09060f2209ec1ed075a00c413090cf027a187430983a9050509861618065075a00c40f6813b03a609846eb85eb0619098679381b11662194432188bc840b099c34441ed88aa1d643d48c6b0e0e0b0c5be8b4b1c662c7a060cb691e322e32047d185141901961d680310182023c03284810792104a060d0f325da0eb40188065058607b4165953503da0eb401882c300ca120416588e111b203fc40380c1167a48d42b842038c1a464a0f6c3ad282a00c20d8c6290c4e2c72032c455281e0192065c2c300062e1a032c0cb075a00c40f6837f023a06c40018481046211543ac820508720a2c1308065054e0f84101428b875a00c416180cb03da3c8c1bf8bed064507b60f6827f02750a163ae84c484ff0b0c04941ed8c9616141618f2705864bb41e941b1875a00c4065834d05e20ba4240842908661d6413f90bb0799032e1d68031019606c4240823105d21144748811d2c1219ec07790cf00060f1c1af86d70e4e3c2477883e109ed06c61d68031019604740d88a5700060a140f6848106be1b5c118845508720f8423982690e4e1834adb947e850b0eb401880cb0362047422a8e550d6906c61d6803105e2032c08e848103621d64765828d0e2e09fe219823128fe0a9c306827f04d106c60658759075a00c408e8481085210cc75982a727a614f428b40cb8d860eb4018848104620b8c06582e908a20a1486a90a5256a3a4491486f505b60ab433040cb85c60b0c001864b0b0a3c9c36183ad0062120420092b50eb20a2c0d880cb09020d7c48c8733058e044c1e841b18d860b8c1618f2708021d6414583ad0062120495a864b0b0a06c4065c11f23ca3c3406541b18d860eb4018848105c610043ac828b06ca0d7c87390e5058e54841e88455054e1b140d844c5818203fa200c2e305861b0c1d680310eb20a2c20092c5098910062008a83169653bc58f44c5875a00c417886c30eb23b2c17182c705aa0d8c39386d30f310b8e1d680310006))))) (q (q (q (ReplayFast.packedGroup 6 0xa840178223021a05fc17780d106be034c1c18c7b173e189c2228240858b37cc481886f11fa203c0148039001e0b1409a8cac858b2f3c153cab91a9109be2e3826f04f60a9c07e8cfc854f581c6be427b801a0f5c13d8d151952189c1ac94831a122f14a97840b01be544213dc3d70c9600bc13d8ccd03f6336a13dc00f180a0f5c325802f04f6368c4398586805f030408e8481070a4b7401782c502d2058c214839f25a2530213dc80f15723702137c00d005200e46a58cb5001e189c1ac8bd11a76037c13d8134849b34245d08d208237164c20a4059887a046a006c00d26660164126826f0e92372202cc00d049a00e41378059161a2b54989890510f623f441e872108de1e7c56590eb01a622ec57b872d06b60e4c32e87e11daa0ebc6b5424d80b20934006426f80b200342f584ab04e253d2126c029019f120411894c32a1243ac067845b01f20bbc34c42199176368a019c477089a00cca8485a70a1e0e7202cc219065e086400685eb00b222ec6ce4219801a049c007803900b210f4a97824d043233846518cdd19a632f4989876b0d620e6c205811b11fe0ce41f74219801e086468d424d801a0164301800d0bd6086400780591a3d08660078039024e530c875817f01a607340f8c2e706da10f4205826f0fc2048c4398745107a45741534127801e3ffc261847d0c1a08644718427074e0932007d5c70f920474306861703b6075409c82a3024e00b2006c1f1001a0c3445d8cc6801b003c01c843d03e2003417c8acb175e328c31486be801f0bac0f8800f0c0e331c186c00d03e20be658582f1a9de2fea175c1f1001e00342aa8b0b17f6337c3148f1308be35ca0f8c00f2bea00340f842b591762f8a0d4c0291965003e0d4800f056a53bc66f42b5801e003458541a997f6003e0068625001e06a415a9445101e22fc2f58697174228c457c42b5856a00a45d08adf05c753bc65542b580520ad42f594ef19610ad62f58b0e83e317ac34b41a9801e089c312800d091206a401c9445101a203c47c88bf0bd6022c0f8879f08ca561432887b90ed2476c2c5855310d107c601c9445101e22fc0c68625146212242778afb1d6906a60078625001a0ad40ee81a903e25114406880f11f222fcac286510ed2534c33e41f18c4a00a417c86fd0aea1f643b494d318ad06a631280290352203c45f8a31091217ac04581f115790ad631282e3056a511440788bf012a194215ac4650c4a00a417c8f131965009e232879f0882089c45e88bf118e23e4407887b2b0a08fc013935b07b60ad2171c625005206a44078873117e0b1c2c385da858f00a457394ef196906a6a228ae7139632d2007c1a9001e003416388bb05b30d345f242c791762a420d4c00f045a00e421e84890c4a00340d49293136508b62308465178906a654d8a8b07962a32007d5d1001a1204175400d83520034244832e801b003c0d495eb1b8608b40d4800f1b2e57f401c88d92bd600340dd8ee11a36089c6b98cdf06da169449c85cd1d1108b65fd81a9801e06a445d95fd0072511440788731dc257ac2f582f11b3906a600795eb0bd62ffa007c1a9001e03f623e82e2801f003c0d4822d1176089c01c82c705b2366407e8d0085b353cc22e81df29ea00e4186832d08160b62196d4f3085a077ca7a862921ae05fca5b836504350c361138d1d19c235d41b685a51d6a186473c42c78072089c1868d991a020b1c663430d844e0c346e28d7119ba0bec68b430d9b9209dc16cccbd079633d213bcdf3213e161a116c00f17f506a600780290902574406087c9023a581c0dd81db03aa06a43148277070a08b40b481630ad2034c32888a90c1509de3148029045a0b646b88db319ba364c2d4827685b318a411882d91b320cb46c442d98c5200a416c83350ca215a41868164866b22f445f88f9101e37cc9cf8cbd01be359a16ccce11aea36e422f827788162a92116cd291aa635346a1846b0ed615b427341a997922ff45ea8bf707361dac8d983f308160a845ee8ba3070a0b62007c22d04ee22ec01c9445101e21cc40688f9066a003c0ef94f529fa00e42c381a928f61da44f9822106cb029428743358072511440785eb10e617dc00782f103ba0d8411080b3190d0bc62c38cf70fe632fa13bc8bb045a17ac13b8bdf177e30041e58bb0845b1894060811d066a08b41c282f102d251142b49084845b0cd4ae896070c4a00a411683650bd60dd41ccc83128890dd6014800719610d9631285eb1b7a35146b4818d17b10cd6ae88334869b2eac85a8bba865f22ec6cb432d844e00a46998cc701be17c46c080b3065a3404358830f020253dc6af432d888a581c6af8df311fa203c1ba432386da046e205811a85e311dc1188029064600e2116c5eb1b461e7c197822d29ee53f40808d8b0d62340a116c029065a089c178834d199208b464e434d8dce089ca01880d102e23e43db87b90ed21e7c6cf89110b16476a178cd5d198a0bc467f432f80520cb411395d11b16332406f94030a661a72196c0392ba234d2191c0c10f9204741c281db03aa058c186d3a704450c2e5d6822d17610be60148ae485e31d044dc42eb8bd64f740454277a9fa09da171d4f703ba0d8411088e3014a0e9c28740fd81fa26e2163cd93061e357a007c00f29fa0b062b38d9c801f00e41138d07001e53cc22e8da30e42) (q (ReplayFast.packedGroup 6 0x380409f828e8297003460a413f8be2022a09bc117000e0404090813708c6096440d90ab10e2052c314813f1c25052e4078ab90fe6344a09bc10108c609648558871103618a47098137027f15b466c4137901e00a425782a70b0e0ad434a82c48243045c00681ad1829045e00381010052045c09b846304b242ac4388bcf087a124c5da83731531045e09b80070202118c12c8821120642ac4388029179e10f42c3849301e62e94090811713750486231849301e60dac4dd8c0501fb52b438c82f6800f003400380fd0fae04fc3148651117e203c0f6907f024237d4662413f81f62a445d58b9117b6037487640fd800e03f4006813f0c52025432888bd117e42ac407826d212904fe314814b2ab6421454340fd826e04fc07e8a8a829708d40a5413f8aea192c2c28ea2824300a417140fd8a022a62070c39b262a3932013c16f10623642003c007004e18a409f8cca816b2ae46c74027800e2f8a005c00d1875001e13d800b004e18a40038ca707823362003c27b0016009c0e380071a25009e5e181c71769002e13d80fd005204840058cb319b2009c67180b519d20abc0fd8cc0816b00a465980e1198207940d14027805232cc2f880a919a2330405a8c5e8017009c0058283059a1104231840b0e722a940dd894d1b750a0e00582c7056a0a0c14984e90e5d0a0e2318dbb05063732163c463081603845528dc0804f00a42f8802701520b1c166c69505690b1e01485f1004e02a4149c293058b0ad423180b50aa20dac646860119310ad66b6883105d90a4e2318da71b623594141cb2f06d61802013cd491a822ae44068c73215602d4013412184f600a45da8bcf17e6048409a427b801a30545cb81ad98862ae440788bf0465068e1498c5e81fb03f46cb875100522f8c0d1880f117e035c32841a3834606b2137d0ab11f212f49e342038782042a070c4410b0e038443841998816080a07ec19901fa002c1378cd90732337a137c19901fa002c231827b1b6e506c5528c911a36102c1378d73022e372213dcbed01fa002c2319445031a20344078eb5215621cc45f836d212a161c32881bb026a168c68982931ad9002e014800b026a352207ecbb517da03f4090828284df18a423181c71a3609bc438854110f109be231935b0b0e0dac6488d7317c210cc48c423d848635f405a8c98801711043148029117a22fc855880f212a08f40dd817f001631ca126c3f11785048623188bd118e42ac43d90950b0e4d6c0dd8120833300340148c23033204da119c1351885066662394450bee203c4398c150332161c6078c2f016a30fa116c2e5183908660d18cc7035b511465541a395720f3c6c4818d1a6106663f98c1c826f00345cb412181e62e9414989ba823f51146cb40c7836e08cc2db40279c9a34b2006c0c7004e00bc00640c783320484006811f011a009c0d181370096031c2e041a38242003408f810c83334b1401340c7817a03fa013c8bb001a031c013808b0b2600a432586370eae27dc2c280950b76068c0ca8c070a3a3f9401c839306b641c41db906a8293067c31c91d90b7a1d6c91240c7801a520c45d8027012a192c2c280fb018e0524a7687cd1eb905260638629004e02543258585035a093432881dd117e3f4c40785d103da1f6458a40c7801a009c04a864b0b0a2a640a48be3018e18dc10c89bb03ba3ffc30a82210f12066210cc27701f9052607d8bb702922fd2063c03904320d6c21e822d092621c447c80c71809093657894ef198106b612681ad0aea18a4a768651118e21ec2c38cca835b09340d6827715f109363148029058e11ac3b582cd09cd090605b86f505be445c296421985b22a420ccc4f7032a087207ec029179d00be07f8e610df628e2013c02711b24b1408a80e3014a12143239249021a0032013c027005e0304660402f804e00bc00680c101fa0d646b040fd818203f467d941b1ad903f600680c12b8e1f2408e86150c1a185c0ed87570b7e16ec0bf808d096a425c177881301a2226439e8d6c8183581c07e402f805e03f44dd402fac0e26ea013c00d04820864013802f06b2046c664402f805e0934205832d19c500be00685231762289c185827a804f090410c824d08d600341378227004e00bc060874111fa1edc3b4941f06b23672060c59f02360664681402f87ae192c513802f1b39009e314822708d6102c19682fb2a222a9401380d31a1e194408e80c1077909be120800d0a4609bc1ac811b17bd09be1208219049a0034205826f0a2609ea137c52304dd09ee291811b177d09be5138bfe849b003429180290072289c5e583751a890866120800d0432046c6724219801a090415a82c5043200a4120826f04f6289c12642c5801a090415a802904de117c2058aa51b7a289c1508d14856b148c600811b87b2046a137c039144e355a120c00d0a460904199803904de37cc47e8901120a1f7443d82b5058a161c45d8cc50e4215b42e442c586b209dc5d542b5801a148c1208467066600e41cd826f1be623f43cf8d6b044e110c19182b484df00341208333007209bc66d835903f63332137c00d048209bc10cc33300720864150c227081639fc2d2426f8a463012120c26f1be6241443d82c50b0e0dbc162839b1be623fc42e88fd101e1dac1eb800d0b8e192c24095c70f92047400780c10c2e06ec0ed88b307e6) (ReplayFast.packedGroup 6 0x4b141d181150232043202bc0070156091c61d80ab00ae001c05682470466311c45f880f288a303c04f8c2280af07b4003845916c61c1c31b83b30eae02cc056824705d218a411988bf118e203c44b887b273e425c069817f064e17042df8057096a165c2ca81bd2a42072c0b3842d185e15a44f3858728c230820f6c0ad03da001c1238c470bee30fa0f6c4af000e0ba431481b702fe55ba0dbc4590eae1f3c2e040ab815606dc61d81e3815a18a40038233117e203c607939f212e034c0bf8687184651143348c46836f0df400340c79a1a17dc68d40ab815a001c05583ad0052031a055c0ad0156031e61d8629183a20bc62981e3235502ae06380b321ee02ac0608d8f1b46035c0568d07036e07b439088fd12021f742e48d9c840723f448087dd0b9102ae05980ab015a22fc407909702fe5792063c0ad046e001c063864b0b0212bc0fd40c7882a53d4063859b06c907ee396904514c217c453541b78dce34242338d62818f1054a7994f50c8a046c0db860f0c36166c212842f0232031c03682b083db1ee43db8d9f26261dac67940ab815a18a400386510ad205a40b5811501de02aa0f1c56d1885071e3908d06836f077c10d408781c6021a09ac6290ce504b66c48d5f1b2614cc71e40fd88de1e7c19b40ad800e5064003944117c604b45cb80fd000e02b40e98bc304e62fca056cc05049a10f45f98135117a02b462489ba825b001c5f9812d06fa3012096c007048e0ddc5e140fd825a2f3c5f980fd000e0dfc002835d180a26ec78c8bff0a9e26ec78c8bff03921fd2096c00700522e5a002c37f090606dc778812d037a1c1c38a8329000a4332013c6ed004d06fe2348546826311144224023826214da00dc01b004506e6791806e8017118c00541b781de09aa0d8c1a90361018e2e38062803308c400c41ab8eee1662018c3ad006101961d6806480bb0eb402e41a984020b0a0a5c12f0609032623383ec815b1f1c387402380460a8a014c2470071003605690b70059001e0038359001a337c0648625001a001c01495fb02960974566414b801a032401480072bf61134a068cd919d210ec6534029801a189406481a9000e00a49ee8475029606ac0db81b90c0a15f466841b98bee327a0dbc5f7158d052e00393dd08ba512c22793d527f631845cc94450282203481385f703764ebc11080b3197103260a5800d801a032401480070c96051426d400d801a0bc400680c91615003600680c9000e00a40d5c145089e4f749ea865b08ea02dc87a86f5212616bc16f8ba9236d0516227829f21d6523ca4293d50cb611d47388240801b032400685f7028a001cafd8625034630fc12d8242834717dc5814145800e003406485f70bd62c0c0a28479187e0d1c121414597d21a0ca7640f78372088a064c0c9000e12849fd94c321d60fa414d815b02be08840f1807f0a523212064c0c9000e4fec64840c98bee03dc064800727ba4fec22e8c891b6a06ec5d28141aab2511207bc007001a4fec60740c9800e00a49fd8c7280a357940598ba9044205cc0ff40278f021e6a003c051000e009c87580d30c4e035ca4286510e0e575a05ace11297e16e2028cd8f004f05140a0843d01ee03242318051016a231c43d8587004e124a05ac6270ca215ec5664027918e21ec45e88f9028210f407b80c900a2001c014835b01f2009c05a8ace828b014466c41418052014465940f7800e530c875829b0132532407b856d000e032407b862721d6530c14d80990ca222f485586c1212903de00390eb0052032402880f7195a33540cc8cbb0a62316a064c14b00a303240d181410052001c02883e715ca0f9c1aa87f30b0e2b6c55d868f039903260d1814100a2001c00680c9036e05142d6843f03560d5411d41ab8b5a1e14a6985e9035506de0068c0e8193001c028800d0346050401481e508b618ec1178a93298643ac0648035087211740d5c355037d050602880070e62001c02881410b6a06aa0d6c9d7299d06ae285957f160d05060038051001a068c55381ab02821cc435e41aba9b6533c29a8c1882832a9c0a08c448347001c2da8050828b0dcc5554051800e53ac02840fd8c4e080a028c051000e00a407e80f921d65214069870712ae347a07ec007005203e42f594850e0e43ac06989571a3503e631d845b0f561d543a5822f0d2a120c0a28eaf006a530a028c051001a14046298465146e21e4437827d1885014607e808b034606ac003819f08b61d5c5b189770b821c1c06986ab00a2255c38b80f923721bec37f8b151e322b6c578847b2a0213d41b441ab801a2aaa0d1c0fd011604862f58b0a822f167475040fd81fa520c00340fd81fa001ca6190eb0536045c2f38dcd035610fc38781cd0a62325208bc09908563c6425181cc81fb003414640b588c600a42eb88bd118e1c3c43d8ac309260dac1688a67157d009e231849306d61de462f8ce901fa3302005c47108da3422003c1210c52089c08b8007020200a400580d71bba194448d841f08e211a445e88bf004e44344078219016a331465b853304aa0abc40285d3199105be08594451a01002e08b800a827f088409bc173036d04865f18117800e040408b81370242118c31682591036203c09f8ab9160d04fe08b8121000e04042318259215621c440d880f212e05fc316813700522b042c38ac3155e))) (q (ReplayFast.packedGroup 6 0x31ac354800f28821c5c33f863b255e4414a25822f0b8e192ca41803303221674349400f802e104ca75800f002e00c4a2081d10105005ea20800f2906537c0e8808318d652143a580172986064487585c70b3a091438387450c96192401c81270ace1f1c6be809f1b81020ea61817f290a43ac069870718d61d1499986bb0146073405581cf0106352405a810a8157307460a80891845028e61d8d8f0126093c05a409fa98605fc87580d3034d024e2f58d00811310f487594c301a605fc164408382463af47264077822204b2007c00f290a31ac354845b090608bc97688b703a61d2c75789d72aa245e4a5094c280b30534a6f80f8806b14cca6a8895092100a60a494d8801f5214635845b0c7606a400784d7045e171c32582cb04961d2c0e894c3002e064408b400f89ae003cafe841280470c3c5a540078046001c0d4802906b2024a014c0070195008e0d4800716ea001c03281a916be001c0d48b7d000e000c0d48b870046001c21e81a9033206e43138023000e00a421e8463035237743289581020222f41b590ab212a06ec5b4951d167900a6003802303522df413986748047001c24a8029000e008c03284770146127a014c02301121282011c00703522cc404f8029000e019400181a9023a571c3068617003637643e495fd090208bc22d94c30046002401a805900ed00a604f9333000e06a4014809f0156020a04fc00703522cc40038065035202bc5af800703522dd4003800303522e1c04f80bd000e06a40be880f10e6161c8d08b68817b027c08e800703522e340be8277101a2da447c81eb1679027e08e84810462001c001837f017a027c39940bda7f20dfc240811d05d20d7c36b87190462001c0d88003035211640e5809f04d206e489c860d23562d8c3d78745033902be0d4800700522dd400381a9087a02bc0d886750cce11840dc8f8a815f0df405e40a382a24ab41ac80088113512c00381a900060e1404440598706028c5af836b16762cfc59b80591669020e00381a90052001c018800303523a4c87594c3288202bc0418b86815f116c23e86c525be5212041c0030352192c05785eb040a10f45ab8b4706462d9203bc08311d601dc872871716c502f600381a90006022605e81ef170e001c0d481b9163e02245be40bd800e19d2055c007187202b40518003035243aca6180d302fe02ac5ac8b4903e22d9a055c007187202b405181a901562e32056c1a916e902ae5ad866700b22da204fc2e903960dea044c72104064c4a014c03100722c92003c007283200a2043c82f1839015e2fb8d96805302f401480ad0c52015c06b8651117e203c0558007010e0dfc11b81d301121bc43708d61052a3c7a044c029015a18a402b80d70ca222fc40788bd11f202ac003808706fe31246cb8d61288a02240e4809f1a7102f6003808703a6015c05580bd1b0e17dc6cc40bd805202b4314805701ae194445e88f92156001c043837f08e2139c4fe93c718921da489981bb1ac2179404440ab815a18a402b80d70ca222fc44b880f010e001c22c81d316c61d5c38380ab1b22518425a8e4b0b82156469d40ab800e11645b18087005202b43148651117a23e485580ab05d20dfc02b847109ce04d462493c70ed210b46b081bb0e9a02242f284d90cc102ae056862900ae12e432888bf101e001c043837f28120ba431481b702fe508c69c408780ae02ac06b80ad00ae00a43148651117a22fc855880f010d02ae3348006810f3fdc0b7406d9b9206346ad40578052015c003806d06fe02ac2b484af0166168c37a8ad72a52021c155852f22361df409580bd0f3102ae003806d09060ba41bf80ad0c52192c7098651020222f445f946f2156203c84a939f212e06ec069817f06a216040b380b10132197c8ef406d88c602b4220800708b2503c03680ab06d63ad4249887121563fdc085818d1a3502ae056862901fa03b4328406d8c96098202bc00700da0dfc02b8029015a18a405580b301fa19442b480c681fb22f445f90ab101e425484b81bb02fe0d42055c06d0052001c174837f015a18a432584590b0212bc7098651020222fc0e5880f273e425c069817f02860c9c0b380b1013202945d98c77289901b602b802908c602b403680ab01db12bc0598569000e031e2d18087851203b487f828709a101b605686290ca222f445f90ab101e425484b81bb02fe0d4405686290ca222fc407939f01a6231c43d917d212e22f485595bb06d6384c080864b0b02059c058806d1fee042a036c441044e06341d88c9301fa31a202bc029010e015c2b48463015a001c22c8b6313ee1d4c38a871302fe065405985c3212e3ad4806880d06d601b485589f480af02b431480570ca1021e0148057015a18a43288463010e02ae1b58550810f12bc05985690b461bd417091190a5d015e003845916c61d5c05688bd117e42ac4079095212e06ec0bf85c1043e0d4413c402980ae00a422980068053015c0f1800706fe02ac05980c700524b1446c95eb0786045408c808729f60154af240298182001c01480ad08820dfc1b5952f1d6a124c0c6887111f2346c9898dc8818f0dac06380c10689031e08d80b3015a18a400394e31d6a15a40bf821b03b60754a7d806d098e143c0b240ab800e02b41bf836b0c52192c2c084af0156031c23094e28157001c1bf811b03f6) (q (ReplayFast.packedGroup 6 0x10f41ad8acd091a577c205871922f22bc202cd44b075a02f400280c12bea022c8d09333090a03fc48b864704623984017870300b2024e22c8ca51b1a280202cc059012503062ba80050c9616140a540bda896001457c40ad998226ec4e18cfa815701c40fb40a384520382044c39b08d20c2202cc5c70bd60a144e18bdc804f24e4773840b001e24e443885cf0fc5003e21e939c800b00149fd8027000a003c250838500ba31ca013c0270006001401384a100b24f7422e88bb106e303c5d2808902c2088411181bb02fe1dcc12b4089800a009c25080592856113c9ea9195174a22ec607883727ba11741ac84e50112508c40690ab04ae028c1ef8c788147193c7fd4089831a324202cd50921d6039c0ad8356804f001400784c08017111c31380df047e204c44c8817044e028a002c00500161f1c01380592ad64bb447081d900a23704036c7071c66213202cc00b004e00143e380590c6e1d5c51c859327de436464c405980161f1c0138dc1082601642ef80050b6a01440448d251b9251142fb88111b62215c1d6806d1932436430f823c81131f1c7fb83bb103621344078669288a372202cc005004e002c3e381df06c23262013c005001e536ca6795f500ba1c64013810b184657c46a44027800a0d9c212940f085a06ac00594db2bea1774a678719001e01743be8ffd00b202240dd80c1004e05046db95f11a35009ea0780bd185e311c1df85f70e8a30fc3d486e30f25002e013800b1a724bb45f18227000a07644268057815e363a013c00b000a003ca6d805d1a71002e05584130156002c3348d9724fa02b45f18d8f000a15b406395d105d2177ca22880d2156443402b802702f6183c30686110a66032438485e10b86134c38987050ac103260dd81e50515031e0558d8f018e177c6d183e51a0d031e0058669000a077c6da8056801702ac0568be31b1e0014426800b2ba2177c11480af9572204c44c881701be02bc71988031b2d02be6d1879f0145002e055884d015a363c5f180af0bbe2ae440690ab001609640888d06815f00140ef8361190102b62da80048157001404481bb06ce1094a07845d2bea01645f18c3b0282365a044c367085a06ac212877d299e065c38487550f55016631d8dd903590016007849900b2355402e92ed11c200145ff87071b7638cc6714059801e12640558dbb00b203d45c3405980b22ffc0448d1f03a657f434a8ce3094a35dc719839b08161c1c55b8a39060204c46e1408980b22ffc0448ce306fa19a462585e31b850226230836d156e102c6bb8ee10776312a02cc0590c7631aca428dd91a3e07443a286bb19c602246bb40ab801e3672051c69b1221008e243831a801f008ca15800e806355ac69c400f8062028c3348a390e0e2134007805101561f1c7198dc0815700c4051866914721c1c426800f00a238cc6c740a38062019202bc0571b0901962e380c90581014660287c717c500c6018802300a20194afe80a30d5a02ac61181d3018d02ae2418e4b22d2201c48686b30d3d019603280e88147014401880230b8e57f40e98695051a099c06340518062003c13a8bce8063008ca1580232bfa00c434a81d3014617ac02840a383a61a543ab8a390e0e028c0568769015633047198d6c8157171c7268fdd015502b60e986852aa1028e60a8e33188501462e38d73051a337c3358db680630eb4011800f2bfa50ac5cb8be30d2a02d45f9849b13761da42998e4d2aa2207c38c87dd28d9008e02880310146008c5af85ef03e5008e051844f27aa028c1ac81a9001e014405680af044e028c5b48b5b171a2e0415c8929004502be58f85ef17f5014605193df01464fec00785c7015e00e41ac84ad03e601442f68d40815f22ec5d28359181e32446168c78815b512c051c0a3001e02b40f48413006202bc8d091790e3203a42ee862901962d6caab8c1c819706a424a95f116f902be018827f0cd202bc06585f316b5032e334844101962d7c6118d2d1966103c1b6833c819719a40d4849516d2199c02140af80720d140d48b5b16d2199c5a5896316f902b605680a381461f1c0578d250196003c3e38c050cd228e41a7884c819702bc05180c98f8e10aa063cd491a5a19ac65940af814602bc77091790efe1c64a9b80c70196032436440cba69e18348bc817b0d965552064c5eb2bde337a063c5c7051903065e18b972be22fca057c0a3001e02bc31b90f30cd21d5c51c940f005e547c21285dd241a1f0c3df86150ed24fbc2df90d902fe02d484b880d2156303c726962d04b102d64dd8b971fba2f3a057c0a3001e171c05781a5018202d404e828d0e1617ac6b98db70086102c1cd81112be20cec0df40c1983a33ec0858c2d1a3502f622085dd185e311c1168c230816545205ac5c7051a17ac66f83bb1b6d02be01c891711b20df43b481bb015e17ac68d8d730542337a057c9bb01e624e2051c0af1b46341c0518c3b07ca12a2051c0a301823582057c0a31ac2341c0078be30b8e3b8461d80ab1fed028e0078be30b8e028c61d8e4d0157206c4078d8f15720b043348cca8147003c5f18d070072028c6d182270e420c3c746884d11fa19a4407811e8147171c01782c0813f108409b40839c9a073c114843d0086102c1cd80c880f74fd42a64033a54a451c00bc07b02c5003e00781a9002e4fec59e4017a90a) (ReplayFast.packedGroup 6 0x9c49e582b3005e0e5a006c069213a149c075801d001900be23d82a9016e1bd41b492cb0ab500aeaee901a800f000c673400580725314002800719e100664df8d2c800f00e400c94c5000d006601c841d007252bc31a94c50056115c84e8051092e115c31a822f1736521496f8018805700ac0178039000a11bca6290eb0cb2034c2b4835b18460c1caff40518c6a01a40f0822100e610143c1817a805700bc01c94af298a0014612802b1a7500be01c94af298a00145739483083a43ac3cf8ae31546521432c80d30b1a1c1c0178ae08073000c002803105e6008a018c0031ab10016002841d001e001420e802380062c42002c005183a008ca578d250f3e116c9ed80d3290652143838d1b0b1a1964689802f8ad218ac48440238006348a002c45b000a122401393db004600bc3d8803106e2521489195d92c2204a441783071f3500c60118aaa805f00140138023295e314a011c45b27b6034ca4182290056008c3cf94850e0e19642b48b0b160e16347b2402b88b64f6c244810306e252148918ef48047530c22d93db091208bc0158c6b290a52bc011402b88b60d0c58a402780062c44007c00301a900160078005075a001e35c8006800b003c0028003089a03540018ad915524f544df8aee801f00140078c3b21d6520ca618191290a4b7c891870718d6034ca84845b0f620eb411780272bb21d2ca1a9611003204a4148800d01d60d6c0e38f9a804f1e7c57b8af50b1a18ac32c8569121100669e09346800b001400c4007a8f2001a002d479000900660078dd51b45003e0018da0800b1ae41d695fb000a001e0a29434800b000c06a8b12800700143258585012a000c8254005800e000e0018027001e00149768030800b000c013800f000a00643e387fb2ad6014447086290882370438387108033000c0158027001e177c01c84811a72464c3ac88e108261834308802f24fa00641748ef11dde0e9417e80bb2a42038c19080d0805f009c0078be30006363c69c806d11c1003e0158003001e4ccc3f2400f801e23843ac809d005e453407f402f801e1d643f690f300560a32007c02b00060014325800f184600e40e9857500ad00ae0138003000a00ac02c802f0f8e55ac87992ed027a37046e4805121b620342fb90ab01c23262017c00300b200ac0138d390c9600bc8798d9700ba363c9768be301b60014470875908aa08a42c280af1eba213466b832124fa0c9419483cc80bb17ac02e40598056009c056402f804e0c4a015c02b0aea00ba015c0050c9600bc01592ed013a015e07d80592a7100ae0178251000600140158bcf075602f2015c003005635242318353005d00ae0138003005e094400280c11a62074c1d58cab01ba00aa017c027000a003c9768759013a1fb4017808a8057001432582f510a1009e01393e7004e000c03192750559009e01388bb0006308a013c005004e04ec2f5800303e5009e007802b08ea523c02b8027101a42ac00194bb1ab5015e001847903e617ac6aa402b8056000c074402b8056003c001810b02ee0d64002814521d6034c2bb8a528057003c001810b1dda206c407802780062f3ca7c8cb2801f000c0028ae48007000c0138005001e213401584990cd217ac06b400f804e000c2098027000603242ef82f50c960eb400280c7001e0144067839306b616142ba900a801f003c3e38227004e000c02b400f818e53e44078873004e000c06485df1b460dcc0078d7d03ba11f46e0857b04be040499b849910120192065c6d1080903263258003000a032c22d940f01ae032407987c707d217dc0768d8481e7009c32580c90196116ca0780d7000a0fa42fb8db101db02dc3a340d78006009c6cb87c71b91032e063802700060144a7c880d2156032c2fb80c901c21f1c9e380d71b0903866d18db1212a035e05b86c08197031c013800300a253e440690ab1dda203c43980c901961f1c9d693c71a0e365c08081bb281e54c4212842904420b5c167835e81973bb46d18d251b920dcc84a940f001e06ec21389e31af90326013800319321f1c64040c78006009c056c0051015002e9ef8cc0800706a400580ad000617ac5c340ad86b2002c5c0409383162fea005c3ad000a192c227800b01261ae431d88bb27ba128423a8e0f028a15dc2c48ea50455024e862800b000a024c1ac88bb17f62f0c5cb8bf31c7617ac09d8bb48127002c00283591176024c05680c701923052063d445101a42ac77680c9194d02b668d8db71bea1a2c40640938126270c60e4093a9f2203485580051dda024c09993ac8127009c692400b800a0d6405683ad0016128470781450345002e0028359015a2a6404984e1018e2c1c07d80df0c9602542c28e1d0015024e0028a9906b202b404980c7019317ac09d40c7800a2b32049c005004e22ec1ac80ad288a203485587d101262c1a056c0051615024e3cf800a801f102c007408986820222013d44b000a192c01394db03a60eac04580fb012a16140178f5d00b3452c5f980d919b100be0028acd15322c1c71987070bd628e45854027800a512c06395f5011603fc38c89170ed246842428647046200bc02c83ad1cc21c0c04a80930d02009c05640c7805e02f6002864b0ec500bea2580bd000a57d4045802f024102f60028aab000a0164a2580bd027619a409040bd95b63fdc855887108c2)))) (q (q (ReplayFast.packedGroup 6 0x27200cc0230c6600a401c8b1500322bc457c840b0bfa027200cc065153200e458a8029045224dc00c8b0b281e19a42138425159a2c1c4138109101a2aec56d90ab1226278a00cc0230c66019454c8039162a00a4a22880d21564f1c9d681bb020202245668abb01462b6ca6982a90032278a051c039162a101c57c408982f60ecc33b8783019601e2032c04300ae2a0a01ccaf90052008c0328b0f13ba536c578840b0112008c1b3842529b62b6c31f863300fa1eb41d98569007101960328af881132b3457c82bd15b501960218a83000a2a64011863f005227745788fdd185a1da458587c1084a503a021c043161e17bc58585f515762c0c02ec75721b1010ea1e80228073008c31f8713160e06141074029804a504c011400ba82653ac0da4007800e002c20e8c148017001c014800b01462d2a015c1010376534c1ff8019884e060c0fa400b98be010c0148bb50016332c2208ce300322b3401c802b1982393440d880f0f96336201ccacd04a2329c1ad92988057001c4ee8ce92172010c0058ccb19c600e4668914709aa00ac02e40438016332c671800706d6019400c8393011200940218cc1007250d2044d413000d00660058ccb0052006400340658016332c0148007072e0066a0980588017002c6718029176a001ca1f8acd003233a425080a90f3e001c22280650112317a00cc0070c7e52f44ee93fd003233046168cde8147028c054d413004900a66718029000a2d2ca7580a88053001c6718659005215fc5a585f519a100a60038ce3000a18d432c86570afe18540148cd10bda337a056c43518cd028e5da80a3000e3054056863128ba33a4238949119c6555c3178cd8815b2ed400380a3182a061c1d682010366337ca2285ef0bf620346718cd1215602b47fc8cc0815b27743c28ce9278e06ec91880f10e12146c32a40a3800e02b40518cdf0bf6585466840ad8c824ff445d80a9287a022a054c5ef19bd028e32093fc8143053c07b409da80e2c3a044c387070202247bc8d3d2b16113c69293d519f650f468f876b0e960004a8f878e81130e04044944b1a4902261c087b10e5900c62ab903c804b00c431980251562308a012c09d15ca009469c8f1d013a2b940128d3901122f3c2b2881a813b00c404e8b5f0142355432c857f0bea3502050cb5f006252446a880310cb215fc2fd8d40813b009469c8089006250f402c402580620064a1f8ae48007000c012406f800601ba04ac0031b7d006600c944b1ab500660448bcf08e202546aa8e651036203c1538cb30896138400c4095800650f46ac40898006356431a940701122d7c6aa845b281e17bc6a840898006356404480031ab208a43cf80951aaa520c87594851a92354406987070a6618ac2c686590ad24d6204ac0032c423562044d4af1ab500669ea801919e1020ea03805880fb18cc329407b8c6605ea036c483276d01a635395e0809b4084a03804d0cb215fc85984df1f02157c80d40658ed611b4051808908fd016600180251baa00d600f8633083a196432b857f0c2a00d4032805900d237346ad8dc11b9236c433284d51d1101a632c857f0f3e01a46258c43188e1994611406980d236ec6d58dc301be01ec55c406980d2369c2f68db680d31e7c113862f1572203485593c703760d840348665192101a61a48d5080b32ffc5f585ed17f5007e02c8227003e18cc32c86570ad215fc30a803500da33946ab8dbd1b5a371422c850d0c5e12dca2287ad1d0a01a2036c79f0c66196432b86150afe00d42b4822719c635546dd8dc308b218bca2287ad00d3203440987070a9501969ec9147254a1b62031c0b102ba525a02ed0410b9e173490e93c6803f016431986590cae15fc30a8035003e37242f68db0803f18cc32c857f0cae185401a805d044e1e7c031801f19b218bc2998cdf29aa212201ac75727de28e200fc6590afe15a4319841d0cd211643d68707003e01941bf85b3006a310c2fc8d6c806b1e7c113862f00d218bc3cf822700da135401a95dd0bfa35ca036cda9185a3592032c79f00ca310c68980831ad90196113862f0f3e14cc03285d500d1019668680351a35007e31984590f5a1c1c0bd86770cb215fc334850d28ca49f42b4841d0136007c03c91470dde1b441328405250613ac193837f02c201948b18da680cb18bc3cf82270a660194034cc3f006a311a032c5d522c63432031c6590afe01740318cd109aa410426f94270d9e1e6a031c6590afe15a4319841d0cd2116403187ad0e0e019461f8c471886089c317803480cb02a46b985ed1ac9018e319817b0cee19642bf86690a1a519422c927d0136007c03c91470dde1b441328405250613ac19381611e82322202eccb31a8219a42f68d5080b310745ff8b97045218cc32c85690afe30145da8bf317d61e7c22c86690f5a2fec383862b0069015e0178005095618eca038022805f00142559621001d009e89883ea800b0014a59800d804e00340289435000a171ca4190eb290a275c138802f2796547c1cb81a080a3009ca1a80692256028431a817b07d20afa017d093016e1bd40cd8191044200bc0ff80bb274500be03e807f0ab5003601386352bb2196430a800d033e44aca6c85bd0052088c84993cb260d003601380050c6a50d40068621005d00e615480b724121bd42d7402f800a11ec2e390eb13ae) (q (ReplayFast.packedGroup 6 0x504c031402f805e474c037402f80060194037801300fa195c32084590f5603b42bf80eb02ae00aca28809103f201840bc9469005e10bc03882cf289101c602f85f5031100be032801300fa11643d687150062057421b832705aa00ba030c07100c103b60018065002611642bf80eb02ae01f42de87290f6a186c021806f0122474a075c04b012902460389203246607da009c459281e000ca28845901ca19040748013282604fc04840e9844607f40374053a11213b484040138062014c009840281cb000c03e86568137086c04d40e3802a007405f40e1810e070c5354013806203bc8b08012812b4a2404a84cc81bf18cc00740dd89aa00aa06ccf6f01b23dac1808f7481b30bfc181906481af12fc01540d5896e00aa067c0db2a650336a1a800e819750fc007402b801e375401540c99262003a015cdb10056003a063d3eb001d02a620e800e80a31964007402b8c6601440379407005501469f58da9287a17bc6d5402b8f6200aca428c6b00a2547c3a590eb0cb250d40ae84a31aca1e3c000876b1b5500ae3198ab10152020c0158c3e81531ec40638633156202a461940c7894234f4ac593df286a0e34018951f0eaa1bdc19840a9a7d636a4a1a865917d6089c06394450151031e3cf880d102e42ac9e381bb27ae35fc76b8d82805700ac00c40c389923e5c061409b814601ba01bc6170cad00be3cd91d301360fdc1fd8f0880571224097802b018e00bca75806f1b5217bc01b40c7a826009421e84631a6e2faa01bc037011500be097802e806f160c01b4051a8a20142061c755259d030631e800e817b4ffc007403d8afe00f2056c2cf06c5003e0078003003102861058fcc81230244037409da7fa06ca048c1b303f900f601e80b3014205a203ec6330005018625880be804700940c3802280bf017c7df85051f89017e27c84ed1f81016e109901a807b02cc2bf816a806f18f403e403180060dfc1c48031006e00c438c893d0ef601ea01bd5a118d900c619f809d07120dfc018902f205619bc0b0857f24823cb48168511191100c632c803d0afe00c41e1837f0cde05841c4812f02be056401b85050712322201bd2411e663d7c7c4850724823ccc02d82f5006e1524826831f18b20c4201ec03106fe04bc822816102be05642bf83c31e6a3d8c7c6850700b60bd401b854920aa0c7c02f40379a16044461e403186fe1cb404e80ad205e00f4018904502c220e2018ce9507120dfc17a812f00623cd4281803720022684a4d83f507f240f418a806100bf31647f54037806e0bd402f809118b21f9c7f5910b063a0c7c7b1958f20a900c6097815b02aa00c201ec09d06fe1cb481780ad05ea3f5c810812f04123cd40b0815b02aa4114018cf631f1a00f42a280c301ca1fdc441928f209e4bdc01840bb838e368a057cf3504163f5a04ec6590afe0584056809d0146089402a84cd0d4a1e7204ec57f22b6057c0b080ad28a2027405792890996133431886af0cae18542df952d0df211441e640af80aa07f2056c09d00dd028e0788211040e3c9204ec38b08a6000ca288082812b1abc15240838c66504c0414093987600342998be30c5e36746838da3067e1752032c6590005013661a8d9119fe362c4df8d5c80870264052815d02ae1b940e0400d8056363c22780950c6600340379407281e0f146dd402b808636ec0158bf3001a01bca7583c480870254015962117e500ae04a943d005500e6a0986330b2602b2015c0391886118c015403980723704232802b9b760034037802b00320254a0980250086336406c83730099010e006806f0cd20f1201ccdbb001a01bc0158019012a277448b8d6d0ed207142f78db70c6200e4012893906e6243c66c4039801a01bc6dd85ef019900ae04a802b0afe369c006806f0bf617d46db94911b7500ae0158dc1012a00e431891ad188601f404a800d00de18f46dd81c329d2207442e94eb281e19a43ab9413084e3364ab38025080e54fc6898d6d13c6323201cc00d00de02546db80390c7a17bc6dd403980fa0252015cdd50129003604a80a9075a003404a943d1b1e00ac9ef8d6c805736ec01588bb188500ae04a943f000a2fcc616840c801b0094015803917e6003420580431ad900ae04a8019005e2fcc032942d1886118c0068c8d012636dca22880d21563bb412c8d1302020a640154093812a27746e0809d1a260dc4049409d8cd200aa049c79f08c6089c682881b0cd220f466c80d9052d01966b6840b001900e6012823700b2003420580391ad900ae66c8441012a27746e08465046e04bc06c837301f60134037942d188600ac646404d888215e2015c0950c6627746e0800d0056206c4079445047236dc1dc83b52a621d5c7b882d31ed900ae154847b278e00ac9d64043807236ec002858f191900e604a81e50f0a548c384921b0caa146c397400d812a18cca038dbb012a107462180431b1e118c01c80251baa00345f9803500323c7440d90ab101e21c4a2289cf1b6e19a466c400d8c66375400681d1288243aca61948522720132021c095083a310c01c802527be512ca1e8d6d1b8217f46dd4039a8260252014d4c500dd008e04980248033008c319801915622aaa00cc023287a008c3198b0f00320d6401180431506517458a879f00722a640148229161651142c6881712222c1a01cc635000a) (ReplayFast.packedGroup 6 0x29405980b126f64a0c20280d103ae0702007c123001d00a6014800e811b02340074027804e003a061c0c3001d04ceab4800e803f007c007405380a6003a03ec07d001d0246048800e82631934007412fa8c6003a04ec09d001d00e601c800e8107020c00740938126003a036c06d001d04b6aec800e825724f40074127a502003a090d611001d046eac5800e822f34f4007410fa822003a085c631001d03ee31f800e81db190400740678cae003a01bc0b3014a00dc03380eb8216406a072c9e101d50366080929680cf00dc05980a501620044033815d01ca40247ad80d901fa000c98d8fe305fe317a06cc37922b60364075c32b18bd0396007815d014a02cc058937b002203b407280eb21520de4631915b099a18c47f389e106561abc00f818120a103ae00780fd01f600a42af902e80cf003c00891cf0236019c81b80e52055019e0758067205100de00780b3014a02c404c8659001e00449bd815d12fe44cc271810f020200dc01089e106563152085c0ed01ca4064958901e8203000ca8f40d58d9e44cc1ea836281a7034c0a990ea81a7034c0ae90ea81a7003c008816301a602f461d8229001a14cc2bf8569001e18d4a2e8da30f3e003406a94eb1b2d035600786350c5603541ee858d280e009a07bd455001d039e7e685cf2035035e03a92ca819714b406b406580aa019204fd09d001d025636a8017a28a004403a801680cb3c9410680a080ab021410a80a08017003c097810128f2530ca8490eb2862002a00dc01b0381012637a8116808751d4aa681f680531b2c37b93f72ada00a201bc4e30cda4a9403a804927920a7405f9067006e010a016c10b005603bc8144029927a01b43374027804e576c6254027810200a4a1f8d9d0c6a3764671843f295e373423894eb1b861e7c1008025082243aca61845b1d2631aca4281d101a61d14383817100ca009c37f81cd1a3e11ec3624029970e00a4a5786351bb243aca61950929060a7c1f480e7001a064414d8dc303825854a4281d113ae035438384df0256025453586eb252d004604f80c9002202a4016807100aa032c2ae812106d62ffc55b800c8023032c00884110221032e01680cb00e2367204fc00f2c2a00b40388dc300c2004202dc911001900d6a48800e806301fc8e281fc805f016c7d8402d8102003c016802f002217bc0658d96805f015401a801100620dac08f802f0679015600794a521d500d60548035188e17bc0084035801e00b6b0a80c68023003c037809f005a00d4028857f02c2056490d801100a9025606b9289024d01560658063001e375402a8c0d0186035a02ac47b00aa035c26680f701290156a13928727b21022008c011228e035c02a80e8806b014400780cb0afe0564abc806308f627749fb834b06d20adc49586f70d464b3a016c081001e027c4ee806f013e04b4058800f217214e490d80e9006a04e40cd93db005a10a432c8159006e0342096c0b1243614e485c8383001e02a406585a7012504ae83d80ef1e7d049e09380ed018a3d12061d3eb0185049e7a580ef210d027e007943d013e01ba091c19123d903de21490e506d1027e00780a901021964b0a816102be4fac11080e921d6027a046d0a9011a03da090c03100e2001a08fc441087e2ed208ec0ed1e5d03d607a8f3282374e2c854816a823310949154117816e43643cd8221031e1dba08ac5cf1f9504460408024819f1c1c06740f581ea3cb2086c1051875042e79780e51e59001600284aa80830104640410993c2001a083c6a11901040e02a85fe807b15fc007401f807a007a050c0a11e55040631a8005280e12aa07ccc0b156631c407c8b9c81ff4a9407ec0fd2072039481640fd81da03d481440fb9f0a03947c140f981b604142b781470ffa1ffc855880f0832399207bc04b099618c493f40378c2200da015c507005503d6282802a81e717d401540f18bda00aa077c4fb005503b627c802a81d713cc01540e589da00aa062c5110055014eb0a80528177057c8fa4039a9d600e2040d413001d01f631a91ed008e23d200ec01d035d01ee25891d080ef0d640454071a87a003a033c4ff005501961cd82291ff2062c40d84a709b9018e1c78031072901862fd802a80a705cc0298063042e0184a10841b1a21018e3ce876d031e1e6a030cbc12c4252540fc4053a18a014a02fc105020e3022029c6ed0dea128403d8390809b15cc015403ba65200aa00fd15b11aa459c2d88767099a1e248614013801e1b74040863d2235000e00180650afe004c00f943d254900be2088024803f0194009815702ba000c018802f00a6007c320922f08fa031200fc459281e00bc00980531bb6000c0328dd508b215fc075815702ba032c015856928a201f401882f501ca185c3c687ad0f56017c05880990086064c9c7816d02ea018c00f842f05d202ec15d961107fe013403884b71ee641b47d0906920f6418c01d929a80bf000c0179451282606ca029c00300fa501a017c003287a03b400180650026375422c857f01d6055c065802b0ad2514403e82f50f5a1eac32b86170c8200bc10080b1008608740eb806105d20c5c4cd96111cce007c05d804d00be1e440298071096e41dc7d0906920f6418c7e183b500ce48f2038cd0100ee30da02fc05f18fa2e7c0c68c6e80c300bc0098065000601f422c87ad0062))) (q (ReplayFast.packedGroup 6 0x1bc00d81fd0006006c07b8429084a18341248319001e002400980c101da4bdc06b8075002a02e49bc83690726539a00dc0030012004c03780c101da03ec3488eab238a446c9659147024a1bb4a42950921d6014405d84170a360b741b180af01c200d47e5400f80120304007801b0d22446c88e8761228d006e004806f0182183418c8249005a028c95292f72b52146c2788798801f002403780c101da06cc8e9818f27b2247c01c81fc801301bc004800f0102006c635801d8366474a00dc0810012003c03791d30366000c060808b00123ebc3c8806f23a6003c014876d010243ac01e803e801f002403780550056586c040800300de00248e994eb003a171402e910880130024007801b000603b403780c10116183430a801f00f61d7c96d879d0a3e03ca00fc003018203b430a95e303fa1484052401b801e03b400480c1096201bc00f875f23a2006a00fc003018203b430a81311bb6007c39a400f81da002406084b100de4304007801b800603b4060808f005e3ecc00d82130aae3e0200dc5571eed003e00480c101da12c4860806f03fa000c06080ed03f2003c004808f00de022c01c852521b21e6c1fe83fb0f0617bc001879b0ed24a34060808b01da03ec3068c47010205ec3aa94e706d60e4c4e283690e3200846d18d530822006a016c003018203b429d400f8006030407684b1014a00b4267800e80130204a758008807b000c04f860d010253aca42817b1c1e1a3420b859105b500e60018c83015500d60208003003100ce000806e802b0054022807c805303f4014810301fa42fc3ce40298006022c079806e802f000408640118442004400b80ed2b85005e0388003010a014401480b70a36000404580e7002e015c0008c8101be020407c840b00660e5c0448c788067122c08a95dc802f41042e78fda8023000c06f8067024201c400b80a902520004031808b0022479c039401180221e6a00bc0b701990006028803309420dac00b8001010a15a4a25844f1176127422e8475025200d4396896b00be021c7c64035802e1284038811706f20b5c05b80fe8067005c0008018802f00cc01a8071002d00d601a80390f2e088c1108053254e00b201cc791023500d601a851900a100d636780711e520882019c22300a60882013c027095500ae00180a1005200ac28d80e7026601da015c01f203900a600180cc8047008c7a8402188e23464259401b823e0cf42f78c46802f1e6c3ce9427011a032a008d2151f5d000e028803d0186006c0018033007a005c01486f3002200b40ab82cf0232025a001c01b0066008401e8017003600cc03880070d96000c01a8011005a01a44f04021802e048401e812d00e200a40018021006a0044195828105aa016404e80e88037006c00b4003802e00f40088101241a44e4241806d000648d4a9d80df030610a401993b52ae1008608780a9187615a40068533002e1c6401e80711b3a03742b0889d045200846d1872d0f3e11c4a0b80d30b962f8c3178804804303240788d96803700d401e8094802f005c01e80c2802f006c00b80470065005e01a803d002d006e01086db007a44cc3368047003600ac01984c9009e1334093804b013100ce01e80fc805700f40109133008e1b6c336802b099203f2015c03d2266006c0938033021603b401e815704c602cc0488015099a1ca2010c011007200ac0ab80208057011c336803d005600ce03580ca805700d4008866d007a00cc023803d0056132402789f68073011c01c8035002200f400d8071006500e60808047006a00f4008803902ae024c8ad82dd01c900e6008836300de00f403080f31a3600e468f4047808e1b44008804d02ae0d8c3778073804231b2026c0470cda00f4035803d0d9e00b2023c04701f604ac3e18791084a04ba023c073002200d401e86f70d4a011c0b1933b0059011e01e80730dee1a8c00880350f461a9c35280472ac24bdc0ab803d01b200d4008800101c601347a38108809b01f46888021009901ce023807302ae02c405382cf25ee01bc087803d002200846838081004a10440754073806a00440b1933b0de600f4016806b809e03a2023c035002200f4062804700e6035405e809b00de01ac041409b8de6080401684c9009e133404d89f7096101ce00881570159011e008803d01aa1bdc35280c700220d8c01e86f70d4600d43d186a70d4a03640b18073006a00f40088001017e011c4f085c10b56337a063c03d02ae00b2062c10f1b46034c3cf8be3021e003401e800300e202040638ccb1b3a00943328d96806b031401a815d007a00b49a6822100ca01ba062c03502ba024e01e802a806b00f401a815d0126057401e935f006a3ccc0779038806b4e2c01a8430812f000c04b80df0f5902ce6ed8113008e11f40f3853e814b12c48ab40998962026a015c0f5018a00ac8164093818a0472046d2a7044501362d58d1a806f013400c401f801a15bc00c401b8002003e06180ca8003014404c80b3006e03048a386170c1a185405880a526f60574000800f003e094c04680fc801f057405280b301624dec007801a803f000401b955f013202cc060914701da03ec30680110126016400f80fc800302c401b80a501664dec06080fb0c2e00a409186f70da21b34068801106c600840008c991a3e1dac67d41238d4655b43cb40d182ba) (q (ReplayFast.packedGroup 4 0x1c013803300ee020400e400780060064002803301e600141ac8003000a002c0608033000203b400381f900a6010c9ea9493001a112c8a58022800f001402884a100160dac2b48033000203b48e980550366112424e85ef08ba25ac6234005801a000c00480ed000e03ec629879f010200940608005172e30ec00c808b01b6436c0078813188e22640678a38801f089c2c6856a800f000c0608009000a03ec00380191b46301423184411a6e0032003c0030032001c00480ed001e005ca148769002254dc6cb401180060024060808b000a004c5f1400f801e000c060808b0b1a11c43cf801080270204012944504de2032008c2291cca208c02d400f8006001c0608009000a003c5fd85010cd22ed2007c11108e2198c0064007801e04142388e65103e200400881070182001c72d800c8023000c08284711cca206c407881f0fba00440608009000a022c076860d010205ec93e95f90e26009400686ed2a8637d403c87b3016a2f8a008c0030182022c06e80370ac614cc006400f820a11c4732881f0fba20743ed8003001201442b480c10116012406e803b0ac61ecc30485d903760042004c00f001203043068615002656a43ea4013801201bc06080ed00620192007c08100de003c0d991d30012030403f818f27b2446c376879a801f) (ReplayFast.packedGroup 0 0x2037c0334001800a113c9ea800301da001400080c103f2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40899 : (runProg 6 (evenMask 217) (s40899,get4 s40899 0) p40899).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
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
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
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
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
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
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [12, 60] 1 0 (by decide))
  have Z5899 := (m.poolC false [17] [12, 60] 1 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [12, 60] 1 0 (by decide))
  have Z5923 := (m.poolC false [39] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [60] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6069 := (m.poolC false [5, 39] [12] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 15] [60] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [12] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [12] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [60] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6477 := (m.poolC false [23, 54] [12] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6671 := (m.poolC false [51, 63] [60] 0 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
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
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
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
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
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
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h20 h39 h44 h47 h56 h80 h92 h102 h103 h108 h120 h124 h126 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s40899 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3395,(R (R Z7419 u16 16) u80 80),(R u1 Z3 1)⟩,⟨Z565,Z4452,Z565,Z565⟩,⟨(R Z1408 u92 92),Z5182,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R (R u44 Z2267 44) u60 60),(R Z6026 u128 128),(R (R u44 Z2267 44) u60 60),(R (R u44 Z2267 44) u60 60)⟩⟩,⟨⟨(R u65 Z130 65),Z3633,Z7764,(R u65 Z130 65)⟩,⟨(R Z907 u20 20),Z4744,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u93 Z1593 93),(R (R (R Z5369 u20 20) u56 56) u120 120),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2516 113),(R (R Z6309 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z300,Z3884,Z300,Z300⟩,⟨Z1108,Z4862,Z1108,Z1108⟩,⟨Z1830,Z5535,Z1830,Z1830⟩,⟨(R u113 Z2719 113),Z6590,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z460,Z4167,Z460,Z460⟩,⟨Z1232,(R (R Z5038 u56 56) u120 120),Z1232,Z1232⟩,⟨(R (R (R Z2077 u102 102) u103 103) u120 120),Z5710,(R (R (R Z2077 u102 102) u103 103) u120 120),(R (R (R Z2077 u102 102) u103 103) u120 120)⟩,⟨(R u124 Z3033 124),(R (R (R Z7071 u16 16) u80 80) u92 92),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3465,(R (R (R Z7440 u16 16) u80 80) u92 92),(R u65 Z27 65)⟩,⟨(R (R (R Z616 u80 80) u92 92) u108 108),(R (R Z4537 u56 56) u120 120),(R (R (R Z616 u80 80) u92 92) u108 108),(R (R (R Z616 u80 80) u92 92) u108 108)⟩,⟨(R u29 Z1477 29),(R Z5238 u102 102),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R (R u109 Z2328 109) u125 125),Z6082,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩⟩,⟨⟨Z176,Z3688,Z176,Z176⟩,⟨Z936,Z4770,Z936,Z936⟩,⟨(R (R (R Z1657 u80 80) u92 92) u128 128),(R Z5422 u102 102),(R (R (R Z1657 u80 80) u92 92) u128 128),(R (R (R Z1657 u80 80) u92 92) u128 128)⟩,⟨(R u113 Z2549 113),Z6350,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z343,Z4007,Z343,Z343⟩,⟨Z1137,Z4920,Z1137,Z1137⟩,⟨Z1857,Z5576,Z1857,Z1857⟩,⟨(R u39 Z2807 39),(R (R Z6749 u16 16) u80 80),(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨Z499,(R Z4256 u20 20),Z499,Z499⟩,⟨(R u93 Z1281 93),(R (R Z5079 u20 20) u102 102),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u44 Z2138 44),(R (R Z5743 u56 56) u120 120),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u45 (R u29 Z3124 29) 45),Z7133,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3536,(R (R (R Z7460 u16 16) u80 80) u128 128),(R u1 Z44 1)⟩,⟨Z696,(R Z4595 u102 102),Z696,Z696⟩,⟨(R u29 Z1503 29),(R Z5278 u102 102),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2412 109),Z6146,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z194,Z3761,Z194,Z194⟩,⟨Z986,Z4800,Z986,Z986⟩,⟨Z1735,(R (R Z5450 u56 56) u120 120),Z1735,Z1735⟩,⟨(R u49 Z2587 49),Z6430,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z369,Z4050,Z369,Z369⟩,⟨Z1161,Z4953,Z1161,Z1161⟩,⟨Z1931,(R (R Z5613 u56 56) u120 120),Z1931,Z1931⟩,⟨(R u113 Z2934 113),(R Z6847 u128 128),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z518,Z4319,Z518,Z518⟩,⟨Z1341,Z5110,Z1341,Z1341⟩,⟨(R Z2186 u108 108),(R (R (R Z5813 u56 56) u102 102) u120 120),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R (R Z3260 u125 125) u128 128),Z7251,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3582,Z7503,(R u1 Z92 1)⟩,⟨(R Z771 u80 80),(R (R Z4680 u56 56) u120 120),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1555 29),(R Z5326 u20 20),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2492 49),Z6238,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z268,Z3823,Z268,Z268⟩,⟨(R Z1040 u92 92),(R Z4829 u102 102),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨(R Z1813 u103 103),Z5493,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R (R Z2649 u56 56) u60 60),(R Z6502 u92 92),(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨Z398,Z4123,Z398,Z398⟩,⟨Z1196,Z4990,Z1196,Z1196⟩,⟨(R (R u39 Z1998 39) u47 47),(R (R Z5659 u56 56) u120 120),(R (R u39 Z1998 39) u47 47),(R (R u39 Z1998 39) u47 47)⟩,⟨(R u126 Z2989 126),(R (R Z6941 u16 16) u80 80),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨Z546,Z4378,Z546,Z546⟩,⟨Z1369,Z5143,Z1369,Z1369⟩,⟨(R Z2237 u108 108),Z5958,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3339,(R (R Z7399 u16 16) u80 80),Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3422,(R (R Z7425 u16 16) u80 80),(R u1 Z10 1)⟩,⟨Z573,Z4475,Z573,Z573⟩,⟨Z1412,(R Z5194 u20 20),Z1412,Z1412⟩,⟨(R u45 Z2306 45),Z6038,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z148,Z3641,Z7792,Z148⟩,⟨Z922,(R Z4752 u20 20),Z922,Z922⟩,⟨Z1606,(R (R (R Z5378 u20 20) u56 56) u120 120),Z1606,Z1606⟩,⟨(R u113 Z2521 113),(R (R Z6315 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z314,Z3974,Z314,Z314⟩,⟨Z1116,(R Z4875 u102 102),Z1116,Z1116⟩,⟨Z1834,Z5541,Z1834,Z1834⟩,⟨Z2744,Z6610,Z2744,Z2744⟩⟩,⟨⟨Z472,Z4196,Z472,Z472⟩,⟨Z1239,Z5046,Z1239,Z1239⟩,⟨(R (R Z2082 u102 102) u120 120),(R Z5718 u102 102),(R (R Z2082 u102 102) u120 120),(R (R Z2082 u102 102) u120 120)⟩,⟨Z3038,(R (R Z7076 u16 16) u80 80),Z3038,Z3038⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3491,(R (R Z7444 u16 16) u80 80),(R u65 Z31 65)⟩,⟨(R u45 (R u29 Z634 29) 45),Z4550,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1486 93),Z5251,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2333 45),(R Z6098 u128 128),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z180,Z3719,Z180,Z180⟩,⟨Z967,Z4779,Z967,Z967⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5430,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2553 113),Z6366,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z350 u103 103),(R Z4013 u102 102),(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1143,(R Z4928 u102 102),Z1143,Z1143⟩,⟨(R Z1866 u108 108),Z5591,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R Z2835 u120 120),(R (R Z6781 u16 16) u80 80),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z503,(R Z4265 u20 20),Z503,Z503⟩,⟨(R u93 Z1293 93),Z5089,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u44 Z2151 44),(R (R Z5770 u56 56) u120 120),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R (R u126 (R Z3206 u125 125) 126) u128 128),(R (R Z7189 u16 16) u80 80),(R (R u126 (R Z3206 u125 125) 126) u128 128),(R (R u126 (R Z3206 u125 125) 126) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3542,(R (R Z7466 u16 16) u80 80),(R u65 Z64 65)⟩,⟨(R Z719 u80 80),(R (R (R Z4607 u56 56) u102 102) u120 120),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1527 93),Z5298,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R Z2433 u103 103),Z6162,(R Z2433 u103 103),(R Z2433 u103 103)⟩⟩,⟨⟨(R u65 Z226 65),Z3765,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1019,(R Z4804 u102 102),Z1019,Z1019⟩,⟨(R Z1759 u102 102),Z5458,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u49 Z2591 49),(R Z6450 u92 92),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z377 u16 16),Z4070,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1172,Z4960,Z1172,Z1172⟩,⟨Z1943,(R (R (R Z5621 u56 56) u102 102) u120 120),Z1943,Z1943⟩,⟨(R (R Z2968 u60 60) u62 62),Z6857,(R (R Z2968 u60 60) u62 62),(R (R Z2968 u60 60) u62 62)⟩⟩,⟨⟨Z525,Z4331,Z525,Z525⟩,⟨Z1353,Z5120,Z1353,Z1353⟩,⟨(R u44 Z2191 44),(R (R Z5849 u56 56) u120 120),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R (R (R Z3290 u56 56) u60 60) u62 62),(R (R Z7294 u16 16) u80 80),(R (R (R Z3290 u56 56) u60 60) u62 62),(R (R (R Z3290 u56 56) u60 60) u62 62)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3594,Z7593,(R u1 Z102 1)⟩,⟨Z776,(R (R Z4695 u56 56) u120 120),Z776,Z776⟩,⟨(R u29 Z1565 29),(R Z5333 u20 20),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2497 49),Z6258,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z276,Z3852,Z276,Z276⟩,⟨(R u93 Z1070 93),Z4839,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1818,(R (R Z5505 u56 56) u120 120),Z1818,Z1818⟩,⟨(R (R (R Z2653 u20 20) u56 56) u60 60),Z6538,(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R (R Z2653 u20 20) u56 56) u60 60)⟩⟩,⟨⟨(R Z404 u80 80),Z4134,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1200,(R (R Z4998 u56 56) u120 120),Z1200,Z1200⟩,⟨Z2030,(R Z5674 u102 102),Z2030,Z2030⟩,⟨Z2999,(R (R (R Z6945 u16 16) u80 80) u128 128),Z2999,Z2999⟩⟩,⟨⟨Z551,(R Z4388 u102 102),Z551,Z551⟩,⟨Z1377,Z5151,Z1377,Z1377⟩,⟨Z2241,Z5974,Z2241,Z2241⟩,⟨Z3353,(R (R Z7406 u16 16) u80 80),Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3454,(R (R Z7430 u16 16) u80 80),(R u65 Z19 65)⟩,⟨(R u44 Z580 44),(R (R Z4499 u56 56) u120 120),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨Z1425,(R Z5213 u102 102),Z1425,Z1425⟩,⟨(R u109 Z2315 109),Z6054,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨(R Z164 u20 20),Z3649,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z926,Z4757,Z926,Z926⟩,⟨(R Z1629 u16 16),(R (R (R Z5399 u20 20) u56 56) u120 120),(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u49 Z2525 49),(R (R Z6326 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u39 Z320 39),Z3980,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1120,(R (R Z4894 u56 56) u120 120),Z1120,Z1120⟩,⟨(R u44 Z1838 44),(R Z5554 u102 102),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R (R Z2760 u56 56) u62 62),Z6658,(R (R Z2760 u56 56) u62 62),(R (R Z2760 u56 56) u62 62)⟩⟩,⟨⟨Z486,Z4227,Z486,Z486⟩,⟨(R Z1250 u120 120),Z5062,(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨(R u45 Z2090 45),(R Z5724 u102 102),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u124 Z3080 124),(R (R Z7080 u16 16) u80 80),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3498,(R (R Z7450 u16 16) u80 80),(R u1 Z36 1)⟩,⟨(R u109 (R u93 Z660 93) 109),(R Z4556 u102 102),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1491 93),Z5257,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2356 109),(R (R Z6111 u16 16) u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z184,Z3733,Z184,Z184⟩,⟨Z971,(R Z4785 u20 20),Z971,Z971⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5437,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2557 113),Z6390,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z354,Z4026,Z354,Z354⟩,⟨Z1147,(R (R Z4933 u56 56) u120 120),Z1147,Z1147⟩,⟨(R Z1870 u108 108),(R Z5599 u102 102),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R Z2839 u103 103),(R (R Z6785 u16 16) u80 80),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z507,(R Z4288 u20 20),Z507,Z507⟩,⟨Z1310,Z5096,Z1310,Z1310⟩,⟨Z2170,(R (R Z5785 u56 56) u120 120),Z2170,Z2170⟩,⟨Z3211,(R (R Z7193 u16 16) u80 80),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3547,(R (R Z7476 u16 16) u80 80),(R u65 Z68 65)⟩,⟨Z724,Z4652,Z724,Z724⟩,⟨(R u93 Z1531 93),Z5306,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R (R Z2459 u16 16) u47 47),Z6186,(R (R Z2459 u16 16) u47 47),(R (R Z2459 u16 16) u47 47)⟩⟩,⟨⟨Z244,Z3794,Z244,Z244⟩,⟨Z1027,Z4816,Z1027,Z1027⟩,⟨(R Z1763 u102 102),(R (R Z5469 u56 56) u120 120),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2605 113),Z6470,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z382,Z4083,Z382,Z382⟩,⟨Z1181,Z4967,Z1181,Z1181⟩,⟨(R u39 Z1978 39),(R (R Z5634 u56 56) u120 120),(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨(R u126 Z2978 126),(R (R Z6902 u16 16) u80 80),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨Z533,Z4343,Z533,Z533⟩,⟨(R Z1357 u92 92),Z5126,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u44 Z2199 44),Z5883,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨Z3320,(R (R Z7298 u16 16) u80 80),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3614,Z7664,(R u65 Z116 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4720 u56 56) u120 120),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1569 29),(R (R Z5343 u20 20) u102 102),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2508 113),Z6286,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z287,Z3861,Z287,Z287⟩,⟨(R u93 Z1083 93),(R (R Z4845 u56 56) u120 120),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1822,(R (R Z5517 u56 56) u120 120),Z1822,Z1822⟩,⟨(R u124 Z2668 124),Z6558,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z429,Z4146,Z429,Z429⟩,⟨Z1209,Z5006,Z1209,Z1209⟩,⟨(R u39 Z2035 39),Z5687,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R Z3023 u60 60),Z6979,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z557,(R (R Z4408 u56 56) u120 120),Z557,Z557⟩,⟨Z1383,(R Z5160 u102 102),Z1383,Z1383⟩,⟨(R u44 Z2247 44),Z5990,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3366,(R (R (R Z7410 u16 16) u80 80) u128 128),Z3366,Z3366⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3460,(R (R (R Z7434 u16 16) u80 80) u92 92),(R u65 Z23 65)⟩,⟨(R (R Z612 u80 80) u92 92),Z4527,(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨(R u29 Z1468 29),(R Z5226 u102 102),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2321 109),Z6069,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z172,Z3675,Z172,Z172⟩,⟨Z931,(R (R Z4764 u56 56) u120 120),Z931,Z931⟩,⟨(R (R Z1653 u80 80) u92 92),(R (R (R Z5414 u20 20) u56 56) u120 120),(R (R Z1653 u80 80) u92 92),(R (R Z1653 u80 80) u92 92)⟩,⟨(R u49 Z2529 49),(R (R Z6341 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z331,Z3992,Z331,Z331⟩,⟨Z1131,Z4906,Z1131,Z1131⟩,⟨Z1850,Z5567,Z1850,Z1850⟩,⟨Z2787,Z6674,Z2787,Z2787⟩⟩,⟨⟨Z492,(R (R Z4239 u56 56) u120 120),Z492,Z492⟩,⟨Z1254,(R Z5073 u20 20),Z1254,Z1254⟩,⟨(R u109 Z2121 109),Z5737,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u124 (R (R Z3102 u92 92) u108 108) 124),Z7110,(R u124 (R (R Z3102 u92 92) u108 108) 124),(R u124 (R (R Z3102 u92 92) u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3506,(R (R Z7455 u16 16) u80 80),(R u1 Z40 1)⟩,⟨(R Z692 u16 16),Z4572,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R (R u93 Z1499 93) u125 125),Z5263,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u109 Z2362 109),(R Z6126 u92 92),(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨Z188,Z3741,Z188,Z188⟩,⟨Z982,(R Z4793 u20 20),Z982,Z982⟩,⟨Z1729,Z5444,Z1729,Z1729⟩,⟨(R u49 Z2577 49),Z6410,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z360,(R (R Z4034 u56 56) u120 120),Z360,Z360⟩,⟨Z1154,(R Z4942 u20 20),Z1154,Z1154⟩,⟨(R u45 (R u39 Z1886 39) 45),(R (R Z5604 u56 56) u120 120),(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨(R u49 Z2907 49),(R (R (R Z6792 u16 16) u80 80) u128 128),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z511,(R Z4310 u20 20),Z511,Z511⟩,⟨Z1323,Z5103,Z1323,Z1323⟩,⟨Z2182,(R Z5801 u102 102),Z2182,Z2182⟩,⟨(R Z3235 u47 47),(R (R (R Z7201 u16 16) u80 80) u128 128),(R Z3235 u47 47),(R Z3235 u47 47)⟩⟩⟩,⟨⟨⟨Z88,Z3568,(R (R Z7484 u16 16) u80 80),Z88⟩,⟨(R (R Z748 u16 16) u47 47),Z4671,(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,⟨(R u126 (R u93 Z1535 93) 126),(R Z5317 u20 20),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R (R (R Z2486 u80 80) u108 108) u128 128),Z6202,(R (R (R Z2486 u80 80) u108 108) u128 128),(R (R (R Z2486 u80 80) u108 108) u128 128)⟩⟩,⟨⟨Z261,Z3800,Z261,Z261⟩,⟨(R Z1036 u92 92),Z4821,(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1799,(R (R (R Z5477 u56 56) u102 102) u120 120),Z1799,Z1799⟩,⟨(R u113 Z2615 113),Z6482,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z389,Z4099,Z389,Z389⟩,⟨Z1190,Z4973,Z1190,Z1190⟩,⟨(R u39 Z1987 39),(R (R Z5643 u56 56) u120 120),(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u126 (R u124 Z2985 124) 126),(R (R (R Z6935 u16 16) u80 80) u92 92),(R u126 (R u124 Z2985 124) 126),(R u126 (R u124 Z2985 124) 126)⟩⟩,⟨⟨Z542,(R (R Z4354 u56 56) u120 120),Z542,Z542⟩,⟨Z1362,(R (R Z5134 u56 56) u120 120),Z1362,Z1362⟩,⟨(R Z2215 u47 47),Z5923,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨Z3328,(R (R Z7305 u16 16) u80 80),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3618,Z7733,(R u65 Z126 65)⟩,⟨Z900,Z4737,Z900,Z900⟩,⟨(R u93 Z1583 93),(R (R (R Z5359 u20 20) u56 56) u120 120),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2512 113),(R (R Z6303 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R Z296 u102 102),Z3880,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1098,(R (R Z4855 u56 56) u120 120),Z1098,Z1098⟩,⟨(R u44 Z1826 44),Z5527,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u49 Z2682 49),Z6570,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4156 u102 102),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1227 u20 20) u56 56),Z5014,(R (R Z1227 u20 20) u56 56),(R (R Z1227 u20 20) u56 56)⟩,⟨Z2043,Z5697,Z2043,Z2043⟩,⟨(R u124 Z3029 124),(R (R Z7053 u16 16) u80 80),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z561,Z4431,Z561,Z561⟩,⟨Z1403,Z5173,Z1403,Z1403⟩,⟨(R u44 Z2255 44),Z6010,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3378,(R (R Z7414 u16 16) u80 80),Z3378,Z3378⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3399,(R (R Z7420 u16 16) u80 80),(R u1 Z7 1)⟩,⟨Z567,(R (R Z4454 u56 56) u120 120),Z567,Z567⟩,⟨(R Z1409 u92 92),(R (R Z5183 u56 56) u120 120),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R (R u44 Z2268 44) u60 60),(R Z6027 u128 128),(R (R u44 Z2268 44) u60 60),(R (R u44 Z2268 44) u60 60)⟩⟩,⟨⟨Z139,Z3635,(R Z7765 u128 128),Z139⟩,⟨Z908,(R (R Z4747 u56 56) u120 120),Z908,Z908⟩,⟨(R u93 Z1594 93),(R (R Z5373 u20 20) u102 102),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2517 113),(R (R Z6310 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z308,Z3885,Z308,Z308⟩,⟨Z1111,(R (R Z4864 u56 56) u120 120),Z1111,Z1111⟩,⟨Z1831,Z5536,Z1831,Z1831⟩,⟨(R u113 Z2720 113),Z6594,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z465,(R (R Z4174 u56 56) u120 120),Z465,Z465⟩,⟨Z1233,Z5041,Z1233,Z1233⟩,⟨(R (R (R Z2079 u102 102) u103 103) u120 120),Z5711,(R (R (R Z2079 u102 102) u103 103) u120 120),(R (R (R Z2079 u102 102) u103 103) u120 120)⟩,⟨(R u124 Z3034 124),(R (R Z7072 u16 16) u80 80),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3467,(R (R (R Z7441 u16 16) u80 80) u92 92),(R u65 Z28 65)⟩,⟨(R (R (R Z617 u80 80) u92 92) u108 108),(R (R Z4538 u56 56) u120 120),(R (R (R Z617 u80 80) u92 92) u108 108),(R (R (R Z617 u80 80) u92 92) u108 108)⟩,⟨(R u29 Z1483 29),(R (R Z5243 u56 56) u120 120),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2329,Z6086,Z2329,Z2329⟩⟩,⟨⟨Z177,Z3707,Z177,Z177⟩,⟨(R Z957 u20 20),Z4771,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R (R (R Z1658 u80 80) u92 92) u128 128),Z5424,(R (R (R Z1658 u80 80) u92 92) u128 128),(R (R (R Z1658 u80 80) u92 92) u128 128)⟩,⟨(R u113 Z2550 113),Z6354,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z347,Z4008,Z347,Z347⟩,⟨Z1139,Z4922,Z1139,Z1139⟩,⟨Z1860,(R (R Z5577 u56 56) u120 120),Z1860,Z1860⟩,⟨Z2828,Z6756,Z2828,Z2828⟩⟩,⟨⟨Z500,(R Z4258 u20 20),Z500,Z500⟩,⟨(R u93 Z1286 93),(R Z5081 u20 20),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u44 Z2139 44),(R (R Z5749 u56 56) u120 120),(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z7150,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3538,(R (R Z7462 u16 16) u80 80),(R u1 Z45 1)⟩,⟨Z714,(R Z4596 u102 102),Z714,Z714⟩,⟨(R u29 Z1505 29),(R (R (R Z5281 u56 56) u102 102) u120 120),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2420 109),Z6150,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3762,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z988,Z4801,Z988,Z988⟩,⟨Z1736,Z5453,Z1736,Z1736⟩,⟨(R u49 Z2588 49),Z6434,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z372,Z4055,Z372,Z372⟩,⟨Z1165,Z4954,Z1165,Z1165⟩,⟨Z1936,(R Z5618 u102 102),Z1936,Z1936⟩,⟨(R Z2942 u125 125),Z6848,(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨Z519,Z4322,Z519,Z519⟩,⟨Z1343,(R (R Z5111 u56 56) u120 120),Z1343,Z1343⟩,⟨Z2187,(R (R Z5839 u56 56) u120 120),Z2187,Z2187⟩,⟨(R (R Z3261 u125 125) u128 128),Z7253,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3585,Z7527,(R u1 Z99 1)⟩,⟨(R Z772 u80 80),Z4690,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u29 Z1556 29),(R Z5327 u20 20),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2493 49),Z6242,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z269,Z3830,Z269,Z269⟩,⟨(R Z1041 u92 92),Z4831,(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨(R Z1814 u103 103),(R (R Z5495 u56 56) u120 120),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R (R (R Z2650 u20 20) u56 56) u60 60),(R Z6518 u92 92),(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R (R Z2650 u20 20) u56 56) u60 60)⟩⟩,⟨⟨(R Z400 u80 80),(R Z4126 u20 20),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1197,Z4992,Z1197,Z1197⟩,⟨(R (R u39 Z1999 39) u47 47),Z5662,(R (R u39 Z1999 39) u47 47),(R (R u39 Z1999 39) u47 47)⟩,⟨(R u126 Z2990 126),(R (R Z6942 u16 16) u80 80),(R u126 Z2990 126),(R u126 Z2990 126)⟩⟩,⟨⟨Z547,Z4382,Z547,Z547⟩,⟨Z1370,(R (R Z5144 u56 56) u120 120),Z1370,Z1370⟩,⟨(R Z2238 u108 108),Z5962,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3341,(R (R Z7402 u16 16) u80 80),Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3427,(R (R Z7426 u16 16) u80 80),(R u1 Z11 1)⟩,⟨(R u44 Z574 44),(R Z4479 u102 102),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨Z1414,(R Z5195 u20 20),Z1414,Z1414⟩,⟨(R (R u45 Z2312 45) u47 47),(R (R Z6042 u16 16) u80 80),(R (R u45 Z2312 45) u47 47),(R (R u45 Z2312 45) u47 47)⟩⟩,⟨⟨Z159,Z3642,(R Z7814 u128 128),Z159⟩,⟨Z923,Z4753,Z923,Z923⟩,⟨Z1624,(R (R Z5383 u20 20) u102 102),Z1624,Z1624⟩,⟨Z2522,(R (R Z6317 u16 16) u80 80),Z2522,Z2522⟩⟩,⟨⟨(R u39 Z315 39),Z3975,(R u39 Z315 39),(R u39 Z315 39)⟩,⟨Z1117,(R (R Z4885 u56 56) u120 120),Z1117,Z1117⟩,⟨(R u44 Z1835 44),(R Z5542 u102 102),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨Z2753,Z6614,Z2753,Z2753⟩⟩,⟨⟨Z475,Z4202,Z475,Z475⟩,⟨Z1241,(R (R Z5047 u56 56) u120 120),Z1241,Z1241⟩,⟨Z2083,(R Z5719 u102 102),Z2083,Z2083⟩,⟨Z3042,(R (R Z7077 u16 16) u80 80),Z3042,Z3042⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3493,(R (R Z7445 u16 16) u80 80),(R u65 Z32 65)⟩,⟨(R u45 (R u29 Z637 29) 45),Z4551,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1487 93),Z5252,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2334 45),Z6102,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z181,Z3726,Z181,Z181⟩,⟨Z968,(R (R Z4780 u56 56) u120 120),Z968,Z968⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5432,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2554 113),Z6378,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z351 u103 103),(R Z4016 u102 102),(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1144,Z4930,Z1144,Z1144⟩,⟨Z1867,Z5592,Z1867,Z1867⟩,⟨(R (R Z2836 u103 103) u120 120),(R (R (R Z6782 u16 16) u80 80) u92 92),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z504,(R Z4276 u20 20),Z504,Z504⟩,⟨Z1304,Z5091,Z1304,Z1304⟩,⟨(R u44 Z2152 44),(R (R Z5775 u56 56) u120 120),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R (R u126 (R Z3207 u125 125) 126) u128 128),(R (R Z7190 u16 16) u80 80),(R (R u126 (R Z3207 u125 125) 126) u128 128),(R (R u126 (R Z3207 u125 125) 126) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3543,(R (R (R Z7467 u16 16) u80 80) u128 128),(R u65 Z65 65)⟩,⟨(R Z720 u80 80),(R (R (R Z4608 u56 56) u102 102) u120 120),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1528 93),(R (R Z5299 u56 56) u120 120),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2435,(R (R Z6174 u16 16) u80 80),Z2435,Z2435⟩⟩,⟨⟨(R u65 Z227 65),Z3767,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1021,Z4806,Z1021,Z1021⟩,⟨(R Z1760 u102 102),(R (R Z5460 u56 56) u120 120),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u113 Z2602 113),Z6454,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z378 u16 16),Z4074,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1175,(R (R Z4962 u56 56) u120 120),Z1175,Z1175⟩,⟨Z1945,(R Z5624 u102 102),Z1945,Z1945⟩,⟨(R u126 (R u124 Z2973 124) 126),Z6869,(R u126 (R u124 Z2973 124) 126),(R u126 (R u124 Z2973 124) 126)⟩⟩,⟨⟨Z528,Z4332,Z528,Z528⟩,⟨(R Z1354 u92 92),Z5121,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u44 Z2192 44),(R (R Z5853 u56 56) u120 120),(R u44 Z2192 44),(R u44 Z2192 44)⟩,⟨Z3317,(R (R Z7295 u16 16) u80 80),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3595,(R Z7635 u92 92),(R u1 Z103 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4696 u56 56) u120 120),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1566 29),(R Z5334 u20 20),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2505 49),Z6262,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z281,Z3854,Z281,Z281⟩,⟨(R u93 Z1076 93),(R Z4840 u102 102),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1819,Z5509,Z1819,Z1819⟩,⟨(R (R (R Z2654 u20 20) u56 56) u60 60),Z6546,(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R (R Z2654 u20 20) u56 56) u60 60)⟩⟩,⟨⟨(R Z405 u80 80),Z4136,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1201,Z5001,Z1201,Z1201⟩,⟨(R u39 Z2031 39),(R Z5675 u102 102),(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨Z3018,Z6950,Z3018,Z3018⟩⟩,⟨⟨Z554,(R (R Z4405 u56 56) u120 120),Z554,Z554⟩,⟨Z1380,(R (R Z5153 u56 56) u120 120),Z1380,Z1380⟩,⟨(R u44 Z2243 44),Z5978,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3355,(R (R Z7407 u16 16) u80 80),Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3455,(R (R Z7431 u16 16) u80 80),(R u65 Z20 65)⟩,⟨(R u44 Z581 44),(R Z4518 u102 102),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R (R Z1437 u20 20) u60 60),Z5216,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R u109 Z2317 109),(R Z6058 u92 92),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨(R Z165 u20 20),Z3651,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z927,Z4758,Z927,Z927⟩,⟨(R Z1630 u16 16),(R Z5402 u20 20),(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨(R u49 Z2526 49),(R (R Z6330 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z321,(R Z3986 u20 20),Z321,Z321⟩,⟨Z1121,Z4897,Z1121,Z1121⟩,⟨Z1845,(R (R (R Z5555 u56 56) u102 102) u120 120),Z1845,Z1845⟩,⟨(R u126 Z2769 126),Z6662,(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨Z488,Z4231,Z488,Z488⟩,⟨(R Z1251 u120 120),(R Z5064 u102 102),(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R u109 Z2110 109),Z5732,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R (R u124 (R Z3099 u108 108) 124) u128 128),(R (R (R Z7081 u16 16) u80 80) u128 128),(R (R u124 (R Z3099 u108 108) 124) u128 128),(R (R u124 (R Z3099 u108 108) 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3500,(R (R Z7451 u16 16) u80 80),(R u1 Z37 1)⟩,⟨(R u109 (R u93 Z663 93) 109),Z4564,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1493 93),Z5258,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u126 (R u109 Z2358 109) 126),Z6114,(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩⟩,⟨⟨Z185,Z3735,Z185,Z185⟩,⟨Z972,(R Z4786 u20 20),Z972,Z972⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5439 u56 56) u120 120),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2558 113),Z6394,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z356,Z4027,Z356,Z356⟩,⟨Z1148,(R Z4938 u20 20),Z1148,Z1148⟩,⟨(R u45 (R u39 Z1873 39) 45),Z5601,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨Z2893,(R (R Z6787 u16 16) u80 80),Z2893,Z2893⟩⟩,⟨⟨Z508,(R Z4292 u20 20),Z508,Z508⟩,⟨Z1318,Z5097,Z1318,Z1318⟩,⟨Z2171,(R Z5796 u102 102),Z2171,Z2171⟩,⟨Z3216,(R (R Z7194 u16 16) u80 80),Z3216,Z3216⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3550,(R (R Z7477 u16 16) u80 80),(R u65 Z69 65)⟩,⟨Z741,(R (R Z4658 u56 56) u120 120),Z741,Z741⟩,⟨(R u93 Z1532 93),(R (R Z5309 u56 56) u120 120),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R (R Z2482 u108 108) u128 128),(R Z6190 u92 92),(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩⟩,⟨⟨Z247,Z3795,Z247,Z247⟩,⟨Z1028,(R Z4817 u102 102),Z1028,Z1028⟩,⟨Z1765,(R Z5474 u102 102),Z1765,Z1765⟩,⟨(R u113 Z2612 113),Z6474,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z383,Z4094,Z383,Z383⟩,⟨Z1183,Z4968,Z1183,Z1183⟩,⟨(R u39 Z1980 39),Z5637,(R u39 Z1980 39),(R u39 Z1980 39)⟩,⟨(R u126 Z2979 126),(R Z6906 u92 92),(R u126 Z2979 126),(R u126 Z2979 126)⟩⟩,⟨⟨Z536,Z4347,Z536,Z536⟩,⟨Z1358,(R Z5129 u102 102),Z1358,Z1358⟩,⟨Z2204,Z5899,Z2204,Z2204⟩,⟨Z3323,(R (R Z7299 u16 16) u80 80),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3615,Z7665,(R u65 Z117 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4733,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1580 93),(R (R (R Z5348 u20 20) u56 56) u120 120),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2509 113),(R (R Z6294 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z290,Z3866,Z290,Z290⟩,⟨Z1091,Z4848,Z1091,Z1091⟩,⟨(R u44 Z1823 44),Z5521,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u124 Z2669 124),Z6562,(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨(R u65 Z434 65),Z4151,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1215,Z5007,Z1215,Z1215⟩,⟨(R u39 Z2037 39),(R (R Z5689 u56 56) u120 120),(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨(R Z3024 u60 60),Z6997,(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨Z558,Z4418,Z558,Z558⟩,⟨Z1386,(R (R (R Z5161 u56 56) u102 102) u120 120),Z1386,Z1386⟩,⟨(R u44 Z2249 44),Z5994,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3370,(R (R Z7411 u16 16) u80 80),Z3370,Z3370⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3462,(R (R (R Z7435 u16 16) u80 80) u92 92),(R u65 Z24 65)⟩,⟨(R (R Z613 u80 80) u108 108),Z4530,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u29 Z1469 29),Z5230,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2322 109),Z6070,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z173,Z3680,Z173,Z173⟩,⟨Z932,Z4767,Z932,Z932⟩,⟨(R (R Z1654 u92 92) u128 128),Z5418,(R (R Z1654 u92 92) u128 128),(R (R Z1654 u92 92) u128 128)⟩,⟨(R u49 Z2530 49),(R (R Z6342 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z332,Z3994,Z332,Z332⟩,⟨Z1132,Z4907,Z1132,Z1132⟩,⟨Z1851,(R (R Z5568 u56 56) u120 120),Z1851,Z1851⟩,⟨(R u39 Z2801 39),Z6690,(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨Z496,(R (R Z4240 u56 56) u120 120),Z496,Z496⟩,⟨(R u29 Z1255 29),(R Z5074 u20 20),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2122 109),Z5738,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R (R u124 (R (R Z3103 u92 92) u108 108) 124) u128 128),Z7114,(R (R u124 (R (R Z3103 u92 92) u108 108) 124) u128 128),(R (R u124 (R (R Z3103 u92 92) u108 108) 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3527,(R (R Z7456 u16 16) u80 80),(R u1 Z41 1)⟩,⟨(R Z693 u16 16),(R (R Z4575 u56 56) u120 120),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1500,(R (R Z5264 u56 56) u120 120),Z1500,Z1500⟩,⟨(R u126 (R u109 Z2365 109) 126),Z6130,(R u126 (R u109 Z2365 109) 126),(R u126 (R u109 Z2365 109) 126)⟩⟩,⟨⟨Z189,Z3756,Z189,Z189⟩,⟨Z983,(R (R (R Z4795 u20 20) u56 56) u120 120),Z983,Z983⟩,⟨Z1730,(R Z5445 u102 102),Z1730,Z1730⟩,⟨(R u49 Z2578 49),Z6414,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z363,(R (R Z4035 u56 56) u120 120),Z363,Z363⟩,⟨Z1155,(R Z4946 u20 20),Z1155,Z1155⟩,⟨(R u109 Z1917 109),Z5607,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2916,(R Z6831 u92 92),Z2916,Z2916⟩⟩,⟨⟨Z512,Z4314,Z512,Z512⟩,⟨Z1327,Z5104,Z1327,Z1327⟩,⟨(R Z2183 u108 108),(R (R (R Z5803 u56 56) u102 102) u120 120),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R Z3237 u47 47),(R Z7240 u92 92),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3572,(R (R (R Z7485 u16 16) u80 80) u128 128),(R u1 Z89 1)⟩,⟨(R Z750 u47 47),Z4676,(R Z750 u47 47),(R Z750 u47 47)⟩,⟨(R u126 (R u93 Z1536 93) 126),(R (R Z5318 u20 20) u102 102),(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R (R (R Z2487 u80 80) u108 108) u128 128),Z6210,(R (R (R Z2487 u80 80) u108 108) u128 128),(R (R (R Z2487 u80 80) u108 108) u128 128)⟩⟩,⟨⟨Z262,Z3811,Z262,Z262⟩,⟨(R Z1037 u92 92),(R (R Z4822 u56 56) u120 120),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1800,(R Z5480 u102 102),Z1800,Z1800⟩,⟨(R u113 Z2616 113),Z6486,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z391,(R (R Z4107 u56 56) u120 120),Z391,Z391⟩,⟨Z1191,(R (R Z4975 u56 56) u120 120),Z1191,Z1191⟩,⟨(R u39 Z1989 39),(R (R Z5649 u56 56) u120 120),(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R u124 Z2986 124),(R (R Z6937 u16 16) u80 80),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z543,(R (R Z4355 u56 56) u120 120),Z543,Z543⟩,⟨Z1364,(R Z5139 u102 102),Z1364,Z1364⟩,⟨Z2233,Z5935,Z2233,Z2233⟩,⟨Z3333,(R (R (R Z7306 u16 16) u80 80) u128 128),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3619,Z7737,(R u65 Z127 65)⟩,⟨(R Z904 u20 20),Z4738,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u93 Z1590 93),(R (R Z5364 u20 20) u102 102),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2513 113),(R (R (R Z6305 u16 16) u80 80) u92 92),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R Z297 u102 102),Z3881,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1102,Z4858,Z1102,Z1102⟩,⟨(R u44 Z1827 44),(R (R Z5528 u56 56) u120 120),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u113 Z2708 113),Z6578,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z447 65),Z4162,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1228,(R (R Z5017 u56 56) u120 120),Z1228,Z1228⟩,⟨Z2045,(R (R Z5698 u56 56) u120 120),Z2045,Z2045⟩,⟨(R u124 Z3030 124),(R (R Z7068 u16 16) u80 80),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z562,(R Z4435 u102 102),Z562,Z562⟩,⟨Z1405,(R (R Z5174 u56 56) u120 120),Z1405,Z1405⟩,⟨(R u44 Z2257 44),Z6014,(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨Z3382,(R (R Z7415 u16 16) u80 80),Z3382,Z3382⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3410,(R (R Z7421 u16 16) u80 80),(R u1 Z8 1)⟩,⟨Z568,(R (R Z4455 u56 56) u120 120),Z568,Z568⟩,⟨(R Z1410 u92 92),(R (R Z5189 u56 56) u120 120),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u45 Z2299 45),Z6030,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z141,Z3637,Z7770,Z141⟩,⟨Z920,Z4750,Z920,Z920⟩,⟨(R u93 Z1595 93),(R Z5375 u20 20),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2518 113),(R (R Z6311 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u39 Z309 39),Z3886,(R u39 Z309 39),(R u39 Z309 39)⟩,⟨Z1113,(R Z4869 u102 102),Z1113,Z1113⟩,⟨(R u44 Z1832 44),Z5537,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R Z2731 u125 125),(R Z6599 u128 128),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z466,(R (R Z4175 u56 56) u120 120),Z466,Z466⟩,⟨Z1235,Z5042,Z1235,Z1235⟩,⟨(R (R (R Z2080 u102 102) u103 103) u120 120),(R (R Z5713 u56 56) u120 120),(R (R (R Z2080 u102 102) u103 103) u120 120),(R (R (R Z2080 u102 102) u103 103) u120 120)⟩,⟨(R u124 Z3035 124),(R (R Z7073 u16 16) u80 80),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3488,(R (R (R Z7442 u16 16) u80 80) u92 92),(R u65 Z29 65)⟩,⟨Z618,(R (R Z4539 u56 56) u120 120),Z618,Z618⟩,⟨(R u93 Z1484 93),Z5246,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2330 45),Z6090,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z178,Z3716,Z178,Z178⟩,⟨(R Z959 u20 20),Z4774,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5426,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2551 113),(R Z6358 u92 92),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z348 u103 103),Z4010,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1140,Z4924,Z1140,Z1140⟩,⟨Z1863,(R (R Z5583 u56 56) u120 120),Z1863,Z1863⟩,⟨Z2831,(R (R Z6764 u16 16) u80 80),Z2831,Z2831⟩⟩,⟨⟨Z501,(R Z4260 u20 20),Z501,Z501⟩,⟨(R u93 Z1287 93),(R (R (R Z5084 u20 20) u56 56) u120 120),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2145,(R Z5754 u102 102),Z2145,Z2145⟩,⟨(R u126 Z3201 126),(R (R Z7173 u16 16) u80 80),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3539,(R (R Z7464 u16 16) u80 80),(R u65 Z62 65)⟩,⟨Z715,(R Z4599 u102 102),Z715,Z715⟩,⟨(R u29 Z1506 29),(R Z5284 u102 102),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2421 109),Z6154,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z218,Z3763,Z218,Z218⟩,⟨Z1016,Z4802,Z1016,Z1016⟩,⟨Z1737,(R Z5455 u102 102),Z1737,Z1737⟩,⟨(R u49 Z2589 49),Z6438,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R Z374 u16 16),Z4062,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1167,(R Z4957 u102 102),Z1167,Z1167⟩,⟨Z1937,(R Z5619 u102 102),Z1937,Z1937⟩,⟨Z2946,Z6851,Z2946,Z2946⟩⟩,⟨⟨Z522,Z4326,Z522,Z522⟩,⟨Z1350,Z5114,Z1350,Z1350⟩,⟨(R Z2188 u108 108),Z5842,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R Z3263 u125 125),Z7259,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3589,Z7534,(R u1 Z100 1)⟩,⟨(R Z773 u80 80),Z4691,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u29 Z1557 29),(R Z5330 u20 20),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2494 49),Z6246,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z270,Z3841,Z270,Z270⟩,⟨Z1042,(R (R Z4834 u56 56) u120 120),Z1042,Z1042⟩,⟨Z1815,Z5498,Z1815,Z1815⟩,⟨(R (R Z2651 u20 20) u56 56),(R (R Z6530 u92 92) u128 128),(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨(R Z401 u80 80),Z4130,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1198,Z4995,Z1198,Z1198⟩,⟨(R (R u39 Z2001 39) u47 47),(R (R Z5668 u56 56) u120 120),(R (R u39 Z2001 39) u47 47),(R (R u39 Z2001 39) u47 47)⟩,⟨(R u126 Z2991 126),(R (R Z6943 u16 16) u80 80),(R u126 Z2991 126),(R u126 Z2991 126)⟩⟩,⟨⟨Z548,Z4384,Z548,Z548⟩,⟨Z1374,Z5147,Z1374,Z1374⟩,⟨(R Z2239 u108 108),Z5966,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3351,(R (R Z7403 u16 16) u80 80),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3451,(R (R Z7428 u16 16) u80 80),(R u1 Z16 1)⟩,⟨(R u44 Z575 44),Z4496,(R u44 Z575 44),(R u44 Z575 44)⟩,⟨Z1416,(R Z5198 u20 20),Z1416,Z1416⟩,⟨(R u109 Z2313 109),Z6046,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨(R Z162 u20 20),Z3644,(R Z7850 u128 128),(R Z162 u20 20)⟩,⟨Z924,Z4754,Z924,Z924⟩,⟨(R Z1627 u16 16),(R (R (R (R Z5386 u20 20) u56 56) u102 102) u120 120),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u49 Z2523 49),(R (R Z6318 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u39 Z316 39),Z3976,(R u39 Z316 39),(R u39 Z316 39)⟩,⟨Z1118,Z4888,Z1118,Z1118⟩,⟨(R u44 Z1836 44),(R (R Z5547 u56 56) u120 120),(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R Z2757 u56 56),(R Z6626 u128 128),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z478,Z4215,Z478,Z478⟩,⟨Z1244,(R (R Z5053 u56 56) u120 120),Z1244,Z1244⟩,⟨(R u45 Z2084 45),(R Z5720 u102 102),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z3044,(R (R Z7078 u16 16) u80 80),Z3044,Z3044⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3495,(R (R Z7447 u16 16) u80 80),(R u65 Z34 65)⟩,⟨(R u45 (R u29 Z638 29) 45),(R Z4553 u102 102),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1489 93),Z5253,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2336 45),Z6106,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z182,Z3729,Z182,Z182⟩,⟨Z969,Z4783,Z969,Z969⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5434 u102 102),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2555 113),Z6382,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z352 u103 103),Z4022,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1145,Z4931,Z1145,Z1145⟩,⟨(R Z1868 u108 108),(R (R Z5594 u56 56) u120 120),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R (R Z2837 u103 103) u120 120),(R (R Z6783 u16 16) u80 80),(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨Z505,(R (R Z4278 u20 20) u102 102),Z505,Z505⟩,⟨Z1307,(R Z5093 u102 102),Z1307,Z1307⟩,⟨Z2156,Z5778,Z2156,Z2156⟩,⟨(R (R u126 (R Z3208 u125 125) 126) u128 128),(R (R (R Z7191 u16 16) u80 80) u92 92),(R (R u126 (R Z3208 u125 125) 126) u128 128),(R (R u126 (R Z3208 u125 125) 126) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3545,(R (R Z7474 u16 16) u80 80),(R u65 Z66 65)⟩,⟨(R Z721 u80 80),(R Z4618 u102 102),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1529 93),Z5302,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u44 Z2447 44),Z6178,(R u44 Z2447 44),(R u44 Z2447 44)⟩⟩,⟨⟨(R u65 Z232 65),Z3773,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1022,(R (R Z4809 u56 56) u120 120),Z1022,Z1022⟩,⟨(R Z1761 u102 102),Z5463,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u113 Z2603 113),Z6458,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z379 u16 16),Z4078,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1177,Z4965,Z1177,Z1177⟩,⟨Z1946,Z5632,Z1946,Z1946⟩,⟨(R u124 Z2975 124),Z6884,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z530,(R Z4334 u102 102),Z530,Z530⟩,⟨(R Z1355 u92 92),Z5122,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u44 Z2197 44),(R (R Z5859 u56 56) u120 120),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z3318,(R (R (R Z7296 u16 16) u80 80) u92 92),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3596,Z7648,(R u1 Z104 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z4718 u56 56) u120 120),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1567 29),(R (R (R Z5336 u20 20) u56 56) u120 120),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2506 113),Z6270,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z284,Z3855,Z284,Z284⟩,⟨(R u93 Z1077 93),Z4842,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u44 Z1820 44),Z5515,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u124 Z2662 124),Z6550,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z406,Z4138,Z406,Z406⟩,⟨Z1203,(R Z5003 u102 102),Z1203,Z1203⟩,⟨(R u39 Z2032 39),(R (R (R Z5676 u56 56) u102 102) u120 120),(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R Z3020 u60 60),Z6956,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z555,(R (R Z4406 u56 56) u120 120),Z555,Z555⟩,⟨Z1381,(R Z5158 u102 102),Z1381,Z1381⟩,⟨(R u44 Z2244 44),Z5982,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z3357,(R (R Z7408 u16 16) u80 80),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3456,(R (R Z7432 u16 16) u80 80),(R u65 Z21 65)⟩,⟨(R u44 Z585 44),(R Z4519 u102 102),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R (R Z1438 u20 20) u60 60),(R (R Z5218 u56 56) u120 120),(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨(R u109 Z2318 109),Z6062,(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨(R Z166 u20 20),Z3671,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z928,(R Z4759 u102 102),Z928,Z928⟩,⟨(R Z1631 u16 16),(R (R (R Z5404 u20 20) u56 56) u120 120),(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨(R u49 Z2527 49),(R (R Z6334 u16 16) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z328,Z3990,Z328,Z328⟩,⟨Z1122,(R (R Z4900 u56 56) u120 120),Z1122,Z1122⟩,⟨Z1847,(R Z5558 u102 102),Z1847,Z1847⟩,⟨(R u126 Z2778 126),Z6666,(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨Z489,Z4236,Z489,Z489⟩,⟨(R Z1252 u120 120),Z5067,(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨(R u109 Z2115 109),Z5733,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R (R u124 (R Z3100 u92 92) 124) u128 128),Z7091,(R (R u124 (R Z3100 u92 92) 124) u128 128),(R (R u124 (R Z3100 u92 92) 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3501,(R (R (R Z7452 u16 16) u80 80) u128 128),(R u1 Z38 1)⟩,⟨(R u109 (R u93 Z664 93) 109),Z4566,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1494 93),(R Z5259 u102 102),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2359 109),Z6118,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z186,Z3738,Z186,Z186⟩,⟨Z979,(R Z4789 u20 20),Z979,Z979⟩,⟨Z1712,Z5442,Z1712,Z1712⟩,⟨Z2575,(R Z6398 u128 128),Z2575,Z2575⟩⟩,⟨⟨Z357,Z4030,Z357,Z357⟩,⟨Z1149,(R Z4940 u20 20),Z1149,Z1149⟩,⟨(R u45 Z1880 45),Z5602,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u49 Z2895 49),(R (R Z6789 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z509,(R (R (R Z4298 u20 20) u56 56) u120 120),Z509,Z509⟩,⟨Z1321,(R (R Z5098 u56 56) u120 120),Z1321,Z1321⟩,⟨Z2179,(R Z5797 u102 102),Z2179,Z2179⟩,⟨(R Z3232 u47 47),(R (R Z7199 u16 16) u80 80),(R Z3232 u47 47),(R Z3232 u47 47)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3564,(R (R Z7479 u16 16) u80 80),(R u65 Z70 65)⟩,⟨(R (R Z746 u16 16) u47 47),(R (R Z4659 u56 56) u120 120),(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,⟨(R u126 (R u93 Z1533 93) 126),(R Z5313 u20 20),(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R (R Z2483 u80 80) u108 108),Z6194,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩⟩,⟨⟨Z255,Z3797,Z255,Z255⟩,⟨Z1031,Z4819,Z1031,Z1031⟩,⟨(R u39 Z1770 39),(R Z5475 u102 102),(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2613 113),Z6477,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z385,Z4095,Z385,Z385⟩,⟨Z1184,(R Z4970 u102 102),Z1184,Z1184⟩,⟨(R u39 Z1983 39),(R (R Z5639 u56 56) u120 120),(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u126 (R u124 Z2983 124) 126),(R (R Z6932 u16 16) u80 80),(R u126 (R u124 Z2983 124) 126),(R u126 (R u124 Z2983 124) 126)⟩⟩,⟨⟨Z539,Z4350,Z539,Z539⟩,⟨(R Z1359 u92 92),Z5131,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨Z2205,Z5907,Z2205,Z2205⟩,⟨Z3324,(R (R Z7301 u16 16) u80 80),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3616,(R Z7689 u92 92),(R u65 Z118 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4735 u20 20),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1581 93),(R Z5353 u20 20),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2510 113),(R (R Z6298 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z294,Z3868,Z294,Z294⟩,⟨Z1095,(R Z4850 u102 102),Z1095,Z1095⟩,⟨Z1824,Z5525,Z1824,Z1824⟩,⟨(R u124 Z2674 124),(R Z6566 u128 128),(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨(R u65 Z440 65),Z4152,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z1224 u20 20) u56 56),(R (R Z5008 u56 56) u120 120),(R (R Z1224 u20 20) u56 56),(R (R Z1224 u20 20) u56 56)⟩,⟨(R u39 Z2039 39),Z5692,(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨(R u124 Z3026 124),Z7004,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z559,Z4422,Z559,Z559⟩,⟨Z1400,(R Z5164 u102 102),Z1400,Z1400⟩,⟨(R u44 Z2251 44),Z5998,(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨Z3373,(R (R (R Z7412 u16 16) u80 80) u92 92),Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3463,(R (R (R Z7436 u16 16) u80 80) u92 92),(R u65 Z25 65)⟩,⟨(R (R (R Z614 u80 80) u92 92) u108 108),Z4531,(R (R (R Z614 u80 80) u92 92) u108 108),(R (R (R Z614 u80 80) u92 92) u108 108)⟩,⟨(R u29 Z1470 29),(R (R Z5231 u56 56) u120 120),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2324 109),Z6071,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z174,Z3682,Z174,Z174⟩,⟨Z933,(R Z4768 u20 20),Z933,Z933⟩,⟨(R (R (R Z1655 u80 80) u92 92) u128 128),Z5420,(R (R (R Z1655 u80 80) u92 92) u128 128),(R (R (R Z1655 u80 80) u92 92) u128 128)⟩,⟨(R u49 Z2531 49),(R (R Z6343 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z334,Z3996,Z334,Z334⟩,⟨Z1133,(R Z4912 u102 102),Z1133,Z1133⟩,⟨Z1854,Z5571,Z1854,Z1854⟩,⟨Z2802,Z6694,Z2802,Z2802⟩⟩,⟨⟨Z497,Z4251,Z497,Z497⟩,⟨(R u29 Z1260 29),(R Z5075 u20 20),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2133,(R (R Z5739 u56 56) u120 120),Z2133,Z2133⟩,⟨(R (R u124 (R (R Z3104 u92 92) u108 108) 124) u128 128),(R Z7120 u92 92),(R (R u124 (R (R Z3104 u92 92) u108 108) 124) u128 128),(R (R u124 (R (R Z3104 u92 92) u108 108) 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3528,(R (R Z7457 u16 16) u80 80),(R u1 Z42 1)⟩,⟨(R Z694 u16 16),(R (R Z4576 u56 56) u120 120),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1501 29),(R Z5268 u102 102),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2409 109),Z6134,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z190,Z3758,Z190,Z190⟩,⟨Z984,(R Z4798 u20 20),Z984,Z984⟩,⟨Z1733,Z5447,Z1733,Z1733⟩,⟨(R u49 Z2579 49),Z6418,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z365,(R (R Z4036 u56 56) u120 120),Z365,Z365⟩,⟨Z1158,(R (R (R Z4948 u20 20) u56 56) u120 120),Z1158,Z1158⟩,⟨(R (R Z1920 u102 102) u103 103),(R Z5608 u102 102),(R (R Z1920 u102 102) u103 103),(R (R Z1920 u102 102) u103 103)⟩,⟨(R u113 Z2921 113),Z6840,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z513,Z4316,Z513,Z513⟩,⟨Z1328,(R Z5106 u102 102),Z1328,Z1328⟩,⟨(R Z2184 u108 108),(R Z5806 u102 102),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R (R Z3258 u125 125) u128 128),(R (R Z7247 u92 92) u128 128),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3575,(R (R Z7486 u16 16) u80 80),(R u1 Z90 1)⟩,⟨Z767,(R (R Z4678 u56 56) u120 120),Z767,Z767⟩,⟨Z1553,(R Z5320 u20 20),Z1553,Z1553⟩,⟨(R u49 Z2490 49),Z6218,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z263,Z3813,Z263,Z263⟩,⟨Z1038,Z4825,Z1038,Z1038⟩,⟨Z1801,Z5488,Z1801,Z1801⟩,⟨(R u113 Z2617 113),(R Z6494 u92 92),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z392,(R (R Z4108 u56 56) u120 120),Z392,Z392⟩,⟨Z1193,Z4978,Z1193,Z1193⟩,⟨(R u39 Z1990 39),(R Z5654 u102 102),(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨(R u124 Z2987 124),(R (R Z6938 u16 16) u80 80),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z544,(R (R Z4356 u56 56) u120 120),Z544,Z544⟩,⟨Z1365,Z5141,Z1365,Z1365⟩,⟨Z2235,Z5939,Z2235,Z2235⟩,⟨Z3335,(R Z7345 u92 92),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3620,(R Z7740 u128 128),(R u65 Z128 65)⟩,⟨(R Z905 u20 20),Z4741,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u93 Z1591 93),(R Z5366 u20 20),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2514 113),(R (R (R Z6306 u16 16) u80 80) u92 92),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R Z298 u102 102),Z3882,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1106,(R Z4859 u102 102),Z1106,Z1106⟩,⟨Z1828,Z5531,Z1828,Z1828⟩,⟨(R u113 Z2713 113),Z6582,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z455,Z4163,Z455,Z455⟩,⟨Z1229,(R (R (R Z5025 u56 56) u102 102) u120 120),Z1229,Z1229⟩,⟨Z2048,(R (R Z5704 u56 56) u120 120),Z2048,Z2048⟩,⟨(R u124 Z3031 124),(R (R Z7069 u16 16) u80 80),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z563,Z4442,Z563,Z563⟩,⟨Z1406,Z5177,Z1406,Z1406⟩,⟨(R u44 Z2260 44),Z6018,(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨Z3392,(R (R Z7417 u16 16) u80 80),Z3392,Z3392⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3413,(R (R Z7424 u16 16) u80 80),(R u1 Z9 1)⟩,⟨(R u44 Z569 44),Z4470,(R u44 Z569 44),(R u44 Z569 44)⟩,⟨(R Z1411 u92 92),(R Z5193 u20 20),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u45 Z2300 45),Z6034,(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨Z146,Z3639,Z7782,Z146⟩,⟨Z921,Z4751,Z921,Z921⟩,⟨Z1604,(R Z5376 u20 20),Z1604,Z1604⟩,⟨(R u113 Z2519 113),(R (R Z6314 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u39 Z310 39),Z3887,(R u39 Z310 39),(R u39 Z310 39)⟩,⟨Z1114,(R (R (R Z4872 u56 56) u102 102) u120 120),Z1114,Z1114⟩,⟨(R u44 Z1833 44),(R (R Z5538 u56 56) u120 120),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨Z2734,Z6606,Z2734,Z2734⟩⟩,⟨⟨Z471,Z4186,Z471,Z471⟩,⟨Z1238,(R (R Z5043 u56 56) u120 120),Z1238,Z1238⟩,⟨(R (R Z2081 u103 103) u120 120),Z5716,(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨Z3037,(R (R Z7074 u16 16) u80 80),Z3037,Z3037⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3489,(R (R (R (R Z7443 u16 16) u80 80) u92 92) u128 128),(R u65 Z30 65)⟩,⟨(R u45 (R u29 Z628 29) 45),(R (R Z4540 u56 56) u120 120),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1485 93),(R Z5249 u102 102),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2331 45),Z6094,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z179,Z3718,Z179,Z179⟩,⟨(R Z960 u20 20),(R Z4775 u102 102),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5427 u56 56) u120 120),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2552 113),Z6362,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z349 u103 103),Z4011,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1142,Z4926,Z1142,Z1142⟩,⟨(R Z1865 u108 108),(R Z5589 u102 102),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R (R Z2834 u103 103) u120 120),Z6771,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨Z502,(R Z4262 u20 20),Z502,Z502⟩,⟨(R u93 Z1292 93),Z5088,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u44 Z2150 44),(R (R (R Z5757 u56 56) u102 102) u120 120),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R (R u126 (R Z3205 u125 125) 126) u128 128),Z7180,(R (R u126 (R Z3205 u125 125) 126) u128 128),(R (R u126 (R Z3205 u125 125) 126) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3540,(R (R Z7465 u16 16) u80 80),(R u65 Z63 65)⟩,⟨(R Z718 u80 80),(R (R (R Z4606 u56 56) u102 102) u120 120),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1508 29),(R (R Z5294 u56 56) u120 120),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2424 109),Z6158,(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3764,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1018,Z4803,Z1018,Z1018⟩,⟨Z1753,Z5457,Z1753,Z1753⟩,⟨(R u49 Z2590 49),Z6442,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R Z375 u16 16),Z4065,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1169,Z4959,Z1169,Z1169⟩,⟨Z1940,(R Z5620 u102 102),Z1940,Z1940⟩,⟨Z2956,(R Z6855 u128 128),Z2956,Z2956⟩⟩,⟨⟨Z524,Z4330,Z524,Z524⟩,⟨Z1352,(R Z5118 u102 102),Z1352,Z1352⟩,⟨Z2189,(R (R Z5843 u56 56) u120 120),Z2189,Z2189⟩,⟨Z3274,(R (R Z7293 u16 16) u80 80),Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3591,Z7570,(R u1 Z101 1)⟩,⟨(R Z774 u80 80),(R (R Z4694 u56 56) u120 120),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u29 Z1564 29),(R (R Z5331 u20 20) u102 102),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2496 49),Z6254,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z275,Z3847,Z275,Z275⟩,⟨(R u29 Z1044 29),Z4837,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1817 u103 103),(R (R Z5499 u56 56) u120 120),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R (R Z2652 u20 20) u60 60),Z6534,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z402,Z4132,Z402,Z402⟩,⟨Z1199,Z4996,Z1199,Z1199⟩,⟨(R (R u39 Z2002 39) u47 47),(R Z5673 u102 102),(R (R u39 Z2002 39) u47 47),(R (R u39 Z2002 39) u47 47)⟩,⟨Z2992,(R (R Z6944 u16 16) u80 80),Z2992,Z2992⟩⟩,⟨⟨Z550,(R Z4386 u102 102),Z550,Z550⟩,⟨Z1376,(R Z5148 u102 102),Z1376,Z1376⟩,⟨(R Z2240 u108 108),(R (R Z5970 u16 16) u80 80),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3352,(R (R Z7405 u16 16) u80 80),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3452,(R (R Z7429 u16 16) u80 80),(R u1 Z18 1)⟩,⟨Z579,(R (R Z4498 u56 56) u120 120),Z579,Z579⟩,⟨Z1419,(R (R (R Z5204 u20 20) u56 56) u120 120),Z1419,Z1419⟩,⟨(R u109 Z2314 109),Z6050,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z163,Z3647,Z163,Z163⟩,⟨Z925,Z4755,Z925,Z925⟩,⟨Z1628,(R Z5397 u20 20),Z1628,Z1628⟩,⟨(R u49 Z2524 49),(R (R Z6319 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z317,Z3978,Z317,Z317⟩,⟨Z1119,(R (R Z4890 u56 56) u120 120),Z1119,Z1119⟩,⟨Z1837,(R Z5553 u102 102),Z1837,Z1837⟩,⟨(R (R Z2758 u56 56) u62 62),Z6654,(R (R Z2758 u56 56) u62 62),(R (R Z2758 u56 56) u62 62)⟩⟩,⟨⟨Z481,(R Z4219 u102 102),Z481,Z481⟩,⟨(R Z1249 u120 120),Z5058,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R u45 Z2089 45),(R (R (R Z5721 u56 56) u102 102) u120 120),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨Z3051,(R (R Z7079 u16 16) u80 80),Z3051,Z3051⟩⟩⟩,⟨⟨⟨Z35,Z3496,(R (R Z7449 u16 16) u80 80),Z35⟩,⟨(R u109 (R u93 Z654 93) 109),(R Z4555 u102 102),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1490 93),(R (R Z5254 u56 56) u120 120),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2338 45),(R (R Z6110 u16 16) u80 80),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z183,Z3730,Z183,Z183⟩,⟨Z970,(R Z4784 u20 20),Z970,Z970⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5436,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2556 113),Z6386,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z353,Z4023,Z353,Z353⟩,⟨Z1146,Z4932,Z1146,Z1146⟩,⟨(R Z1869 u108 108),Z5597,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R (R Z2838 u103 103) u120 120),(R (R Z6784 u16 16) u80 80),(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨Z506,(R (R Z4280 u20 20) u102 102),Z506,Z506⟩,⟨Z1309,Z5095,Z1309,Z1309⟩,⟨Z2161,(R (R Z5779 u56 56) u120 120),Z2161,Z2161⟩,⟨(R u126 (R Z3209 u125 125) 126),(R (R Z7192 u16 16) u80 80),(R u126 (R Z3209 u125 125) 126),(R u126 (R Z3209 u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3546,(R (R Z7475 u16 16) u80 80),(R u65 Z67 65)⟩,⟨Z722,Z4651,Z722,Z722⟩,⟨(R u126 (R u93 Z1530 93) 126),(R (R Z5303 u56 56) u120 120),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R u44 Z2452 44),Z6182,(R u44 Z2452 44),(R u44 Z2452 44)⟩⟩,⟨⟨(R u65 Z233 65),Z3793,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1025,Z4812,Z1025,Z1025⟩,⟨Z1762,(R Z5464 u102 102),Z1762,Z1762⟩,⟨(R u113 Z2604 113),Z6462,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z380,Z4082,Z380,Z380⟩,⟨Z1180,Z4966,Z1180,Z1180⟩,⟨Z1948,Z5633,Z1948,Z1948⟩,⟨(R u124 Z2976 124),(R (R Z6886 u16 16) u80 80),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z531,(R Z4336 u102 102),Z531,Z531⟩,⟨(R Z1356 u92 92),(R (R Z5123 u56 56) u120 120),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u44 Z2198 44),(R (R Z5865 u56 56) u120 120),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3319,(R (R Z7297 u16 16) u80 80),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3613,Z7655,(R u65 Z115 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4719 u56 56) u120 120),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1568 29),(R Z5341 u20 20),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2507 113),Z6278,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z285,Z3856,Z285,Z285⟩,⟨(R u93 Z1082 93),Z4844,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1821,Z5516,Z1821,Z1821⟩,⟨(R u124 Z2663 124),Z6554,(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨(R u1 Z408 1),Z4142,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1204,Z5005,Z1204,Z1204⟩,⟨(R u39 Z2034 39),(R Z5679 u102 102),(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨(R Z3022 u60 60),Z6973,(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨Z556,(R (R Z4407 u56 56) u120 120),Z556,Z556⟩,⟨Z1382,(R Z5159 u102 102),Z1382,Z1382⟩,⟨(R u44 Z2246 44),(R Z5986 u92 92),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3359,(R (R Z7409 u16 16) u80 80),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3458,(R (R (R Z7433 u16 16) u80 80) u128 128),(R u65 Z22 65)⟩,⟨Z593,Z4526,Z593,Z593⟩,⟨(R (R Z1439 u20 20) u60 60),Z5224,(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨(R u109 Z2319 109),Z6066,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨(R Z167 u20 20),Z3672,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z929,Z4761,Z929,Z929⟩,⟨(R Z1632 u16 16),(R (R (R Z5408 u20 20) u56 56) u120 120),(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨(R u49 Z2528 49),(R (R Z6338 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z329,Z3991,Z329,Z329⟩,⟨Z1128,Z4904,Z1128,Z1128⟩,⟨Z1848,Z5566,Z1848,Z1848⟩,⟨(R (R Z2783 u102 102) u120 120),(R Z6671 u128 128),(R (R Z2783 u102 102) u120 120),(R (R Z2783 u102 102) u120 120)⟩⟩,⟨⟨Z491,(R (R Z4238 u56 56) u120 120),Z491,Z491⟩,⟨(R Z1253 u120 120),(R (R Z5069 u56 56) u120 120),(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨(R u109 Z2116 109),(R (R Z5734 u56 56) u120 120),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R (R u124 (R (R Z3101 u92 92) u108 108) 124) u128 128),Z7099,(R (R u124 (R (R Z3101 u92 92) u108 108) 124) u128 128),(R (R u124 (R (R Z3101 u92 92) u108 108) 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3505,(R (R Z7453 u16 16) u80 80),(R u1 Z39 1)⟩,⟨Z671,Z4568,Z671,Z671⟩,⟨(R u93 Z1496 93),Z5261,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u126 (R u109 Z2361 109) 126),Z6122,(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩⟩,⟨⟨Z187,Z3739,Z187,Z187⟩,⟨Z980,(R (R Z4790 u20 20) u102 102),Z980,Z980⟩,⟨Z1723,Z5443,Z1723,Z1723⟩,⟨(R u49 Z2576 49),Z6402,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z359,(R (R Z4033 u56 56) u120 120),Z359,Z359⟩,⟨Z1152,(R Z4941 u20 20),Z1152,Z1152⟩,⟨(R u45 (R u39 Z1885 39) 45),Z5603,(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,⟨(R u49 Z2901 49),(R (R Z6791 u16 16) u80 80),(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨Z510,(R (R (R Z4300 u20 20) u56 56) u120 120),Z510,Z510⟩,⟨Z1322,Z5101,Z1322,Z1322⟩,⟨Z2180,(R (R (R Z5798 u56 56) u102 102) u120 120),Z2180,Z2180⟩,⟨(R Z3234 u47 47),(R (R Z7200 u16 16) u80 80),(R Z3234 u47 47),(R Z3234 u47 47)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3566,(R (R Z7481 u16 16) u80 80),(R u65 Z71 65)⟩,⟨(R (R Z747 u16 16) u47 47),(R (R Z4660 u56 56) u120 120),(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,⟨(R u93 Z1534 93),(R Z5314 u20 20),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R (R (R Z2484 u80 80) u108 108) u128 128),Z6198,(R (R (R Z2484 u80 80) u108 108) u128 128),(R (R (R Z2484 u80 80) u108 108) u128 128)⟩⟩,⟨⟨Z256,Z3799,Z256,Z256⟩,⟨Z1034,Z4820,Z1034,Z1034⟩,⟨Z1789,(R Z5476 u102 102),Z1789,Z1789⟩,⟨(R u113 Z2614 113),Z6478,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z386,Z4098,Z386,Z386⟩,⟨Z1186,Z4972,Z1186,Z1186⟩,⟨(R u39 Z1984 39),Z5642,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u126 (R u124 Z2984 124) 126),(R (R Z6934 u16 16) u80 80),(R u126 (R u124 Z2984 124) 126),(R u126 (R u124 Z2984 124) 126)⟩⟩,⟨⟨Z541,Z4352,Z541,Z541⟩,⟨Z1360,Z5133,Z1360,Z1360⟩,⟨Z2209,Z5915,Z2209,Z2209⟩,⟨Z3325,(R (R Z7303 u16 16) u80 80),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3617,(R Z7693 u92 92),(R u65 Z125 65)⟩,⟨Z883,Z4736,Z883,Z883⟩,⟨(R u93 Z1582 93),(R Z5357 u20 20),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2511 113),(R (R Z6302 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R Z295 u102 102),Z3875,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1096,Z4852,Z1096,Z1096⟩,⟨Z1825,Z5526,Z1825,Z1825⟩,⟨(R Z2677 u120 120),(R Z6567 u128 128),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4154 u102 102),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R Z1226 u20 20) u56 56),Z5011,(R (R Z1226 u20 20) u56 56),(R (R Z1226 u20 20) u56 56)⟩,⟨Z2041,(R (R Z5694 u56 56) u120 120),Z2041,Z2041⟩,⟨(R u124 Z3028 124),(R (R Z7038 u16 16) u80 80),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z560,Z4426,Z560,Z560⟩,⟨Z1402,Z5172,Z1402,Z1402⟩,⟨(R u44 Z2253 44),Z6006,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3375,(R (R Z7413 u16 16) u80 80),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3464,(R (R (R Z7438 u16 16) u80 80) u92 92),(R u65 Z26 65)⟩,⟨(R (R Z615 u92 92) u108 108),Z4536,(R (R Z615 u92 92) u108 108),(R (R Z615 u92 92) u108 108)⟩,⟨(R u29 Z1476 29),Z5234,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2326 109),Z6078,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z175,Z3684,Z175,Z175⟩,⟨Z934,Z4769,Z934,Z934⟩,⟨(R (R Z1656 u80 80) u128 128),Z5421,(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u49 Z2532 49),(R (R (R Z6347 u16 16) u80 80) u128 128),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z340,Z4006,Z340,Z340⟩,⟨Z1134,(R (R Z4917 u56 56) u120 120),Z1134,Z1134⟩,⟨Z1856,(R (R Z5573 u56 56) u120 120),Z1856,Z1856⟩,⟨Z2805,(R (R Z6733 u16 16) u80 80),Z2805,Z2805⟩⟩,⟨⟨Z498,(R Z4254 u20 20),Z498,Z498⟩,⟨(R u29 Z1261 29),(R Z5077 u20 20),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2136,Z5742,Z2136,Z2136⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7124 u92 92),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3531,(R (R Z7459 u16 16) u80 80),(R u1 Z43 1)⟩,⟨(R Z695 u16 16),Z4587,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1502 29),(R (R Z5273 u56 56) u120 120),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2411 109),Z6138,(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨Z191,Z3759,Z191,Z191⟩,⟨Z985,Z4799,Z985,Z985⟩,⟨Z1734,Z5448,Z1734,Z1734⟩,⟨(R u49 Z2586 49),Z6426,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z366,Z4047,Z366,Z366⟩,⟨Z1160,(R Z4951 u20 20),Z1160,Z1160⟩,⟨Z1925,Z5611,Z1925,Z1925⟩,⟨(R u113 Z2928 113),Z6844,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z517,Z4318,Z517,Z517⟩,⟨Z1330,Z5109,Z1330,Z1330⟩,⟨(R Z2185 u108 108),(R (R (R Z5807 u56 56) u102 102) u120 120),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R (R Z3259 u125 125) u128 128),Z7248,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3581,(R (R (R Z7488 u16 16) u80 80) u128 128),(R u1 Z91 1)⟩,⟨Z768,(R (R Z4679 u56 56) u120 120),Z768,Z768⟩,⟨(R u29 Z1554 29),(R (R (R Z5323 u20 20) u56 56) u120 120),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2491 49),(R (R Z6234 u16 16) u80 80),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z267,Z3816,Z267,Z267⟩,⟨(R Z1039 u92 92),Z4827,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R Z1812 u103 103),(R (R Z5490 u56 56) u120 120),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2628,(R Z6498 u92 92),Z2628,Z2628⟩⟩,⟨⟨Z395,Z4119,Z395,Z395⟩,⟨Z1195,(R (R Z4987 u56 56) u120 120),Z1195,Z1195⟩,⟨(R u39 Z1996 39),Z5656,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u124 Z2988 124),(R (R Z6940 u16 16) u80 80),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z545,Z4370,Z545,Z545⟩,⟨Z1368,Z5142,Z1368,Z1368⟩,⟨(R Z2236 u108 108),Z5954,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3337,(R (R Z7398 u16 16) u80 80),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3632,Z7742,(R u65 Z129 65)⟩,⟨(R Z906 u20 20),(R Z4742 u102 102),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u93 Z1592 93),(R Z5368 u20 20),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2515 113),(R (R (R Z6307 u16 16) u80 80) u92 92),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z299 u102 102),Z3883,(R Z299 u102 102),(R Z299 u102 102)⟩,⟨Z1107,Z4861,Z1107,Z1107⟩,⟨(R u44 Z1829 44),(R Z5533 u102 102),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u113 Z2714 113),Z6586,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z459,Z4166,Z459,Z459⟩,⟨Z1230,(R Z5028 u102 102),Z1230,Z1230⟩,⟨Z2074,(R Z5708 u102 102),Z2074,Z2074⟩,⟨(R u124 Z3032 124),(R (R Z7070 u16 16) u80 80),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z564,Z4447,Z564,Z564⟩,⟨(R Z1407 u92 92),(R (R Z5179 u56 56) u120 120),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R (R u44 Z2266 44) u60 60),Z6022,(R (R u44 Z2266 44) u60 60),(R (R u44 Z2266 44) u60 60)⟩,⟨Z3393,(R (R Z7418 u16 16) u80 80),Z3393,Z3393⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40899 ok40899)
