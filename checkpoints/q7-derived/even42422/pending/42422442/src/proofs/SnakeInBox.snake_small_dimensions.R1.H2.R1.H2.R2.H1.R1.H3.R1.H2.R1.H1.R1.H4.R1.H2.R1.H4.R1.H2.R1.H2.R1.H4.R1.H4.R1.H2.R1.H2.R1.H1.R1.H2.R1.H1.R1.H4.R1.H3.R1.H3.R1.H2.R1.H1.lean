import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1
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
private def s36304 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1693418338862825528) (lf 13959790604) (lf 155653)) (node (lf 10478164998020038606860) (lf 810737553727979550) (lf 9076689904751377694788) (lf 10478164998020038606860)) (node (lf 11584834534455200006170) (lf 7896161312436369653788) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 53332287348809) (lf 1130538755796418572) (lf 53332287348809) (lf 53332287348809))) (node (node (lf 2751537159) (lf 3375385) (lf 8707908119275567382548) (lf 2751537159)) (node (lf 31338833174565) (lf 100066497396790) (lf 9003074085033454960744) (lf 31338833174565)) (node (lf 1613893) (lf 6641602578033813061672) (lf 1613893) (lf 1613893)) (node (lf 15101304989) (lf 16509747227) (lf 15101304989) (lf 15101304989))) (node (node (lf 95668115988614) (lf 3457353) (lf 135251071254566) (lf 95668115988614)) (node (lf 11142112669538808283150) (lf 6715317487938654404632) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 7969930299079227113608) (lf 8265105209906579554348) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16443547813) (lf 1130537660177088582) (lf 16443547813) (lf 16443547813))) (node (node (lf 118207768879251) (lf 3359103) (lf 9002839860469435924516) (lf 118207768879251)) (node (lf 34638441930791) (lf 9298167903037351002136) (lf 34638441930791) (lf 34638441930791)) (node (lf 64327403610133) (lf 963880277192015936) (lf 64327403610133) (lf 64327403610133)) (node (lf 1135037413930401964) (lf 118756383326216) (lf 1135037413930401964) (lf 1135037413930401964)))) (node (node (node (lf 1597579) (lf 141304224653501) (lf 91268994875406) (lf 1597579)) (node (lf 999903581552459926) (lf 1134993975838007326) (lf 1153055658179723332) (lf 999903581552459926)) (node (lf 9224227824150015983770) (lf 6420241643651337650206) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 119311441764553) (lf 1130504671472320532) (lf 119311441764553) (lf 119311441764553))) (node (node (lf 900803497552822404) (lf 3178789) (lf 7969732112650693017622) (lf 900803497552822404)) (node (lf 11342766217) (lf 116553870237760) (lf 11342766217) (lf 11342766217)) (node (lf 8412634141899923931268) (lf 9297978760649094119464) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 123710025179345) (lf 828753601303609382) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 1220629) (lf 3424599) (lf 129755526299716) (lf 1220629)) (node (lf 11745468585) (lf 8264852997332330070040) (lf 11745468585) (lf 11745468585)) (node (lf 12249052438445024641036) (lf 963865983540789294) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 16577781959) (lf 1130537661385048152) (lf 16577781959) (lf 16577781959))) (node (node (lf 7896026205551489900690) (lf 783715955561054232) (lf 1153022670817132582) (lf 7896026205551489900690)) (node (lf 135802505322663) (lf 7527028272577902870556) (lf 135802505322663) (lf 135802505322663)) (node (lf 134704738771141) (lf 9298113888429124780108) (lf 134704738771141) (lf 134704738771141)) (node (lf 16577880275) (lf 7969741112153366380552) (lf 16577880275) (lf 16577880275)))) (node (node (node (lf 10000343173) (lf 2105568) (lf 8707836058382994440206) (lf 10000343173)) (node (lf 88255274414891845003001860) (lf 963864884028997667) (lf 1153049061244076102) (lf 88255274414891845003001860)) (node (lf 16980091053) (lf 8264925058224903012382) (lf 16980091053) (lf 16980091053)) (node (lf 761931) (lf 1130522263792844822) (lf 761931) (lf 761931))) (node (node (lf 3020005387) (lf 3457327) (lf 1153030366324899862) (lf 3020005387)) (node (lf 1400875) (lf 1008916274136809539) (lf 1400875) (lf 1400875)) (node (lf 57729259987013) (lf 6715398563727063498796) (lf 57729259987013) (lf 57729259987013)) (node (lf 1925349) (lf 1130511270958104632) (lf 1925349) (lf 1925349))) (node (node (lf 99516339626131) (lf 3514795) (lf 16376266868) (lf 99516339626131)) (node (lf 31339638579237) (lf 9297933715856727310360) (lf 31339638579237) (lf 31339638579237)) (node (lf 130305886822541) (lf 8264961099116549947444) (lf 130305886822541) (lf 130305886822541)) (node (lf 1049465172316979368) (lf 138005220016246) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 10330573011789929414664) (lf 1008889885857701912) (lf 1153049059096592422) (lf 10330573011789929414664)) (node (lf 31339772715033) (lf 7379481341585722294300) (lf 31339772715033) (lf 31339772715033)) (node (lf 65426915254295) (lf 1130493675550572552) (lf 65426915254295) (lf 65426915254295)) (node (lf 1135041812513980628) (lf 8560172030501967134728) (lf 1135041812513980628) (lf 1135041812513980628)))) (node (node (node (lf 2617434119) (lf 3293449) (lf 135249863294996) (lf 2617434119)) (node (lf 88859811084653856798556166) (lf 98966985769012) (lf 140753327751276) (lf 88859811084653856798556166)) (node (lf 105015575691422) (lf 954849988058808350) (lf 105015575691422) (lf 105015575691422)) (node (lf 1663131) (lf 13288128539) (lf 1663131) (lf 1663131))) (node (node (lf 918828891447050372) (lf 3440961) (lf 13959987236) (lf 918828891447050372)) (node (lf 11068532857727317475340) (lf 963886881576763476) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 128107132035271) (lf 9297978762848117375020) (lf 128107132035271) (lf 128107132035271)) (node (lf 7852597349) (lf 1130522266879852612) (lf 7852597349) (lf 7852597349))) (node (node (lf 7822230218758660702340) (lf 3252619) (lf 135255768875116) (lf 7822230218758660702340)) (node (lf 134702322573461) (lf 7527091320773662916632) (lf 134702322573461) (lf 134702322573461)) (node (lf 15034097864) (lf 900819985864589366) (lf 15034097864) (lf 15034097864)) (node (lf 8389501005) (lf 6051207670890045292552) (lf 8389501005) (lf 8389501005))) (node (node (lf 972878684850667668) (lf 107212853215260) (lf 8560262128882793775160) (lf 972878684850667668)) (node (lf 101717107875993) (lf 7527091322972686172188) (lf 101717107875993) (lf 101717107875993)) (node (lf 118211661586583) (lf 1098963530357309448) (lf 118211661586583) (lf 118211661586583)) (node (lf 135805928259766) (lf 8707836055084459556872) (lf 135805928259766) (lf 135805928259766))))) (node (node (node (node (lf 77978150488493595035746308) (lf 2072827) (lf 15973056524) (lf 77978150488493595035746308)) (node (lf 990878240020267148) (lf 89620801388574) (lf 1062963874422947908) (lf 990878240020267148)) (node (lf 1548443) (lf 9298122869240100470812) (lf 1548443) (lf 1548443)) (node (lf 5973401625) (lf 828747553117241358) (lf 5973401625) (lf 5973401625))) (node (node (lf 4899151881) (lf 3375389) (lf 101165136543766) (lf 4899151881)) (node (lf 57728185999399) (lf 963877534855512118) (lf 1153056760107286632) (lf 57728185999399)) (node (lf 97926681079912863791333380) (lf 7379481348182792060968) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16980353229) (lf 2097307) (lf 16980353229) (lf 16980353229))) (node (node (lf 18253725708) (lf 3490125) (lf 13960151096) (lf 18253725708)) (node (lf 11745452199) (lf 7822122132363240767512) (lf 11745452199) (lf 11745452199)) (node (lf 8560262142083443753096) (lf 810743594733699118) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7047274567) (lf 138003206504536) (lf 7047274567) (lf 7047274567))) (node (node (lf 100615582834823) (lf 3473791) (lf 8707836070477622345764) (lf 100615582834823)) (node (lf 65424633159703) (lf 6641539521041959993372) (lf 65424633159703) (lf 65424633159703)) (node (lf 102762089264516544363790356) (lf 963882476215304256) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 131407344877742) (lf 134149546344456) (lf 131407344877742) (lf 131407344877742)))) (node (node (node (lf 1089541) (lf 9445872513900345000124) (lf 13959806990) (lf 1089541)) (node (lf 319523) (lf 107213658521640) (lf 130855843971142) (lf 319523)) (node (lf 4362575901) (lf 7379472335485979164702) (lf 4362575901) (lf 4362575901)) (node (lf 119311441666201) (lf 1130531059751780372) (lf 119311441666201) (lf 119311441666201))) (node (node (lf 900812294652502148) (lf 3309861) (lf 8560036930209727168534) (lf 900812294652502148)) (node (lf 128104447402121) (lf 117660831105088) (lf 128104447402121) (lf 128104447402121)) (node (lf 5839069255) (lf 963862685005905960) (lf 5839069255) (lf 5839069255)) (node (lf 141302345474265) (lf 891803996086911014) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 29139004497941) (lf 3359067) (lf 13960265798) (lf 29139004497941)) (node (lf 1409192) (lf 6715371531134182948888) (lf 1409192) (lf 1409192)) (node (lf 114912724082885) (lf 7896107279136445759534) (lf 114912724082885) (lf 114912724082885)) (node (lf 1908841) (lf 1130533264412213352) (lf 1908841) (lf 1908841))) (node (node (lf 1253401) (lf 819738699561877528) (lf 972891879862108198) (lf 1253401)) (node (lf 9076653869361651925142) (lf 6641602571436743295004) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 121510330671253) (lf 9298167936022699835476) (lf 121510330671253) (lf 121510330671253)) (node (lf 2007157) (lf 1153012773199069192) (lf 2007157) (lf 2007157)))) (node (node (node (lf 11074117765) (lf 3195139) (lf 6789077440436839301140) (lf 11074117765)) (node (lf 99517145063557) (lf 1008900880973979692) (lf 1044953874765250648) (lf 99517145063557)) (node (lf 4362592303) (lf 7379508364282998194206) (lf 4362592303) (lf 4362592303)) (node (lf 1810643) (lf 1130537656955863062) (lf 1810643) (lf 1810643))) (node (node (lf 5167620109) (lf 3506485) (lf 140751448227862) (lf 5167620109)) (node (lf 11745468587) (lf 1135017070347386952) (lf 11745468587) (lf 11745468587)) (node (lf 57729259986953) (lf 9297942734051098345516) (lf 57729259986953) (lf 57729259986953)) (node (lf 1925351) (lf 1044936279022436408) (lf 1925351) (lf 1925351))) (node (node (lf 99516339658901) (lf 3178861) (lf 129756868477016) (lf 99516339658901)) (node (lf 64325255864357) (lf 7822203197156533583896) (lf 64325255864357) (lf 64325255864357)) (node (lf 8707854109071898132620) (lf 963869282075672628) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15906726091) (lf 140754334695542) (lf 15906726091) (lf 15906726091))) (node (node (lf 84122774184073) (lf 1135014318682636312) (lf 936857586492817464) (lf 84122774184073)) (node (lf 35737953542169) (lf 8264925057125391384604) (lf 35737953542169) (lf 35737953542169)) (node (lf 12618104419557713788998) (lf 1130504670667014152) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 9298262528114529304756) (lf 936857583271591944) (lf 9298262528114529304756) (lf 9298262528114529304756)))) (node (node (node (lf 10134560903) (lf 3440913) (lf 7969822183543728963604) (lf 10134560903)) (node (lf 96218610196615) (lf 918841538447507508) (lf 140753998839926) (lf 96218610196615)) (node (lf 175926223028284) (lf 7527172388865490616350) (lf 175926223028284) (lf 175926223028284)) (node (lf 6510321741) (lf 1704091) (lf 6510321741) (lf 6510321741))) (node (node (lf 2080497671) (lf 3547567) (lf 15973253156) (lf 2080497671)) (node (lf 11611234445) (lf 1135023667417153620) (lf 11611234445) (lf 11611234445)) (node (lf 128106595147913) (lf 963864884029161516) (lf 128106595147913) (lf 128106595147913)) (node (lf 7315693605) (lf 138004682801220) (lf 7315693605) (lf 7315693605))) (node (node (lf 30238650343447) (lf 3449251) (lf 2097390) (lf 30238650343447)) (node (lf 134702591025317) (lf 954846689523925016) (lf 134702591025317) (lf 134702591025317)) (node (lf 5704933395) (lf 1008906378532094006) (lf 5704933395) (lf 5704933395)) (node (lf 68726792233005) (lf 7305586267904576503816) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1269787) (lf 954852741669879836) (lf 1153040264211398712) (lf 1269787)) (node (lf 101717040857240) (lf 9297978754052024352796) (lf 101717040857240) (lf 101717040857240)) (node (lf 135804653068439) (lf 140747891343368) (lf 135804653068439) (lf 135804653068439)) (node (lf 1112522164304265398) (lf 1153049057083326472) (lf 1112522164304265398) (lf 1112522164304265398))))) (node (node (node (node (lf 1335429) (lf 1711436585663037532) (lf 936849886958518284) (lf 1335429)) (node (lf 1302559) (lf 918823944785068062) (lf 140751448604740) (lf 1302559)) (node (lf 1564827) (lf 6641584558137745408030) (lf 1564827) (lf 1564827)) (node (lf 5973385289) (lf 972862741193359374) (lf 5973385289) (lf 5973385289))) (node (node (lf 92919001325703) (lf 3490077) (lf 127553416003606) (lf 92919001325703)) (node (lf 57727112224777) (lf 109955995140131) (lf 1153056760912593012) (lf 57727112224777)) (node (lf 125907840344261) (lf 7379508369780556333096) (lf 125907840344261) (lf 125907840344261)) (node (lf 15101321375) (lf 828752501791981604) (lf 15101321375) (lf 15101321375))) (node (node (lf 1543675923) (lf 3457359) (lf 15973417016) (lf 1543675923)) (node (lf 11745419407) (lf 6198817661073102192664) (lf 11745419407) (lf 11745419407)) (node (lf 15772262603) (lf 9297969756748374245422) (lf 15772262603) (lf 15772262603)) (node (lf 6912794663) (lf 138005219770486) (lf 6912794663) (lf 6912794663))) (node (node (lf 118208171532435) (lf 116561319460899) (lf 1153049058962374692) (lf 118208171532435)) (node (lf 135802102669491) (lf 7526983236581629083676) (lf 135802102669491) (lf 135802102669491)) (node (lf 119311307530437) (lf 1008922871206674496) (lf 119311307530437) (lf 119311307530437)) (node (lf 3014764) (lf 6789140484234552836104) (lf 3014764) (lf 3014764)))) (node (node (node (lf 4630585349) (lf 25636552766) (lf 15973072910) (lf 4630585349)) (node (lf 1368227) (lf 1134999476013858856) (lf 8560262136579375169606) (lf 1368227)) (node (lf 8389107765) (lf 8264916051025648255006) (lf 8389107765) (lf 8389107765)) (node (lf 123709622395033) (lf 1130538756333289492) (lf 123709622395033) (lf 123709622395033))) (node (node (lf 11476770955) (lf 3260711) (lf 9076626829067826954262) (lf 11476770955)) (node (lf 101716168319113) (lf 138549404860480) (lf 101716168319113) (lf 101716168319113)) (node (lf 127008023044231) (lf 7822320299542938452008) (lf 127008023044231) (lf 127008023044231)) (node (lf 1013431976714764496) (lf 1044926383417786406) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 46732801187861) (lf 3490139) (lf 15973531718) (lf 46732801187861)) (node (lf 7717953587) (lf 7895963151853741735960) (lf 7717953587) (lf 7717953587)) (node (lf 112713566560397) (lf 9298077843139431333934) (lf 112713566560397) (lf 112713566560397)) (node (lf 860201) (lf 1108013062084804712) (lf 860201) (lf 860201))) (node (node (lf 31337759301641) (lf 900803493190197272) (lf 1098992669428711462) (lf 31337759301641)) (node (lf 1515577) (lf 7527046286976412385308) (lf 1515577) (lf 1515577)) (node (lf 9003002018649834406036) (lf 698136016694919176) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 7852433461) (lf 8707691939896383438856) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 13221798021) (lf 3416479) (lf 101165002326036) (lf 13221798021)) (node (lf 8412526040113757855906) (lf 95668450885678) (lf 1108004269548552280) (lf 8412526040113757855906)) (node (lf 4228309023) (lf 8264952079822667284510) (lf 4228309023) (lf 4228309023)) (node (lf 1827027) (lf 11007123492) (lf 1827027) (lf 1827027))) (node (node (lf 112710479093899) (lf 3277113) (lf 9076770944255903072278) (lf 112710479093899)) (node (lf 15772016811) (lf 963882483530252364) (lf 15772016811) (lf 15772016811)) (node (lf 57730333745161) (lf 7822230229749414133804) (lf 57730333745161) (lf 57730333745161)) (node (lf 1990891) (lf 138004682702904) (lf 1990891) (lf 1990891))) (node (node (lf 117110136316053) (lf 3408241) (lf 17181638744) (lf 117110136316053)) (node (lf 93091568025198314593337380) (lf 6715425574329711493144) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 183623408467982) (lf 7822338320538517733428) (lf 183623408467982) (lf 183623408467982)) (node (lf 15772246187) (lf 1071934785766670344) (lf 15772246187) (lf 15772246187))) (node (node (lf 119307280507017) (lf 774708756574732316) (lf 9002902921859335503928) (lf 119307280507017)) (node (lf 3825639449) (lf 7379508363183486566428) (lf 3825639449) (lf 3825639449)) (node (lf 119311441748119) (lf 114359612276744) (lf 119311441748119) (lf 119311441748119)) (node (lf 974903) (lf 972891877848842248) (lf 974903) (lf 974903)))) (node (node (node (lf 11208351879) (lf 3522835) (lf 972891878654148628) (lf 11208351879)) (node (lf 127005875364007) (lf 963869282075697204) (lf 1153049062452035672) (lf 127005875364007)) (node (lf 565315) (lf 9298077834343338311710) (lf 565315) (lf 565315)) (node (lf 8389369941) (lf 15570526312) (lf 8389369941) (lf 8389369941))) (node (node (lf 3154239499) (lf 3293509) (lf 101166210285606) (lf 3154239499)) (node (lf 15906218149) (lf 1135024762163740739) (lf 15906218149) (lf 15906218149)) (node (lf 128107668906181) (lf 9298059827641410191404) (lf 128107668906181) (lf 128107668906181)) (node (lf 15906709733) (lf 1130538759554515012) (lf 15906709733) (lf 15906709733))) (node (node (lf 47832447049751) (lf 3219847) (lf 6789149506826970382372) (lf 47832447049751)) (node (lf 6936804533563976614036) (lf 7822320290746845429784) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16309215443) (lf 8265042165009354391606) (lf 16309215443) (lf 16309215443)) (node (lf 130307900154029) (lf 8707538817509052563464) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1286299) (lf 963877533110681628) (lf 1153049060304551992) (lf 1286299)) (node (lf 516157) (lf 963856087936139292) (lf 516157) (lf 516157)) (node (lf 9076798002144061571222) (lf 1130494775330652172) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 7986815065) (lf 1153056753664835592) (lf 7986815065) (lf 7986815065))))) (node (node (node (node (lf 1335431) (lf 14020088509751603462204) (lf 1153040261258608652) (lf 1335431)) (node (lf 10551816850382935736334) (lf 963877533244899358) (lf 1153040265016705092) (lf 10551816850382935736334)) (node (lf 2056371) (lf 7822176178857304195102) (lf 2056371) (lf 2056371)) (node (lf 6510288921) (lf 10403086356) (lf 6510288921) (lf 6510288921))) (node (node (lf 110511187370117) (lf 3440927) (lf 135249997512726) (lf 110511187370117)) (node (lf 11342766245) (lf 112161125400640) (lf 11342766245) (lf 11342766245)) (node (lf 125908377247941) (lf 819747495453573160) (lf 125908377247941) (lf 125908377247941)) (node (lf 193520556802136) (lf 1044925283906158628) (lf 193520556802136) (lf 193520556802136))) (node (node (lf 14161191059) (lf 3424597) (lf 108864805060676) (lf 14161191059)) (node (lf 16040452239) (lf 711652308303462424) (lf 16040452239) (lf 16040452239)) (node (lf 1679437) (lf 8264961095818015064110) (lf 1679437) (lf 1679437)) (node (lf 15638257831) (lf 1130531064315183192) (lf 15638257831) (lf 15638257831))) (node (node (lf 118209782210711) (lf 711652308504789016) (lf 8560118003799113007142) (lf 118209782210711)) (node (lf 101717107859607) (lf 9297870667660967264284) (lf 101717107859607) (lf 101717107859607)) (node (lf 117112149942421) (lf 1135030259721961536) (lf 117112149942421) (lf 117112149942421)) (node (lf 13651122103080490516530) (lf 9076536749378697986056) (lf 13651122103080490516530) (lf 13651122103080490516530)))) (node (node (node (lf 2483200005) (lf 17249042656) (lf 936849887092736014) (lf 2483200005)) (node (lf 29140078370853) (lf 94568939257900) (lf 1153040265150922822) (lf 29140078370853)) (node (lf 12685058221) (lf 783713200876404766) (lf 12685058221) (lf 12685058221)) (node (lf 977398781112287384) (lf 1130504671606538262) (lf 977398781112287384) (lf 977398781112287384))) (node (node (lf 13624500363) (lf 3375405) (lf 7969876227838769135638) (lf 13624500363)) (node (lf 15637881001) (lf 954873077803057219) (lf 15637881001) (lf 15637881001)) (node (lf 8486466154191170060422) (lf 9298113868637915480104) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1153045214430691536) (lf 1130537658029604902) (lf 1153045214430691536) (lf 1153045214430691536))) (node (node (lf 83418980840616371454885892) (lf 3408225) (lf 14497218648) (lf 83418980840616371454885892)) (node (lf 12282388627) (lf 6715389545532692463640) (lf 12282388627) (lf 12282388627)) (node (lf 114912724033677) (lf 8265105211006091182126) (lf 114912724033677) (lf 114912724033677)) (node (lf 128108474212521) (lf 138004683128940) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 48929945329673) (lf 954846689523949592) (lf 8707836071577133973542) (lf 48929945329673)) (node (lf 3825655861) (lf 9297933718055750565916) (lf 3825655861) (lf 3825655861)) (node (lf 1761367) (lf 1130485978969063432) (lf 1761367) (lf 1761367)) (node (lf 134706483601589) (lf 1153022668803866632) (lf 134706483601589) (lf 134706483601589)))) (node (node (node (lf 2617319431) (lf 3547567) (lf 127553281785876) (lf 2617319431)) (node (lf 1368103) (lf 1135002774548742190) (lf 1099005866386817128) (lf 1368103)) (node (lf 516127) (lf 8264961087021922041886) (lf 516127) (lf 516127)) (node (lf 1728715) (lf 16845832248) (lf 1728715) (lf 1728715))) (node (node (lf 112711552835717) (lf 3522875) (lf 91270471270436) (lf 112711552835717)) (node (lf 59926403964965) (lf 1135019264605519939) (lf 59926403964965) (lf 59926403964965)) (node (lf 119310502125765) (lf 819749694476828716) (lf 119310502125765) (lf 119310502125765)) (node (lf 1990819) (lf 891820488761327684) (lf 1990819) (lf 1990819))) (node (node (lf 117110136283269) (lf 3506545) (lf 135255500439656) (lf 117110136283269)) (node (lf 101716973740181) (lf 8264952076524132401176) (lf 101716973740181) (lf 101716973740181)) (node (lf 123709085556937) (lf 7896161325630509187124) (lf 123709085556937) (lf 123709085556937)) (node (lf 7315742765) (lf 7969660047360073564168) (lf 7315742765) (lf 7315742765))) (node (node (lf 119309428007061) (lf 819744752848519196) (lf 1044949475108126776) (lf 119309428007061)) (node (lf 3825541145) (lf 8264952078723155656732) (lf 3825541145) (lf 3825541145)) (node (lf 135804250415303) (lf 1130531058946473992) (lf 135804250415303) (lf 135804250415303)) (node (lf 7986667575) (lf 1098992667415445512) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 13356032135) (lf 3162391) (lf 1098992668220751892) (lf 13356032135)) (node (lf 8486285992611741450374) (lf 1008913530995081268) (lf 9076897081329353392216) (lf 8486285992611741450374)) (node (lf 1614019) (lf 8265105202209998159902) (lf 1614019) (lf 1614019)) (node (lf 8389369885) (lf 1949851) (lf 8389369885) (lf 8389369885))) (node (node (lf 783713206178758790) (lf 3260743) (lf 127554489745446) (lf 783713206178758790)) (node (lf 130303739076749) (lf 6198808653873847435288) (lf 130303739076749) (lf 130303739076749)) (node (lf 119311039013001) (lf 9298077842039919706156) (lf 119311039013001) (lf 119311039013001)) (node (lf 16443613413) (lf 1130522267014070342) (lf 16443613413) (lf 16443613413))) (node (node (lf 84023517546404981246148614) (lf 3441021) (lf 8707610890496253411364) (lf 84023517546404981246148614)) (node (lf 9002857884217955877012) (lf 9298077831044803428376) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 64327135158341) (lf 8265105215404137693238) (lf 64327135158341) (lf 64327135158341)) (node (lf 139104127393965) (lf 101164197019656) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1286173) (lf 1135014318951071772) (lf 1153056756886061112) (lf 1286173)) (node (lf 516147) (lf 8265042150715703230492) (lf 516147) (lf 516147)) (node (lf 1777753) (lf 972862741059141644) (lf 1777753) (lf 1777753)) (node (lf 7852597305) (lf 91268860657676) (lf 7852597305) (lf 7852597305)))))) (node (node (node (node (node (lf 548869) (lf 1693418338862694456) (lf 118756651761676) (lf 548869)) (node (lf 103914386137229) (lf 878300893987373086) (lf 1153030369411907652) (lf 103914386137229)) (node (lf 1564861) (lf 8265096193911231774748) (lf 1564861) (lf 1564861)) (node (lf 6510288983) (lf 140747891376140) (lf 6510288983) (lf 6510288983))) (node (node (lf 4899020807) (lf 3408153) (lf 140753461477396) (lf 4899020807)) (node (lf 22542605918217) (lf 100060054945846) (lf 1153051262549065832) (lf 22542605918217)) (node (lf 46734412161093) (lf 774711499179786280) (lf 46734412161093) (lf 46734412161093)) (node (lf 14832804045) (lf 16510050422) (lf 14832804045) (lf 14832804045))) (node (node (lf 783713206178758790) (lf 3375437) (lf 17181229094) (lf 783713206178758790)) (node (lf 1360121175480811558) (lf 702645109048705048) (lf 1360121175480811558) (lf 1360121175480811558)) (node (lf 8560226109437932765320) (lf 9298122878036193493036) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15369543845) (lf 1130538759688732742) (lf 15369543845) (lf 15369543845))) (node (node (lf 87421443301511) (lf 3383707) (lf 7969885242734605287460) (lf 87421443301511)) (node (lf 31339772698647) (lf 6198817663272125448220) (lf 31339772698647) (lf 31339772698647)) (node (lf 51132995510293) (lf 1008916274136809536) (lf 51132995510293) (lf 51132995510293)) (node (lf 1135037413527748780) (lf 127552476479496) (lf 1135037413527748780) (lf 1135037413527748780)))) (node (node (node (lf 1335443) (lf 139104664527037) (lf 101164599672846) (lf 1335443)) (node (lf 999903581552459918) (lf 1135014319085289502) (lf 1153056757691367492) (lf 999903581552459918)) (node (lf 1548349) (lf 6641602572536254922782) (lf 1548349) (lf 1548349)) (node (lf 119311441764505) (lf 1130512368053829652) (lf 119311441764505) (lf 119311441764505))) (node (node (lf 900812293645844612) (lf 3195173) (lf 8560027923010472411158) (lf 900812293645844612)) (node (lf 15637749927) (lf 116561319460928) (lf 15637749927) (lf 15637749927)) (node (lf 8412670170696942895236) (lf 900812289283194920) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 141302345490649) (lf 1130504672680280102) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 15944596496403) (lf 3490135) (lf 134153572876356) (lf 15944596496403)) (node (lf 11678351528) (lf 9297870665461944008728) (lf 11678351528) (lf 11678351528)) (node (lf 12249124496039062568972) (lf 1008901980485582894) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 16577781927) (lf 1130538760896692312) (lf 16577781927) (lf 16577781927))) (node (node (lf 7896026202252887867526) (lf 810737553325326360) (lf 936856485773213734) (lf 7896026202252887867526)) (node (lf 135801968320663) (lf 8264898035527627112476) (lf 135801968320663) (lf 135801968320663)) (node (lf 119311307415701) (lf 9298122895628379537484) (lf 119311307415701) (lf 119311307415701)) (node (lf 16577880243) (lf 8560036922513145774088) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 11074084997) (lf 17249042656) (lf 1153040261392826382) (lf 11074084997)) (node (lf 88255274414894044026257412) (lf 963864889196724268) (lf 140753461887046) (lf 88255274414894044026257412)) (node (lf 16980091037) (lf 9297942726354516951070) (lf 16980091037) (lf 16980091037)) (node (lf 680011) (lf 1044920335768289302) (lf 680011) (lf 680011))) (node (node (lf 24740957888523) (lf 3522863) (lf 972891878788366358) (lf 24740957888523)) (node (lf 3154485291) (lf 1008916280780783688) (lf 3154485291) (lf 3154485291)) (node (lf 40136939708425) (lf 783720897457799212) (lf 40136939708425) (lf 40136939708425)) (node (lf 1990885) (lf 1130512370469748792) (lf 1990885) (lf 1990885))) (node (node (lf 117108525670547) (lf 3539297) (lf 16510484598) (lf 117108525670547)) (node (lf 29140480991253) (lf 6715398552731947221016) (lf 29140480991253) (lf 29140480991253)) (node (lf 8707854109071898132676) (lf 900818886352961588) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 128108541313192) (lf 17181925614) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 10330573028832560988180) (lf 1008913529116033048) (lf 140753461624870) (lf 10330573028832560988180)) (node (lf 3825655849) (lf 7527055294175667142684) (lf 3825655849) (lf 3825655849)) (node (lf 65426781003847) (lf 747682759421771784) (lf 65426781003847) (lf 65426781003847)) (node (lf 1135041812513980596) (lf 8707745983091911983112) (lf 1135041812513980596) (lf 1135041812513980596)))) (node (node (node (lf 4764917767) (lf 3326217) (lf 17181081620) (lf 4764917767)) (node (lf 88859811120682653817520134) (lf 107214463828020) (lf 135255903830134) (lf 88859811120682653817520134)) (node (lf 1441187619047702584) (lf 963857187447767070) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 9224371956932425629850) (lf 13288824902) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 918828892453707914) (lf 3473729) (lf 118758262374436) (lf 918828892453707914)) (node (lf 11068532865973856059404) (lf 1008922871206674499) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 114912455614601) (lf 900814488306450476) (lf 114912455614601) (lf 114912455614601)) (node (lf 7047258181) (lf 1044942876092203076) (lf 7047258181) (lf 7047258181))) (node (node (lf 7822230220957683957892) (lf 3375481) (lf 17181802604) (lf 7822230220957683957892)) (node (lf 103916265447589) (lf 8264961083723387158552) (lf 103916265447589) (lf 103916265447589)) (node (lf 123159329734856) (lf 918834384642506806) (lf 123159329734856) (lf 123159329734856)) (node (lf 8389500973) (lf 6124994647185017716744) (lf 8389500973) (lf 8389500973))) (node (node (lf 7969822186296669536392) (lf 900827138327379996) (lf 1071975470918729784) (lf 7969822186296669536392)) (node (lf 101716973658265) (lf 7822239228152575868956) (lf 101716973658265) (lf 101716973658265)) (node (lf 135804116164759) (lf 1130537656016338952) (lf 135804116164759) (lf 135804116164759)) (node (lf 135805928128694) (lf 1153040260990173192) (lf 135805928128694) (lf 135805928128694))))) (node (node (node (node (lf 1106053) (lf 2056435) (lf 134149814779916) (lf 1106053)) (node (lf 990895282651873428) (lf 86865915412510) (lf 130855843954756) (lf 990895282651873428)) (node (lf 2056381) (lf 9298167905236374257692) (lf 2056381) (lf 2056381)) (node (lf 53332287332425) (lf 882790748645785614) (lf 53332287332425) (lf 53332287332425))) (node (node (lf 4899282953) (lf 3391773) (lf 108861718052886) (lf 4899282953)) (node (lf 57727112241161) (lf 1008906378532118582) (lf 1153055660864077932) (lf 57727112241161)) (node (lf 97926681115941660810297348) (lf 8264925063722461151272) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 14832738461) (lf 2097403) (lf 14832738461) (lf 14832738461))) (node (node (lf 18253725704) (lf 3539277) (lf 118759604551736) (lf 18253725704)) (node (lf 11745452175) (lf 7895909108658213191704) (lf 11745452175) (lf 11745452175)) (node (lf 1663051) (lf 7527082325669036064814) (lf 1663051) (lf 1663051)) (node (lf 7047274535) (lf 127557308735592) (lf 7047274535) (lf 7047274535))) (node (node (lf 118207768879239) (lf 3506559) (lf 1153040262869221412) (lf 118207768879239)) (node (lf 93696104730989123407855638) (lf 6715326497336932417564) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 102762974726248130400632852) (lf 1008918473160097856) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16040935598) (lf 135249057988616) (lf 16040935598) (lf 16040935598)))) (node (node (node (lf 872488965) (lf 9445872513899808129212) (lf 118756785979406) (lf 872488965)) (node (lf 352291) (lf 900812295390167080) (lf 1098992671576195142) (lf 352291)) (node (lf 8389140541) (lf 7527046288075924013086) (lf 8389140541) (lf 8389140541)) (node (lf 123709622493385) (lf 138004682407956) (lf 123709622493385) (lf 123709622493385))) (node (node (lf 1138699) (lf 3326245) (lf 7305739397988488773654) (lf 1138699)) (node (lf 12416524453) (lf 123156241842240) (lf 12416524453) (lf 12416524453)) (node (lf 98531217821732469624815622) (lf 1008898681950699560) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 141302345474257) (lf 1130512369261789222) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 46731190542357) (lf 3391835) (lf 118760544075846) (lf 46731190542357)) (node (lf 1466419) (lf 756688304577249304) (lf 1466419) (lf 1466419)) (node (lf 130306155323595) (lf 9298059828740921819182) (lf 130306155323595) (lf 130306155323595)) (node (lf 860263) (lf 130857454231656) (lf 860263) (lf 860263))) (node (node (lf 13745439023113) (lf 878301993096364056) (lf 1044949473900167206) (lf 13745439023113)) (node (lf 9076626847213796245654) (lf 6715389547731715719196) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 134704470204565) (lf 9298167937122211463254) (lf 134704470204565) (lf 134704470204565)) (node (lf 8389566579) (lf 936849886690082824) (lf 8389566579) (lf 8389566579)))) (node (node (node (lf 13221601413) (lf 3219847) (lf 7969669061156398088212) (lf 13221601413)) (node (lf 99517413499013) (lf 1008913530458210348) (lf 1062968273274765400) (lf 99517413499013)) (node (lf 4362592287) (lf 7527082316872943042590) (lf 4362592287) (lf 4362592287)) (node (lf 1810635) (lf 1107970730551590934) (lf 1810635) (lf 1810635))) (node (node (lf 5167751181) (lf 3522869) (lf 8560262110191096102934) (lf 5167751181)) (node (lf 11611234443) (lf 954875282128011340) (lf 11611234443) (lf 11611234443)) (node (lf 57730333745221) (lf 810742495222071340) (lf 57730333745221) (lf 57730333745221)) (node (lf 1990887) (lf 1130531062167699512) (lf 1990887) (lf 1990887))) (node (node (lf 117108525703317) (lf 3244397) (lf 15973679192) (lf 117108525703317)) (node (lf 64325255864341) (lf 7895990173451506008088) (lf 64325255864341) (lf 64325255864341)) (node (lf 8707854107422429315212) (lf 1008905279020466228) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15906726059) (lf 76974940848136) (lf 15906726059) (lf 15906726059))) (node (node (lf 101715094462613) (lf 734173611149213724) (lf 7969885253729721565240) (lf 101715094462613)) (node (lf 4362543157) (lf 9297942725255005323292) (lf 4362543157) (lf 4362543157)) (node (lf 12618104419557713788950) (lf 882790748243132424) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 1135041811574325428) (lf 7969885227341442498568) (lf 1135041811574325428) (lf 1135041811574325428)))) (node (node (node (lf 11208302727) (lf 3457297) (lf 1153022669609173012) (lf 11208302727)) (node (lf 100616656707719) (lf 954862087988478004) (lf 8707908156658962727000) (lf 100616656707719)) (node (lf 175926223028280) (lf 7896107270340352737310) (lf 175926223028280) (lf 175926223028280)) (node (lf 8389402717) (lf 2056400) (lf 8389402717) (lf 8389402717))) (node (node (lf 3154370575) (lf 3178821) (lf 134151425392676) (lf 3154370575)) (node (lf 15906218155) (lf 1008923970718318659) (lf 15906218155) (lf 15906218155)) (node (lf 119311039013061) (lf 1008900880973955116) (lf 119311039013061) (lf 119311039013061)) (node (lf 7852564549) (lf 1098986071620747332) (lf 7852564549) (lf 7852564549))) (node (node (lf 47830836387863) (lf 3506553) (lf 135256305746036) (lf 47830836387863)) (node (lf 134702591025301) (lf 963853888912883736) (lf 134702591025301) (lf 134702591025301)) (node (lf 14430150867) (lf 1135007169977516086) (lf 14430150867) (lf 14430150867)) (node (lf 110016824868412175078228012) (lf 936831194992132104) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 237595) (lf 954870333855924252) (lf 8707908139066776682552) (lf 237595)) (node (lf 833265998702641304) (lf 900805692213428252) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 135804116066455) (lf 140754333794312) (lf 135804116066455) (lf 135804116066455)) (node (lf 7986913385) (lf 9003074032256896827400) (lf 7986913385) (lf 7986913385))))) (node (node (node (node (lf 1597573) (lf 1711436585663037500) (lf 140751448145932) (lf 1597573)) (node (lf 34636696838159) (lf 954849988058832926) (lf 8560262135479863541828) (lf 34636696838159)) (node (lf 2056383) (lf 6715371534432717832222) (lf 2056383) (lf 2056383)) (node (lf 5973385241) (lf 1044920335231418382) (lf 5973385241) (lf 5973385241))) (node (node (lf 110511187370119) (lf 3522845) (lf 129752439291926) (lf 110511187370119)) (node (lf 57728185999369) (lf 109962102112320) (lf 57728185999369) (lf 57728185999369)) (node (lf 112713432342661) (lf 7822230227550390878248) (lf 112713432342661) (lf 112713432342661)) (node (lf 14967038111) (lf 882795697320525860) (lf 14967038111) (lf 14967038111))) (node (node (lf 82814444134824463330082835) (lf 3539279) (lf 134152767569976) (lf 82814444134824463330082835)) (node (lf 16040452263) (lf 6346391613663047041048) (lf 16040452263) (lf 16040452263)) (node (lf 13758980235) (lf 819750793988456494) (lf 13758980235) (lf 13758980235)) (node (lf 16040927463) (lf 17181573275) (lf 16040927463) (lf 16040927463))) (node (node (lf 118209782145171) (lf 734172511369134104) (lf 7305739406784581795878) (lf 118209782145171)) (node (lf 105015777091751) (lf 7822131141761518780444) (lf 105015777091751) (lf 105015777091751)) (node (lf 134704738771155) (lf 1135023662652096576) (lf 134704738771155) (lf 134704738771155)) (node (lf 3014760) (lf 7969732104954111623176) (lf 3014760) (lf 3014760)))) (node (node (node (lf 1409392645) (lf 25636552766) (lf 134149948997646) (lf 1409392645)) (node (lf 1400995) (lf 783720904101576748) (lf 1071975471858253894) (lf 1400995)) (node (lf 4094009373) (lf 9297933719155262193694) (lf 4094009373) (lf 4094009373)) (node (lf 1008925627905638600) (lf 140754333892628) (lf 1008925627905638600) (lf 1008925627905638600))) (node (node (lf 13624254603) (lf 3309863) (lf 1153022669743390742) (lf 13624254603)) (node (lf 128105521160357) (lf 138546787147840) (lf 128105521160357) (lf 128105521160357)) (node (lf 1035945575462789314) (lf 9298059825442386935848) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1153045214564942040) (lf 1130531060959739942) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 46732801122309) (lf 3539291) (lf 134153707094086) (lf 46732801122309)) (node (lf 12282405043) (lf 8264898033328603856920) (lf 12282405043) (lf 12282405043)) (node (lf 130305886871693) (lf 7896161322331974303790) (lf 130305886871693) (lf 130305886871693)) (node (lf 7047028777) (lf 1130538761970434152) (lf 7047028777) (lf 7047028777))) (node (node (lf 48929945346057) (lf 918823944382414872) (lf 1107999868683468838) (lf 48929945346057)) (node (lf 35737953558581) (lf 7822194192156302082076) (lf 35737953558581) (lf 35737953558581)) (node (lf 9002984002601856041108) (lf 698139315229851656) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 68727329169461) (lf 1071957875511197704) (lf 68727329169461) (lf 68727329169461)))) (node (node (node (lf 1105927) (lf 3449251) (lf 107762072190996) (lf 1105927)) (node (lf 8412490009117514285188) (lf 107214061174830) (lf 140751985573976) (lf 8412490009117514285188)) (node (lf 516151) (lf 9297969747952281223198) (lf 516151) (lf 516151)) (node (lf 1827019) (lf 16845668388) (lf 1827019) (lf 1827019))) (node (node (lf 112711552835723) (lf 3359035) (lf 1153040261929697302) (lf 112711552835723)) (node (lf 15771984011) (lf 1008918477656555596) (lf 15771984011) (lf 15771984011)) (node (lf 12101532535098123534344) (lf 7896017206044386557996) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 1925315) (lf 1130537659237564472) (lf 1925315) (lf 1925315))) (node (node (lf 99516339626117) (lf 3441009) (lf 129757942218856) (lf 99516339626117)) (node (lf 93091568025198314593337364) (lf 810731500105793560) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 22414966798) (lf 7896125296833490157620) (lf 22414966798) (lf 22414966798)) (node (lf 9224444023324234301610) (lf 5534689829625983565832) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 119309428007063) (lf 783715955829489692) (lf 9076689898154307928120) (lf 119309428007063)) (node (lf 35737953443865) (lf 7527082315773431414812) (lf 35737953443865) (lf 35737953443865)) (node (lf 122610110881991) (lf 972862740790706184) (lf 122610110881991) (lf 122610110881991)) (node (lf 7986667575) (lf 1044949471886901256) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 13355835527) (lf 3178773) (lf 1044949472692207636) (lf 13355835527)) (node (lf 127005875298439) (lf 963877534721294388) (lf 1153051261475323992) (lf 127005875298439)) (node (lf 581699) (lf 7896161313535881281566) (lf 581699) (lf 581699)) (node (lf 6241820701) (lf 16846225512) (lf 6241820701) (lf 6241820701))) (node (node (lf 3154370575) (lf 3342661) (lf 108862791794726) (lf 3154370575)) (node (lf 12684992653) (lf 1135024766928781398) (lf 12684992653) (lf 12684992653)) (node (lf 119310502109321) (lf 7822338316140471222316) (lf 119310502109321) (lf 119310502109321)) (node (lf 16443580645) (lf 140754334285892) (lf 16443580645) (lf 16443580645))) (node (node (lf 84022336846697872777953286) (lf 3375485) (lf 7305658340891777351716) (lf 84022336846697872777953286)) (node (lf 9002857885867424759972) (lf 7896107267041817853976) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14430134419) (lf 7822338321638029361206) (lf 14430134419) (lf 14430134419)) (node (lf 139104127590605) (lf 1153003977105915912) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1302683) (lf 1008895937198424092) (lf 1108016362565845048) (lf 1302683)) (node (lf 499763) (lf 1008892084880932892) (lf 499763) (lf 499763)) (node (lf 9076770979996205891734) (lf 828747552983023628) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 7986815033) (lf 81373255860236) (lf 7986815033) (lf 7986815033))))) (node (node (node (node (lf 1597575) (lf 141304224719085) (lf 1153049057351761932) (lf 1597575)) (node (lf 122606218043535) (lf 1008893184392585246) (lf 8707908145663846449220) (lf 122606218043535)) (node (lf 1400987) (lf 7895963155152276619294) (lf 1400987) (lf 1400987)) (node (lf 5973286937) (lf 738675560972320788) (lf 5973286937) (lf 5973286937))) (node (node (lf 110512261111941) (lf 3473695) (lf 17181098006) (lf 110512261111941)) (node (lf 101716168335525) (lf 112155286855744) (lf 101716168335525) (lf 101716168335525)) (node (lf 117111747289221) (lf 7379517376979811090472) (lf 117111747289221) (lf 117111747289221)) (node (lf 193520556802136) (lf 1130531060825522212) (lf 193520556802136) (lf 193520556802136))) (node (node (lf 12013723795) (lf 3490133) (lf 13960249412) (lf 12013723795)) (node (lf 96218744414351) (lf 7526983234382605828120) (lf 96218744414351) (lf 96218744414351)) (node (lf 59928551710789) (lf 900815587818078254) (lf 59928551710789) (lf 59928551710789)) (node (lf 16577847527) (lf 1130533263338471512) (lf 16577847527) (lf 16577847527))) (node (node (lf 118209782145159) (lf 878288798956634136) (lf 8707691956389057855526) (lf 118209782145159)) (node (lf 135802102669479) (lf 6715371533333206204444) (lf 135802102669479) (lf 135802102669479)) (node (lf 134704470319253) (lf 9298113886230101524552) (lf 134704470319253) (lf 134704470319253)) (node (lf 16577896691) (lf 6789149491433807593480) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 4630683653) (lf 2105596) (lf 9076626824669780443150) (lf 4630683653)) (node (lf 29140078338053) (lf 107213926957100) (lf 1071984267951407174) (lf 29140078338053)) (node (lf 12685058205) (lf 7379481342685233922078) (lf 12685058205) (lf 12685058205)) (node (lf 1008925627905540248) (lf 1130511268676403222) (lf 1008925627905540248) (lf 1008925627905540248))) (node (node (lf 7453250302387237781643) (lf 3391789) (lf 9076680872263355498518) (lf 7453250302387237781643)) (node (lf 15637749897) (lf 954873085252239432) (lf 15637749897) (lf 15637749897)) (node (lf 1035945575395639430) (lf 8265105207707556298792) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 876647) (lf 1130538757541249062) (lf 876647) (lf 876647))) (node (node (lf 86321931657363) (lf 3440993) (lf 15570960488) (lf 86321931657363)) (node (lf 16308953267) (lf 774702703086764056) (lf 16308953267) (lf 16308953267)) (node (lf 130306155323533) (lf 9298122879135705120814) (lf 130306155323533) (lf 130306155323533)) (node (lf 128108541542600) (lf 134156391768180) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 48932092846101) (lf 954870333587488792) (lf 1153040263003439142) (lf 48932092846101)) (node (lf 35737953558569) (lf 6641611578635998052380) (lf 35737953558569) (lf 35737953558569)) (node (lf 48934106587207) (lf 10402988040) (lf 48934106587207) (lf 48934106587207)) (node (lf 139104664461525) (lf 7305793433487435923464) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 4764803079) (lf 3383707) (lf 129752305074196) (lf 4764803079)) (node (lf 30239724216359) (lf 1135014320159031342) (lf 1108013065641574504) (lf 30239724216359)) (node (lf 12819292335) (lf 9297978755151535980574) (lf 12819292335) (lf 12819292335)) (node (lf 2056403) (lf 13153894427) (lf 2056403) (lf 2056403))) (node (node (lf 112711552966797) (lf 3350935) (lf 101166076067876) (lf 112711552966797)) (node (lf 59926403915789) (lf 1135019269370642508) (lf 59926403915789) (lf 59926403915789)) (node (lf 128106595147973) (lf 7822239236948668891180) (lf 128106595147973) (lf 128106595147973)) (node (lf 8929278100447367282850) (lf 1130512371275055172) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 6641530511650192507012) (lf 3539313) (lf 17181769832) (lf 6641530511650192507012)) (node (lf 134702591025331) (lf 9297969744653746339864) (lf 134702591025331) (lf 134702591025331)) (node (lf 123159329734856) (lf 9298113875234985246772) (lf 123159329734856) (lf 123159329734856)) (node (lf 59930564993069) (lf 8707529810309797806088) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 119309428007049) (lf 819740898585133084) (lf 130855843856440) (lf 119309428007049)) (node (lf 94298575369917379513745432) (lf 9297969746852769595420) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 119311441649815) (lf 1130533257969762312) (lf 119311441649815) (lf 119311441649815)) (node (lf 135805995245751) (lf 1107999866670202888) (lf 135805995245751) (lf 135805995245751)))) (node (node (node (lf 7305658333200028598407) (lf 3211543) (lf 140751448211476) (lf 7305658333200028598407)) (node (lf 8486322021408760414342) (lf 1135006073083625524) (lf 1153055659521900632) (lf 8486322021408760414342)) (node (lf 1630403) (lf 9298122870339612098590) (lf 1630403) (lf 1630403)) (node (lf 15101305045) (lf 2056430) (lf 15101305045) (lf 15101305045))) (node (node (lf 86871016292486) (lf 3293511) (lf 129753513033766) (lf 86871016292486)) (node (lf 8707709974640019669132) (lf 6346382606463792283672) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 128107132035209) (lf 7896161321232462676012) (lf 128107132035209) (lf 128107132035209)) (node (lf 15906676933) (lf 1044943975603830854) (lf 15906676933) (lf 15906676933))) (node (node (lf 84023517546408279848181766) (lf 3473789) (lf 7305739405685070168100) (lf 84023517546408279848181766)) (node (lf 9002857885867424645268) (lf 7896161310237346398232) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 46734814781461) (lf 9298167919530025418806) (lf 46734814781461) (lf 46734814781461)) (node (lf 1135037413930598604) (lf 107761266884616) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 10478020865789331144716) (lf 774708756708950046) (lf 936857587298123844) (lf 10478020865789331144716)) (node (lf 516139) (lf 7822338307344378200092) (lf 516139) (lf 516139)) (node (lf 53332287348821) (lf 1044920335097200652) (lf 53332287348821) (lf 53332287348821)) (node (lf 7852466233) (lf 101164465455116) (lf 7852466233) (lf 7852466233)))))) (node (node (node (node (node (lf 155655) (lf 1693418338057388088) (lf 127552744914956) (lf 155655)) (node (lf 121506572181645) (lf 878301993499017246) (lf 972891881875374148) (lf 121506572181645)) (node (lf 1548467) (lf 9298113862040845713436) (lf 1548467) (lf 1548467)) (node (lf 53332287348761) (lf 698139315632504846) (lf 53332287348761) (lf 53332287348761))) (node (node (lf 1677795333) (lf 3424537) (lf 90170020102166) (lf 1677795333)) (node (lf 57727112241189) (lf 107214598045750) (lf 140753462165608) (lf 57727112241189)) (node (lf 55531042086981) (lf 7379472340983537303592) (lf 55531042086981) (lf 55531042086981)) (node (lf 16980353237) (lf 16846340214) (lf 16980353237) (lf 16980353237))) (node (node (lf 1006739465) (lf 3391821) (lf 107764488110136) (lf 1006739465)) (node (lf 1360121175480811534) (lf 7379400274593406222360) (lf 1360121175480811534) (lf 1360121175480811534)) (node (lf 8560262138234951729288) (lf 9298167914032467279916) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 9003074085041038983332) (lf 140754334302278) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 100615985504407) (lf 3408255) (lf 8560181053094384680996) (lf 100615985504407)) (node (lf 65424767508519) (lf 6346391615862070296604) (lf 65424767508519) (lf 65424767508519)) (node (lf 64327135043605) (lf 1135017065582231616) (lf 64327135043605) (lf 64327135043605)) (node (lf 16040935654) (lf 129751499767816) (lf 16040935654) (lf 16040935654)))) (node (node (node (lf 1597587) (lf 9445872513900345131228) (lf 107761669537806) (lf 1597587)) (node (lf 8191210140077751713934) (lf 774711505823563816) (lf 972891882009591878) (lf 8191210140077751713934)) (node (lf 4362575925) (lf 6715389548831227346974) (lf 4362575925) (lf 4362575925)) (node (lf 123709622509769) (lf 1130522263658627092) (lf 123709622509769) (lf 123709622509769))) (node (node (lf 7379454317793297612932) (lf 3227941) (lf 6789149499130388987926) (lf 7379454317793297612932)) (node (lf 101716168335497) (lf 117658683621440) (lf 101716168335497) (lf 101716168335497)) (node (lf 8412670172895966150788) (lf 918826688061112360) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 141302345490641) (lf 882796796832153638) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 29139004465171) (lf 3211609) (lf 135253084520516) (lf 29139004465171)) (node (lf 1425580) (lf 6346436649659320827928) (lf 1425580) (lf 1425580)) (node (lf 12249124504285601153036) (lf 1135002771931004974) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 15503777959) (lf 140751985139800) (lf 15503777959) (lf 15503777959))) (node (node (lf 7896026205551489900678) (lf 878300893584719896) (lf 936857585284857894) (lf 7896026205551489900678)) (node (lf 7010591510958326464662) (lf 9297915703657241051164) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 134704738771093) (lf 9298167931624653324364) (lf 134704738771093) (lf 134704738771093)) (node (lf 16309182643) (lf 8707610875103090622472) (lf 16309182643) (lf 16309182643)))) (node (node (node (lf 13221568645) (lf 3162371) (lf 1099009160492515342) (lf 13221568645)) (node (lf 99517413531813) (lf 963864884029186092) (lf 1153055658313941062) (lf 99517413531813)) (node (lf 1564735) (lf 6715425577628246376478) (lf 1564735) (lf 1564735)) (node (lf 1558296054108602394) (lf 1130531059885998102) (lf 1558296054108602394) (lf 1558296054108602394))) (node (node (lf 3020005381) (lf 3391797) (lf 1062963871335940118) (lf 3020005381)) (node (lf 3020251147) (lf 1135017068199903304) (lf 3020251147) (lf 3020251147)) (node (lf 57730333745223) (lf 7822203208151649861676) (lf 57730333745223) (lf 57730333745223)) (node (lf 1876163) (lf 138002669436984) (lf 1876163) (lf 1876163))) (node (node (lf 117110136283283) (lf 3162467) (lf 2097360) (lf 117110136283283)) (node (lf 33538930286629) (lf 783709902341521432) (lf 33538930286629) (lf 33538930286629)) (node (lf 8117504253868195217548) (lf 918833285130879028) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 128108407095464) (lf 1130538762775740532) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 10330573028832560988168) (lf 1134996726496591896) (lf 7305793459875714990136) (lf 10330573028832560988168)) (node (lf 3825655833) (lf 7822203199355556839452) (lf 3825655833) (lf 3825655833)) (node (lf 65426781003799) (lf 1130494775062216712) (lf 65426781003799) (lf 65426781003799)) (node (lf 1135041812513849524) (lf 9076680864566774104072) (lf 1135041812513849524) (lf 1135041812513849524)))) (node (node (node (lf 4765048839) (lf 3375377) (lf 7305739396888977145876) (lf 4765048839)) (node (lf 88859811120685952352403462) (lf 900818892459933748) (lf 17181819088) (lf 88859811120685952352403462)) (node (lf 1441187619047702584) (lf 1008893184392560670) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1810525) (lf 16845946950) (lf 1810525) (lf 1810525))) (node (node (lf 918828892453707908) (lf 3506497) (lf 127554355527716) (lf 918828892453707908)) (node (lf 11068532865973856010252) (lf 1008922877850550356) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 128107668906183) (lf 918828887084367916) (lf 128107668906183) (lf 128107668906183)) (node (lf 7047258149) (lf 1130531062973005892) (lf 7047258149) (lf 7047258149))) (node (node (lf 7822230220957885309060) (lf 3408249) (lf 16376512628) (lf 7822230220957885309060)) (node (lf 103916265447573) (lf 900803493190172696) (lf 103916265447573) (lf 103916265447573)) (node (lf 1728595) (lf 954863182198341686) (lf 1728595) (lf 1728595)) (node (lf 7315497005) (lf 6789077433839769534472) (lf 7315497005) (lf 7315497005))) (node (node (lf 972878684850667656) (lf 918823944650850332) (lf 9002983986652628320312) (lf 972878684850667656)) (node (lf 833265998702641304) (lf 7896026204447548293148) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 135804653068487) (lf 1107970729612066824) (lf 135804653068487) (lf 135804653068487)) (node (lf 1112522164304265398) (lf 8707908112678497615880) (lf 1112522164304265398) (lf 1112522164304265398))))) (node (node (node (node (lf 1138821) (lf 2056427) (lf 135249326424076) (lf 1138821)) (node (lf 990895282651873420) (lf 107212987432990) (lf 1098992671441977412) (lf 990895282651873420)) (node (lf 1564851) (lf 6346436652957855711262) (lf 1564851) (lf 1564851)) (node (lf 6510288981) (lf 1130511268139532302) (lf 6510288981) (lf 6510288981))) (node (node (lf 40134926082057) (lf 3440925) (lf 13959872534) (lf 40134926082057)) (node (lf 31338833158153) (lf 1008913531129298998) (lf 1108019664724607092) (lf 31338833158153)) (node (lf 97926681115943859833552900) (lf 6715425583125804515368) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16980353181) (lf 747687708499165220) (lf 16980353181) (lf 16980353181))) (node (node (lf 18253709320) (lf 3359055) (lf 127555697705016) (lf 18253709320)) (node (lf 16040452267) (lf 8264843990133075312664) (lf 16040452267) (lf 16040452267)) (node (lf 630859) (lf 7822230230848925761582) (lf 630859) (lf 630859)) (node (lf 7986798663) (lf 138004280246376) (lf 7986798663) (lf 7986798663))) (node (node (lf 118209782161559) (lf 3539327) (lf 8707908128071660404772) (lf 118209782161559)) (node (lf 101717107957927) (lf 711654507326717980) (lf 101717107957927) (lf 101717107957927)) (node (lf 102762974708232082422267924) (lf 1135019264605519936) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16040902830) (lf 17180983304) (lf 16040902830) (lf 16040902830)))) (node (node (node (lf 1409359877) (lf 9335178535360133824700) (lf 127552879132686) (lf 1409359877)) (node (lf 417827) (lf 918841537642201128) (lf 1107999870830952518) (lf 417827)) (node (lf 4094074925) (lf 7822194193255813709854) (lf 4094074925) (lf 4094074925)) (node (lf 123709622493337) (lf 1130537656821645332) (lf 123709622493337) (lf 123709622493337))) (node (node (lf 1006739467) (lf 3162407) (lf 7969822184643240591382) (lf 1006739467)) (node (lf 11342749833) (lf 123151745310784) (lf 11342749833) (lf 11342749833)) (node (lf 127008023060679) (lf 1134999473396121640) (lf 127008023060679) (lf 127008023060679)) (node (lf 141302345441489) (lf 972868789379727398) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 46730922074117) (lf 3440987) (lf 127556637229126) (lf 46730922074117)) (node (lf 3691421747) (lf 7379454317788934766616) (lf 3691421747) (lf 3691421747)) (node (lf 114912724082829) (lf 7822338317239982850094) (lf 114912724082829) (lf 114912724082829)) (node (lf 860261) (lf 138004683096168) (lf 860261) (lf 860261))) (node (node (lf 31337759301653) (lf 89620398735384) (lf 1062963872409681958) (lf 31337759301653)) (node (lf 9076653869361651826838) (lf 774704902110019612) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9003002018649834406084) (lf 17181925403) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 8389566549) (lf 7969822176946659196936) (lf 8389566549) (lf 8389566549)))) (node (node (node (lf 11074183301) (lf 3260675) (lf 90169885884436) (lf 11074183301)) (node (lf 125906229502117) (lf 1135001675037114412) (lf 130856380923992) (lf 125906229502117)) (node (lf 532543) (lf 7822230222052832739358) (lf 532543) (lf 532543)) (node (lf 2056413) (lf 1130538756467507222) (lf 2056413) (lf 2056413))) (node (node (lf 42334217805837) (lf 3408183) (lf 8707836062781040951318) (lf 42334217805837)) (node (lf 15772000427) (lf 954875276826345539) (lf 15772000427) (lf 15772000427)) (node (lf 48933166948361) (lf 7379508371979579588652) (lf 48933166948361) (lf 48933166948361)) (node (lf 1892547) (lf 1130533261190987832) (lf 1892547) (lf 1892547))) (node (node (lf 99516071190661) (lf 3285391) (lf 134154915053656) (lf 99516071190661)) (node (lf 64324987297813) (lf 8264925054926368129048) (lf 64324987297813) (lf 64324987297813)) (node (lf 8707854109071898083468) (lf 1135006070465888308) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16040943819) (lf 8707493781512778776584) (lf 16040943819) (lf 16040943819))) (node (node (lf 119307280507029) (lf 711654507528044572) (lf 8560181064089500958776) (lf 119307280507029)) (node (lf 31339638497305) (lf 6715425576528734748700) (lf 31339638497305) (lf 31339638497305)) (node (lf 119311441748167) (lf 1130511267736879112) (lf 119311441748167) (lf 119311441748167)) (node (lf 2023543) (lf 8560181037701221892104) (lf 2023543) (lf 2023543)))) (node (node (node (lf 13355786375) (lf 3490065) (lf 936856484565254164) (lf 13355786375)) (node (lf 127005875314855) (lf 954870335466537012) (lf 9003056061838852423768) (lf 127005875314855)) (node (lf 175926223011896) (lf 7822338308443889827870) (lf 175926223011896) (lf 175926223011896)) (node (lf 6510321693) (lf 14496784472) (lf 6510321693) (lf 6510321693))) (node (node (lf 253967) (lf 3195205) (lf 135250937036836) (lf 253967)) (node (lf 12684992677) (lf 1008923977362178134) (lf 12684992677) (lf 12684992677)) (node (lf 128107132035269) (lf 1135001672419377196) (lf 128107132035269) (lf 128107132035269)) (node (lf 7852564517) (lf 1130537660042870852) (lf 7852564517) (lf 7852564517))) (node (node (lf 47830433718279) (lf 3539321) (lf 17181868148) (lf 47830433718279)) (node (lf 134702859460757) (lf 1008889885857677336) (lf 134702859460757) (lf 134702859460757)) (node (lf 16309199059) (lf 7527172402059630149686) (lf 16309199059) (lf 16309199059)) (node (lf 139104127639757) (lf 7969669054559328321544) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 253979) (lf 963856087935901724) (lf 9003056044246666379320) (lf 253979)) (node (lf 101717040758936) (lf 918820090991345692) (lf 101717040758936) (lf 101717040758936)) (node (lf 9076798002144061571270) (lf 10403020812) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 7986913369) (lf 1153051256106614792) (lf 7986913369) (lf 7986913369))))) (node (node (node (node (lf 1138823) (lf 1711436585662906428) (lf 8707836057283482812428) (lf 1138823)) (node (lf 1288063580369010710) (lf 954870333990141982) (lf 8707836088069808390212) (lf 1288063580369010710)) (node (lf 1466539) (lf 756691603112132638) (lf 1466539) (lf 1466539)) (node (lf 6510288969) (lf 1098963530759962638) (lf 6510288969) (lf 6510288969))) (node (node (lf 110512261111943) (lf 3359007) (lf 15973138454) (lf 110512261111943)) (node (lf 10920940896786378440712) (lf 109955995164736) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 125908377215173) (lf 8264952085320225423400) (lf 125908377215173) (lf 125908377215173)) (node (lf 1843297) (lf 891802896575283236) (lf 1843297) (lf 1843297))) (node (node (lf 10134659219) (lf 3375445) (lf 135252279214136) (lf 10134659219)) (node (lf 12819226767) (lf 6420178589958019465240) (lf 12819226767) (lf 12819226767)) (node (lf 15772246155) (lf 7822239238048180518958) (lf 15772246155) (lf 15772246155)) (node (lf 16577798375) (lf 17181925584) (lf 16577798375) (lf 16577798375))) (node (node (lf 100615985488007) (lf 878287699444989976) (lf 936849888703348774) (lf 100615985488007)) (node (lf 105015777091735) (lf 7895918118056491204636) (lf 105015777091735) (lf 105015777091735)) (node (lf 119311307530389) (lf 1008923970718318656) (lf 119311307530389) (lf 119311307530389)) (node (lf 24696946792) (lf 8560027915313891016712) (lf 24696946792) (lf 24696946792)))) (node (node (node (lf 2483134469) (lf 3129406) (lf 135249460641806) (lf 2483134469)) (node (lf 1466531) (lf 810742501865848876) (lf 9002983994349209714758) (lf 1466531)) (node (lf 8389107757) (lf 6641611579735509680158) (lf 8389107757) (lf 8389107757)) (node (lf 8265118743802991411352) (lf 10403102742) (lf 8265118743802991411352) (lf 8265118743802991411352))) (node (node (lf 11476787339) (lf 3326247) (lf 7305793441184017317910) (lf 11476787339)) (node (lf 128104447385737) (lf 138551552344128) (lf 128104447385737) (lf 128104447385737)) (node (lf 963880284776317062) (lf 8265060171711282511912) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1153045214564942032) (lf 130853025046566) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 83417800140907063963435012) (lf 3318163) (lf 135253218738246) (lf 83417800140907063963435012)) (node (lf 12148170899) (lf 6420241640352802766872) (lf 12148170899) (lf 12148170899)) (node (lf 121510062301381) (lf 8265096203806836424750) (lf 121510062301381) (lf 121510062301381)) (node (lf 7047028777) (lf 140753058881640) (lf 7047028777) (lf 7047028777))) (node (node (lf 48932092846103) (lf 918841536568459288) (lf 140751448358950) (lf 48932092846103)) (node (lf 31339772813353) (lf 7895981168451274506268) (lf 31339772813353) (lf 31339772813353)) (node (lf 9003002017000365523092) (lf 1130484879457419272) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 139104664576213) (lf 9002839845076273135624) (lf 139104664576213) (lf 139104664576213)))) (node (node (node (lf 1006706695) (lf 3482023) (lf 13959856148) (lf 1006706695)) (node (lf 8412526037914533249156) (lf 1008901980485607470) (lf 1062977069367787624) (lf 8412526037914533249156)) (node (lf 4228243487) (lf 819741997895434270) (lf 4228243487) (lf 4228243487)) (node (lf 2056415) (lf 11141341222) (lf 2056415) (lf 2056415))) (node (node (lf 95118293049477) (lf 3391803) (lf 8707908120375079010326) (lf 95118293049477)) (node (lf 8633859947400709554314) (lf 1008918473160097859) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12101532535098123517960) (lf 8264952087519248678956) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 1925283) (lf 1130538758749208632) (lf 1925283) (lf 1925283))) (node (node (lf 117108525670533) (lf 3457393) (lf 15973810280) (lf 117108525670533)) (node (lf 93091568025198314593222676) (lf 7822230218754297856024) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 22414934030) (lf 8265060178308352278580) (lf 22414934030) (lf 22414934030)) (node (lf 1941613) (lf 81372987424776) (lf 1941613) (lf 1941613))) (node (node (lf 101715094446217) (lf 810737553593761820) (lf 1153030368606601272) (lf 101715094446217)) (node (lf 4362543145) (lf 7822230220953321111580) (lf 4362543145) (lf 4362543145)) (node (lf 135804653084887) (lf 1130522262853320712) (lf 135804653084887) (lf 135804653084887)) (node (lf 7986896983) (lf 1062963870396416008) (lf 7986896983) (lf 7986896983)))) (node (node (node (lf 11208417415) (lf 3195157) (lf 1062963871201722388) (lf 11208417415)) (node (lf 6715398561535624495238) (lf 1008905283517022260) (lf 1108016364713328728) (lf 6715398561535624495238)) (node (lf 614467) (lf 8265096195010743402526) (lf 614467) (lf 614467)) (node (lf 8389369933) (lf 15838961772) (lf 8389369933) (lf 8389369933))) (node (node (lf 96217938911371) (lf 3162439) (lf 13960003622) (lf 96217938911371)) (node (lf 15906349229) (lf 1135030259721961539) (lf 15906349229) (lf 15906349229)) (node (lf 128106595131529) (lf 7896125292435443646508) (lf 128106595131529) (lf 128106595131529)) (node (lf 15638241477) (lf 138002669551686) (lf 15638241477) (lf 15638241477))) (node (node (lf 84023517438318590189256710) (lf 3391869) (lf 7969741127546529169444) (lf 84023517438318590189256710)) (node (lf 9002857885867424759956) (lf 7896125281440327368728) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 8929188018558074372242) (lf 7896125297933001785398) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 139104127590573) (lf 90169080578056) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1269907) (lf 1008892084880957468) (lf 140753461772344) (lf 1269907)) (node (lf 499755) (lf 1134992876326354972) (lf 499755) (lf 499755)) (node (lf 9076798002144061472918) (lf 1130504670935449612) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 7986683961) (lf 7231790286609372577804) (lf 7986683961) (lf 7986683961))))) (node (node (node (node (lf 1204363) (lf 141304224719037) (lf 82472901722126) (lf 1204363)) (node (lf 855771350710796430) (lf 1134993975837745182) (lf 1153049061109858372) (lf 855771350710796430)) (node (lf 2056363) (lf 8264898036627138740254) (lf 2056363) (lf 2056363)) (node (lf 103971162662587912732344344) (lf 747682760227078164) (lf 103971162662587912732344344) (lf 103971162662587912732344344))) (node (node (lf 110512261243017) (lf 3490079) (lf 6125057705276382412822) (lf 110512261243017)) (node (lf 128104447402149) (lf 112163272884288) (lf 128104447402149) (lf 128104447402149)) (node (lf 8412670172896167502018) (lf 7896026211044618059816) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 23623114844) (lf 130852890828836) (lf 23623114844) (lf 23623114844))) (node (node (lf 14161207443) (lf 3539285) (lf 118760409858116) (lf 14161207443)) (node (lf 131403384971407) (lf 7822131139562495524888) (lf 131403384971407) (lf 131403384971407)) (node (lf 59928551661581) (lf 918829986595995694) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040911047) (lf 130856380489816) (lf 16040911047) (lf 16040911047))) (node (node (lf 6715326495144419672198) (lf 878294296514854936) (lf 9002839861568947552294) (lf 6715326495144419672198)) (node (lf 135802102669463) (lf 756690503600504860) (lf 135802102669463) (lf 135802102669463)) (node (lf 134705007239381) (lf 7896161338824648720460) (lf 134705007239381) (lf 134705007239381)) (node (lf 16443662547) (lf 7305658325498614562824) (lf 16443662547) (lf 16443662547)))) (node (node (node (lf 4630814725) (lf 17249042656) (lf 1071965572495360014) (lf 4630814725)) (node (lf 55528894341157) (lf 918828892922937388) (lf 9003056051943247773766) (lf 55528894341157)) (node (lf 16980091061) (lf 7822203200455068467230) (lf 16980091061) (lf 16980091061)) (node (lf 1008925627771322520) (lf 1130512368188047382) (lf 1008925627771322520) (lf 1008925627771322520))) (node (node (lf 1155085) (lf 3457325) (lf 936857584211116054) (lf 1155085)) (node (lf 128105521160329) (lf 963880277192015939) (lf 128105521160329) (lf 128105521160329)) (node (lf 1646665) (lf 9298167911833444024360) (lf 1646665) (lf 1646665)) (node (lf 106994141370981130044981282) (lf 140748629696550) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 99516071190675) (lf 3473761) (lf 15839395948) (lf 99516071190675)) (node (lf 8929043885775664726162) (lf 7822194189957278826520) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 130306960629957) (lf 9298167915131978907694) (lf 130306960629957) (lf 130306960629957)) (node (lf 128108541542568) (lf 138005085798516) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 48932092846089) (lf 963853888912908312) (lf 8707908129171172032550) (lf 48932092846089)) (node (lf 35737953558553) (lf 6715398554930970476572) (lf 35737953558553) (lf 35737953558553)) (node (lf 65426915254343) (lf 16845438984) (lf 65426915254343) (lf 65426915254343)) (node (lf 139104664461493) (lf 936856483759947784) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 1543626759) (lf 3178761) (lf 15973122068) (lf 1543626759)) (node (lf 88858040197222780681601030) (lf 819754099167117364) (lf 140753059315816) (lf 88858040197222780681601030)) (node (lf 12819292319) (lf 900806791725056030) (lf 12819292319) (lf 12819292319)) (node (lf 1728667) (lf 13154607172) (lf 1728667) (lf 1728667))) (node (node (lf 774704907278172292) (lf 3375425) (lf 107763145932836) (lf 774704907278172292)) (node (lf 11068316684945203691532) (lf 963886874261880867) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 110514274869385) (lf 7896026213243641315372) (lf 110514274869385) (lf 110514274869385)) (node (lf 1876069) (lf 114362363895876) (lf 1876069) (lf 1876069))) (node (node (lf 7822122132367603810436) (lf 3391859) (lf 15973843052) (lf 7822122132367603810436)) (node (lf 99517816152213) (lf 819738699360550936) (lf 99517816152213) (lf 99517816152213)) (node (lf 14027423944) (lf 8265105214304626065460) (lf 14027423944) (lf 14027423944)) (node (lf 7315693645) (lf 1153002877594271752) (lf 7315693645) (lf 7315693645))) (node (node (lf 828746454143238280) (lf 89620667170844) (lf 1098992670636671032) (lf 828746454143238280)) (node (lf 101717107974313) (lf 819740898383806492) (lf 101717107974313) (lf 101717107974313)) (node (lf 135804250415255) (lf 130852286693384) (lf 135804250415255) (lf 135804250415255)) (node (lf 135805189939383) (lf 140751448113160) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 1122313) (lf 3277079) (lf 8707836061681529323540) (lf 1122313)) (node (lf 8486322024707295297670) (lf 1135006070465912884) (lf 1153056759033544792) (lf 8486322024707295297670)) (node (lf 1663171) (lf 9298167906335885885470) (lf 1663171) (lf 1663171)) (node (lf 15101305037) (lf 16375832692) (lf 15101305037) (lf 15101305037))) (node (node (lf 95667109314694) (lf 3342663) (lf 15973269542) (lf 95667109314694)) (node (lf 1433647) (lf 6420169582758764707864) (lf 1433647) (lf 1433647)) (node (lf 128107668906121) (lf 8265096202707324796972) (lf 128107668906121) (lf 128107668906121)) (node (lf 15906676901) (lf 1130531063107223622) (lf 15906676901) (lf 15906676901))) (node (node (lf 87421443301523) (lf 3506557) (lf 7969822192339821985828) (lf 87421443301523)) (node (lf 1499191) (lf 8265105198911463276568) (lf 1499191) (lf 1499191)) (node (lf 64327403610181) (lf 918844280247222336) (lf 64327403610181) (lf 64327403610181)) (node (lf 1135037413930598572) (lf 108860778528776) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 10478164980977407000588) (lf 783715955963707422) (lf 7969885260326791331908) (lf 10478164980977407000588)) (node (lf 516123) (lf 7896125283639350624284) (lf 516123) (lf 516123)) (node (lf 5973401685) (lf 1130531059214909452) (lf 5973401685) (lf 5973401685)) (node (lf 7047159865) (lf 107761535320076) (lf 7047159865) (lf 7047159865)))))) (node (node (node (node (node (lf 548883) (lf 1693417238545760312) (lf 129751768203276) (lf 548883)) (node (lf 846763051944411276) (lf 86865713848350) (lf 1044949475913433156) (lf 846763051944411276)) (node (lf 1548459) (lf 8265105201110486532124) (lf 1548459) (lf 1548459)) (node (lf 5973401673) (lf 10403037198) (lf 5973401673) (lf 5973401673))) (node (node (lf 2751668233) (lf 3490073) (lf 91269531746326) (lf 2751668233)) (node (lf 31338833174537) (lf 954863187500105782) (lf 9076897090125446414440) (lf 31338833174537)) (node (lf 46734412128261) (lf 783718698434543656) (lf 46734412128261) (lf 46734412128261)) (node (lf 14832803997) (lf 2097179) (lf 14832803997) (lf 14832803997))) (node (node (lf 149534520999944) (lf 3457357) (lf 108863999754296) (lf 149534520999944)) (node (lf 1360121175480778766) (lf 7526974227183351070744) (lf 1360121175480778766) (lf 1360121175480778766)) (node (lf 8560262142083443769480) (lf 6715425586424339398702) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1892455) (lf 118761215713368) (lf 1892455) (lf 1892455))) (node (node (lf 118208171548823) (lf 3441023) (lf 8560262117887677497380) (lf 118208171548823)) (node (lf 65424767508503) (lf 6420178592157042720796) (lf 65424767508503) (lf 65424767508503)) (node (lf 102762974726248130400632900) (lf 954875276826345536) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 131407344877742) (lf 15973023752) (lf 131407344877742) (lf 131407344877742)))) (node (node (node (lf 7158066364012550996100) (lf 9445872513900345131196) (lf 108861181181966) (lf 7158066364012550996100)) (node (lf 303139) (lf 92369916002344) (lf 1044949476047650886) (lf 303139)) (node (lf 4362575917) (lf 774706001621647390) (lf 4362575917) (lf 4362575917)) (node (lf 123709622509721) (lf 1044920335634071572) (lf 123709622509721) (lf 123709622509721))) (node (node (lf 900812294652502150) (lf 3260709) (lf 7305658333195195957270) (lf 900812294652502150)) (node (lf 128105521160359) (lf 117653516083264) (lf 128105521160359) (lf 128105521160359)) (node (lf 1630279) (lf 954855485616947240) (lf 1630279) (lf 1630279)) (node (lf 123709890961617) (lf 1130511269750145062) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 46732801122323) (lf 3277145) (lf 17181474884) (lf 46732801122323)) (node (lf 1425576) (lf 6641584554839210524696) (lf 1425576) (lf 1425576)) (node (lf 12249124504285601103884) (lf 7527172397661583638574) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 9076870068535266164902) (lf 140754334449752) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 7896026205551422750854) (lf 819744752580083736) (lf 8560181054193896308774) (lf 7896026205551422750854)) (node (lf 9076653869361651925158) (lf 6420241642551826022428) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 134705007206597) (lf 9298122900026426048596) (lf 134705007206597) (lf 134705007206597)) (node (lf 9224480056519836713138) (lf 9076545756577952743432) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 10000375941) (lf 3187075) (lf 82473304375316) (lf 10000375941)) (node (lf 95119098552453) (lf 1008900885470511148) (lf 1153056757825585222) (lf 95119098552453)) (node (lf 4362592311) (lf 810734798640676894) (lf 4362592311) (lf 4362592311)) (node (lf 1827037) (lf 138004682424342) (lf 1827037) (lf 1827037))) (node (node (lf 3020136461) (lf 3424565) (lf 1107999867609726998) (lf 3020136461)) (node (lf 7181033515) (lf 1135017065582231619) (lf 7181033515) (lf 7181033515)) (node (lf 48933166964745) (lf 8264925065921484406828) (lf 48933166964745) (lf 48933166964745)) (node (lf 1876131) (lf 1130522266074546232) (lf 1876131) (lf 1876131))) (node (node (lf 86321931657349) (lf 3309923) (lf 127557845188696) (lf 86321931657349)) (node (lf 31339638464533) (lf 7527055291976643887128) (lf 31339638464533) (lf 31339638464533)) (node (lf 8707800064226900869260) (lf 954862082686713908) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16040960235) (lf 140754334679156) (lf 16040960235) (lf 16040960235))) (node (node (lf 10330573028832560971784) (lf 1134990677303123992) (lf 936856486981173304) (lf 10330573028832560971784)) (node (lf 35737953542185) (lf 7895990175650529263644) (lf 35737953542185) (lf 35737953542185)) (node (lf 65426780905495) (lf 828747552714588168) (lf 65426780905495) (lf 65426780905495)) (node (lf 1103514964915290292) (lf 1153029265873731592) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 9597689991) (lf 3408145) (lf 936849887495389204) (lf 9597689991)) (node (lf 100617059377319) (lf 918833290969448500) (lf 140753864622196) (lf 100617059377319)) (node (lf 1441187619047702584) (lf 1134993975837982750) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 6510321749) (lf 1703963) (lf 6510321749) (lf 6510321749))) (node (node (lf 1171471) (lf 3522881) (lf 129753378816036) (lf 1171471)) (node (lf 11611234469) (lf 1135023665269669972) (lf 11611234469) (lf 11611234469)) (node (lf 119310502125705) (lf 954857684640202796) (lf 119310502125705) (lf 119310502125705)) (node (lf 7315693637) (lf 1130533261996294212) (lf 7315693637) (lf 7315693637))) (node (node (lf 1237015) (lf 3424633) (lf 16510730358) (lf 1237015)) (node (lf 101716973625493) (lf 918817891968090136) (lf 101716973625493) (lf 101716973625493)) (node (lf 5839167571) (lf 963870381587300406) (lf 5839167571) (lf 5839167571)) (node (lf 68726792429613) (lf 7231799291609604079624) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 972878684850651272) (lf 918841536836894748) (lf 9076770962947600744504) (lf 972878684850651272)) (node (lf 101717040857256) (lf 8264961085922410414108) (lf 101717040857256) (lf 101717040857256)) (node (lf 122609976533143) (lf 1130538755527983112) (lf 122609976533143) (lf 122609976533143)) (node (lf 135805122822326) (lf 9076842994153359736840) (lf 135805122822326) (lf 135805122822326))))) (node (node (node (node (lf 1204357) (lf 2072701) (lf 17181016076) (lf 1204357)) (node (lf 8117414155484147122316) (lf 900827138461597726) (lf 1107999870696734788) (lf 8117414155484147122316)) (node (lf 1564843) (lf 6420223629252828135454) (lf 1564843) (lf 1564843)) (node (lf 53332287332377) (lf 1130512367651176462) (lf 53332287332377) (lf 53332287332377))) (node (node (lf 79791760605869319544422404) (lf 3473693) (lf 118757322850326) (lf 79791760605869319544422404)) (node (lf 57728185999397) (lf 1135014320695902262) (lf 140753999085686) (lf 57728185999397)) (node (lf 117111747322053) (lf 810740296198815784) (lf 117111747322053) (lf 117111747322053)) (node (lf 15101321431) (lf 1130494776941264932) (lf 15101321431) (lf 15101321431))) (node (node (lf 1204243) (lf 3408207) (lf 129754720993336) (lf 1204243)) (node (lf 12819226791) (lf 9297861658262689251352) (lf 12819226791) (lf 12819226791)) (node (lf 876619) (lf 8264952088618760306734) (lf 876619) (lf 876619)) (node (lf 7986798631) (lf 138005085552756) (lf 7986798631) (lf 7986798631))) (node (node (lf 100615985488019) (lf 112163272884259) (lf 9076843009546522525732) (lf 100615985488019)) (node (lf 101717107957911) (lf 7379409283991684235292) (lf 101717107957911) (lf 101717107957911)) (node (lf 102762974726248130400518164) (lf 963886874261880896) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 131407344877742) (lf 6125057697579801018376) (lf 131407344877742) (lf 131407344877742)))) (node (node (node (lf 2483101701) (lf 3129462) (lf 129751902421006) (lf 2483101701)) (node (lf 1351843) (lf 1008913530189774888) (lf 140751448621126) (lf 1351843)) (node (lf 4094074909) (lf 7895981169550786134046) (lf 4094074909) (lf 4094074909)) (node (lf 119311307448473) (lf 1107970730417373204) (lf 119311307448473) (lf 119311307448473))) (node (node (lf 9597722763) (lf 3211559) (lf 8560117995003019984918) (lf 9597722763)) (node (lf 15637749925) (lf 123158389325888) (lf 15637749925) (lf 15637749925)) (node (lf 118210990497927) (lf 7527172394363048755240) (lf 118210990497927) (lf 118210990497927)) (node (lf 9445746397716005191888) (lf 1130522264866586662) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 46732801155093) (lf 3473755) (lf 129755660517446) (lf 46732801155093)) (node (lf 3557187603) (lf 7527028270378879615000) (lf 3557187603) (lf 3557187603)) (node (lf 130305886871749) (lf 7896125293534955274286) (lf 130305886871749) (lf 130305886871749)) (node (lf 860233) (lf 1130537662458789992) (lf 860233) (lf 860233))) (node (node (lf 48929945346069) (lf 107212584779800) (lf 130855843708966) (lf 48929945346069)) (node (lf 9076653868811560468630) (lf 7379472334386467536924) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8117540287063797563540) (lf 698134917183275016) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 8389566517) (lf 8560117987306438590472) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 13221666949) (lf 3350935) (lf 91269397528596) (lf 13221666949)) (node (lf 6641602578041397330052) (lf 810743601377476654) (lf 1098997070293794904) (lf 6641602578041397330052)) (node (lf 4228309039) (lf 7896017198347805163550) (lf 4228309039) (lf 4228309039)) (node (lf 1810587) (lf 11006148635) (lf 1810587) (lf 1810587))) (node (node (lf 95118293049483) (lf 3424567) (lf 1071975468637028374) (lf 95118293049483)) (node (lf 11745452171) (lf 954875284275494988) (lf 11745452171) (lf 11745452171)) (node (lf 57729259970569) (lf 7527082324569524437036) (lf 57729259970569) (lf 57729259970569)) (node (lf 1892515) (lf 130854233006136) (lf 1892515) (lf 1892515))) (node (node (lf 117108257235077) (lf 3375473) (lf 135254426697816) (lf 117108257235077)) (node (lf 93089501971846011145191444) (lf 9297942723055982067736) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 22414966854) (lf 7822320306140008218676) (lf 22414966854) (lf 22414966854)) (node (lf 16040943787) (lf 78074452492296) (lf 16040943787) (lf 16040943787))) (node (node (lf 101715094462601) (lf 878288799225069596) (lf 1071965575313932344) (lf 101715094462601)) (node (lf 3825639465) (lf 810733699129049116) (lf 3825639465) (lf 3825639465)) (node (lf 135804250415315) (lf 1130512367248523272) (lf 135804250415315) (lf 135804250415315)) (node (lf 974935) (lf 1153030365385375752) (lf 974935) (lf 974935)))) (node (node (node (lf 10134610055) (lf 3522833) (lf 7969885233938512265236) (lf 10134610055)) (node (lf 100617059360903) (lf 963869287243235380) (lf 9076843038133824847960) (lf 100617059360903)) (node (lf 1597507) (lf 7896125284738862252062) (lf 1597507) (lf 1597507)) (node (lf 6241820749) (lf 16846094424) (lf 6241820749) (lf 6241820749))) (node (node (lf 385039) (lf 3260741) (lf 17181212708) (lf 385039)) (node (lf 11611185293) (lf 1135024764781297750) (lf 11611185293) (lf 11611185293)) (node (lf 114912455598217) (lf 7822320301741961707564) (lf 114912455598217) (lf 114912455598217)) (node (lf 6778560549) (lf 1107993270875504708) (lf 6778560549) (lf 6778560549))) (node (node (lf 47832447000599) (lf 3187075) (lf 17181884534) (lf 47832447000599)) (node (lf 134702322458773) (lf 1134990677303099416) (lf 134702322458773) (lf 134702322458773)) (node (lf 14295916691) (lf 7896107283534492270646) (lf 14295916691) (lf 14295916691)) (node (lf 139104127639725) (lf 8559964864919107715080) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 221203) (lf 963856087936163868) (lf 9076843020541638803512) (lf 221203)) (node (lf 101716906541208) (lf 954848888547180572) (lf 101716906541208) (lf 101716906541208)) (node (lf 8191327264458147414166) (lf 16845471756) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 7986913337) (lf 140753461379080) (lf 7986913337) (lf 7986913337))))) (node (node (node (node (lf 1204359) (lf 1711436585126035516) (lf 9076770938758344933388) (lf 1204359)) (node (lf 1288063580369010702) (lf 963857187447529502) (lf 9076770969544670511172) (lf 1288063580369010702)) (node (lf 1466523) (lf 7379454321087469649950) (lf 1466523) (lf 1466523)) (node (lf 53332287234073) (lf 9932333076) (lf 53332287234073) (lf 53332287234073))) (node (node (lf 92919001325701) (lf 3408159) (lf 134150485868566) (lf 92919001325701)) (node (lf 10920940896786378424328) (lf 109964249595968) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 117111478853765) (lf 9297969753449839362088) (lf 117111478853765) (lf 117111478853765)) (node (lf 193520556802136) (lf 972867689868099620) (lf 193520556802136) (lf 193520556802136))) (node (node (lf 12013707411) (lf 3391829) (lf 17181376568) (lf 12013707411)) (node (lf 16040583343) (lf 6641539518842936737816) (lf 16040583343) (lf 16040583343)) (node (lf 1053954476615417994) (lf 7896026214343152943150) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 15638257863) (lf 1044953871208480856) (lf 15638257863) (lf 15638257863))) (node (node (lf 118208171532423) (lf 734173610880778264) (lf 7969822193439333613606) (lf 118208171532423)) (node (lf 135802505339063) (lf 8264852999531353325596) (lf 135802505339063) (lf 135802505339063)) (node (lf 134704470319301) (lf 1135024762163740736) (lf 134704470319301) (lf 134704470319301)) (node (lf 1990771) (lf 8707601867903835865096) (lf 1990771) (lf 1990771)))) (node (node (node (lf 4630618117) (lf 25636552766) (lf 17181032462) (lf 4630618117)) (node (lf 1351717) (lf 819749701120606252) (lf 9076770970644182138950) (lf 1351717)) (node (lf 8389107741) (lf 6715398556030482104350) (lf 8389107741) (lf 8389107741)) (node (lf 1008925627905638552) (lf 1130494776001740822) (lf 1008925627905638552) (lf 1008925627905638552))) (node (node (lf 13624270987) (lf 3457321) (lf 936856484699471894) (lf 13624270987)) (node (lf 12416524425) (lf 918844288233209928) (lf 12416524425) (lf 12416524425)) (node (lf 1035937878814244998) (lf 8265096200508301541416) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1153045214564909264) (lf 138004682555430) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 83418980840614172431630340) (lf 3375457) (lf 17181491270) (lf 83418980840614172431630340)) (node (lf 16308936883) (lf 6641602569237720039448) (lf 16308936883) (lf 16308936883)) (node (lf 130306155323589) (lf 9298113871936450363438) (lf 130306155323589) (lf 130306155323589)) (node (lf 128108608430249) (lf 140754334580840) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 31337759285257) (lf 954852741401444376) (lf 8560262118987189125158) (lf 31337759285257)) (node (lf 31339772813337) (lf 8264916049926136627228) (lf 31339772813337) (lf 31339772813337)) (node (lf 9003002018649834291348) (lf 698140414741495816) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 139104664576181) (lf 9076626821371245559816) (lf 139104664576181) (lf 139104664576181)))) (node (node (node (lf 1543577607) (lf 3514795) (lf 118757188632596) (lf 1543577607)) (node (lf 8412526040113556504708) (lf 1008913530592428078) (lf 130857454665832) (lf 8412526040113556504708)) (node (lf 516143) (lf 7379517371482252951582) (lf 516143) (lf 516143)) (node (lf 1826971) (lf 12349300792) (lf 1826971) (lf 1826971))) (node (node (lf 112710479093893) (lf 3506491) (lf 9076843001849941131286) (lf 112710479093893)) (node (lf 1417261) (lf 1008918479804039244) (lf 1417261) (lf 1417261)) (node (lf 114912455614661) (lf 9297969755648862617644) (lf 114912455614661) (lf 114912455614661)) (node (lf 1990851) (lf 140754334187576) (lf 1990851) (lf 1990851))) (node (node (lf 117110136348821) (lf 3482023) (lf 134155988795496) (lf 117110136348821)) (node (lf 101716973740197) (lf 7896017195049270280216) (lf 101716973740197) (lf 101716973740197)) (node (lf 183623408467982) (lf 9298077846437966217268) (lf 183623408467982) (lf 183623408467982)) (node (lf 8389501035) (lf 6789068426640514777096) (lf 8389501035) (lf 8389501035))) (node (node (lf 119307280490633) (lf 878300893853155356) (lf 972891881070067768) (lf 119307280490633)) (node (lf 4362543129) (lf 7896017197248293535772) (lf 4362543129) (lf 4362543129)) (node (lf 122610110881943) (lf 1044920334828765192) (lf 122610110881943) (lf 122610110881943)) (node (lf 7986798679) (lf 130855843463176) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 13355901063) (lf 3277077) (lf 130855843561492) (lf 13355901063)) (node (lf 8486322024707362447522) (lf 1008905279020490804) (lf 140753462034520) (lf 8486322024707362447522)) (node (lf 680003) (lf 9298113863140357341214) (lf 680003) (lf 680003)) (node (lf 6241755165) (lf 16846258284) (lf 6241755165) (lf 6241755165))) (node (node (lf 96217938911367) (lf 3211591) (lf 118758396592166) (lf 96217938911367)) (node (lf 15906218125) (lf 5829873772398985314328) (lf 15906218125) (lf 15906218125)) (node (lf 128107668971721) (lf 8265060173910305767468) (lf 128107668971721) (lf 128107668971721)) (node (lf 15638241445) (lf 972886381565771846) (lf 15638241445) (lf 15638241445))) (node (node (lf 84023517546408279848181778) (lf 3416479) (lf 8560036937906308562980) (lf 84023517546408279848181778)) (node (lf 9002839869819446395028) (lf 8265060162915189489688) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1744981) (lf 8265060179407863906358) (lf 1744981) (lf 1744981)) (node (lf 130307497500845) (lf 91268592222216) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1269899) (lf 1134996726765027356) (lf 9076897063737167347768) (lf 1269899)) (node (lf 499739) (lf 7896107269240841109532) (lf 499739) (lf 499739)) (node (lf 9076798001593970114710) (lf 114359612309516) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7852597337) (lf 90169349013516) (lf 7852597337) (lf 7852597337))))) (node (node (node (node (lf 1335435) (lf 141304224653533) (lf 90169483231246) (lf 1335435)) (node (lf 999886538786652302) (lf 1134996726899245086) (lf 1153051260133146692) (lf 999886538786652302)) (node (lf 2056347) (lf 9297915704756752678942) (lf 2056347) (lf 2056347)) (node (lf 123709622509781) (lf 1130494775867523092) (lf 123709622509781) (lf 123709622509781))) (node (node (lf 756688309476966532) (lf 3522847) (lf 6789140491931134230550) (lf 756688309476966532)) (node (lf 12416524455) (lf 116559171977280) (lf 12416524455) (lf 12416524455)) (node (lf 7822338331541218279556) (lf 8264961092519480180776) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 23623114840) (lf 140748495478820) (lf 23623114840) (lf 23623114840))) (node (node (lf 7748434236364146507923) (lf 3359063) (lf 127556503011396) (lf 7748434236364146507923)) (node (lf 8781505959233624260750) (lf 7895918115857467949080) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12249124504285601153092) (lf 954858784151830574) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 16040911015) (lf 138004682965080) (lf 16040911015) (lf 16040911015))) (node (node (lf 7895918115861830975622) (lf 774708756306296856) (lf 9076626837863919976486) (lf 7895918115861830975622)) (node (lf 135801968418983) (lf 7379454319987958022172) (lf 135801968418983) (lf 135801968418983)) (node (lf 121510599237781) (lf 8265096220299510841420) (lf 121510599237781) (lf 121510599237781)) (node (lf 16443662515) (lf 936839991085285384) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 9463472261) (lf 17249042656) (lf 140751448162318) (lf 9463472261)) (node (lf 88255274378863047984037892) (lf 918841537910636588) (lf 9076843028238220197958) (lf 88255274378863047984037892)) (node (lf 12684992669) (lf 7895990176750040891422) (lf 12684992669) (lf 12684992669)) (node (lf 761939) (lf 972862741730230294) (lf 761939) (lf 761939))) (node (node (lf 1946263563) (lf 3359023) (lf 8560181045397803286550) (lf 1946263563)) (node (lf 8560118005452542083208) (lf 963880284506996808) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 48933166964805) (lf 6641611587432091074604) (lf 48933166964805) (lf 48933166964805)) (node (lf 1892581) (lf 140754334040102) (lf 1892581) (lf 1892581))) (node (node (lf 117108257235091) (lf 3490145) (lf 1949904) (lf 117108257235091)) (node (lf 1482805) (lf 8264916047727113371672) (lf 1482805) (lf 1482805)) (node (lf 121509793800333) (lf 819754092523339828) (lf 121509793800333) (lf 121509793800333)) (node (lf 1049465172316979368) (lf 135255903395958) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 10330428896601853558792) (lf 963877532842246168) (lf 9076843010646034153510) (lf 10330428896601853558792)) (node (lf 4362543159) (lf 783712101364776988) (lf 4362543159) (lf 4362543159)) (node (lf 48934106488855) (lf 738675560167014408) (lf 48934106488855) (lf 48934106488855)) (node (lf 139104664330421) (lf 7969876220142187741192) (lf 139104664330421) (lf 139104664330421)))) (node (node (node (lf 2617368583) (lf 3211529) (lf 134150351650836) (lf 2617368583)) (node (lf 88859811120685952419553314) (lf 98960341893155) (lf 1099008065410072684) (lf 88859811120685952419553314)) (node (lf 12819226783) (lf 918821190502973470) (lf 12819226783) (lf 12819226783)) (node (lf 2056395) (lf 16845930564) (lf 2056395) (lf 2056395))) (node (node (lf 918820095354028164) (lf 3408193) (lf 108862657576996) (lf 918820095354028164)) (node (lf 11068532865973856059428) (lf 963886874261880899) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 119311039013063) (lf 8264961094718503436332) (lf 119311039013063) (lf 119311039013063)) (node (lf 7315726437) (lf 972885282054144068) (lf 7315726437) (lf 7315726437))) (node (node (lf 7822230220957885309074) (lf 3539315) (lf 134156257230956) (lf 7822230220957885309074)) (node (lf 134702322573477) (lf 7379517368183718068248) (lf 134702322573477) (lf 134702322573477)) (node (lf 15034097868) (lf 9298167918430513791028) (lf 15034097868) (lf 15034097868)) (node (lf 7315693613) (lf 82472499068936) (lf 7315693613) (lf 7315693613))) (node (node (lf 972861642219094152) (lf 85766403784732) (lf 140751448506424) (lf 972861642219094152)) (node (lf 101717107974297) (lf 7379517370382741323804) (lf 101717107974297) (lf 101717107974297)) (node (lf 135804116164807) (lf 138004682309640) (lf 135804116164807) (lf 135804116164807)) (node (lf 135805928259798) (lf 8560262102494514708488) (lf 135805928259798) (lf 135805928259798)))) (node (node (node (lf 1677795335) (lf 3293463) (lf 1153040261795479572) (lf 1677795335)) (node (lf 1384489) (lf 1135014320561684532) (lf 1071986469256396904) (lf 1384489)) (node (lf 1728707) (lf 6420241649148895789096) (lf 1728707) (lf 1728707)) (node (lf 16980386013) (lf 16846323828) (lf 16980386013) (lf 16980386013))) (node (node (lf 95668115988618) (lf 3424585) (lf 134151559610406) (lf 95668115988618)) (node (lf 34637770711055) (lf 6641530511643681980440) (lf 34637770711055) (lf 34637770711055)) (node (lf 8560262142083443769540) (lf 9298113870836938735660) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16443547845) (lf 138004682817606) (lf 16443547845) (lf 16443547845))) (node (node (lf 100615582834835) (lf 3539325) (lf 8560118002699601379364) (lf 100615582834835)) (node (lf 31339772796967) (lf 9298122867041077215256) (lf 31339772796967) (lf 31339772796967)) (node (lf 48933972254741) (lf 954873077803057216) (lf 48933972254741) (lf 48933972254741)) (node (lf 1067481769849749676) (lf 13959757832) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 10478164998020038606868) (lf 878297595452440606) (lf 8560181070686570725444) (lf 10478164998020038606868)) (node (lf 417835) (lf 9298077833243826683932) (lf 417835) (lf 417835)) (node (lf 48934106603545) (lf 1107970729880502284) (lf 48934106603545) (lf 48934106603545)) (node (lf 1693418338862825560) (lf 108861046964236) (lf 1693418338862825560) (lf 1693418338862825560)))))))
set_option maxRecDepth 524288 in
private def p36304 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8c438c82a304f14f0605a831b01f14efe379873ca77b0cec21053bb8d0615229dcc47b09c21c5c25c53b786660e9a9dac04f02c14ece16b8324a76304540d153af831a2cb2468c94d11a112d602984b5275e43da25ac47b09694ebe02993a321f211ec9d884bb0e424eba9d8c053274643e42f593af8fe244029d6c56b0cc54eae26d93a0a75314dc2ae487592e221d29d3c70300a21282478c93511e1228e4b888a2a74b0ecc59344b58bb6137c25a53a389c24e8638b9390a73f176c26f84b8a73b045c210539b809a0dbc0b048ab8bb21f92427c84f115502ee0fb80baa7330c3c1848420924f2534493539788f612d29c8c47b096d4e1e23d939090b3227c34e8859128522569c38894a72b083c3268420a5b300740ce4911a5b224429c9c7470f094e4639284b6a71f1c8c13d538d822a06729c5c5590d614a8634092a0a71310fc105490d8cda154434e890d270f260c49b538582aa050c013414f827e053c01353838da21f0a105c68704154e0634185aea6ff1c849bec47b09754dee4a4869ca6f311ec39284baa6ef08c4392827ca6eb19f42ac8544a6e7260c4865371826e25864778877929a21da4a5c96112954dbe33e854491972164465536d8cfe10f49b5c80910554a8e4b888eca1fb1c9413d491f9306247a62bc88b1271215642a891092bb25dc45d4949a57a24e24a2c91f130625ca491c9411245249642989208c8707c432148c191e224d445448ad91da25c4492485b8d164a8a423c8c712d22232321c68d0c85143e0f981f701f50b1e2ac86ad0d4a0b1c87e883b0f161464287464388860832287c6430a1e1e5e22684571a35190e07380ef01da4b1c61d450f906a260442d894f0f221e4c396872b0e62262442a891111822614428895d101e15542a986430a1e1e5c62b8d1a8f2f11cc1838305045201941ff82c30ed6252442388ad11ea251413184ab0d7a0df43e885b90f2e1e643f187f724e94da63d7843110294d9e9588832a6cb4d343c853638e2a1cea946c7d125194d8635f87e08e8b1d143fb87f922151d1688687fb228d1d0e3a186bf0e894d7e3989350a6bb444c8a687fd22ad4d6e36586d10f094d6635f86c10f094d5e448897ca6ab1c6c3f0535393021cc442d894f0f254d46417934f8f264d364c08983129d05660ac849b0b6d4c469888763269725ec9a4c79112ab21544aa531188664c42995d2b112e54c4e95e92cb885e4caa87ec83b058e156435686a50cfa43f4965931303e207cc9a45313a6964a8c9895345884e4aaa989d34504464aac2138c2926264ad29a5d34504464d269708b8ea68f035c10653458632315e2268c56a63b08cc11a8420a5972a4c54b8beb25c607c42218221044603d407b820d259611b287ec83b058e1564352867d267e4b8c98e81f30442088c07a80f721fa338c21980c7253a04249a1c64110de154c42c8912a1fb2a5c549880908821de416493330842046c01380d905f60c6418883210e02010c87e8ca30e8a3e1c1459154a6834cf4233533f88524aaa99ed2a510694cee456896f11d54ce63f787ed22154cde2898662a66b09fc1945333901211043bc882ca6631cc43c9532f8fda1fac8a3532d850a43b2995c6790f5e2052994c85510d60422993c8df111725dc4455325a6061192436c8e50212215e42b886c99e310ac2138cf0a64703dc11148c592ee2312990c47d08fe198a98fc5fd0ace162a98ec0e701da4b1c62e531b8ace172a98cc0d904960bea98bd2bf0f294c5640a81210f5216c2989c0ed18514c4633c930f8ec6205a986c33326114c2e07692baa6130b2421c8420a60f07ac33c81fea60b0f2c3d7846510264c0e95e88dea55b10d43b18791129e254442d8851121a25d4956530188764bfe0a4846ca5fb216c48f85caa5f7091419352f9841a082421d8160a5ef0f840f252f58cf22052979c15103cd4bc60f9818504414bbe15c8326a5db1bcc39d52eb8dfe128a974c8a125cf25bc45642c78ab21ab4163478d81e640c2163c4450cfa1464163878d08be1e2c62bc8352296260442d88dd129e11ac3fe87928f1b11143c6845b25c2315c1df92e5906a4a94235478d81fe1e2c97092e48f171e2c364878ca5cb30ec0779030858f4b8c108845d058e3582971cc5d25c303b495a40ff81fe005408052df931a1194473c85911cd230e42c88c2a5bb1f444184a918fa220ba163c4450826100c5488a9518ba117c68d883b01de1f444078835130226144c4885b10a221544a7895d118224443c88793060a154c3aa86df0e560b0c16383ff0c8620b43b587a912921e6496dc847128a1af296cc95713114b5e22f8324a5ab06240f252d3906a4b4618292cf93124b364ab88c0917f260c45f52cb81ae4b2608a8026a58f07cc11152c58ad616c2961c249057d4b063c88817257f254495ec97712e94aee0f6844b08d2085c95cc8dd256f260c44a52b583da116441a82172567262c44ec94111394ac64c18980a55f26044c4885b10aa25cc48892ad902e19042a952ab889a4aa641a92a788d24a964c0898311b94a8e0f880db254310fc106529f885207ac23480c711ca0804448c85711214a760f580c704024a6e0848867911625dc433420b83e2052c105446d83e2082a235c46d07e211aa94cc1eb0cda10a40ff529783da112c10a5295813a079a949c5110a85) (ReplayFast.packedGroup 6 0x12ca65435986ca0d64210438584520e12a69c11102f151c638b847b09ca51c2a68c3112785533e36686cf004d533617e80fca8ef11cc1c49477293a522ea4588faa9971504250453f8a7e14c433154b78dea52daa64c5df0cc5169e23d871509ca169aa63c18d03c91c3602d870ca98b206c41d54c3873e0e8421053f190364fc43e054c18de209fca5fc7150e7909ee118827aa97b1c5c26d86f50e8152ee1148059070b1c3c1c254b98e8e1dfaa5bc4db0e7552d61cd827aa96711c4018848aa763072c9d854b18e261e22a4cc47929315216a42877aa95f1e6c40d87c0a95b179c33154ab9116225aa54c2d108415006a0088eca94f00c42fa54a584521c3c1c48262a9471e6c3ef5499809e5262a50c719293f0a8c39e549d84521c4413141018e320402a4dc473292a12aaa4cc4f109451c36239870d0b7a12aaa4bc1db056e029aa4ac5b90fc5524e005801b0dfe1684251542f845250baa48c5a302b90ba617982e90841523e95188f6a91b0dac0b0548b926a22caa44c6530a85521e38d85d7a6aa1b443c745d18bae174433154858da21f022fac4710dd615f424545f38be619442fa538780f24e1aa41c623290315ac2f8547f8f361bfc36d547d8afe122aa3dc6ff0b424ff2975c47925d5000602b81790002023aa3cc38928e551de38685c7095551d60478861926a21821d6c72100da12e21d5c3ab081a0eb29eec22727b951ce114946aa8e3176c25c546f801e002c0ce546d8016067aa02c229050e0984a02808ea8d71c2c0308262896711ec2595469845204440d6838304c6519e0bc894d916221f64a6887c86f701cc25b437786f610141bb54658cf6518e34786b0a1fb01e487e5461830e1a4c2f8545f82961a1c2d8545d8bb212caa2dc5590f95516627686f50e75515ea2a8d4d086a332aa2ac42b084a109c66b41a5834a41440dc910a834b06dc0de90568343069400b81a0a8a7514ca2a90e5051a4432a2ac2910526436aa29cf831ef20a3c7ba54519eaa3e241a68f74a89f112c9dc43b5879a0ed41e38b5ca89b0f641ea8b52a897512c82b910b035a423aa25d44b20a206d4823544b837606bc8445449822a056a3e5c67b0c561ac23e2c7cb0d861f123c1c01d01a24be23c0c7830d821e02a23c6b309f21ad2a22c5590cfa153245ec67501964f243b482e312f6255c45e54438f5e1ec46c9544190761adaa1fc2c3060950f638182568b331664331543b8e8e1e1aa1cc0af01b950de3cd87c288131e6c37f87c284471024201869104450e5e33f883a87230e5c1c88420a86b116c1d25433822a067aa18c6bf0d821e1aa17c0ef04c1508e4828977121d47763068b089177508c45d51d7a3ae496492487fb23b108fe113803505b608fa8ebd1dd249e1fe48eb51dd8ffa1fdc8ee542d8f364d52a15c11502c150a60ab8374a84f02bc07e5425815e03823f3c80910791f8e3f186cb0fcd508e4bb89848d731a4c0d146b78d72191c35b5421931a236620088e911b1507e4c388cf92d2233aa0ec7e10fbe0e8c2f7541b873a17ba106c1f10419506634886b0a82f02bc06f541583ee07c406f54138ada1e9aa08c0af01f5503e11982cb004d0e161c28262a4f30c4c38f8788a3ef47dc3fc87f723cd47de8fb87fd24f1503638e8784a81711cc03284aaa8130ccc21054078fde1fb48f05405a5ce2172a01c11d0ba215d2a00c97110bd23d647a896f10b926064c0898312294ffe2c38979123325a448c53fd88f213cc02284a2a7f71b6c40587a10cc54fe6278873aa7ef1c4c39e53f5878a0f5c6b053f3844e230412153f18c56210a4bac44908c921464ba885112cf24e434d485390a6259a9f7c42b10254fb623884889feb00d401e8ff4a7d725bc47a53e98c9e19842a253e7844e08fa9f2c06901414f8e389873aa7bf202c9ef53e19d0639b43f88e70a7bf1e7433153dd868e1b9401c8240a7b71efc41453d9822a05729ebc22108be1e2a9eac50d0cd21482072c1870d260892071c0e3001a0392978c45d25e14ee69dc869aa7a71a0c2478544a7a307b4228816904294f3e0f6845501e6085a9e6c7bb0f6a1b6a9e5c7cf105d4f2621a8769102d4f1e34e93b988d2149e49f894111c908860f982208a47148c3208526a75f19d43b092c090571a244154165901220a4415879b0df21b6a0afc15f001e0592054c22f00861c041b482b104a9029e054800b014d4dde027849e9097217c424c00910962122879c74d0a2d421e059852d01c112d603b84b4a05b1a74813c835203b4ac449b4885927612ee4b48884896b11ec2f58721097509f637a849c820308c41cc82a704f5020602b805900b601540298081204e422c879831104624f0c89681010e4644d43f99107053e0e6413a4101a78644b411893b904fa441c1d187f32269020e372823e8103015c02c805500a611ec0408e35203a421c1888725020212ec9bb869308ba0882040c05900aa014c040902921ea0c4439293c326ee4ee489d83a322121fcc8a14081810201fc041805900aa014c25a8725273e4ee49d793c927864f1c81653af8e4a4ee49cf8311275e4f1e81587fd20454ee611893c6a73f11ec9cf53af84621c94188902d09c20a8c9d793b8a7934ddc392847b0202066425d53c7853e0e6413d53afa75e09ea9e2c5a50c6d169e2ec84b88b2f165c2d38662a787)) (q (ReplayFast.packedGroup 6 0x11427a80a2ab2716940b05591829210ecac7c68b08d9563618c9426aa3f00f4a8682410aee547aac5c70b05160982466c85f10ba228c973824127ce0984131842d06860b0c2278401119a0e2a2a6c0590516541a2a3c5470c961532a66c71100ca4b9ca6682608b3f11741d445958b3e1652a82c0632a0956262df909eab0f0ccc1b855858e4609e2168c2d10db5560e40e87c4ab0316ac252557f8d921deaabec0b105a955ee9ac93f6aaf31c4cab955778b7e4272abac2fd064555ce378873caae34c341f6556f871e068aa6ac06129a955b61b585acaad700fc04f55698cf616baab3c67d0a8555960a2811eaac71e6c49055618dd65432aafc16f095555762d184a2aab7100c1d755598ca61ad2aabc45f0439555622e821caa7f54fc86f55538166037aa6bc71529ad5546154806b0145553e38a94a2aa9b1a2c104554ba91e12aaaa4c5af0cb21512aa3c6530d615516150806b2809550e44f8644aa831a4410f553fa1c616fc8425183a30a460c3fe917aaa7b16ac975553780da4e5a9edc06d27b554be28980ba96e7180c30c8b72aa5b522ca4e54e98df61282a6dd0e30ffa4392a4fd35927c54d6e9ad8920a8ff1174a3bc691258d50763408208a80f23f445a8260a80b0c4c38f8278a7f321dc00453f18e4a12e29edc717097121e60d78878823b4c8408e535d8df24fc29a3c72328394c8e02c9404a5f307c497c529d88664a72244c4710911260e30d94da917b10d445e47458e8a4d724bbc4792a6d25be01f952e92d3019ca97495f8e2653da4abc6f1293d251e23c947e92830194a3b493f80ca53a249ac7eb280d020e1138082926720249ed49318dea4fe20acc68302b107fe0f581fe842f07b410b492f8d164d1a121c227048509061138240840307ac10041fb83d607ea0fec1eb03f91236238848c843307b410c421583da0852132c22904c90976114825c895711cc25542618452098212fc22904bd24b622f932291d3132ca96411391d2044a44fc8e9113d224e474889290df23a44374871928221c248dc941127d24264a0891a91b7250448448879282221a431c8db10c523ee49a88fa90ff24d443f490792ae241a480c957120122de4ab88b690d7255c43548ff92d223fa463c969118d21364bb884c880325dc200490592ee241246ac98311a921164b788448f33257c3cc46bd928e1af2322c9330c8924ae4968644925324bc32248d592521912438c9310c892136495864488032354200411390e2044a004c84d001121164228008a9b307c4a6c553b8e3a12caa9cc6812831519630f9464a93b0194a4e43ad88f60eb2386c4c70e190dee23d837aa87b08bca1e54139016504a11fc6e9047d500e23f94029feb00e47fa40e583e60392879c47d21e520ae404882aa7bb0a3c9ee537788f24dda13ec47904f94e7e03b939ea78301c49e052a183e24a8208fc1f5023d1e9e40587a685ab08cc16a4279846209e213bc23104ed145e23e8516840f07c4103420983e20822107c1f1041d095e117825684ab08bc12a4251845e0942129c22f04a509d61188274893f11e424f44a588f212923a9c80d0ea520a64048828904f202441348259012209225cc47b09710cf611a833c8aeb11fc2ba424f845e093a10fc1f3043d08960f98224843b07cc10e482d901220b297ac43725e9128623c84a0893b11e424e43a380ea0e8aa7cc72129f1040603a8100a9a301c4a6853a788f24e9a999c689266554de29c84a0aa6b15ac2f6553382fa009aa98c3610841523608a948caa5f0adc04f546b80da4df246bc6450802235c498494d80c208a4a7d894d28d551f6265947caa5b00eca3e552b82b6007406e552980da549e38e9390aa4b1d1c3bd552380d60a8404f54cb8df6532aa90c32726120ca2986c45b2619235e4a088d6aa3f0cfc0b0551d80d60a94a5a48b591b622d2a8dc2b707dd535614494d4871b0e342104489806e032c244538f897a525a4b8c6d90d9e1f7a490c71b0fbd23b61be94948b0702dc07e448b807611cc45788b512e2236c47688fd0912122c25585830af6143432289210b950e8e11883a3271d546642488f68f071a2c3c154b5846252d2a2ec72128b9545e2c395159272245e4bb8916a8fb11c4371947caa270a7c87e550588e6541208ed3df0cc604742ba551185ee0ca2a87c311284d4de603c93788b53046433145998b521662a86c4710915098e1148262a9ab08a438594d4aa1710f42105509853e0e641f654af8df252ba87ec23121f9541e01681b9011d54162df84aaaa071914490c92112d224b287ec39921f954060598662a96b1c8ca5a54ff8e461f7aa7ed401011d53ee08881af02f153ce0ea94f2a9931794a64547180ee51c22cac5950cc553e623d80770bd612e2a34c06128d153de15d873e896f11ec03684b6a8cf016c0d581110712171ca33949ca9eb075ca79c0410149526637a85a32931234e4c188d3080152de38b94b6a9e304440d7857f007604daa77c6c90e7953b621c8378a9d70aec05354e987065272a73c1d729cb010405054e38f361f82a70c47b0e2e13a425b54df846243f2a6ec1c9014916de020809e8b6716cc32485b6894711e425154db8e22019423983c50c125274a4584aaa9b31a1c10454d78e821b0c3ef4879807615fc088848b02f223ac4b78878a9ab0e0c13154cb88f2) (q (ReplayFast.packedGroup 6 0x11c8c641978322065c013573383d619b442657318ad618842d7570186de5c02b97c47908fa150ab96c6692c6d5cae3db87bd0db55ca6548901d0d355c9e16180ef25a55c9622e869303320882b91c6cb0d7e1f1ab90c5090a021c5c9be571f8cda5c12b8ec45d030a0872b8dc693030e087ab8cc693030e0882969c45725a55c5e22e819504395c56336970518ae1a6ab89c66d2e0a5c4662b869cae1f03b410b88950d3d5c3634f81092e1721bc4a157098dfe54f425182e581ae083a170c2e507ea0b82b83c6232ded5c1621980c704015c0e2218828adcf159c2ff858aad831a34b60518d8d1a5b9a8bccf97231a0a2c8bc57018e02095ab76c68d2dd95bfe0a594d8ada310ecb6856fd8eaa4daab7dc763255d5be613383aaadef052c2d756f583160792b79c8e70c895ae63e796b8ade31a0498056ef930e20cab76c1492dcd5bae3d8866f2d415ba63e785670a1a19bcb168832adcf110c23656e58fa23582b71d2a510655b8641d86b2adbf1a3c31386b09b371ebc3d88d9aa5a34b4441b56dd8e4609dab6dc66b26d15b6622a82c301d65b52957c45901da4abab6ac305259a5b52b6bc07104e95b564c49698ad575aac4bc43ff879e0ffa957d2af10695b4e11b80bd05b95b460a4820691871bf41294553860a230c2a956678242599ab01c6f92c061dfab67c675102d5b364ae82e2a8431f44a1056cb82325b263d0857491a7200cb178832843320dc95982189173234c45c82deac3b19ecb0e43ff84720b7c1a8c3ff06a15b1e333860d0d2d5b1638086fd10595b0e16182e290331da433a8818ad83110c9b556bf8ec65aca9e4c67527915af6221820aad6b257446296b488cb1194b5dc3f906a55ae62b385fd0b955ade34786b4ad6b0b8c1ff8352ad671134b2956b188ca5abe46e96ada56259cab55c9190b155aa61379434ad4f1f3cb52c44d10655a8e4bf96349247248c2e545258a4a2542b50c5670bfa1f3c2c5898110655a7e958969d88b259cab4dd2b12d33116441a56978a1a2132b4ac3332d2709141b8569186660dd2b47c7cf10055a3637d84a2ad171f340b383aaad1309ac1d2568788564c9440a5685a606205ab41d2df15215a0633f8828acff1f64a0fc38b283e20cab3ec681254211b402380cf0276009ab3dc71f04ed59e6340846cacef11443e888332c5e20024b5c90912d559d62b7811e923b224c48e496d91ce25b2b39c7cf106559c63988794acdf190c34682f726d559b60a48374acd709141b956698ad617bab33c7a906e935be3e787d11add599634786270d65598e2868552acc3551c2a4565f82a20dd2b2ec7d12cb71cc440056598aba1adab2bc7d12c622a42b2ac67126d1594e9b288348a4b241429256518d224bc2a10c32d2841593e301869eac9b116441992b3042d227e39084b28b8b03cc2a9890f12262154426889f131208642e28836ac971434b205649a7be1f1ab23c12903fd5916364873aac874af49b45641906a24442a9563f8ad616b2b1ec6710f5a2052b1dc97b2c73241cb1bc50d0a4958d63d692f4ac67055c236532ba6562052b18c8032c5f214c4c348db91b6262ab16c871131558ae48c85868b27164c33156298fb220cab13c7d102de0e2ab0ec68f0c3e1aca461c8c3122506feb0e81be9247248c4c556258e4212dab11c7cd106558864bc8853100d587e28b8662ac3b222c441561b8b6216b402794e8ac330134127561782ce1f341d456158d020832853c077272d3e76435889a9ed3429c7b4806500c63d8a7b4d0a71f3a01847b450a780ae016402d90a6ac2701642638711011e23d42555433839250cab08c6f70086094a9edc4e927b5564e08a81cd008e564a964c06f259109863888260aa171f1c3e083332a15583e08b833ca73716949cd560d8102023ab05c031037a5826a7e85f4a8fb00b4a83940128f955862c2956089170df42458262ac0f1bcc9fb5605867e0902b01c6d10f8d580615c95c8abff00b426695aaabfb012412955e78e06579a159c6f705664fdaaedc04d2bb5547e377951e8f3f1e7c19e55fb8d5a157aafcc04d0e020dbc12a55f78096127aaaec4d92ab9179e2f3937cabeb1c0c02884a4abe70b9c3a7c74f05a957c6018808eabdf04642ba55ed8da21b043e355eb86220c8aaf4c2ab06d20952af3c0510945579629485350ba7174c2e68662ab2f565c12055e38356023aaf0c29f0651577e2d1937692ef1bd42768976aa7b013ca9e4977809625daaeec525120e24a2aedc2b30dee57661b38254a75701e49d555d586925752aebc6ef27d9571e38b95c6abab1bb412055d389da1cfaae8c5110ea5573e19983a8ab9b12f43a15597ab2e04daae5c4bd2b51572627b8742ab8f13841bd42ed85da0d8c12752ef85ce108218ac31525dd029603580a4ab8b07449f255c380760d1c12055c180c20e0c13155bf8d5a1582adec70104a956ee199845b075156e632385f0ab6f1afc9c855b582a24b12ad9c181023d56c637b8252ab5f194435855ad91e6213c12055ab8afe5432a56c5e12959501ea0384aaab531bbc9f388c12a19569e3818254a843508441855a5808a13bc05155a38e06094aad0c2ef04a5567e03481cf013d546623995192a094fe601d847102224fe4a78559d91460ee4120559b80da13a405154e180da5382accc5190ab9565e43b88a6ab2b) (ReplayFast.packedGroup 6 0x4c6a709c50d0cde1912708c18508ba0e92705c42b2c79382633c82009c0b2fac0648d7c9bff1de44154dfb819208026fcc043055a230a29ec52f0a7a198a6f9c0310dc61c246f9808f10be217495193eb2a1a17f4ba74df38e1200c437186130c12552ca8641378b020d3409b4117822e1e7a6f2c0592b15378695188a32a3d377602795809baf00f4377950c9ba701a408a81c90345372ea82948b2b81371e37c94849b7f1ab441c4db79bda04147034db3869a09026d8d2a3042536be005939095bb524c9c84a41891e142250bc2d7010527b615c94be92c3397473684bf1cc522e601e86ef27cd21ce276974a87470be40db947511510be637795c284a34ba4041422d825e0902109c6e327d907a69bd8816815b012417c40299cea02b401441a79ca20a0c72a40ada98209fcabc81a7015a1bc414e827f1d6a3a7478e8f3f050e0bc4767973b0fda3cea0d3c6f10e325d4a056ce1b04fe55e46ee405d80a2230a014ce75053a386c13f8dbf07461bf4178973b005201746eb8dd30fee378202ece7105163952014ce7507461bf413f82f104a20cfc6df973b053a230c028804d0b66002c02482371c36195c32e81a7020652d42f8802903d201747098e111c0a38547058edf015a529a0f4ce431c7e1fc4725405d80ba04146fc405d80ba17047988eef1c5e1b8caff80ad92c253c202ec1e903e207cc02e822b045a29044f68a170866084c45c405d815a38bc02e8dfe815b02b43f88e26815b01743f88dfa80bb015405693f91dc61fdc77540298cae19742f880291b96374c6d98daf1b6e36c46f2847129e215fc08880ad00ba17044398add10890e8e1d18e1b1b750e8e70d8e991d925d920d3c1f50cae19740f9807507460e6487e85ed034d36fe70d8dbf1b8e3aa47584dc79b8e3ab46eb4dbf9c36370c13f88c305e20124af58dbb1c1236fc0828dfa9b7f0a4c0828df2853b386c13f86610c9e3a4474f8dbf0dfa230c178804900a21514749829d1b873a546eb8dc30512371a14ece911b7e09fc461800b1d3e386ca02829d1ba23b3c1498f2a9c13384c1498e08853b1bf414e4dbf9d3e386c13f8dbf1d42371c7568e8d1bad3a8613f8e1b1d3e36fc7508e8d1d613a8613f8e1b1d3e36fc7548e8d8de25d5a6dfce8d1b7e370c1408dc69d3f3a4470d827f0822105c7508ebd0de252fc3a1873d2af21c64a4894cf287601bc1d783ed0c62210474f543b84fe106c208943aa923106c208800b0a1e50ee18f83269d4309fc7504ebd9ba243841488f0a9d3f3a7c6f44e9d9d6a0a0c74e4e9f9d3e0a0c75e4e93a9de3a4a78bc04f29213a6674c8f171bad3bee42088289d931c7c189943a9d23386c6dd827f1d223a8617883289d2b3becab64e9184fe3b24b0084f71d2a3a36748828d050e3a32748cea105063a42764ce51052239c2758cec905223a42754c2931d513a66ba48eb105063a62ba4c28b05223a32ab6cec905163a8278bcdc3050a36fa77dc293050e3ac2756c28f052636fa754cdd7051a3a6274bc18d03c13a5638c97609c6b072404f42f98dfa0be41294e1b9c6a386c4ab8e549c37386c72b827f05023a5271ace1b04fe395c738828f1d29386e13f8e1b03b638d474b94b527c2255e38c89569d4b13740514e979c6a386c13f8e970de21d0c04c94cf0e7938d613f806b1c6a3a5e13f8e1d1d2b3a5c7284e35aaf239e270dc27f1d2e386c0fa81f31c6a01a40cf819d073a0e647288e951c393a5e02188c29d2b1d0c32b865d09d213f42f64e938de21dfa70dce1b04fe029c02080451d2613e47344e939d26138c7344e938cae19740b385ef0c9e16bc7318e6d1cba5df470c4e1b9c3639a270ece55050a39c270dd74904fe029c04f84f909f6138c035956d1c3a230c32e864f0b5e195c0b385ef1c363a4c74a977d1d2e0a1478b4e959df60a1474a4e939d260a147714e1b9c4e0a1470d48c385e2230a70ec65d0c9e16bc32b81670bde3ab47548ea51c3a5df62df857f035e2deaa83d4012a0d57a638095e8ae9b16acba655978dda0d34acb577b8dee0abc39f5779a5d24f9abbbc04b0a725052bbac04701b95dce15d8742aee300fc051576f807e037abb6c31901fd040e1888102aed70d9c2d857698c62189c259410383ee07cc0388102aecf19e421b88169dbf133c2688edeaecb3a741488f2aa92307d40f89490aec72a4495993d091db4b9c9f5949d11da12aabb0c6f10e7d584e0d985bf2c255d7e3889468aebb5d7cbae84c109963bdabafced91dc6131476f575daeba3beaba4c6fb008a13bcba45745ae8a3972baec4bf1e2d52c63a394b0aeb707d40fb8479008a009abacc71327255d5e38c873c854f1c641535383a7061df2baac69d2d3624da153c2a70e79591637896450efd0a7638c829cae030134b80575384fe1cf214ec29d0e795d4638d9392ae9f016c255574d86de058aab6c1f503e2193c32e815d2ada056aba5c6fb2e9314dc2505747850e06f404754cf83ea07dca675741ae8208faba2ce63098239c2ba1c51d099e4fb2ba0c8a910c25832a2cc71328b1372e6e58051008a36fa6e5cdcb00863a4aa69c0570356534ab9fc71904f15cf62ec83a89dbb112c2334df79bee147476e49338d0a10f4499573b86d20942066c0cd04011d36406874d0cc55ce634380b7015e198c205820cae6f19b4b2357358c86)))) (q (q (ReplayFast.packedGroup 6 0xc84bd457b58eaa5acabd4c8412d2b1e2c8b4565d90823a242cf8809064e4c34bda4e8d97ce10a4be24da99b5210a4b2e8ba29b535974bb24d779a322f9c6bb84291bf6603c99389749b4b0efc69ec46b11ba4ac465ec44d25b9167ebf3859f087605246d48d051b4a3414213883d197a0f7cc108d7a997b1134213846911ba4ac4b398dab11be25740a4843b03e25ea46bd8333031a0dc411b82dd05820b0c69e845b1d62108465e83d51dad36a6bf3844d1b520f8c1ef8cbd1af61f44b718e8c9b535f9c2cf883d0876052488b83d5077e32f4b4a8d7a99fb3a7c6d4459fafce302c214844d0b3e341423488dd11be4ac4445967319fa3a7c6d58da91066188c3e88d7b2fd70f7c74b459f907a5f9c7448c0b0852167c69e98212fd635eac10c44d303f0efcb41459f8852113423488dd256e4ac46cf967318fa36ac0c388330f9a1f446bd833307be167ac0ec50f1c0d369605e80cb041e1a2c6d2581bacce03b49944cb5805237b45d180c919695ecebd98dfaa95752ac6fd5819a6420592c0bc841222d6056124837099fb04840a881ff03f619cc0638cfcb027157c88458118f7e5c2294dc0c92535603e1df97b32f89603620782fab017118c7548429176d60262148dfab00f19242f7580580ce01bc0ef580398624c445cb580188564c2abffc8dd2ffb4adcb3357fb859e1082bfcc18b095e17cabfbcec92feb4acc10a56179d92585c10a57f38c9219642a557f187aa11aabf7c2352c754bfe21c845f2da24bfc06780d50c8e193449697d3004d5fb674497eb9d164c32bf4c81726ae382297dd2bd11164c1c97a81210f524beabf3c42b25555f963d492f515222f9a332c66526015f8e40682cd084154ce42b810a8307060ca9957e180ce028abdad7b5222d5f7e9668306af37036cbcd57dd972e03ac5e457db887210841b8824b281d4ca6994889aafb305f4b3a503d895240f2bebc1e703c201a405157d58c4615aca2f57d383ea0cd498457d18cf210dcbe381feaf4303dcbd057cf849605341bb42e582a60b92be6cd231ad232acb6b97c987825f22be5d0232dae43c2be4c25b21e15f1e9ab92f4af8b2f9c6fd8d76af87123cb9857c1a58e02bcbb057bf9d7a225abdec07504f15eee3e08374af7305040a98026af233164bc88216af6f0f5c1df8b62af6b0f541df8c9eaf674c9c234573b8d065ceaa14c43b28515ec6bc58c30af5f4ae410b57ada22e5eae1ea83d716655ea61df9116af4f0f5c5a657a58a265d8297dd2fb06ed5e8e20a840706e55e8607a80268f4f0cdc3d34a4b86e60dd40268252948f291c52586daaf3f337c1de8b3eac770cd401355eb8d06123caf585ac8ed319d43b4963aaf3b10d433c95c326ae205ab1dc0cb2c764f22bcdc68b041d5e6646f888b2b855e5e0568378af2b0544b8457938282009a42bc85711c95e1e236978704190b4698e82d108415e460768c58af1f112c2238c58af1b0124ad8577f88925dfabc5c44b2ccd5e260398504af0f011c0705785841a11b40239424af074c9c235578184b64082bbfc4471a31367e07582169807300c6fd8d9e8fcb1b0c35f87e4ab5356a41bc577d88424c7416686daaecb32d46fd8ba2aec30884963806f01f95d4e21c835725dd5d2e02584a4ae9300740d157478d16451429d820ca5d34ba412047a18f421b6aba0c55f228951ae284946b09fd09d60358274ae77123c2a15739816a0b52b84c48f0c5e16cab83c35708414c3e338930eae07055c10756f786ae0beab67c3d7222d59f62b685acaba30b34ae8566fa5ea04843d485b2acdb09049748262acd718bcb7b566781da085a45ec42b279222f44bf83fb2c8f239c234563388ba1082b14cffb0a3a4412ad0c0492b414c1621d9304ac2305c410a53178ec24c5cae9560d91ce3a42af5c6590a85575e21c815701b6083aae9c7612d9d570e33c9704ab570ccca4555a9882a0beaad1c2fb05920c9aac5c3330b3d56060a4843b041d55be21d846caadb115cb294df3898237ca09bc039026d372e3888dcaaac307c4b9c555d80b25d1aa8fc0352e8151f6265947c8f0700343c14ea18dfe3a82a87c457106936ce3768db2a9df15acb8354c1887659b2a5ac4412cdd529e2179646a92300acb06548b887259aa2a6c4d10a99521637a95d2a8eb00f4ad4545d807656aa5b9c11b2add07be30a8b72822707bc089498387b2260a066c433019950f622996289c1310dc704543b80e2543aa19c03d2bad09860328260a7f31334a5353f1807655822f3c71d0bcd4dee0349432903310d440c53058d0e58ca8fbc04f2ab90bb615582eca3cb11eca2e50fd88564c1279fd1f70fd61fcc3f891e4925f07c4497492d83e624b208bc361022d377637f8ddc9e770144ad14f318d1a5c0a15ac2b52c213cae03c93f09e3b0144a1e4eef8cd21a721a8c35105b9033633b80cc9dd71a4431686b29dc719b421786190d36315cb9b4edf841a5cd40704ecf82aa083a764c45910653af621b867911164af40ff966725e93ad6338812b086e07fa758c26728693ab622687cf2dc63a42754c42708c53a8624e868b2e113a7e33997049d3b4adc9588215070e20ca6fdc6771bf53a5621f967c9d2719b434d4e9187ae11aa746c3bb08d5392e10b8f9d0215390e21d820a9c7f05ac10a4e2f8c0a1a7a713c69b1c3740744194e158bf6) (ReplayFast.packedGroup 6 0xdacbfb46bb849a0ec40818809101e10e416b833f064e0bf4164967707da0df4986864f1cea20b41b587bf0f7a0da470c82fb1ca21ba401c824311422294973894b2f5611ac46f888b282a14643b586bb1cf20c4c9fb8e551c3a097aa0ad41516ee00fc5d1948716195eae5b697ab17e559de193824d020610e42cf83df1ad259dc413c841104d612622897f4acef32ac39883b1101210e41b5836906b659dc984864f10824daab3bc45f2cee3192c21c8670219301e339984298075c946034b7788522ddc3398c02af5b55ac01f97acb08f016413157ab82563642b3bc40d06f21ea4b3b424d849a5eacc0b4b778852300c0ff8dfb02562ddabfbc68d0c860bdc416424d864e040c2cf8cab049a35a41e19816849b32ac40484390666116c986864f00521d5441687bd0e6239c412697f70e7961163398429308704ac0ff4d9fa572367ac20c28521e160e644e898b106909ceb95802704e60654b6b582b83125aa2bd5d7ab19560f645b6582791124ac496ec44f25b95ff609596e6a9431fcc0e14db79b6e36ea126c24d29415fde38a83a6af031f340b397f6837f1c540df87e096c703240fe410396c6040cbed845f18ca116cbc08d68afeb5ff444457e98ca6033c05d57e3886e37eabefce9d12e55f6e41f9694af9b1f3cb2657cb886e4c1a9a9d2e118c9040e5b197cb18ca040c1908cab26a65a62be5c1f316c6040cbe58453305635a2be5cb6302060c8465597c9a6a620d2bdfd6d702ce1164bfa9698af031144b4c898b113a599a6bcc7cf1af15b762608fc8adaf0ccc1d256a3886e19e4bf44275817a09d2aebd2b727a1521e0438dbaa78b088403792c6a787027cab58041040d4f064b992b12879093621c824ca72b01a40ce495991222562977c83d22a147d601f80a08207040c8fa83dd064d47d65b191f4a59f1a1caeb51f5908635a43e89169290e45ba126c24d0de60dca81dc437260e224cb5150218e5e1e4a7d9d46f00d2027a7a8c5750cc53af644e898b1d91381e22c943d02e25fd22ebc5d7051a0a1c86c45d79eee0a047ba4307860e0a241438f82860f43e41498f7684d72474b73425b88ae59ca10cc0871bd506fe361873c82a710dc0df9306820709acc1c8b630872348c0a98c6508aa040c10c825b06660c1c5f997bf1b3d0c1e21c81f102920dc417782e72729096e69180eb195635a4b6e96d707861f4481d421996c6054c6918c6501d6115412d8d6906660e9c1d287cd02ce086212dcb6304d632ac691825b02a6319407580ff2041040e6918c6501d632ac21c8b6d010e0c1c12c81030bae0ccc7038dbd27823d3a2ebccab1ad20f04be5430796da10e41838333074a175c6de8f4f1b76108403782cb01f1175e21c80690bae027a183ccab1a4635a4be6978082a72d8c6918153060e0ccc0c28e1123ea0ea2183cb6304d6348c5b18d69089e32ac12d8307259e20d23c7c28f21b109d64488e0882a707cc5b1826b1956348c21c8b6d010e054c13a83332fc6381c75e83a90e4609e4038878f01de3d4275ec3331c0e07cc21c8195278636f497794529c0f10e4a9185d78496609a13accab1ad259ec13a83c11f65054e5b1826b19562db40438d23155e60e421c84570bae0ccc1d383a50f9a06540c7815317e620cc75e898482a707cc21c8153013e503c6de842082a710e4125815306e1175e5b1826b1a4632ac5b697c91ad109ae5b18d2304d6319422a93c504b25f7a081c1031c0d09ae9e28b63155e091421c81f30bae20fcc20833304d609b41b897e3027a1e1c7a197dab0832d8c41f8d6930821f448b745d783e64f145b18439107e175c199826d2fc61e1c8b445d78bae2db2c20cd2323eb115c12c87cd1062262496683068baf35a41e287d123ea47e438f85d6b07b47a486981b11fc54f165b18d23278a60cc63253c596c6091421c983d06660e94a4583711c22210c0cc8b6d1b2a4f143049150b07f01a40d1583d96c635a442187d11ad2445c881916f078a0e0c3f18b6d030e426a97dc43725f560ee1e28b6cb0732d8c6cc58378216256e3c9886f12b560d695892dcafbf03ac6cf97df11354f069e08420b067115495957db88721084bed814d281d60c600781a2ab0b01acac2582d80d609eabd6c01501bd32f6020837696c75eb41d897e716c611ac46e92b107ba32f46bd57adafce167c5c083d72f894ace6cf92b32d315a260ca968896c70c9cbd68b6303e2167c1f6982b9b524c32c14d64712fd5eb641f859f2f594c6e2ff931aafcb022430d81c6ae071a1cb81430781de0c1a5b1c59f107e3a247458b63261a0c9c1ee98290b3e3a2c744930d089a10ac23488dd256e4ac4b67982a96c7167c41f97e506422d8c1f69116afcb167c226982511ba4ac446f883f2fca4b746bd57e58b3e0c9c95e844d2fca45b4c1682b922b61fac418582f8e5e023ac16c42b222e4becc11582b969a367cb398b212e4a2df2c14d6cf1701609e020837096c72d8c1e983bd193d2d8e5b183bb1665609623584690852608e58683bd17cd603e2158814af8b20f488b4da98fce3a2a2cfcda9029246342cf4d198fa234626d4cda91d1b3a3495557658f9a3b22b2ecc311d3e31d2746c429084e2eda6d4c59f087a59741d883e307be21046ff846b11be238c470888b12aa214c7468da90f52209c3aa9671174610a4bb2565dacba)) (q (ReplayFast.packedGroup 6 0x3fe48028e9d1e9505a69948c59032a3bec3218103108224cc0b4978f3016403c59f88dd104e031c586416996da5eac0b44b0d97ce575c586565d99d6031c5f955fd9b1619dc3b288a5914a033277dd329032a3bec9e8cc590605226621e880906c21084186911086072104181911682d331646328d691b2205a49e88613113105a66328b6d02d235a277dc195087a040c07186891df6040c05e9329032a1efcb2e978f304a237446f92b7111657f4bc8565d98ca2fccb2e8d68aff7613446e5329832a5bb4994859f17e6040c67580c71082403a994c0bd0b3e31949948d68acbb040c67581950f7e3644c248e9eabfb4ca4b2e8b96a0735fecafe5011a0223eac0829038b047113441a5815afbe60c4070580380160572525c43d149620b2517c9c307b228babbac375009a0dcaafed7752bf95f7e00a800b01c15edec0a80dd03ee1082bcfc459042958e621e87bf0d0a20b2a08d63928214ba622c8216832b4ba40ca530f8fa24d42497c0e725590b7e341854b0cb216d20cac103032a34149a28d98832b040cc31930f06660b7c0ca845f03e620fc745832904ce0e9c3e69877125e5e7c21d8421061a45a2bcfd7b726cf11349b3492f820661dc3b49311125e2fca987c83f222e4c3c081979f086a4aacc418d68a61f040c2cf8ceb310235a2497caaf155624bc6c54c5998b24c3abccc06904390b7e16f8d990b3e2e0463e81031a0a109c22583d716435ffc23142dfa5d22c84c31845b02060ca413397df085620fc7458e8906665efcbcc9835186210ec46f8763295225748b1987105bd5f7ebdf8c64af8b12f4a195799b0065e64b0b97b7886a222446e95c3306a2fcabcccceb0856112c234961711b92c8659092e9b0c60bf4081833f107e0ca414f82b9056e0aac13f910322b63e348778e9d9bca1b9401792e89aef5e64c1a4c59af6e60ea590cd771d3a31646328b21077a5f1274ecd77107e445c74e930faf6e35a274ec1032f3e5f7c9828451086a3a7446e8973306a4c3c6c857dfaf3e114474e88892b86608c5f94d77820635dcac8859f19d635a46328d8b08a220f488b97df279135de08192e11aed3ea61448fa8b10b18fc2e55883820633acc40c76330ff114cb29587d895a141ac3dc2cf01a254bac3cc44708c561d605e9874adf710d4b7d5877afce33aac3ac121041d61ce310856b2d53123c9c04195832a5aa2c38c6f90ef961be0339410967f2cfc618976319bd61b637e877ca9532034a5458698ad61884341848f0b594ca6076932930d161ae0ca818f004d61a62289666b02b105416780dd008e6052be3d7c71c114eb634193acb0cf00340504f779f063ddc1428f74b0cb002c07e430386063cc23a7c0b50e9d618e0818324aad755ac01f801501b90b96345843b05c961862b98662af3f5e7c675585f884e11a2c2ec8dd1d2150a63df942891332264bc9c4bb038524be982843b03e21a2cac8892f0f065e4a3ffc7cd0ffd5e4ebc9956ea58310d43b1867125812b5e3d481212dcd2b4e5698ad7004d616e3ec943d0bfe159c0b78922abfb615cafe8370b0b3348cb938ceaac2f116495b92b12c2d615e1b8870106e921be437810cb0ab1134c29d33d1d21154e22b80ef0a1a154ab44c45d2d1158ce19996329b3f367cc1a42df86e6108411b82c105bd5b5622b82c32da9292e1b986fd14955936075964cb0a31164b334f9d9f3a041ac27c04102b938fe4c5889d1c7d61369588ec8b0970664b6b48bf917e0c12954c429255160d62268468b04f01bc0ce581387b2021c0e357a7a562543abbfc067013d59de3498224ac73002ca1c4cfdab8633f2182c45701de0c12ad5c4570609521e4c4950e9a33346441954158d06150a81dc12b20754d2e1ec81c490274d2c4094fa38d2606641124f9b8e421f827c7d2b1279539566189833198d05c63e985670bfa05c42e5484b9096023a70ed7c72b8535dec018c7c996b1f648064b779a0a031c60549579f363e3c1478fa2904f30c40638b968ac7196c32685ae849b0c1c7bc90f105164432081c103049a2104a5a444f87ae270a181c36b231909362b18755049a5acc5f9424d86060c8412643038206252c4ab81030852113c9998303104e09324abc1030ac61d5422793330606362c33b80c9114a2d8cbd5894b908224ca452d639111d209e5bb888b11be11ac23483b12b565dfa2b1c44f104e040a227c1030872093419085630606093422788a507ba5dfc6bb9825306a2372452c44f0606229458683d73025229608187bf060610a45bb888b11be11ac23484492f4d113e08187bf06062fcc6c897ab1b16348c3398b630192113a181c24d048a040c2cf83e3155e2aac5f983032666522c1bb8d8b066e04840a8867701922d8c6c8888f120e22943aa87750ede148c36d84831b06027439b82bf0e460bdc8068ffb0fe64012452c1030606209e21c882686070c0c08186bb8872158e4208dfe86070934190859f17e6362c06481030f7e36443398d23060604845b1844f911e21ac07781088607167c12683e31a462fcc6c580c9048a10e41b883331ad2609c6fd83f5089e4b744c4886b259a255408683030f2601f412c8729057d09360818809049a1dac35d87550ef20bc417b8327196a4c341f6859f19562fcc6c5873101923fdc80090050ac613ec4ab8f4b05063fe23b5c439231a) (q (ReplayFast.packedGroup 6 0x594c3c883fb07f225444ae88c505c661d41a9481390260b72930d2bd2ba5362e22d826708b23ac4bc083a69027204c6cc885b1b16157c3b0926524c24d64a9248139b32040c6a5843119d61d8c3d788129bff11046ff541188962c825accd2307ae2d629e8c42508522f629b2d4ab2ccd4d063179294a64f1104210531384ce0f847084c958d06152c64a8548a60f1bfc3e3444f885e113c7464fa3803e006407c4efb8e561e4a655c01d002e03f264ac48f0ac12abe21b8aae9747011c0ad47a58f4a15cc19e42dd85ba040c64a8ba3085e4aac6554d69a64e2cca5bbcd6916ee352a6b4c3cb077235a272ac33b074d35ee22693409aef138c0504d41ae321f8a69cc6cf0daa1e1269ac01d001e037a66fc01d01bd0b76bd4832105b9331e2128b3282f710a42344177a6ce2372002c17b000a05da65dc4292f6532de214967e993f3a349ab9654889f04c42274c8b8b36057a60ec7612ad9292e0b795d6860719e418142dd85ba292c60e4c65a952237260ecceb020633545db842f2f62302e95b88dd16671134b2e4a4b99d6040c66a8a4b19be584469e4a4b99d611340818cd5176e10bc1e5972508ce5abc680486d82064c2c62846b990da11aa16ec84105ba32ac35c8c1d0896040c6058c948d730b746558103192a1ae46018c9e8d730b745d18cab089a031c2198103192a11a446e88df2562222cb5296731d3e07ec3e68cbb196e04a4349819929062cca16ec2dd02062f6421692ab17e50b7616e86b9018e57f21a8c3e9302d0b76525868905ba0d445254825897a15821a8c0c7086607ac0818c7d0d7235a458683b908a62a443aa8985284220944ae88c505b21ea41a846b988664aaa16ec0c70d72031c0818c8b05ba352c5f38c5085bb322c16e8267018e0bf4081900f2206331c88b9411206e0f2c6324d2387960f445b64c6581da319268cd69b11b934161e58c64998f0adc15582b907c23e34877915b2a5600bc02c8de520c622cc0948861305d322e16e8267018e10cc525810319160ec466381851c225be420287cd10561d549b2882e998f31f4807952b20c604a49558b6c991710cc63e86890a32099c17e9817056e0aac15c83e1201e440c7c690ef22b600bc02c8de5115e22cc95188610e5e023ca198129224e418c2a0815f0b56209263ed2ab1a9531063aa87a9105930c6063981a88c719dcb1b42dd88c60b7472a4c0bacce4adc46e83cb1d510b762318c0b08c6040c16e8c512db2343a16ec2dd08c631040638b4c97931ec41a94b4d88b2606a45fc7170db50b76161845705b9118e08188bf176e33546638ceb085e11245a6978f08c52d3646e92b1089220d245fcb4d17922fcc0818bd9079611241618ea9117e23725a6d7271916348c0818d0f07962d325cbc5670b112d3622681031a1e031c2198ea911ba237c47192b1111621ac74f81fb1a6a04840948b4d172e34641f0818503c601f40864b97889a188cb398d3896ef0efc6a0440188ba3e8a1a1c79b2e461f8216ec0c705ba2614a8742dd886607ac445895d080207ec1a182dc94972e5c5258c7d16ee36645f3c44b30352e5e5258be7172e60045f94c0b972e2f24bee96d497cf292c5f38c310206335421b8c0b08964c4a605cceb17cf292cae1930727a1292e5258b7718162f9c6824cfdaf2622325f3cd990206357c5f38d7b18070ecc69e4be79b32113421981031abe617c46e88df2562222cb398cfd03f636ac094869303325a9477d8b809497040c5258bd917e60f2c23588dd25622fcc2268a912ce6300c5f34a4b820610dc5258d4b1aee3352bc7c3cb19d5292e21b8a4b2cff1134989d31311be59761e58466ac23337c1d98ceaaa57011ca955039886e40e23a7c3391d610c7618e874eabaf114cb3f53838df24e0aad3c6f704a952a695b92e8a7a3040c66a8c512b861164bfa53298eaa151a983c89312fe4b2a181c303259540e644592bd260e0d2c97a4efb8f9a520a746c42f0ce604c40ff4a4b949633aa62cc32d130a261c46288cf10a60d4c1c581af10052abebf193572ba51146228961094971ebc70e4a2f911607fa44cc0512b4d211e03380fc889f211c1a9430392fa2244a534273801e005c04f419589c617ba0b4c01f0022037a081c19518b2040c1d883028207040c0ca843d18b2618c0b4845b066620240f88421059e52a498e82731d62099c1d38841231a0504b9a96ed0d1a10f4798970111322abc227911691330594013871500d20afa139c103032a3164c31827302d10c1ec20910c84e74634199868d149610f422d880903e21084167814129524c74b9a96ed27322264b6b8333074e28bcb95802704e61c5403483072f7e307262cc169020631641ee832898b321040ca843d30c605a419981031012116c62c900f02063a34b2e4e9d88fe11e42d64c59904e0374bdb81f72071209e024804706e11ae6071900e82d306540b496ed27a105a635c986305fa040c19f816918b2209cb2e8cb588d6167e952982282d31ae4c31816908be040cb8c859f1b2a1f8c6b4965d19691ae674e8c59032a040c071868930c605a422f81f3087a20244208829302e0d6c21082cf06160374963821d001e002c35c4e9db0c605a422f97190b3e36546b487d30fc621048b74d798fa235e259fd2b1105d2c36c3f8d68904f3fec1f682ab053e0ae415b827f1fee) (ReplayFast.packedGroup 6 0x407476459018cb2192c2d658ff8d1e59a2bb8d8bd2ee163f634185aca7e74fcc246555180825542c01c017300563ee9708b10b1f3186434f52c58cf6187c96255a988720914ad456f788721054b7b49498cf21a5c4a492f4a65324e444592bd1c125d9c05e932894970cb45254c6598ca11aac7bc7310786201ac07c42b0d36389c49c8943257a239cc0787ef08cd597e19983df2cbd63d630687ad0cea159cb6389371272245c95e8587102a20441fb851b11a963ce34e98f18f2263be4aa893cb1db149c34f58eb894e1542c74c6951081639e38b84b2b1cb1a7c2938b32b1c7407434f58e1884a0f2cb5858df8d2a63764208dfeb1b71cc488658d98c061a6ab55d6550f665aaac6bc42f03fd6356038973eb1a7239c23557f788825fda5b1c67716c560460a89810acd71a1cb354df380b637ca3c1c1f10f0562ae21498aa8e9f0f843a757d9827e5f62775c67b1dd536ce01c8db2854f1bcc1535737885e5cda2f3c0770bcd634601790e0919b00e446656b5885a5ad22e2c4590b890ffe21683feaa33018ca8c487988e221e20f4c66b03d1409e813869ab19f0dcca9e8370b19b10d440a58cb803a0572c55c43331556326a1e8c54b18f18345c958c5ae523362ad9c13d2b65630e4f587ad13f1630637f84a4b17f16841ba58bd802a002c06e574b8a825d2a8d5c291050646aa7e5d2131f9562ee21493c69f973efc7e58fdeb17310f4416582fb05e262a70dce1b0d391036206840306e562de22693c6b16b1a7c293846ab167007400780e0b16304640ae58af8d1a20b2c56c44d205962ae21b8cecae0710ecb8158a98a3a2adaab2c56f2ac9629e04481c48b3b0cdc2ce58a5899e4812b19c1f32c655ee6bdc846cb14711fc36b86cd0fc217dac4fc4290401484ec4f9213098648c2c50d89f1f7e3f2e2608fcab13f132426791fcb13b19a43338d86b13719a43338d2cb13310acc1a55b38ae656cac4bc61513c562560c696d69dbf1a3432180af1dbd624e37a84a2b12319ac3338d92a5734ae4c2f588fb11e2da43028d8eb11f183c2fd8b6a92132424472588d8cda19a43338bfab1171f445f258898c0618346395887887a5cac41658858d12150a7a8c33508320cdc7a857ef88765fbc1ba8373045e5ee2c41c22f04620afa9a0c3e302a24d02c40c0c91709559619a9564ab670cd4ad954138cd619b43348bfe8f7334746fd8bbe8b3b1ee4a094307860e436a2c9c59d0b2561fe1bb83750872094aa00d4012ab95df621c977cb0ef19ac3368667180961d6912924909923f42c38c6fb09395d2e37d974ab0cb10342018378b0c701041bc57f5afea0f541df8c12ae0f10a4213842b177145de30c9176a33301b402180a2a2ff032c0638b90a2ef180c3068b7a86c70d8cb83517199b25c545ee4f9596520efc59549579f2a45dc8b882850522255a8bbcf9505260a244ab51719f220a2c8b84f959f2a45dc140828d12ad45de8cc82831f5d3e568bf9177050e3e527d0d86330ca0a141488fa0b0cb3e4c1459174b0c7461c7ef8283236d6166301860d1b1d615e3658574b09b061c31485eeb09303245d6584181d62942638c66b0cd231c2c1dc66b0cd23632b1dc43b03e24c74b1d8420b0631cd4269582f92361a72981d30308d560a636586bf0f81609e3068c76b04b10acc14980eb017382c2159324912b112c10bc69d112a085abdbc6192f6d5fd660a83c318a95f761df8c24af7f19ac33486671b415eee3068c6caf6f18345b457b386ea1e6cc2b97baaf63246c34f5533aa6611aabd5ccc3086a3492ba4c0152e915ea60d28f78af4b005c0058162ad631134b5856c38dae1b143e348bbad8622eca87579bb10a4da2227c7b1089d5e4e0c4826f07555e3e0f8978eaf23082c3e3578f8d1a6062bc0c7010f8553be34394ee874700c41d156e78d0e083207cc0f9304d5b6634385ae840f03540a38206ad9b0e741f45417807e505ab3fc00d30c95976006800b01f558be021809eac231fac3c953d1834e36ea07cc01d002e03e23d0d3210f42198a989c7a306794b7e0779662a57f463409d965d2e390c6e18d83ae9d9f1a142d64d998d16051cb3f474f82fe1d3a6afd2df2879355642989529a9758bc4024bf3ad9a25425ecc43f2f35204e045829685bb0b744098bf32c22040c6ff8d5517b2352c22693d12f652fce08182dd1026357c5f98d4b089a10ac23488df257a574c63ec85b1aa92fce08182dd1abe2f6421b8c7c85bb204cb08881305ba37fcba042dd85ba2fcc682c42525552fce5f98d9925964afc9984b778d0e10fc06a8ece96b30a147e94b0d8d265202409c813065121b605e8642902709fc40982dd2db22c340818b5916ee0ec4192826710da4c4c0c292f12e4a101419d83ab0c8e5b9c10587df2e4620a2436c1031a0a3354213886c9a0b10949858d04adcf040ca2a92aa858b10941a940c1858a030417156d9996a204ab6ad2b1304559fe06b8208acbb5cd4bd0561190b65d02afec42508d14fee39093faaa571f3c93e55258f8a45b2a55c5670906161aa54c6532f49508609796e6a6a713e4a73481390264d4a71fc4591c7e59ca691c00d003a0582675d18d2e6a0582409c813161b0c84b4a481385ba204cb608755161a33acb6087551e621be43d484430d1a040cc2c8d232626082c19d87c69a47040c6a58d23085a))))) (q (q (q (ReplayFast.packedGroup 6 0x47dc6e69469327547de78084cf045e47dc25e93f51016203423d86db28d31c746ef53f5800246628fbcf01099e12f4adb806d1156377a7cdc8b504c93c067808f69845e1bdc2454f0191563cb2779d4df2e7a3caa726ce4d05333b4c3fb8ec680030a640004ecd901653fa000c2ab00013aee4058e338e4217643ef4e319dda1fdc7704e238dc6133ca594df59e021fdc77c4db98fd64582476c80b101223b25afc85d27d65254a0548ed86d25e0236fc80b0fbe1f842dc837d0dbd000600082af1ce522fe9fa8b5f077e2d9236fd52d2815122e406880b08f622fa000ce590002122c15687f31bce1ff43fc8dd51bc61774ab18dde891723b472c800104fe202c404822f0ffa1fcc3fc8db90e021f04bc0857706de158c36f848b1bea133ca5988eb11e64b9c4318e230bba1f8c3ef837d0e0e1c84c238eaa9c473aec7188059036e36d26fac80d0cbe107c32a864d1de23b6c23d93fa8dbf1b8c36f87e91dcd122e264805b04fe00044768e590ffa1fcc3fc8db910162024bc0836f0e021f042bb848b1c3e3a9c01681b71b5b53f4a59448b8992016c2b187f30ffa09fc6fa870902ce65247798e331b5a177424587e29beb158c2bb827f101220e430f8df506fa1f8c7424df5a93a22bc95194b31cbd36e64058f211e8a17744908f3c91db39646fa8e231b7223b4726c7fd1c731fe479048ed91da16ac72648ed91da1ff475748ed9c72132402d993b0e0e09fc3fe87f31c4a3c8c016808f11da2172726c703101620243e04e39837a06dc7124db9b2761c0c72c880b101238e438d8db90ff23cf271cce590fe6653c381880b101236e2711c7031cb2202c4048e231b720ab43fc8de29c470ab43fe8dd49c030144ba64df59cb264ec6fa8eff0e3665026fad93b0e0611e4406865f083e1954326822f27f61c74c9c4df190121facc9f8ed30b4260a24a0c8091b7e64fa000c41308320e9400089411daa202c9aa8ed092830ab40008dc91d46016471c82af1d9609fc205841928f222cc43089411be212f426884cf09923b1c7608ec323ee3c74c5f95e69be31fac76997011c4200b4af14941855e00047658ea304fe38e4a3c88af25460ab46e482f105de3b346fa8df11d82250425e84d12bce3b1c2d0993092831f344a088ab1da137c601586df2e85373e28e93ec80030abc000880910763cda6dcc5a10f8100063f980008fd3203440487e891572034a0647e985e261b2000c2af0832104c1d282ad04fe202c00087e91f36379a3f4c47b101a197c405841f0caa19341178db91d6638dc75d805703621c849fd993b0fd21c0475385d91d7236d475788ab10bd36e602c84ab0e423ccc72694d5036222cc4308db51de236e425e84d12bce3c8c2d0994e9b6b133caf844ab80b211ec406880b045e64ec36d87010956653c3f485d91016195432d87e10be112ae255880b1c8a3ccc7728f2f03621fa4018808f0bb2217c78c88aba5464fe2255c80b09563ccc77287e9099a176478c44ab901613442678ef111563b82000c2af0832104c1d282ad04fe202c255993b0002655ccaa992d32a61fa4c9a85b91b6a13242678eda9b6b0ab46da8dce80033da440580010fc2379a000ce01000237c2700c80b0fc23932000c3830362000449f94d51df9000640588b1116621f44308001011e16e401887e91de137c6405994289570ab47b482af0832104c1d2827f0e0e12ac7598dc51c6e3aac75d84c91be221749f5949a9be306c42649491011e37c401682ef1c3e5c04c9b44ab855a3da4157827f09561c6c7998de71c9a3c0c26494d5036222cc4308db9a922023c3fc8e01005a3d1417797011c6112ae1568f69055e106420983a50e4e388c1c18db91c8a1f8c71e84c90d7e1c1c40586551012196c2dc85ef095623dc95187f91c921f042d085771c761b8ca594e238e0e0abc156827f0caa196c13188b1116621f443088fb0fc616e42f7995d1dfa38f46e794690362388c00084bd099e656c76d595d855a09fc25584bd1b6a1324722992d28d2579c2d18e289b6b12f4156827f1bb236e426094691b9a36d4cadc5a32bcd65663e78d16b2af379c78184c31de165566e28eab09863a9a544c7cf151125067518e391d86250476a5953b2a6375477c84c31dc1654eca98dcd098e3b6aca9c4bf099a373aca8cec7098a3b0aca7c7f91e89653678887f31d8947de38191f6b297189ca9b59499dae1fcc7a459478bb6429ac97d933325e3b1aca2d9450982131477059459df2132c76d59438fc23aeaca0c7f31e0564fe3f987f11d8d64f635f87deb2772034405822f08f21c0c36d59398fe63d02c9bc7f91d7164d6384870b1d5564ce3fe87f11da964c63f58ed2b25f1fcc791592d9dfa3b942618dd8b2571b8c3708eecb253579c2ac95f4b24f1bfc96259258ec207a2c91cf7705220a2c86c580f889a19acc0759218cce1a6ac8fc44b278d647621a876303d1085e3358216912b03b444a591b877e61e2c8cc0310dce54329f9c6ef27e55376034804129b9104620b8411074941fe2f2889e9ebb41fc7f181bb1eb941fe0de81b720fd645e2888548b22b0df4973949cb227019c0505911855e5e32c87c2ef1e755e36177978cb21b13eca7b540b8e22502ac85d0db21e20a0c7bc5909807a090ab71c44d2dc66262c17d82f2d49641e33d85acb20b0a047cf59038d3a) (ReplayFast.packedGroup 6 0x304e32a864d16bf0b1c35948ed9dae1bf63fe8f36873717d41ed839b0dfa0b1c79346fd80020a642fa838711320da4c9d93a709da3c64c97871b1e3d0e6e2fa87e71e4d0a662fa8001070e1c0c32688090cb60a646ea85b132520e6c41c8f26873700041c385f505321c0c6ea864d0cb616c4c9495e709da39cc40487f710723d1a14cc5f5070e0a64af384ed16be17d472642998bea0e1c1cd84ed0dfa0a6476546fd870e0e6c27685f50dfa17d447646fd8ff21bf479048ed91da3cba1cdc001070e2264205841906ea05442fa83db274e0e6c5af8c13325e000405385f507b6326c1498b2d037a38e264dc38732761c6c6ef4c13901236fc76b439b870e17d41cd993a96bf3cbc76588ed8ff63c622fac3eb070e20246098e330bea57d2468c4dd2a6d12ae42e991516bd0e6e38987151e823c7c3fa8ed0870f0e1c1cd800109563bf437b873d0e263bfa255c3871e01107e404883a870f0e6c1c38edb11563ba21c3c41f070e12aa380c0691c6912ae40688d10e0250346ef4387883e0e6c1c38eff00620e6c1ed880d1e0a379c755993509563b0c3f98f030e361e1c17e9323037a328477c44ab873623b46508df4870f107c1c388ed11563cf47a18ca10fee3c7a1c3c41f1b4e22ac26f872907b6000420984191da20a4c6cd939f1de60e947238eb719360e1c2554da791563c7c3fe8ed09b371c84c9c4d4f85fa3792468c39b1cc91c0600086df89c6466220fc39b1dea3da478686df07363bd47b48f0d08f6203432f841f0caa1934117870127f623b4ca646df9e1e1fac3fb8f111d763c221cdc39b1cd517d631588391e29158e01b8dce87370e6c2fc856311a20e6c2fc8e31073617e432d864d0b5a234436f85f5094e0f6c0008df31a9e366c6588505008637343fb87091c5a23a447593eb2a0a567c7244d9b8afa15fc6f18dcd1c59353e6fe88d08dfb1fdc6f546df8bea369c772839b0bf2129c37e850507b61934404865b0ac616b47978d9b0ff615f43f68d4f1d963ccc1b386de9b4f1bf41cd85f9094e202c32a865b0fee1fc42b18de31e8a0a2c9a38eb88dfb0e6c2fc8563073617e42fa864d0cb616b437e8ee51e5e369c3fd8eca9b4f15f437585f9094e0f6c32a88090cb63734714945d11de21dc6f885ef1c8a16fca7887af1b4d37c602180012b3d1bf61cd85f90cb619342d6804307b60004384992b0dfa3bb46f895051c92567c6fec6fd1bd60e6a6f8c3db11ee4a8ca2e8e2d1b9a37ae3fe8ed29b9b00046e646fd8fee0e6e1cd86fd11a237ac3fc8ec69bd7234437e839b19421fe476b48d18bea39ca3f4c05b005a06dc04746fd91a20fae6508e8a873737c4476839b19423d1a1cdcdf10fd20e6c6508f48873737c42fa83db101a202c65083eb0dbe1c246f587df0fc216e42ee837d073637f403286fd28161e1c47e82fd1f3537f67538e1f1c6e4fc4031954a9bd71c6c37ecdf119423d0a36fcee51c524fc447593eb0dbe1c6c79646df90161f7c3f085b90736502c75943eb8bea0f6c000880b1baa0d9c0ec96190dba1afc37e83eb0fbe0e6c2dc8deb0dbe3b946ec8f291d6600c4a0588f725460bbc9f6851d1bf937ae27c80a68dbf37ac75f828b0dbd37c63f484a707b6000440586550cb63b8479188ed1e4237c47128dd50d7e1f7ca0d87e09be3129c405865b0caa4d1c75793f111d64faca0585b926b63c7a6e6c04306ce07544a0c27302c1234679085638e02158a3f4c9410fd223443f58ca11b99234646889409bcf203493c47e98bea3cdc3e687e911da65226eac04d2bb137364768f209b7f0b1c41c49418bea36fc78c48d18f9a2504ca447e99e6e1fac7a345f591a213dc6e686f700021fa49fb873d0e2a17d2386c2872975158e000880b101257e42b145f587b600047748f1f1e723d0401886e70e1a23dc95185f528ba3cf4afc8e2a91a323442ae4dcd9b9a13ec7784dcd8dee00046e68de30e861cf427b87151baa1fb46f34dcd8dee000440588092bf257242b1c5630f810f6e8fb83da99431ab43f3473f8e261cfa468c0010cbe19343f4978d0a950f6e7398dcd07b639942648dbc87b7373425e8001008637c41ed95a71132328477e9945014e01ac0348e3d1d56019c7078655082610640ed88d11d8532866e6800107b6226402195a71be2019c034806b194213047394ca1897a195420984191dca3a9c7068e3b328a525c4688ec0982738cc9d343db897a00040538dcd07b6304c8fb8efc982737c40348dcd1c7a01ac75580671c1e000432a84130832234476181db28d1234611283b105120e0c1d280ed18250f6e6f881a9067e104c033865500d208940358001101210649fa84c5098252541d883a519420f6c20584191c82234471d4ca1881610647578ea711a3075ca3c43db87060a24a6a8ca1182622c43f9845911a23b241ed898d0856591aa4ac40b083251a40ed81d71d8251e6a3d8374a8d3373425e864d0cb66514ca895e701525daa9face7323ef12f4778c0010e8537c602184bd0002028a6e6c4bd000237c48cc8dcc9c67000432f864d00ba643c2a44df19be23c026dfc8091b7e3cda6f8d1f709a22024719993b1de21fcc3f58df111da3c3c7908dbf1e8d3bc632a847b045e1934406865f083e1c0c9fd88091e463c446df8f489c67202c77093f51c663bc29fac7f30fd63b044768eec9b9b)) (q (ReplayFast.packedGroup 6 0x11ec25e86cd0d8a2584c50873b1fbd258636286cd097a11ec4f384bf12c1279e36286cd097a11e47df847b1f76131439d8fc09387132c7e6496189961cec7e647aba23a44ac2618f808caf20e48a241d783ae175636986cd0f0a44fa2c9d03701da283a28ec6d30d9a164a0ebc80f006e048c0eb86d30d9a14742c9c7851cf5147636986cd0f0a0d2c8b4448da2c639dc1a541d78da61b140098479004207c472e89e303ae156406f89e70ef637b428e8e7483af07c432b86c50dae1f2cc6187c11cf9048e23d847903ad00de23d8479024600dc0ebcdfd091a075c1cd8960891b11ec73284c1132239ca0ebc1d708fa11fc1a583870d461aa4331438788f626441c3434b88fa11fc35286ab0cc5075e6fe847b226e12fc1cd9150806f048c25e847b08f2264401b9119223e13242628f7b223a075c34f8939257a4bd41a581db0ff244121a5c01b002602820ebcac3006e11e423d91190246264488f84c5223a13247bd81f9101e0cfc0eb905302520d2c4e181db2209075e012801303ae056a1a5c33f0d8a1b5c23c834b0f86448a01bc123132212f400d8593098612fc26091471f0617548868037017a3824a73888b1126416449c897f0d3e4bd41a58ac2806f048c2c984c1132212f425f914709863e0c2ea910d101e009400d80130042401401b8a3f29ce57140509059212206a4088848d12721a7c5618ad3067e327c3d58ae4891b37c481c9371257a37c497a86eb091928fe36986c50a3214743bd91528bab006c00985d48b27048c4c884bd08f6006c009912d099e132c7be912b0b26441c2eac1db0141164e091847b132244b4265912b1cca11e4ba2880f0d8a11f436b8a3f0f82164c3f991350baa37da51fc12308f6264489687f9226528b636286cd321926d60959056932312f44c7c6cd0d8a1cea4a4c4cf2db91eae40786c50dae1f0c23e847908fe1a0c2da854b02421d546f597ca8eaf0ccc21c969282db0f7cc4a4123807605b40918d9b15c9193e2bd88d482db05b41cdcdcf1cd239ac6fa914482db05b41cd8ae102462abc567416d8dae203c09186c50f82369c6df87ad2299048e1cd81230c562ada091c03b07362b0c0b681230c5e0c0c4e1416d807605b4701446f88be08820b6cda700260094010801b00761a0c569816d130a193c326839b0c5e188454889c315da2a3412d8a570cf21b4c36686c50dae1d5c4be8891019a529c23747578da61b3436286d727924da4237ca47261a29e2091c47908fe379a01dc6790d3a048c01d8da708f224e449e888b257a37c44aa97cb1c124bd4bb38121017a158c3d486eb0eaa23ac16f8757132211bc3d58efb25b5048e6d38123127205b644592bd1c121474bb341238cf21a7201dc6790d3a369c1cd867908f224e449d888b257a37c425d97cb1c124bd4bb38acf0076158c3d48755129223ac2fc862f0c424da44da8ad114d25f2c0918e09017a04844c7846f2b8602fc51f88452b5202040b6934b1459369e6fe8da71c1b203c41c4dfd9bfa369c23c86a50d56397c72e93209c0719e440786c50dae11e45618103193e4da43e18ae512fa16cc44881212f9537f623c911a9bef1b3436b87de95c315645704df58d521a8c9904ddf911a24642c44dcd889a119a6cdcc9f15852b8633e8dcc9587040c53c49678c062b824a4c88b257a59bcbe5439b87362b0c4a4867912ce2aec6ef8d9b1935379e6f385ac9bd74d5cbb34ddf929211e488e8deb1272222c95e8ddf1c125d9c34198a89bd70e6c56186790d35259e1cd8ac3129219e423c8deb223a259c6f8c88b257a5f2c2c292f49bd70e6c3068ac28737252455b8abb0f5a252455b8abb101e1b1436b847925ea25f444897cb0f820e6c8a64ab788f211fc33d8ab71bcf16bc6f1c7a902425f4255bc47908fe641a4a4c43703f2004c23c80210bf2252455b80df019237ec4458893127225fc74997671586378c35686a90d4637dc6f793209bc7380c6f590129bbf11e423f888b257a5f2c97a81210f5216d26e7c6ad1d1237aa4a4c6791bbe373c6f38deb15861a6c4a48de312721a0c4458abb0b0a5f2a6f5c6ad0d421a9c74593209bcf193c6f18ac30d5a3a226f1c67908f211fc34d894912721ea444597cb024216142da8aba9b9f373c6efc67908f2373433e8ac326521a6a6e7cdcf15861ab46d34dcf88f21a7c4a489390f52222c95e97cb1c125d9c09080bd0eaa0b7c3d68aba9b9b11f423c972f0a8a1d546e4c0bd2d4536fe2be857f2fa1369e23c91269b374af4445847925ea5f2c3d481210b0216cc55d439389f61d0a1c6c3930719350635f86c90efd328603594f298274b9c9f5955f04c523b63df965e8fcf10d43b1866b102d1bf6b288d408beb011497545638dce158a1c3c387227112ae255908b0b8244d2255c5bf0b7a42621edc39b20a615f482f439b8b0215fc8914387a27613148944299807a5432000c5f505323c241c3993b000222641ed8ec506d23c3c3fb87ed07350f6e3fa87fd07373c4438a8f0c853300041c3889905320da41cd8c1307b61f9c3a188ec87b70e1c14c839b000222641b495f932760f6c27784ed09ae12ac1c384ed18260e6c3f386fc993724e434e4c1380020f6c1c388990bea0a64afc83690736304c9d384d709da13bcc9d84ab0ffa39ca255ce211d96372476199330e463a8c2a6828b0955) (q (ReplayFast.packedGroup 6 0x48cb6188411e61075e00981231b36004c36686c50dae1f7c41e87c122de45b4544877b06660f7ca60412385c2075c23e812315910b8600986310041086610c899d15462694506845905c22a3c306970e933b4c144ce49a58026366c55482e1151e266e2fd87cf1335267600986c50dae082c5728ab69337199c4cacebf0d2d08661708219151d0b8600980210c62048c54b421993c2004c336869d126e4ac410c8a0d1b364f2c554421993c20096336975480371eb433896a08027004c1cd8a8e80270094009801b0c32265200dc0130bf2006c71289ba8037004c2fc801b1376055c56d401b80261b1436b8dbf0f863b1451686930c32006c00985f908f626944cd84251dba171446e401b9db2004e4d5802513c2004c762821900362a8c333843b076226bc1e28a8506660dcc11b83d9133a522c34d893912ba4af41708ab51c6658f2170ca3b0d1a20b43218755017a0b8210cc0131d8a26ac4d783c5150a0ccc1d8802513c21ea410c8ab5145a50a455186670d3624dc49c92b7122e4634090931f1c2a2aa210cc9ab004a27844078db6803711e423f86871bed004e4d5869f12724af449b92b1004a27840f889af0d2a006c00988412a1e2a445298a851db62ad433587e726d228ec5318321261a027c10c8a289db724ec4298937256e28b47988e150f525a3c5544ed388965c3a4d5c69f126e4adc95896a515223b4c4d5985113353b4eb0689429c330f5cc5a4e158d26614450649c98f9a3852012c1f91c32009474989391116272476989af0a4e4a64762812115393b4e34a97371da6252c53149c983f23864012803713923b4c55a40258bf2009430c89c8804b00940098a5b13ce1efc0ad4ed98c3226ba769c3d70a4f19b434d85271d95386633689bb1c3210a422693b89c3326ec34a81f9004a004c0ae89af154604ac70c90570c6e00dc55a88090cda5ca434d8ee32e2a2a1449b8a6314765c9498692b7141a4f3c5294ed1884a3b422e2d2b725624a5c2e296a49da30f242334ecf8856513a765c4291b990e6e1cd8020933b28a41eb899c9d8b3b141eb83d114c53b164d783cb13490e8e14683a29d83193432a86b49d7f2cfc49b4ebb8d3e5e9c49b49ab8f9a1f3c4d54eb988ae40b275bc60d2e513abe3aa98f29d571a5c753d01d27953a8e1f888349d3b183cb864e2d8eaa38b2536c6c50dae11e453649678c1a259a73dd00921d20b6c8ae4e799ffe437c16d912e9cd719acbaa4e658fa2640a428d3690c06214272fc1db039e17ca726c97d12365b1a724c66b10a2205a723c97d12363916335869c9c83115c07796409c7b03b4be64e3b8ce2159c09796aa9c731a4471bc45d044126fea81931a935711ec23f89ab137e1a4c0cc85f6956f11e423f814b156d38d6229902c9c6710ac21a8a3a947f112cc2f477b8ef628fa718d16f22b61fac8b649e39e6216948c6403b93c600ec5644e2db1e21a7a544c7d1151138ae22c90269c5304ac5b14e258d0e3a72710c71100ca501a70fc1b72095383e21595d29393272401b89949c0719b4214991e93d719b433389ea9bfb241c49e4df782ae16d26fac52708cd37c6220936a9377186430689ba9bd71a5c6f3d6431271373e14190e09b7f186430189be9b6f1b1436b8da78f864c143e04d9b88f61a4c0c397253145327e3d8931e95db054454e4ae99d1a24742c54ae588861f0a570c96d100d2b6e23c847f2db12b3e221820e956f1a1c2da4a9d88f211fc3df86850b692a3e42082dc84cb1c3c1324a798d266132536c5b30f86296e23c847f0d0a16ba516c80903e21a34990477b8f5a1dea4c7ca91151d1dee3d78a6c8da7113471345d7acc64dcc44445d5a29a442c1a490e28b8b059c3e685f28b27175cc85451d92724af4b2a450f9126384a23ec67f101211f423f8ae0891b14342e2434b8a1e36da010c6d30d9a1e14010851d156d008623d84790696140401086c50d9a0aec39e434b931e00862ea8387091a00840f992e1141d00863bd867f10120e1c246801b00424c841a5869101f6164a3bdca79091b1b4c362847b08f213fc2ac8acf0ef628b454e8ab50ec239d42464a2d8ab211340eb8adb0a1a5accb208a2d01ce03bca3b845f14b52b860f98ae0959f1b4c23c847b09fe1b343c28809156f45a473c834a94f30e1c53c4a8d888a594a516ca2d15b529e60eb8ac8945b1d8451189918a1a1164076964092c312ac84748258d1e17ba1c3c99115ca0e1c55b84bd159e25821c3ca7908f211ec516975d15ca26441c384c51dca0d2c4124387897a29e4572847908f63b6476d8a8d070d28b6516896095cb264426584bf14f2258425e847b08f22b3cbae8efd151a489a567c6cd0d8a53da53cca791322258423c82bb159e12fc262921c959f11ec23c920309964902561c6910d021aca55bc47b08f247ec26292069323258423c8a79156e2b0c15d8990958729e44b082bb158611e423d975d156e12f457284c1159d2b96561847908f65d7425e8a8d24e12b86348866295a7117cb8c4ad18c8e11b2567c4790ac20d2c90c4ac388f611e4ca28f18956f11ec912847b1df23bdc25e9239151b0d2c2b04a798026006c25e80a312c1264690284c12491258623c847b12c22644534d213098e134426691fe94af12fc2628fc0948f00f49f94a3f95d21ec453f49e788f211fc767496188f2) (ReplayFast.packedGroup 6 0x6411a8e5308423bc43b380a129f239e44fb82db1eea28ac04489aa94571d8c4e249f787621b3c118822f21ce43ec7c2949d115e228caea915f25da620c8a984c914551d9e1198e53046a08bc4d98767084126ce72882db1ce91d9e25e80c7019602f41188019045e007c2118ef1136627dc21d8a67091e12d473c8ef905b6436480f90dd299a3bec3b388eb09113bee4e28a7b07922ac277cc231003208bc00f90e7205e43ec89094cd11d650ca4fbc9f70ec644f42ac81e913e5299e00880230d164be24d9c9e5136610ec53383c9153139de99a87c91dea28c406386d50d8e0064729877d1de2607498e4a31818e041477c86d50d8e00441198019046a394c2108ef10efa39dc518809f0ec63e1273bc011003208bc73b82db1eea438405082bb09f2536a778c43d0886275477883c913b939de00880191f0a44f405082bb09f2454c3fe91489ca71b54363822f1012394c3be82db1ced3be60f981f11de703b44e547c9818e0ec411882351c221f244e58ef3286a0eac4e987cd2c993bce0638231046a38444e581671de53bde98e8ef588b60c92779c0c713ba2b2e22592b904291f2605e96d12dfe190c3e48acb14f61ec45734acb817a5bfcb6883b1046208d470880cb003208bc00f8ef315963bd47ba810501f6407a565ca670f662b2a77ac231046a1a2caa6820d0392100c1d24ef386921eb453547c9817a5b4436386d90c865bfc3e486d5045e43ac16d877d22bd373e6e790f4964310945904ef19326031c4cf4eed8f7e56d2774c267276d3b9652b8fba9dc7005400580de9dc30ccc1ef83749db719c44264ed9a22a442c3f8910c9b3f112c6cf4ec588be51da2ebc5d71bf53afe08a846c9d2b216c1924e8f9286239cc2f4b2788be2c9a719ce0b2c1a25fa712c7b12d413856333975482175c2c085448d83da12326fbc60f324136fe22683d72ce64a947654db7b07e003cae24d9b88565a142344d698bf6159c34c95150b15335e0768c6498171094605985096671a44496485790ae0432593c69128ee004c1104af391164af498a97ca95db10f44144ae98ce604c45744ae5805e0a0c02c977904c52b6e38a87a30db52b2604c8093004d2afe057804700252aee963840304192ade33f8691088611b4b0a973528ee08840578012853300e495188a3045a0a6255ac073272d1d1e3a3871d0db5041e08388670401085e10b83f103d12aa634795348e3f1c7c189838d04ed2a8e025974b094a2a7637f882c952f1d2405985168027004c9644a8980265ee2542c0132fdd29fe009977c94e7004cc434a6d802658ea531c01330d5060e009818294b7004c95f4a5380265e82168c01305a128ee00992fe945b004c74a41978026065a0a7c013029d28a6009972a9447004c9c24a198026503a50ac0132799059600981648db7004c36d40278026009a507c70b00b20a340178a0f04c628541e2808e942b1b94ace885e941f0164372828d005e22bc45988a310c209041e8808e941b4e443648516940b20e416e4a03a25a44cc3fc910693ff168c31c46df855a1b7a4fcd5072bfd27c64f88f7d097e3dea4f8c4cd098e44624f5c5a32769279e33896aa93c3011424f49bb9376394a4ebd6250bdd273e19080a2937739641a48e7e935f26bc3b18761199d26be6ab876519ad26ae3b18ac4855301ac15494f4934b14e4a12498f850a00bc6f2972701051b5e000828b05223a3a2e2c41f1d15149e38a87de88ff010403481c9014111ee0ea80a688f315ac30f85ac873704ac0fe4387a1123de40d590508433086459583cb164d08661e883d7191d048eba5930710590086c4780208077003ca3640219b2236542ff8b6c80270e6c54780210432004c23d8479024611fc29385f9070e283c30685c515762224a77803b312e29b40909298807711fc091839b151e004c23c94ef0c4605441c38a5b0075149e2938219089a0e6cb878a8e8a4f11fc0918219089a0e6c54780210026283c1c38623142a199cb638e27126e1f3429392b1031a543c4ff863314061094c72463387be56ea23fc12307362a3c0108219002611fc5078a190c2a6384c0783871406288c576863288ff08641cd8a8f08fe5a944c5891b0dae1a7c1cd8603151d1b5e1cd8a8f04325a944c5891b02462afc366c6150d3d11fe0918219089a0e6c54787cf157e1854b87412384321134c1c812330a20e6c54786670cda0084009847908fe2854b3589ce8a4f00843e88a04824708641cd98ad151d00de2e3912a8043004c0918037151e18b4010403784321b5c01b84290cda1b34009869b126e250c95888e7134a263c29396a5166611740c283b10f9a573c53f49a584321b5c366866d02461a6c49c888b25320484214801314b62a7431189a531ca29ca4d2c2190dae1b344cec66d0d36259e49b877ba5625a9a36bc6cd02461b5c0f982190026603c4fc88090d0a4c8434989f131c22bb44eb46cd8d9a1b5c009847b08fe180cc4b8a7913e11b5e4ce81228d9b17e41c3812303e608640fc8429006e180c36688090d0a279c52d93210f7e04843498a731ad24a62366c01308f611fc5798a7900751b16473847d8852646a0ebc45d030a0f7cae7412383ae048c54789eb0026366c4b3869b126e4ac410c847d2d4e27c223eca8f13d60864226896705c31a6c4a188e702f5075e00981d72dda)))) (q (q (ReplayFast.packedGroup 6 0x4ba211ec22d047601f409c87a9010a0204117845d08b61034500823d149e3e749e7422d847604e43d48085065202040088023045e007c19f82f9013a0d1c06e80e10d160a641a685d5074a100c1168161091e58fa1d2c22f0f5226ec0f88231046a0e9c1d285a7263a178c2f4868b03e21ea420582030a7e5cc41ed87af15cd0d361188011004608d43108161045a100c1d385dd07490a660428023003208ec19482f9013a0a641a6819e8b4f07c4404844326390d3611a82310ecd0a660428139045e08c411a83a5286a117414c43479fee0d247fd42f9810a04e411d801105f257143d4832905761d1217cc085046208d411d8011003202847088139045e50d414ccfa3053203b41178085027208c411a94351f460a6407789fc8533408c1a4901e847702141188235047650d4192423b845e0ca41188085057e04e413f808100320df411d8ff71ff23fec7a586ed069200bc12088a111524b9c430949d0e1a3ffc80685a729f2400c25e955c84770ca404281390f521b5436380110032007c06e8a8505f208ec3be8299068e29ec3d6876314d6443c8b187fb108618ac8a443478022007c06e823b064a1ebc0f886cf0d8e1b6411a822f08b62ac41e58e5921b60b441a6820320a10be61178231057e1b3c363873a82733bd409c422d8022007c06e958f01c104e609c8085065209fc04086c70462004411986d9046a08bc00f837d074e0e9411680dd1bde3fdc7fc8ded1ff6542c2bb83470b4a16847f98ffd1fea1bbc17c88a111524b9c478949d2a1a3ffc25e94f8868f0204008801f027208b406e8ded04661b643638def0652021411a8231074a1084a858ffb1ff208bc7fb900310463fcc1a381bb114e079c3fe82bb2009229e4d18993133e1efc70e89c4904715dc1b685ab28923ff40e4803d0dde3d2c2669401296508b61188085046a0e9c36386d9045a20246d3422d83e21b1c0088233003208d400f8a6d0842110ca1b4139803e004404280190102402c06e8a85222604e4116845b1f4640cc11e83cb3082282211eca0101d6293a116c139003e004400c8a851cfe08bc87591131cfa08c41198235074a10840b3820320be0d1c51a8a611596280209cc01f002200645428e7f045e43ac8898e7d046208cc11a845d1c221084101905f068e29841eb89a2810b0ca413f80810d8e08c400882330db208d400f837d07ba0f8404280dd01c207c409c823d0f8639fc87f822d2e4a1174210820320be0ae415b91571f121c2c02c8263115e22cc95188610a9a453441194770c6e15dc453482390460c648b2422d86521b1c36c83dd047a1f0c09c801f06fa02041f0808500320c9422d80fb045e43ac008801f01ba08cc73f81f1046a1084101905f00720bf411890ff01c209fc36a86c72066017c15c82b704ba455c7c4877d115e1b94385915f2546228c5728a2b045a229e8a082b90a72455c7119122847b004400f837d01020ca41ee83e1010a037411dc1f1047504e6008801f06fa020419483dd07c2021406e81f1027208ee40484431ded04e619483dd07c226ac3d48011003e0df4040808501ba038434581f103f20ec413f8233053208ec5308a7b0f5a11ac53588e111ca12ec48d81390242080cbf28a65091e229c4d9862b0c4229d411e8a6e936739bc15c8391265e453a453c5f90c1216b42b58a6e82731eb453587a90022006411789b314ca022430d98a701423dd47aa80391b6604444538877027126ce24797310b6629bc3158a75047b19acc6c423b87ba0f844d587a903e20ec413f822f06fa10b43d787b115622b9c11e82b9136627dc98e82030476514482690e503561fac842839d21d908ee28c823104760d347aa904f20b20164044870b158a098c24788af1b62414a4fbcdbd1ce602243fb96b1158a39bc3108aee9367117422d8a1f1b3e296211ec3e1003225ba042c23d0c86021214cca350f5e2932042c6c70db21f0c80589ab13660a6404282b71e9526ce1188ff9045e3fdc13f801100460d347f9816105720adc8028f4b0e161fdc02c808904c6400c45785a31bc23ff24d5c9a30f5e271211ec2311ff208bc7fb827f0d8e004401186d902b63fcc01c89ab05320d3411e900b13261f1c09882b9056e40147a5870b00b2098c45788b325462184711854d1ffa1684801429984623fe41178ff704fe0ae415b90051e961b9438580592cd908f61188ff9045e3fdc13f823d069a04a4097900b13d20ae415b90051e961c2c02c81b90112098c80188af0b420a647fe49ab946a267c09489d09047006400f80fc81030c9422d86d50d9e08c41198019003e020407d8785063d020622d808103e6097c05e86d50d8e08bc3be8d391cf5097e06380bd1012190c98e8423018b4aac4ee4081818a4cd4512808107ba28d451c842504be50444fd425fae4a63845214081864a08bc06290db006a08c48788e571cb24cd451286d50d9e1b1c36c823506fa0bf422d8eb105a20e9c04088af114608fc9f3910f0dda444c411877c8103527412f825d220e1c2c04094f9221a13a47bc476788ba25c41d340c5876208c411a80c51dea0e9a062c0c507621d9c36786d90fbe1f3411882351c2227ec0c694352c9a28ca3e4c1b51f011d9e062899f07ae28e2062c3b1266a08c411a837d0f923bd41d383a51cee08bc4d98a31018a031c05e80110466) (q (ReplayFast.packedGroup 6 0x28460059396941302cc29690f294031564a0a49fd888662ba4fdc4a1094627de29a85290b22198a4f9c3692b7927c60188dac8c6b198c2e986a10c6927a62d1974a93cb00c4266960893bb1334b0549d9801e002c0d140a5808602924eac7132ef5205e21a9303102d274683481ab1f59273e747869e9397188c776439b8ce60e6a4e2c4c714ad26b61db8a4a8f5719ec3d54235846a2b6a380c0410e0126ae30f8aa88b4f169c55b44798cf611e2154c4fd055123b621e88ec854b0a94650439385760e4a4d3c6ef321114ce2998a9693471dc4ae849a189c654a24cbc0011b8121960008e9a90b30ee462c478d901260623c3c8092f1d1daeba498148db310ec5444417882e3d4236ac3c52c4d1b3e000975288c3115c968436380020d8a1d3c3cb16410d1e0a5844b0ece02f4c0d423388864ccc3bc80db17b257e4ad141fd88865d1cb6041d3ac9e05a6b4f89368273052c5ec40fb9bea1a6a062c809264d004669c9169002220ea040d32d220100460408443002221040b44081901208cc11a83a701f607cc22f8421084603141198809074e03ec22f823503e61084220808108460d1c33681d30d9e19b409c8447278d03ee0fe846113961b5407d86d91de64aea07dc0bd068e08cc11780fb13ca110477782fb127a1d549a446d983fa109c4e8801131b91b5623081fd17ce272a230c1fd068e19b421484610d9f5c44100446183fa0d1c119822f017a03240638e0308c228420fec347046608bc4ee8a092e2628e422081fd017a03244ea82fa83fb0d1c4ee971314721104336869d1276214c49e886b1272222c49b92b7046a08bc10081fd021a0fc42178121042a29841bc81ab138a1ea43df89ad07be2a7c1f18a810c1a63dc51346c790b24f3a230c9fb088227c21edc66d085262da1d3c0110daa1b3c3c3884122d10d1e0088aab267e27ca17cc66d253d05a632186d50d8e05a4a5a97470efd05a6b60816885330ec4235425f8cd210949e341d393ba5c4c51c413993b2031c51b4019885e37ea008c0190022169c09c81d308b6269c65a41d3803204e400885a703a611744d3844525c9074e00c81390022169c222985313424acc4cb41398022110c2d3813903a6117cbfb832483a70044221813903a6169c23097f70101074e00885a708b6006400896f11356110c10585a7088a097c21281d32d062a1a12fcd3d14b9074e00c80112de21b6422181390cfe20b43aa918d0c8602f410581230b4e11143d884252de226ac36c86cf0fc20484118822f2226448c8b590eb21fe119c0ea81cb0dde1c3c46f8f89212e0e24b5a8ae4803300442d384430d9e1b640e996f1041604e45308a9f0f62097c14c845b00321f848b5429994121b543678a511f461e1c075904484bf1b5436786d92ca2117c54087e10f0e4a320e9c0110b4e1b5436786d9135a074c22e845f15021f843c387d1078a47cc1f4876b0649074e4d6844514125d8c4f4845b150105ee1b583e882731b1c36c96f12f2103ee4d18298804710f4b19401fa536602200cc231046a1f343e887cf15022a940c6845b075d004669c8019003e004407d82310466008c18f8445074e4aa44e58ef32569008e00883a71a72006400f80fb089a4aa43c6401182f619fc4048233046a07cc348825f0d6a0d1c008842110ca20b2008c17b07b61a4433f825f0d6a0d1c35886cf0d8e110421e83290102004431881d303a21cecc41401180220064011815b03460fa409c92c505f2414212fcd3904be1ab48b4425f8d2207cc0bd867f101208cc11a822f0d66097c22082fb084221963aa8a8c84bf07cc0bd8809064a3b1422f80e7263a2084432808110124c7421e8423089a11a4471886b0212097c4d58d3d146d219669c822f1cf628e21a3c1f3101208cc11a822f1036207417d92d7084105ee40486cf0d8e00441198019046a007c05e80dd02d2037c22089f713fa0b1c35685590e764e44534975d084211140bd845f068d1036397930e868f1b3c00c93910022103408680a110ca5b541a3417b8d9e00649c88d390022007c07d83a7081a04344e7886b0f1a238c0bd49fd9a7244fa4a4d11b129244ea4fbcd390022007c06f8539227d27c63bc82fa93d329449598a0893ab1de454c49d383a60fb23c6c9d30f1a272a4e2c235045e10e41b849bb889a602a4d3c3d7077e269a4dbc45d309526ce0cc8b0c8f131ea43c449ab87960efc52e49a3818e032451e499f8ace2ba24c9c3dd1dd125c60908a2e92db1a4411048a78f9e5b8a411c2851b891eae347861f0d5d1e2609092c48efb031c0fd45d5900625b4235448d8cd6609217cc2f90baa26da17cc2f9091a29aa3b3c68d159d04e609c8a5d15020f244d345e9886a64922eac9a30262264a246c12913d110364f887aa87b71a4400c801f2a82088422f80fc874f4b8450443a58cfa59821a6d9231eee43e414190e4868f294436a86cf0032007c33e941901fa1e242ac971b01de2a4c9c8903d15490be6095812f13a90a664e880cb13c908f62ac86ae82d3004400f80dd1bfe05a211dc66f091908b62f685ef0f9a059ca0f413982720edc1d989ac8273268c1de8a60810b156435b40818022006400f80810652021409c87a9047608b454280dd1ff60aec3fc9004845b0214116823d046a08c41d38081047601f414c972512e10a6650080ed1f3a) (ReplayFast.packedGroup 6 0xa920ecc02b224a040484c80f311de249cae482a7229e45ac26681b30afa187434a916f2bc2210c999855e81e700ac89295c9054e453c9fc916a805b1d0c016913509c2450a016c02d1f16445438c84a700de6354b9f97bd04ee40d484c97170362450c27b81e50be62d2c0798b1e81f33a0c742828d21da0134ad895a7061e0d74984406f8626459a016d55109f6450a015c02d22b200ac50f8f8a805b00ac7c5806f09de450a015c02d21da00ac3679158805b00ac8ac802d226a136c9d5910101f2292c9d040f9a06a00ac47a9158805b00ac8ac802d04fe0a0c8808719290a450a016c02b22b200b4880914305461cfa016c02d00564564a4c914f098e076401786f5009e3a0c74296130e2242648a1897709da21cc294900d094645842cc86e9047e0b6ca8f88a115ca06a4973837d020a098481a82fd043603e20ecc02d0056456437a804f094213b48a1402b805a01bc113914300de12f401684eb0a7214dc8a7900d22c200ac87682912a3e06a40d9847b213100ae29a853900de13ac248848f0056440403e802d009e08c4121801700ea079497c815c805701bc1b28491005600b40ec829b21d907660ec885d25ce379417e885f11460a2c01793b301050d96037802d044f37748b587f7044d076602c828b00de12f4016836521da00bc04781a9228613ac8a781b32132076423dc115009e123c29c853525f24f621b2c02b005a1c0c14dc2ab1ba900ae03784bd005a445450790ed053600ac80682ef2e0228e214dc02d10ba4b9ca6a87f9213245ac08a8ddd2e02216c700402b805612f4aae822684870a6c6ea423180de459c12191150ffa089e113914e83b3377452740a584fe5012037c02d2a7a45ac3fc802d2a7a45ac03790ed2bce168c25c406fa22a01bc052829f2201029688a802d2a7a45ac25c806f056e3e2c02c870b04620294016804f1d063a140ec85a326ee5a348b0914306ca14e42948535023204548068635213208fca8f913518262282118c06f005a3a0c74282b71f161344264914f226a450c0ec85a306ca4ddc08c85290a6a18d2037c47b1f1601bc88082310992257a118c06f220208c4052802d2a7a45ac027854d0dc2168c9bb84a32d1a32c435f86c10c7a19f43d687b1196629cc64846e1805a54f425c916a80df00b4a9e916b00de15360ec84b880df00b4a9e916b00de12e63fb914e80df01bc23d8f8b005a013c7418e850b464ddc25186bf0a9a132489a91432bca12e22a6c02d009e168cb46916126ee11ec7c580590e1602947418e85165a450c1b285390a5214d408c900d0c6a08fc89a88a11826045484c406f88f63e2c052802d002e01bc89a8077213215348a783652285153626881b316590d9602785a313d64ddc0ae83650a7214d4106406f802e0164385802f014a00b4a9e916b0dc2132459691430a9a40d403790990366304c8a788a12c0a27aa2a6c105201a14e42ae447b88f600b2052c02d04fe029488a82e721da0a441428f8b054a4402173c7031ba9029613f802d009e0a4c14782891f1643b488080a50e06579c0a88254844f13ac8a14135b28e4262061c2e70e3e459a038d40522cd00b6016914309d6018eadf916e805b01c48ac914f044e445409a807122b2030c89a8227222a23e48a780631f1641840168e810dca0a4451a910100b21534466885f10ba059c45192e703be0904131833f06fa0fa251ac07122b2018c7c58291018644d4113911520c2453c0dc84d12a260a7c0ef8b2d09ae450a47cc70b2202459c03c8243853e5012113c071146a4562061d14f00e24564512807122b241848a780631f16030c09ad0ed00a257a452740c38762016c38484a7037213440168e810dca0a44047885f10ba228c9f582412e9e541419f84ab119a440414f839907cd018e8a7807122b241840228a5121da1b9452c8a57226a1c243fe9115056e298447b88f911fa21d4451887d116a018c84c81cf2a120fb4880837d050a5272031c039044e044403181af0b7e53eca8c837d01560f9c19f8243026a0b5c06181f901ba4032530c07122b21c2402295052b3e426252bca57229d29769c3910094af01c48ac804509ba295a52cc04500e2456425e84c5226a295e0368a27014529460389159229e28940548a4f8fee45aa51ec4d706f5257e9c3913480e31bd4038895f1f15287e37a895f89ea257c8b3473f8dea13b439f916680e301c481a88f5820a40344bb9142862b40d4c888105201901c68308a3d0016019c03980711f1644d4880802d149643b415795b12b4e293c8a78a1f098e0c5447a940a949f0abc526c4f10e8528f651e90ed0d9f450c15784ed0e850c56741955d222a0c543674a3da0c228f4a689100947b28f489a95c7228528f651e8f8b050600e437a8e831d0a450c4bb84ed201a293452784c7229e29448b0823f11424b9c13082fd0ac203f4350800d13f5294627693a8949f0a0c02c808f2a3e21748b094cd001a21ca526c1b703724454b00914e949728f47c58283005e1bd4005806f00e6426489a9613229e13c4a4c9493094641848b585770356290e0889596947b019c15d959494731fe48b54a37a28626848b34a358ffa453a519d14f0ffa1fdc88a916b015243b41428a31a20228beaa29166945751d445c91010bfa22849f5940a944f0adc512c7fd2229287e03780730955))) (q (ReplayFast.packedGroup 6 0x16948b540f9853e57841f780f3aae20c9a078c01322b202a47c5802b224a00c41098519010702a402c802b002600b404185048187004c8ac8059005602a40168505224a3e2c018885f2546084c28c8083abf645ba02cc02d0026456426f914f00b223e45124059805a137c8a7802b224a02a47c5803100e2004c8ac8083115e22cc95188611c461ff4309911500b2023a041c02d09be453c009915900e202a47c587f722d6020c81a8073018603c48069491035206f40d981b9222a4264830805906d6544c08a91011bca098c17e837d01fa03fc9d8800d043617840b09561289103c60548f8b00264564a1d94271a9e4402061c02b224a02a47c580310026456442f92a31c46084c2bb851922de018c8b08563201a56348b34083805a137c8a7801322b201c4015912501523e2c01887f722d60154a3e90610186388c10985770a3203c442f88a30ffa45bc88a806322c2158c3b2900d0106011caf490ec81e302a47c5807100264564015912500aa51f483081051b6a40340d481bd0366011c88a948d2131030e0548f8b00e2004c8ac802b224a0154a3e90610fee45ac4798863109e04146da900d037a06cc0239115213257a4a8990ed131e4402055cad1044102a68a18071005a004c8ac802b224a13e4271914f226a289c3fe87f7222a45ac054832921da0b5c5178a2a80e300b4009915900e244041458f8b146613e48a140718026456403890ed052228bc7c5407184fe01c413f801322b23a0c7428015001601ac7c58293222a0bb406182ed049e094c1ab86bf0d824e6413b82d50719029600991590e162972031c81b1b8d00b603192a3002645640159125005a3e2c01880aa80c700b47c5801322b23a0c74288af00c609fc149828b0522445488090ed22ce02940788015001659ec17695f30719018e457885f005a3e2c0159125002645643718063229e37cc3fb87fd226a45ac88a88f900b236d44fc81a90366418484c836b2a260fa4880837d04c5016602c80572202544c84c40f18026456417e83131bca4402016ca31005a43b4009915901e20a2488a80a922d6525c25c40f1805a43b40788df922c103c601690ed008600ac8929143055a1b7c05397e1226a028c81a80f12546158c80682ef2fbe62f4ac8824e81e322bc0778260805b00b451b913480df1b443bf402d8056449401e801322b20a14371802d056e445403788f711fa228c45a824107725272037d40b0b72004c8ac8285005644940168a27229e0adc88a803d00de22bc95180ab842614642ae914280df004c8ac949d29aa0df484c81d11b6d00b60159125007a004c8ac828500fa3a048a1802d281601bc457826105fa0c8c0798a1680df00f437192a31146084c6eb80830a1a19bc2b3848910de1912016c03d050a23dc47e88a3116a020c13082d72ae9004e0098f8b0726450a009c02b224a004c88a802d099a01ba016c013222a00b4880802b224a02ac8b380f120c203e415990ec81f30164377828313f103c68b380ab0026445401691012bb643b415c80f901e255e48b040f98572581a078c2830056449437785f900b200c47418e8522d615f49fc89e528ea23ac47981a903660b5c16d92e7109e42648068241022a011c19f815b02c20c8c101820505fa0c5c18685ad04ba10842b6837d2c1d01be037914e8157453c009911500df58048a14013805a440402c802b224a00c4740828700de43b40558013115e22cc951886111f65574047914f035206dc0d8906121320454a38939b226a45aca0586eb27da52cc286866f0af226fa055c06f21da00ac89284bd098644d438b977a802700b4880802b224a00c400980ab11e5004e009913501e2426403b93a3228503c603790ed005a44041438059005644941c1825d05fa459ca5891610ac664448064013805a440401591250062004c47e80ab90c655748a7806f21da450c8b384f713a9004e0169101050e52741bf826105fa24fc03790ed2816004c8b094b122cd004e02c802b224a00c41148e810dce64649f685670cde1434009892b10be2494aae85ca8027143484c822f005644942388e810ace1214337892b124a172ca2e90610202013442480ab01e2004c81a406f805a4404143802b224a00c474086ef00de03e442f885d2546228c97393eb2866375c45c82412baa19bc1a083452286044cae3913504c25274a0582c30702159c28688d6822745ac37982d700564494a1985191bae4fac973802d22021bbc11484711d0240d48b394b922c2158c16c875b201a5f7c9d191350e220984a0592db05fe159c46c8798820315a40898e1281f300b488080590056449403783a320c20a1c018955d229e450c01591250dde13dc07982412baa0cfc8b592ed0b4a5c8a079c8a911e25664a19406f8056449425e84cd229e018e0319142805b0a8c0159125005a41845178f8b01f243b4a68903500aa01bc88a95cd074501be8a180f921da01bc5178f8b005a418408080f32c020a9c84c88ef229e45ac0888877026d03e65178f8b29a20c52037ca2f1f1600b483081b7035644540809098805b450c0168719005644940ec8f8b00de13dc270914f226a12ac02d81012f7a445407c89dd277e45aa037c06f2b92453a037c02d0b723cac38c84ab00de5ef20ecc02d0b720aa427d93db229e5374255402d805a450c0ec8f8b09f6) (q (ReplayFast.packedGroup 6 0x70c0b382052c465202102c51f15ea11c42d285a3107a1ebc9104203889a1ecc090851f08e25c941018af50856119c46f8917040a27a457181570296168c1f4910493d311c423b86710b11081628f92ee8407147c3d9972515161a4c10191510a3e2102101c809040608140f8851f13de168c55189e90a7e27f42b886ff02061f1a4f7c47108e644642ec80f893b75d2c4fe47b38a3e276c571918d15ea19c43d9810314ed276e28f8aad0a3e463441e89ef13b627024f7c62322a1276e34381a92d9e5c94ab783e8921310943d8890908cd2736346856b0f7e055c488c6210b61233650a89ef10ee233442a8459131227322abd50f1222155a4e6ca2d139a5c943e889da945b20cc7648453139a5c944ed4a2b879629da514c51f14522b8c3378ad49453199c3348acc944f601410e4a2588be0acc10e4a23811e099c1944a1f8cd621422e4c7cf0b91285e13b94d89417110c3468aa30ece013c6ee84a50df627f24fcc12f13f117261e888028a3f23dc28f847708e6282c3e78a950c0e172250ac7cf08ee11cc2e4c5c9141f24944c3882e9417282c47b8aa6941723dc3f48a0b2e4a283c541494d87122532508c5110485283e2298876921324242c649f98f6216324f9c67d16be1ac23c4d2bd11165f2c3c492f481071a3c04149e5829e009c24d85ae92ef1efc9994897912e25da4eac5c50cc526fe25993970d7e002c250498f894211e24bbd8511331257e2f789478e420dea1aec43f2542033c23680d506b9251624f849d001656da3d9c47108ee59543d993fe92571ebc1e586752d0d235e1be88d692531f8c0094927808a01b4050491d8eaa1ea44fe48fd9422127a47dc62500b20e5c35b48f98d0210fc950801108d9147e28f88f7889a21da47ac4972e6123be15c82b70a1123663d88ae891af1f8c0ec4877906a24444664275891e09d43d495eb32021d546e493d290e71134215847708ea235442688dd12e6261423388150fde5a923d0c84d10ed1e6648e8c068a434dcc466451f90e6147c970847708e62acc505852113be54e42fc86250c562a9c55087cf0f4219c43d685c907ee251440a45218a3e11c423b847503d619e446a89030f32148454d47998cf207ac9708a0b0d2219f435887cb0bf21e6455048cd88e611d42a748b58d221a0435a452181921482439d2e114161a4423b847308ea153c42a8989105e2a4441a87cd150611141fe87cf0b4e24a455389df0ce618940cc88728a3f156445a851e917318ac35948b5a5c211cc23a8a9b1416153c4878855131222d433b89df0b4e111441a48b5920a11c423a86e30a4207ac05e864313bd147e238847308ea2acc54d86750ec2147ca11854e915362f4b90421583da11dc23a821490ef2614b394873a9022a82437c42b1db9218e33a87611b35218695b889d11ba262c76e87f52d4908f633e823c8fd35a643f4898890bf19f49c54215aa86085242ec44b08524d92424c1ed08ee11d449487e990aa11cc23a80ed0aa11f4e3b097668f4319c43ccc47108ee11d43d6962b12551e3634996688b1f021c1e681c68b1b163431f858e8f0f0e24572475b856608923a3c61931691cfeb1c87bf2f2d1cce8f88fe9050e470238fc5290b524ed2388ceb90c823902375ceef18ae0062373c6750d391b8e23a847710991b863e785c884eb1a0cbe892f5024225f413a95488dbf1db412146db8f264d34b4c43b9877e0f141dc8b528db319fc41646cf808e337c0ae46458d2218d617682208b9714dcc384231807a08c22bec44d0856603c33584670fea1fec99596a48af3110c76f45698eca63ca2b1c427316d15362e085bd215512e691985c7219d122e02784a28913009c0ad8161019e5b9a242c43f041911ee164831e87474d3c41a438da15642c42de90ac87031be43a482428023004455f437f80222b221b2c0110e8d0d760088b26868b0044245434180221b62191c01114e50c5600887a085ff00443c342ed8022298a0c1c01103050b660088a5a8567004452942a9802228ea153c0110f190a96008975a832f00440cb414f8022053a14dc011145109de0088a2284c7004451642618022251a127c0111429059600881648487004436d40278022009a118cdd70dde56b2117c0612949089e02889f2807300e4521421b884a62da0ecc7d3002504d630c93b8822745e408991bd05063f92089c291050a3e92080c2c32b55023e95892b7011e085207cc7d1002503c63e78012818712ec470846a81534cacb4e40a58ec219d42268d9a811f5a2c76440838ad6187c2f8408188be0312038c4cd1f05016e344882c80b31894a31402d8f9e59cc3048d4a80571ccc04584d4802700ac892801322b200b425e84c1099e44d48a18f8b00b24e1c36f808080b3004c8ac802b224a00b42678f8b2286130489a80590dbe43b202cc059222a00b425e802b224a004c8ac84c1226a02942678f8b00da132c8a793872202539c83093dd11424b9cae0813480b3004c8ac802b224a00b42678f8b09964e3c8a7402da28600ac89280a91f1600c4038801322b23a0c7428059226a016c061808f035203c447588f325ce213c016911501f244044c78de521da0bf41558326805b02a47c58059226a016c038802b224a00c4061808f0352004c8ac870901e223ac9f5974f0b7200b428280830ab218dc3f487f920c2) (ReplayFast.packedGroup 6 0x20ec35a41538d22117c1108167166607cc6c085c50112068c6a4812902a60f341908ca893df27bc5f84a13811204324f7cd21155e362481d8d8f01de27d46c0855913dd27d6044872f306d27be315827493d302f424249dfb066318a47bc8f713b74b8463149cd89fe1c84a35492fa24e23e6356911c8b0f12042c348f790c223dc762869108be088447c892f19d123de69088f72e4e33a24e3c43b0fd123de42d886f840a3622430ca0511ee21844378b6b1c8a24e44a192bd11ce11ac1e58e0b16ae4c145bd486f90c221bc4bec66b10ed21be43088f710de07cc4be991d19d2391449b893925622314164843f106a2a441f883f91ace07a4c9287551b12036c5ec82fb02420c8411b800119524c346a483cd069d2706159987a92fb1c4469048f790c219ac47b887716d523de43088f710dd068ebe9930d034523de33581f3107e3a2c47b98ad323a19ac5f88ce912fa5cdc71a8d49261a359a47bc66b11ee270475c8d20938319ac21b813492fb19acb8848f78cd62fc443bc42b316d081610292de8e8f1d1cb1a486f90de2df46ca8c790206357422597ff1da121be4308e6b0cd6318c58f842b026b113409a48619b2e1b145bf48498c3219ac6f54819a5ae169a40bc45f1d8a08840be82b28fd31a04b0a846d008e191622e8645015e51da008d18d0022190a3a4c63722a11d1ebd8897c8dc74a9ca8746c587ae1d1a343ce4d2c7914864738cc68a3f0ccc1ee8d8a88ef10acc104233864208ca23ac9371ddd03e63f180f888e75f3cb7b930887031b144a142038dfe1272001c203000619b423b84752e66326a1a1c2cf05d9080e28f8a8e82ab1ea477041478e924daa001c0030a3e27d40f882030bf211cc0a387e914360554404868d08863cc4b6083431266082c3da8a7713820f44304861b15d62b042b586930cc60e04256878d23aa06641f44343828e147c00189f502aa3cc4b6086f90fd2286c10185f915c6184c2fe89c115d65bb4b9287c706861e74a3041558a3e000c3f48a1b04062bd40aa8ae30c261eb42fe867113822bacb8c9725088a2ab454583bf2d0d0556001851f15ea1fa450d89f5040617e40aa8aeb0f9e18244e0820b02961014201843f08765bfc55697d9149229dcb5286e30f5e261456a92bd10310556001851f0fd2286c0a389f5040617e44248aad112e270430d83d71582225c2b58687260a0554b9285210b5e0fa420491f888e32184b3341478006147c0a387e91435051e001851f102e2bd44fa820310de2b8c30985fd13822bac8c681870d26051c09d847090df147c00189f5102e2bd422182030bf2082c4e086090c362bac4398ac09093000c28f82030bf21f343e88b0d03322a2a40bc51f1c1911c6238821e8dc7366406880d70306289a2abc0970e9e024401344718a3e11cc23a80e70566155a11cc5c12401000e00188f713bd001e212991a8007080c4378817040621bc0018006842b617c51188dc8007080c001886f10ee08543338a29047211c4239918d0c8604ec06b84af223214e489442398c2a2ae210ac203000621bc43b82150b1a11c4239918d0c865cd409d82392e3602bc0138073223108e64248238842b080c001886f10ee110c34685f908e211cc32196ed138e085411c8a790ae2048c88c421583da116410a86e302ce2614bb285f2938f463409d97350c8611c4257802701ae02bc505971b047203b4812487790ee113455949bd8e2a26e6488873c936314e450549a9a7be090a2c6c4430b1a3a844ed8766922b062c48a49998126245632180d781a2035c01349118de61bc44fe4909b2021512466cdfd27a9225e10584032e3121be3438003040617e443788970c2a186456389c702965f0c56c866915665f54a77856b08ee11d4982938914fa1024a2a83cb28c228840f696f31db9225eb5e82030c321854001886f0bf226c43f4899910e705548c6486f90de186430196bd137921be3018af0902f186444b457d8ec6205a11cc60d1425001e30180068007080c2be86030005001e3068ade80072a9c226847108e621bc7308e5b119a000c56f860b10e5000e4de84711cb6001c0018577260a4e240a58a71148a3c7470b8e4f091a08e4acb48cd88e2396c2398e610c2e21ce55e84d71ccd21be33588728afb21bc335857d04165f5421187a91c8e20522bec2030c1a19ac407851f08ee11d4550883d0afa3a1cb79486f8406186443741558d2615ac0a18155119a55840cb8027095e1e32466c6930ad61a1c0f8821f258e2aec0cb84132a01225e30689b890df21bcb9289a90cd638d2437c66b08ee11d44cc81ed109a225a290c6870ad62442101c2030d3e148449b47b3884a0f246bd45b58d3e5b5449b458d809e54f4b4689fc8407233450a82028aaf155c52a420590aa521a101c51f15d60814101858d0a3e119c5158aac8b1b147c0818ae308e2463409085b50b1a148448a45b58a3e29dc3d88ae2840b147c50242038a3e080c50d8aad040a2bd468c886e840b081428f8aad08ce29dc2128d7a88cf15ac34389cd0f7e58e40ab9703299616d2102c51f0406286c5568ae3040a2bd422c8103231a29dc0908466840b07b423b847510de3b6c46f42038a3e2ab410186430409119e2388908840b11343d981210d26147c57a842b08ce237446f88e12562245c25d89e915c6055c0a58a771382)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10c42a9933f17f9154e2a998550dfa113465d899117291bf622f844d144232ec37e96511489154e95583f50852154c5e344318efe07340a984311b4a4b846ba8c6f08ba169a218c77f039a054c4ee843110de289cb768991255610946274a2793222c7a218c1cd02a61e2c21885a708ba44fc3f18325064e52d400986ad22961fc43fa9155057244424eed8550efd10c607f843090df117c2d3479f97ca5944585477f9b121dfc4c88c628eff1dfc6c481cd02a6117c2d38bf10f3e33a4066c765019a25643c8479f8f3e1dfa409c5652bb91e7e0e681531b12117c2d38bf103e6202407c930d1a9210bc51885d68eff21bc690457ba2ee1d222b4c60d19f5097e19c82e8839b0734409421d81aa009a0e6c1cd02a6087452998dd144e62b210ec1cd02a62fc4b898ce9043a63746c4421d839a2fc42bd8152839b054c42081fd02a6210479896c10df21d54527825f0ad207c40e6877f089a1b443a5821d0cce19a467a8d9d084e617c49988dd11c6354c958895531ca5a943f88794843b20242b198b732062924212845b19a624cca8541cd82a628bc527825f0ad207346178a4b18dd0736346844303e220248c696ed04160b6422f813b0c865e14bc38a0b0abe087481480b12236072c0e481cd08420ca48848f7f22721e7c13f805513ba45022b4cce90ad229446c4425f82a6293c1198a2f10825b0412f86670cd236740a58a5684bf054c5178a4f0466295442088952d82241c226825f0292295e17b876684bf313c12f8c6e94ab28bc527890713b5293e192885b145915ee336869d126e24e444589050cda07ac064801916c65cb49ea850d1a921d5446a96390af6363a51dc7312ce23104400400990fa0022517ca3b1027365451781031aba204c6804a3b945e28ec5278a5285f3113417c4a53a68a0f6c5da4a51908207f2527ca3b02a62104bda96c094973bbc2138939128625744738a3907f6617a51dc153145e33a4b898bf116d6210430c8e2d2d8115a633485689473032c3b282e2946b112cbff4a2f82a66374515c55f10824512513c66d0cd22ff2511c7750ede090a510cb0b19762dd2162c7b1025e0b124f4c72d0eba1e524efc7d11acd24ae3e88c9c8dcf5f8c62b86e6920f117c164843f040e02ac51282b303065fa496340ab82fa04ec0554813885a4aaa0a9c1531026340c9a28d969027054c6cb8813120e24ac1ae8a2a920f054c6cb8d3b120e24ae99f8c08920f216c1028da2840310bc10048139026054c6d58d9710b60f6c604481382a6368c6d58d970e8f19a4c5646758cfa1a944ea4477808a079a239c7552fe510c651c9030855318c442f423787f6594a0aac72f262d054e0aa815313be10c421586750cf20aa4239844d253e11a446e92b714420b2411b4473855219e421581f30d22117cb2892c704421bf422680f50306004cc12929f1b3611a43d4875511be222cc4f97cb017a048423b8747149211cc41d8e8a88ef18b424d85b2855319e42268a4f1976609494f82a90f5233d40a8843908ee3b846ba46758862054c0aa89df102619d4226890713d22e52483c85b144d19d6215869108be59449638221089a03d40c18d990ce9204e495844d120e5bc4511938914961d1cc124675b03e2f92218c15302aa277c33a843117e2276c348845f2ca24b1c1108d6701ea060c5488985257a4bd496596350f5235246c7862d02b110c633a815302aa277cb78885b1a9233a421888128ceb362433a8aaf17e119d66c481530cea05524f4c0ed2f5e6262483d8011729204e3b192ad255e039c7628c62846f32dc33c842b304a366c23487a90f5a1d5446e88df11c64adc44592bd116e3824be580bd0242599c6278c732f2a10e4ad48c6b14760becbfa8c1b0e5e08dc4094675ade2352421886810cea1d84ae9897b120e1da4b1b89e919d124aeb28892b17fa35d4b78835d088e354c51790fc925759443b4892b088e2f941ae8cdc925710acb28892b17ca574c1df932492575bc41ae892b19a5277e0aa815313be626446e92b7256228d451c92e92a1e30fa51ad6510fc6004ca878a34949f19e465d98250f5a3672525c6710cea36724efcd2102aa054c4ef8a33aca203e607c8d66925724ac67a47478f5e1eb46ac4155afce0552103c43f040d0aa665b8d52800b21f4002415582aa5f6a10bcde70d3905566ca8153042e0aa46ca885b17e205546a48e47259505563a3866b0872054434e893712724ac495e8a9125ea05546b342179b2a085c6c442a9b23a33a210bc7610552318c0768216855336246ca8aaf17e2054c2af8a33324a0aa42188d4894931f4466e4a45b116004a521d73b1b1d28ee97a963525961ea4639965f189d28e607680ef187d28de1498fa88e8f363cc2c8746946b1f44cac4a338f0244f4517c7610ec633d2516c55f1459054e0a98a2f1b2d28c60738ec4945f61545bf4a2d8f1644fa515d2e118f528a60538956944f4d14c4c88dd256e2882511d89911ba4adc51088bd30a231ba510d851185d2856c1c8a149437202c9de4a15acce2e52425c04d04a90d76340835c82a75f9c0a940038006212a004c0030011211600188448d7b000c35e49ef80064b6a47bc0e702ce55020a9c15316d5218639783a283471434b319641121e0fc4930415393b6218447b8bf1155e362433e869113de4c4467481530ab2) (ReplayFast.packedGroup 6 0xa9ec74852113ba276c6ff98770cae5d54153465793ba63a44ed8dff30ee148432b81470d26117c34e893725622a1cbdb8a932e4a45140c8822122a22a4419084f909ee092c4e9945319312a1e16495b3150e3abc53c4657b1d214844ee869513b637fc54a865722a218a45444a95b0ee1a7449c893d257a25543068bef1b264bd43fb879295174b8458c4a89b0ee1a7c49c888b1d722efc68f8d251d6a2d12543c693030e1d6a153cc67171a0a9c63049cb8d0a272a541c0ed01de30e253ec4ff008a141a53cc439263129b60a89872948f1c8438a8506921b15ac2f68077290114862908147121a25dc489c5190ad615dc0a3833f05ae1a544218a9330d2123c8938a470c425aa41b790ee921b14840a38695108224cc536464f86d2568a2adc7170be514864ed89dd0d2a21046ff987731590c8e34483228533193c74640fb8796113407d41478ab627740a382990a422434489866d0d3a24e4445801931ae0484c39975518bd244e5c68a9f2eaa1a5433498dd17d924362ad85210c4215ac14c814703e61a4c489866d0d3a24e444592bd0032635cb9b812130e62d9c53c9461094e1c849658d8d10121a1433185b10a161ed448680e71505244e34981f30ab61484310856b028e277434a8a9f10121a14331850b31ba2fb4334869d126e4ac49b98a9112262f72290c299028e27742908a7d0cda1a7449c888b1d1a2a5253ecbef1c2a2e32327c88b12725b1a290c299028e1a54290866d0d3a24e444592bd1d1a2a1c96598dd1b2514864ee814717de5b1c49b92b115110a660a3855b13ba2f3c336869d126e24e495b92b126e6222c14c85211a9a2024342864f0c4215ac0f986930cc6142c5488d3f122710040cc80e731d61e3214cc1470532351a327d851188d0a660a389dd179e0a9c6a6866d0d3a24dc49c888b120a0a64c6f8d448a432a84bf18d44853319b40f580c90a1a2d8c32793d4828f156c4ee8147122614843368e0308521a7449c89431116239cc04929908fa312c0908c4530e631346038b170c520a6474b49139a0a244a524c60d01f5244e34a8b89112a19ac3348bdb31ba2f4a290c66d0435051e1ed8146854f3934b1a41478d2607cc2ad89dd0d2a2a94524856b0c42148440484410d0a198c4898a7928c21c844208147054d244eb928a7c8a4318842b58695107a2a2c53c9461094e1c843e68aa70802039cc1786410aa214844894aa78f9a538cc349413305d29264ee8aa5154e156c34a8841151629246ff8629311a518434e87cd26ce24da553d87704352a9634981f313ba1a544be8bdb10122a945ea856b0d0a198c285844d0e222eec22f88412c822a2c07380e4954b2774333860d2e525c945e64aa1b0d2378cc394a9f979e2fd472396da8ab71a5454988410ab52a6e6308c471d1a2e322adcdff0ab6451254cc66d0cce2fba54bc4c1226d2a56baa8c60949311043248571105229249b5495f830e1a4c4af946095271a5432bc5610cad0206164808095175c941f4819b222d2a26548972517b92a1e00c98d70262361a542c04529d12a0e20087e0950307d4c304a7d87d2066cc0b4a5b94b6034c0134a7b889657f253bc3e90336442a538c43f08d90ee63b795ed13f9066e0cd83b914e129d63068d1e94e729bc93d419b877229ca0c9c19b0326009a539c3d707962d42538cb5d07a234fa537d4431a9a1eb46a34a6d90865d02535c3c51931299e32495b894cb1afc38a84a50a091dde19983ae8ee31ddc3b8824294b7296c0134a63889a3b4251bca370e65042e085869e94c328640624a59819e29623adc45f0eb529768f490b303663ee252dca192a5d296606a819694af01043b34a55859a0bea529c01d0ae6587a527c18d0c6524760c5891c843b033c10e4a498eea1f1a522c18b0bde01b40ef4a43817a2d32519c339018928c625385f2890b10fc3248573090a11b406a8160945f01b46bb4a2b9b1a361cb2a8d44944f19a410d4a218a2e1b4436487e0942b5ca46b549f5881e4f1450c41918d26117c963822103220aca4eec85b13b71a54515495b8c1a31824acc6670cd231b24a0c6292ff124760c0802691930f14b2b48c7923a55b2448c629004e0dfcb7a4887840a30e2442c2051689206603980268f3f18346c945338a661dd4b2445278676149a08bd787016201be21081172c1e27f4361806e8eff005c0058160811f09b4047458f808225022a9c8850b1d10c613383e11ca90736b3392b730b903e607c8431039a113499f8a14839b10c407c81cd267e154a37ec3d72f0661122a9d8551b4a1e7a227c559091e18ac280443181f2113c218885b25c24d14617444f886207340a9832b90b6206207cc431039a054c2a98bf113b628cc5b5869103e61bf4690845f01f233a406384330656363c2278d81091e18ac3bf8d4902520f440fd8889111e22349588955118e20d4417879307f21fac1a9477f8f7e58e42d9875502421e444ac81fa889f1cbc4ad8a128657031c09586730736184c94e8889111e223407392b112aa12ec112882f0f26059ca5040f996d6202422093330ef203e416484210f524c341958d49085e04a41e88353089e23246c78891110e07ecbf280bd1b02123ca2246fd81de3904a87956d13ea4b4c28589850eaa36041fa888b0ab2301c5214553839a054c4ed85a708ba03e2218c77f039a)) (q (ReplayFast.packedGroup 6 0x159c2fe88d890bb092c01343c781ce59021c5c3bf25ba26344738989259a261c46787d112ea0fd41f995ab11ee0e2a0cbd6731302065a1b9c3dd06e50eee1e383bb27490f1e59483c716a11e8633d85b08ebb10dc57946e3880e0b3cbc3469981f21134b57985e84af159c3d041978bfa2e5a029ca8f1682014c192819716ce2cec3b280cb04ae2c0c33b88a484af065c5b3886f13222c62108c3b31601065e0cb886f042209369a28b12842311342cf985f198e11acbf88b37077e2c9428f8b38832f4aac9a2842915f5014e0298b410882065c5b38b47042260cc58d87e9049a2d82108cb6708922c1c21486e2832f014c5a088850eba08441028441162a1fa45a1825725425cd446b80bd019e03e435c819701ce5502126c24d25b9084610898330d311d761028b5e80a70c840298b67165e164e226859280a70c84029835d0eba2a2a416c9871312214c4aa8a3a8ebb0d7422692e11622164e99e97f0849b26341df98d280a72d045c08ae30cfe014c47d80f9049a313c190873d0e2a03c2126c2c908822024190824d03e63b1463680e706222a4c3ae424d90ba1cc489d405385922b8c220867f10121ab402984fb09da313c190873d2eae1c54009882d03e63b1463680e70eba09341788592905b0b24220880931f609343aa82f1005231b42c9424d901220b412683ef18da0da49e8424d9512164c3fa95a12c52443a029cae30d5a1a9416484410cfe2024190805303e63b144968c6d01ce0c443ae8ab704991d7657c801f1655014e1648441101263ec3988e7118da31e4220882d31f60b244048c6d18e6014c986873116da4432029c80908820b2463698fb00a6138ca6f824c80a7202422082c918da12f428297ad1f660bec021962f2b7a57e4a91805306be0314222831722961d742dc8c6a8ebb594c3ae8c9b20b24244886912d223e43e443c83c31b95326e3fe911099235d4463dc013265e45343f8915698f3206c3a24c73888220b46398aa32bea0bea639c4411012125cb1c85972b7a554cad14c4f88821dd4379882c95c7313c639872f0aba44ec571913e989f0c843a18c4f0e5e157489d485d96222be442e8b2a98e72d9499f8b0498df481c92484cd1fa5313e5b28c4f160931b61f78b2707d931ae3f184aa97032d04a5a8b8094670b2422d8a3297035a545a084410cfe4dac190875517012cb63978b2c98b33f2c5348ee498832c0c5b4813116a52e06b598b03165619dc06496710a4b14342924ae18e622b825bcc5090e2e140210cc21916db0f3ca264b5f968a11345af425784ae2d125afcb4519762bf25a0cc4116be2e045b78b7925c22c8c5b6934516812db61ae8205169d2d7e62097e716da2d9c3b092e116322d7c1ae956d1689315e10e92a096bf2d7c59d4c4198822de4bf38b66988331045b78c4f161d31060528c40989f113465d4c41955e2c0a5f3cbe7294d18fe31f92fc9827181422987d9124618fc7134c098c0a2ff6753869e924750f40b7892297e3222448f931a97cf04a467e4be582de05ac62a473f87e237ea0abc33302ae5c0ca1483dd0e7d15ee34a857a979b0b3c5934ad786660f74122837115ae522a1a1c3432c652f26420874992661d225e1c5e919852eee4e98160972b287c69249238fb2248a585cb0b12790ff6286882f106a153c2e183fd10992dfe0b790d096fb5cd4a15918c96f71f8c0784b75b1c62a425b8c42708522ec25b5c4532c812d7e3b48b6e96af0f14216832d025e2f225a6c6692ea92cce13382be964f116ca044b21885610a45cc4b1f884e2e1258bc3ef222e0f3610c83cd28992c2e4aa967095eb58849b44a819502009a578c9e322a12bbe30c860d16792bae30c8afa95d35ca46704ae78196620256fcadf0a2d2b8ea1893e2945b1a545164adf8ea2108247ac68511e92b6e30c86150c1a2dc254fc04f153d0b161eb82c490e71884439473f887a1cfa218c45b086127e62fd9920922b184c4fc41818302245246bc5b911ad28062478a0095b317fc71d4ad5828e03e2493c4dd124d264e22d8992845b114c1164ad18cce35a217fc44305fd2b3e336866917850b3616582cd0a2d2b366b593c919b1042e044810a959704ac6a34ac9832e087a12bc3bf1685012612b804d00921d9a52bc03f14ad2b1e38b85ec958b3cfc936478792221cea387c70f0f0d2b067ee90c9035641ea552caa50be52afe558873c957b373c7bf4abb8fd6499a553c271154d207e40f876f2c3d2ae63d88c76956f13ecb17830695675c8c39e4ab1895a1c542f94aad8c8e5222555c6490c8e17ba554c6c326c12a9e3ee83aa954b15c43f04aa18ad62a5c54a80a0953f53a4a9e882c952f011402085ae952b01a4036966880f712bc03d47a5a70e58941d5419da8de3b8c0ce478f88421e9498985f0833b337c0ce428da1c20a347d5828323290a361469904860f0c1c54a82890f1d2a56872828121f128de02298c08e671ccc51b8fb905164682489cf5d1f72244c8f44a93a276442414490f4834b06947aa8f7903763e02544d10b1f020a1c87b4a878d7e55fa4e9c1f52739244e0dc906a890b15ac24247a58cb61e9421048cb8cd619a46984699962a26445a34553825e183c2a986988caf13442658fbc869f183c0978699069e232c4a142a7b1fa0dbc9c04147b1d2051c15389331226276a290ca9722b5) (q (ReplayFast.packedGroup 6 0x387c7b64bc38fce30b25dec7cf2c99211e42d8b8c886b10d442347ff8e621ffa574cb3b323a2dba53aca7515d12d265d58eb717652d0e3b096708c2b18546774b1f8e22023a566c60d289d29d63068cfe94db1864581484d8c1a30b2423c68718c11ef69dc82e1163d1cfe33686671725182e5c287e7173111f6335866718ed023e0478c6a87034adcbc541698c161a5a09ac16931b1023e047866b10ee04d404783810c06185453a847d1a3629b468e8ad517850e0606a8135011e0e04407866b0d3624dc49c92b711164af439f8bbf25ea58d43d48d1f0f7a10e4b2f88468e7f390c0a4880f0e7e347c5ec8ad531ea3472423cad508a22ef47018d1290572b5419243818cd621dc61c4371a9fe5b5a047c135011e0dc41c086031a750e06301847d0c2a1834b768d291a662f1cc0888ed1a5e345c1c08eee88fb180c690437181aa04d4047837108fa3b4c692447d826a20acb76847d159e1a6c49b92b108965a9c426447d88fa1a5435d447d88965bb4426847d2dda112c42688ed05c22d0c4238bc488fb11f446e88e5256e246c2288e93177921361708bc6905704d4b768d21177e05a4749476d8a3621321b8cc39188630fc301843d316a1a7c1d883bf07aa24e44a18c37181e2574473833311da30f41b88c21084e617cb8a83fb170e05243b396d32b0d023e09a80d50b7231b4047876d0c2a18346958d3714da34c4777894311ce2b545f3476d828e63b45f3408f826a023c4e58acc8d130f7c0c687dd07561c942f9408f826a023c4e5989b2ea9023e34a8841026a272c21e86890d7620ac414876d05365bb4639844b169224dc4a188e7147e5fc423e8c7f07be023a5a4ce93169131ce54c9754959b5bb43068d1f1c062f1223ecacd08fa2d0a636c5b91872310c4e58c3d0c1a1a7c4a188e7089a617c56a8c20826b04d4635c0d525c230d25f3cd25147e3322566cacd1a252f263aa879096cf109ca274b43947e2e9a566ca3f19811ef66618d252b862efa3a4c66b1d9d1cfe68f8d252f561a1a09ac32515aa04d40a38695064e09fc122873f108607bc2bd915121de12f42bb8231224e13ac8a2473f864a2b5409a81470d2a2f2209ac5b91685035609a87110e9234243de8d1d0cd22b340a380f90c065ca434b8d13126e24e41ef92b111160354b39873f177d2b366619713159a2efa3ded591177e1ef469284370cda5c4c6618ad50c0663643438939127a347c44592bd1202054470492f52ece02f43d487552f2a56a468d8c8714ff022c25498308f7b56445df866d03e61a54404894b1a3e1834b8a97291986344c999845d06660f7c0eb8e110f7a1edc3918a7e95af19a45a547498e2204d46848b450d2a210430c98f9126e24e449e92b112aa2a449988d13190e0f7456b8bbf2e4a1d24b8a8d2525f6330a56bcb4531f224dc9588a911a2624f44aa9331190e24e448b843b260a347c3338b6701f22b5c1924b67828e0c925a8d72719952d3e3d68bd488e73824bb380bd08e5277e3e789de84af1ea412b4acd829255bc32392f12dda564421d820b2da260ec5b3971b01f2616434b893712724ac495e943d159a358a00dc12100352d2e3018eaa96931a5463596c712962f125a1c6190c062d2a4cec7551c91259e30c91dc9197063cab2484796a223920abc2cb2a5d04d63888135089a211cc2f8157197d211e388813511ba2394958891b2d4e5a9454896c701f21f346838d0d03322c342fc869e826b1c44423813502af2b544b3964e826b04d4b76815707b62e9a0abc2f91b4a158c5de866711da2f1209ac135169e055c3628b3482af1b146d285631686199c0ab8b48826b19b421482f9026a2cd2423c711108e2b544ce88cb18d52d3e3628afc908f2f9c17c8c6b169e56446368846969f25f43628b4e9197180c22687cf301e389c4658667259e34da4cec603133931b6465887697cf33243358be698d725f45e54be790ee33225cbc60301f12e0601f943896db6364b56893696cf59fca12463b8b8e44da0f7c69503de18ec8a84b5f8fb2386a5a8c91b13f12d1e33698ba908f3324226985f11be2394445891b2e3e3bbc5e595911a6103560a496d12ade035406786470306087c42381dc86e3091421c8371291604843d48ad0968304845ec42e18cda0b82401c7af1006258c4b2891f257a5e6a4f2c68313c90d4e1e88352965f116cb0b463588ba18d2508c547277612645084b298cae3f4258dc4052ab50a4e202811e850f2c6c143828905263e92143d1bd050e3f9232bc65718dd2c9615c83ee963747ac7d8828b23352c4682b904703663d52583cfd330ea13147e44af9809e1282579c01320ae1fc482c415b8016056a166c2cd0cc52b863ba87bb13f9161e0f2836b03bd1186bf883d515c109ae095867304d5095e2fe85672ce6095c4c2850b122e161cc4242c385861182571c3d72d610ce61df87d115c504fe19c813f2ce92b8ebfd8eca95931a4c564463f8252070c31f8be6957f3504ab94ab788b25baa549c91127ed216642c8832805b0f64398802c930318244c0463f8c7e2202544c7cd149d0c8e3b983228093110c34696c5009128ee4af971a93031f3cb18825a92eb009c0a788f4925b159cb16943c91ef11346af48859082221246ccabf0e8505361f19294827b04f40a68026914b1a3498096bd110b5b04b018f3090f3) (ReplayFast.packedGroup 6 0x15ac34981870bde520c39081f310124eb4288824f30d263f44af853d2cee100c02d45518d26061ca4186230ad617bc0f988090d0a53242a88401027e257c03980b712e915463498187290607cc311856b0bde1a1440494c90e421f843688517016e5c6a21ac4351a8a1da46a644358ac625f43348d56868363845d641738ac62fd2004c00902e50b66672876119d90a66753964e829f053cb544183a18e49442df922c82fb05f40c1843502fa0b640c18299198a34b43b48d3685330a640be82d9030615e4b8e971b01f203541a08435840a5c9c67943419a3e10941a087111a290b660be829901a22b4c05580f900de5efc16c885102fa0a6405580d100de5efc56980f90f9e180c34b893725625a946c942d999a235443b48d5a80df02ac22f81f31012463434682d908865e1c167806e82fb183406a817d0d2a20f406887c5086905f614c81830af25c6c07c918d024218340be42939a9a28ac9e48cca83070a64055832482fb03542fd86670aa102ae6cc80ab02fa27040c140ab88be2894110813b01561944149455187661a5a21ac7b122d90ecea8a8c9e85330ecc14c83db2e26339a1d9c29917660ecc5f7844d30be237447292b126e6246cb5287cd086a061c22f80e501ce1a7434f86410bf228c42a843b385322fbc14c8c0101a263845ea4299876615a414c863381a25c4c66545698766113433398ba85c3113417043b38ad218341d945698c1a11342b4461587c25be2306cad3133603e2305d43d17b915a606a84250cce0f2c5244435ae4e2f121d9cbad2e4e2efa1a0c3b311ed062e22b8e2482db2a446b0411f823e5b1a0a6c76516161a5a08fd8ef0f29034619f8b1f023e1a5441c832901a2054c9a08c78829333b45d697e319c9047e06898e91265034608f814d068211f421a815302da052421d832907c6062c305844701a215a474798890d35182e23e887718b5034608f816d029a10d41a0832901a210ec0a9814907c6062c223860b0ad103460a983e30bf2034445e460b888e3a3c23e869a8ad330cc61697dd301510d61a0814d15b5078e21a8c6681a356cc0a4843b05ca1a2c10780d101ae24740f1418b86665ecc4c9414d8ad22e5c2b4814d0bf2054c0b68149087656cc19483e30a3e182c213860d0d16083c06b818b03c51836c8f86670cd260846b941e38122078a305c56902da0534369991d0f3d05362fc815302da052430a814d065115a60b681530c6615a40a983410c1a1a6c573860b0d0e24da2b4c15302da15a4319c3410c6619945b3463382a6624434d893712724adc95e84591c4e5e7c3e681670c661f9c50a46d3adda054a2b4c153068215a430686d31512182a306c66b0cce33fa305c74914e915a60a9989108b263145448e2689bf0ccc758434182a65bb40b6c11f0c1615a4616873f09be10f44048153109a5b1cb9489371276309448f885307be04f477087a902da30bc1a0832882db116c0b68a4f0ffe30322b4c60b0f7a18344b386030ad1259e30587bd0c2a137c21e880902a656cc597833307be60ac09e89c9031a259c0134b2f8cda182c3de8e65181d2b9e09a8ce88f7b00943058bb30cce054c22c8e2716da2d243e68a4f1769182e08f92e10e7e5c4c5c698c7023e182a343c33307be2cba305c44d0f79137e5e6811f09be2134b8998c682db099c0b644dfb0ee182c34d893912864af44738687147e2f0c26f4687b0ee1a6c49c92bd15ce5c1c7018bb90d0e2eca573cae709bd0d06199899306823ac2306c60d176518563068614981f183466d4bcdb0ee5d525e1cae72e2a63343d68bee95cf339cb1a8bac95b7047c633811f0869182e08f847d0d3624e444592bd0c1631dc5cc8e9f1865182e08f8bc32c6a182a534cae722fe30aa45ed7bb304e256c45e884c827b0cccc15813d139307dc5e6470997360efc5ce411f88be054c3848333030a075c1ef982b286a09c4b8c92f12e3a194407a813d03ba047c512804329460dda4e2c36d2a61259e314809903c51c2622f81532e3213e231ec66713f2159ca8b457b98e62b520a9c9db02a610e419f8b1f05921a5435d883915aa36a46398e89164d137e676971517e910d621a8c268683059c4e4415382a6276a191d4df305a1c8c2f942a7805e0902134d3d92d2108c635f86c1064507be949878482a709a42bb833f068224cc0f785f90c06054c2b58c79097a123c89382a721de4cd411841ef84d20d044998577067e2c7c17e915109be07bc25e848f224e15ec194827f04ce08c488190ef055a0abc61b457b98e6054a26fc62118f10d0634a8c6b04d3146419f8b1f0d2a21042bd85b906520d048a8826915b50d061948695108215ec2dc8519067e2c7c31e826984d2137c3458783068109a625e827f0b720bf413484af2206388489b44f998e603e226fc69512ce31e48a8914509be13dc27584f9226e456c8938f8d0e1200c460749c39f96316453489c5138531fe92990c90b7e48ba63cc6950ac2451220ac04330c5101e20a84072ee909261248cbc98e716e45bd4c6da186171c9124c6b929620f261fd0c923be06b483d4c37a2b63e34711933b1bc91cde39b873904852bbe90b85c721712a9655285ee92cf2bbcb898966981f158427b84eb097a13e48ad91271f1a084ca47974e961f19ac3368b0e97cf180c75d445188a24adc49b964e978f)))) (q (q (ReplayFast.packedGroup 6 0x356226985f01aa11a209cc6cd13b50396970869701ca11340478003120e18f409c8c7116d904e628e80e5089a023c00189070d2a04e433489591296312a28ec51d01c90be662f98c9203a3bba072c6970c7a023c001890715ae317a06ac425166d023e4158c09011e035438880e50c7a16a2072c6210e22039457e83db1689039604786210a6a1c4406a800331be03941ed82f881cb0394310c08f0e22035451686970b5334145a242f9979619ac10d40e58a6a023c38880e531be2e5406a40e581ca2cd457e82f9168914d63888acf0e22023c06a869d1272222c10d86868a3b000cc708ad488fb04bc568414d96be2e2a09cc00316da2b52047c13915aa000c04792e101f21e2c3888b1531f2186449e8955204230ec310914a82734b8409c871118122c5209cc08f13b64b8409c8be7029a2e1a047d2e1011e2b543888c3d1842199c2b18c38811f4b8429a847d1d72023c621851d187914d697089db0b52000c369808f162a14d461e46d39d72543c333898b163a246c71745a9a6661ea4388808f187a16a45688b41170d1b3634a8a5086a71ec41a941398272000a363c43907be272409e83332b0e60ac42e46c58d8a2bfa34ccb4717311a5e42d80028d0f2efc21787b880332f7400c8d628ccb2f9407c465780062cecb8a8b028c7b2b54001462f8e320eaa311d84919c918367d085c11ec2428c145909c82d305a4b858a1283a725740e945e98f9e622a2d6c069033d16a62fd899e8adb0f4431f456998822b2c2a9c129025e2fba2a0c7c50c6e29ca29acdf70cce1ec4a8a94208a475f9c5ad44eb830e077a246c7cf1255121e34285b1153e16b20a4c14913c904f61ef813c88e717ec31e41698cce05a2228c6732ff90ffe2fc8656876707d4519408183e602021d3c08f1a1d0d3e0d4815282af034c0ab43478a32276a15fc667069d0a4e404881e845714d438f42178cce154a0f1c1f514a505fe3908a6482e713ac4fd41338c5e123cc6b8201024202f409997090df205ca093c69d1272222c95e8126823f009433680d1184630bc614842f0d3a047cc39414d8cda2d2a099c62f2e125aa42b687c2824f11cc3ae411f92e224e2074c37f25aa009a02ac7651b41000e1a380e50006309c0bf8b4d19c9000e2b4800300aa03a408f85690006052c1a3817f01a23514093983b042e3632093ca430ecd047e02a856900060d1c0bf80e518be03a6065860301f253bc24088cd1ddd01562b4800300aa032c34f8939120a03a408f869f126e4ac4b4e80f8823f03941a3800300aa15a42f496bd18cd03a6a77848127a901560bf8569000603441a396bd0a81000e1a3817f01ca6274001975512b5000e1a3817f01a21a542d48003057e1232001c5a9068e05fcc4e80e50352034407c869b1272245c95e93c900aa29bc0f182931b2618f4568842d024e0ffc243800280ab03440d480e502fe0d1c2d4860d097a627434d893d12aa21ac49c890500aa047c0658765029a148c4f4810d021203a44f8411f81a206a4072834702fe62742d485690092183425e80550d3624e448b80f9023e10b464f8133024e000e065869b127a21ac49c895d0eca053451c810d0212030411580e90005047e36380cb0d3624f44358451011e1d940a6810d023e323c03e83a680ab1a6c49e886b127225746238a0718c20ecc21680cb0eca0534099812701820154086460db13a1a6c49c8917126e4ac407c969d188e31741ff8c608b5305fc1a380e518be6274baa4541b07635146f58d8c891b1e04421876524e6188c3e28a6f25150ece3348c4718c631841d996c687ff1ec4a5540558212015400143a78e520b8a1a3c3470cd222541ff434787fe112c1a3817f01a20e9c66743ff868e03940bf8c2b01a2289c611434794960d1a1c0c18d25ed0d1e34c817f0ad2039406883470702112c1ff97d50f5212346058d56870331c42b143478ad20e041a383ff870205fc0688c0b084e35443338acc870305fc07280d11a0a312a15fc17f0ad2034434a888482ff05fc15f80e525c2309a15fd2e1057d0b8e1f08b32857f03940bf856901a21a54623991d18ce012442096c11e621d543d4956d18720afcb63964f18c2150407c42bf926e24e449e92b112ba23144aa8a9107fe1e5462a8c150e521cbc1f0874f04ce0afc4cc8c5c83a721b4171417f8ad20e040a5934501ca05fc30681d3146a16a20e9c0e50ad24d141c0814b02fe183434a88412d8215040e980f88c1b034461198e101f261cc3668c288b53112c068945508d10e069a2817f01ca0e0451a8a7b01a216a21c0d6c7185905fe9a280e5126e0e044a188e702fd147628e89f88a83052ca7785410ecd11466a484511a7d16a6b638cd082ff03446638c22827f05fc09f456981ca15a42bc92e12e26309a2bcd2e1171915a607283db25c24d145c2414983ee05222a8c66d0cd22e4221aca9117b903ee21280fa85332e347468c6082fb058c0fa85a882e75fcc9c0414fa7a6151c40d990082931a0c331851313c903960be829901f21a4c0c39483112e03940a794130f9a034434e982f1272222c95e8149086a5c4cb6d8172829f05f414c80f90aa203960be829901a21a5407c971b01ca093c311856b0d26061c2f7895f00e603f4c348513015e4e0c64a40e58c4615ac34981870bde117c072895f00e603d40a7424f8c46) (q (ReplayFast.packedGroup 6 0x1a54015802500661aec62d8c6708a61a62019c02b07b6000c0a982f90c79009601280208057023c00180d10592054c21c8695000e20fc7448e8b164d008600181530c7a034404780db0d2a00845cc8b8d000e1aec22685510299008600180d102a6023c06d86950c7a381c01086bb107e5fb45f4402181b6000c0a9863d1c0e00845f0866902690086001815301a2036c047845b06660f7c003961708ea2ffa003c80907661b1a001c0bf0cd6203c01980070d2a20fc00180d5086e276cb8980f715aa008434d8e4912721d5444592bd2f96382497a8121017a1ea416f848f18f1000e06a80bf0dce10dc31e80030cd600cc003808f07b607a434e8d450eaa24e449e888b257a2404be58e0925ea048405e87a92e120b7c6a184810c0200ac1908c8e81ab02fc00380db2fce2f3a05fc0d5000e02fc07289db2e2603dc56a98df0c0a2d6a072c0d5000e03d4336869d126e039449c40bf817e035207bc3db199503d61ed8d4c81cb4dcc958863d000619b400398df07b60ff46a240d5800e036c5ed800701b62f3c36280db000e2f3c00198df0e8e2f4a019c0070066039406a80330cd61a6c49c92bd25ea203c1ed8a6e81ab001c01980d501cb0394b898cd10c062b52072c0070c1e17ec31e8ad52e262cda06ac033017f0b844ed80070d2a3534c6e86328067001c06d8bd50cce00cc0a38ba90ac62f3a019c00701b62f544cd8bd68043180430285f9004200cc1ed8b6480671a0c336848f024d00862dc869507b6008200cc45316bd001e0038019033600ca003c0bf01aa001c1ed860301f25c943018ad52f6e276c34a884118f212f4b89811e817f02fc00340d581aa18f456a80f92e4a001c06d8aeb085a039430c844d08e22bda072c0db14d903563018006817f180c31e4007817e0354170866d0d3624e44459737257a001c9b48b6e81ab02fc00380db01aa03ec0858b0e81ab02fc06d800717ea212458140bf8c7a638431e8a1f017e039400386eb0c7a3a4c49e89011272222c3368003011e36340998d85064229fc65640bf800e18f4c7080db143e2fd200cc003028e00263f180f10c79001e00480db003202fc336869b126e24e44a192b11116239cb9b97150dd6035432b80071671035656a943d31be2d8205fc0db001215ec05f869f126e250c95888e714c610d205fc01901b62c04601865680671a541a8401981b6000c31e80330cda3a4c49b89392562222ca1e98df04360062019c63d01b61a7c49b89432562239c663860a8013002406d8033017e19b434d89391286222c473973701aa195a05fc00900662ff407c80bf089a042c06d89cf15f502feb9280db0af100cec6f89da8013039407a866d1d2624e4445820131ae049401989370d2a1bac05f88410006637c047844103520df4342869510524dac3da8a2304e25a6c07b81850abe43248da80610452002207bc21b18bd03d600198df0c7a638431e80db15ae2fb2072c0db01ca31cc31e80f501ee109409698ed1b9904b61e4821081ef039463980f501b603dc3338b7517c503de0728c730c7a03d456a80f70d3624e446280db17de2eb45ab917081ef036cb948b0081cb036c5fe80e5089a03ec07c97252e1e1cfa07acad50c7a19b434d893911165cdc74697151679039606d8a9917fa0392060c7590181039634d89391116036c07c97251c560a6206dc0e50c32036c70c80e481b7039430c80f701ca0d3c06d8ad51996647409c8d4c81b70394609812d01ee0d3c69f80db1996647415f8d4c81b704b4072834f01ee1a7c49b92b1011e276c10b80f50d2a08cc06d8bd916ee35340a182ed0eb620d432983f1133a3252096c0f701ca0d3c09681650c0a183c56a934519a105962da812d81ee03941a7812d0c1e351a096c0e5069e03dc0d48695025a20fc6a6991d1996051c2a0412d81ca0d3c07b8217011e1a7c49b92b113b604b40b28a911a7d04b6072834f01ee023c4ed82331996110c6a3866714be1a7c49e89550d160d1c07c899531e61e4c3eb87d50eaa1d643af86bd13fa23c43d48ad108e604840968213041e02f40b44217842e19acbaa80e5069e03dc10b89db323a216c611421781ee03941a7813925c2314a07bc0e50c32039407b810bb1da298a07ac0f530f503de07b884901c903de07280f7021604e46b58c13076e0cb407c856b25c22a446338e351312262c349864110aa246c2a7869f094e17e4116410b81ee042c07c82171ad6624471a421781ca06a44ed834f0a461a4c34581f10d2a21041f4819b1e625b048ef97230df257b429589a8821703dc07289ad1ad63594333847d0f523abc4fe40f781ca276c0478217063603e409c92e118ce100407380f701ea09dcc398d850c2e042a18dcc0901c90afe07286050d2a2104578421781ca0d3c4ed808f0b52188456a80f90802066407381653122364c676860f042e10b44ca8cad1d3a63cc81687cd2df20b6c1fc83b1057d059620081990886116c34581f10d2a210479896c12bda5c8c3b981650f8e0cec18d8a1a8c4303941a781a90d2a16e43028621107e1502310c44301ca18142dc89db0d160d3c0d48695108218dc79895ed2e460594a9545a982726244baa8c668a4703942918c5518c2199c71a4523aec638546b2451d967e258a072c13901ca147468281530a4514d69708b228a3b039409c89dd15d1) (ReplayFast.packedGroup 6 0x24d479f926f0ff647ba024c01b01f2023c015868100921574b6f4049804a0274194402b803603e40f8808f0d1e1a0440496df004a190cb9a90870cc615c48c686272d7a110c037804912221f1c36c87550a762afc1c08a8d005501be012806f0649012604786430d02110c012801b01f25b7c02486d90a761a3c3138755231a040c0e581f110125cd40858a8d01c10126047918d0206072cb5e84430c861a0400d80f903e21a3c40496df004a5cd484386630ae2048c02486270d66206cb9195ed0f8e1b7407d810b0fc21e1403889f3023e1134430411f8e5e452c30886db18c101c6af0811f0e5e451c038911e823f004c8a587f121f2454c8728f8321221c3c3b283891ad9045e3b28c5e81f7023cb5e801b01f207c43478809004a190cb9a8627231a040c0e583b108860aa407d84a7021603842228117106a335c4c4898d10aa239c2a78ea90a1a30aa08bc835131221542a785550a1a03b462f410b87c20ca2081c08f0d02006c07c96df0c4e079408181810ab9040e3219735231a04ec44880b30c525af4346880903e20794a5680fb8a0e26c428240f58a7257da075cb2907fe629463740e1b1660384058878e81cb039465c87af192503963d687b1192d02fe68d82051af90096047802501571a0400d80f90d1e189cb704025803603e40478263087e1a04103885b04164a84b6f868f0c4e2a8c1dc8809002a006c07c81f10aba145c4a084af012605fc28289110629006e00d96f101a9006e05f80e501d6009442d9457003602ac9858c532d7e308a075c0e5011e02fc42d801b01560094b5e8643009203d461184272d620efc1ea8c4501d6304207ac0bf10b60394024808f0c865af401285b90f9e5a74009898d0fc6239c0758a3f2fe23202072c0bf10b6006c05580251996311c07296fb1a990396012801b017e02ac623808f10b65af432180491a8e1f3c7648987124a05c407a8d3e817f009405f810b01ca03ec012808f003621bcb5e918d0242040a072c10b017e0094047801b022e21bcb5e918d0242039208bd4571a9a35140aa8d42821702fc012808f0d02006c1ae843f271211b409080e502074b846258c4d18921134241866f032d03966a28c471a86351c241866f08b2065a05fc025017e039407dc781135e03de41d916281cb02fc2dc8b7b0092023c32196bd01e902fe04786310d02006c2dc81f1087e0b2405f883b0d66195407887e30722039205fd4b5011e18c41319389141602fc049850116f2142403b89b911de079205fd3892542033c1dc85171012098c00b86810b7207c435280be81d31a4440b40e584c64a8410380cf002e03a2012c7cf0b7224a4c70801b011e0394012880f0f8a20ec537916c81cb1a04b5e814b0c5a4e2441d86b30ca216bca2f86ff08121f0c2188328804b638404796510d020094b5e814b0c5a5bfc41d8c6728821acc32885af0a7226446c64025804a023c0728d9301ee190a072c0250f620394321808f01ef012407ac32901d7006c2dc874f07c203ac06b809130565e4c29382e281d7006c133874f231a110c404845b2ca21a042dc81f12f0a1b8cbc38a0b114a0c7c50d80b3124215d433186150bce1a8c352937b26b214049f182e281cb20eca924025811e5944340801b04c60c8421f846d0242216c0128c6118be30543e787b10cde0f3cb2d896b193d0096190843f08da00946c98ca70f9e5a741e7882c804b048442d87b10bfa009455b8d8c804b16e40f8845b087e0b2450d97f72e461f7cbc983b10f9e11644694021889a085200dc021004a5bc400d8d0901ca229c68840e580360094b7880211a121134b5e8d0d01ca594468383bf11ee0c941fb885b2dd2342a072c021004a5bc400d8e3d1869006e2dc8025003659445bd401b98e60094b78802101ca006c21580eb1b3e03da00dc6812de2311c22a8b51087e4e24236801b1a8d0396012802101ca03d401296f100422ef407bd727184503d6012802101d7098c0c4885b2de203ac1028c4a81d711240758d9f279e31941fa889b113a0ec4966898b06020964bb283aa81cb5bc46238d4d01d61f3c07282c319950396b7896bd1a8e311c22a81ed10b65ba46a240dba7822052012c021004a03541d340258006008406d80f50b72115c01280e52dda2812072c00301de039207ac0032e3a4bc4073864726021f3c22b80e5906e26249668855287e4b7c63e8cd481b7008406a8003177a314206ac00302050346aa0822108065e12010d8e10042023cb2887cf0b721f8c19f80d51d2a034206ac83b1dd61f14537929081a30084192918d0276190cb5e8681101216e4348833f03e20ee40678517017f198c2ba879d2fed023e0018a8e8057190c221868d03e2045a010d8e1004100960018d788043023c0158021064a4e240128d1e811f00ac010832510b64e240128c1d1b0d00ce3b1876119c90096340843f08da0484012402b800600844078a04804b159c2fe89e68043638474a802118ce34940129389064900966c6823b1b250086b5e918d0242008462f8c61187219bc0c5402188b260cc68e96eb1a3d006600182dc801317244b1896525622314b5d88328007000c0688153011e0b240a3801908be002421c9633030a0f7c0eb8ecd2dad0066010866b10ee0094001815300560084335863d00323152012ce6b0043008400180d101b6))) (q (ReplayFast.packedGroup 6 0x95c67180c7202e27cc07142578042052c22083c71b02065c0aa87d908a619fc23992e118ba1a441c581391afe19cc0f5892d13e61f8c6be83db0bfa594c28d9216832f20240108d7f078e36042b392e118ba07cc1c581390ce6052c0f5965116ca04ac43c8d4305aa338c9868d1b0f2e095ca8781971afa26143b6956c84af37fc9998779058e095a16ac02125c231741c581391afe052cb2883c71b0221e46a18809087a58cc1998b650bfe04ac22e86910ce60b5cb828889111a247c25d96b93026059c651822507ba3ac405a816905a911ce01083c702964b8462e85270c720f1e010814b25c2317434881f308e6202433f84bd2e4a0554b728453002617742e79541078e198a25ec021029611cc33f92e118ba1a4425e86b088e700846c2802125c231746bf814b071604e481d8b652ca211cc56980be8a831eb406d44638192118a28fcd35174512ae34784aa8717008428f85410042052cb938d1b0a9a0e2c6c2454d8042052c956876301ce03b4b298c5d088a51da2a0c85b19c5148e9868d428a3f147c010814a8a3f147c0108d7d1b0a148c60e8d1a8a4700846be851f1b0a4b8c010835d0ed2338a28fc021017e00841c5c86f25c50e1e98681548043164c01041cd864e0d741944021889a023c0108387195e32ec0e688630272305c659844310de1fa4644838b02a90e1e01092ab268a10a4642885b027100862268021255204e219cc7cf01f10086010833925c20cac42d934518510cae195808e8673216c2a64021870e1134010833930a6000a19cc44d011e040cb288139197631a2010c33902aa0084c1981cd1a4d008619080208673023cbb183390a46000a010c51f004234642a0402187620f2c0108ccc8a9b33c495545419dba331c2138ccc8a771d943c8452b8b9e18e2291c1030271112e7d385c11ec5111e1e08d3e839b112c65d8139011e040c0e6800282732fac09c8d0517a104e65f58139070f36940aa41398a5604e45c783df070e2fac5cf874307aa636a1c3c51f0a4504e609c8beb0a5659440aa83bf088e1a441c38ad308be2fdc11088f702ce0fccaeb452b97d661545824527aca2120a291d8331781137eaf398ce897b27cc2ae415582aa3582255c61f13e511ce34884730905055622692e5117e12ac081815489574cfc5ef44a58942649c24f44838fc635bc009447d813e029c03684fe84c34bac37f82610b2e144425043c78a160f1a23ac681283a11b48fa8067044511ce31389f288e3189c0ef40b98172108222bc0b70b29115622e96330442063c4fa44318862000a15ec2bd0e8511263d88c04886b1b0cc9e443182be0692168c0ab05a10fde1fb898e88371bbc12044098fa22f721ffc3910c46031c5f643fd8ad2154c5e743f788f2013c96243db893a61c454e43cf8d4e17421d4c3a9079e427c0d98f90879f06d40de8f60875342848be81b11f250e9e8e391c909863eaa1cbc27f14510e4606480cb02750e1e1c58bc082cb15fc0b243518ee61b7a0ebc1d72ca50d3e1ee8756868f43848d58b591f3d0d06583987509a2131c91340f1896a03c219dc2f508410cb627395368637452c7c381b321290c0632495ae85f30f5c53542ed8dd22b92171c3bb076a2d4a170c54d23a50b7e2de85bf21ad0b76999883a859b100cc0642c38cfe313a15fd0931f0a06ac82d4185abea0de437d8184853313f43a1411f823e4e9a13cc1bd211d06e65888279035606e484742799f0206bc7af42638dfe1b6212cc4410ede295211dc41b0599016eb46849f25d6016a116c64b2ab108a632595468437299cb6f420187a208020b0c56b0ae6058210bc67f15d9085635b83970d61084e6c28d7d0fa62faa108c5e31442198a107c44d2c81082e3e78a0f2d7104ee09d8bac84031f3c3048802827704ec57d87b3040104ee9708b8504162eb45698ba7027659445d584530715082e5da83410403080441d8bad089a2ea409d92e1170a1a440f9867f106a26244aa820b08be3b1411080e72ca64084b208755175e142c0b886252c96217c5d8420b974e2eb42268ba902764b845c28691101210f41c58bab08ba5c94b1981692e724b1a103c61f1365080609d8bad2556108cb8396b30cfe5bf20f7c67b117107b6926935b24a107a61ee84de83af1e441fd8bf28397043443381fa837718242e441b7870e3d7c0db90468317062c5e381bd03763d4a0c5cf65215a06e48244189a72607ba0c2c04f0949060627a80450945059626588e9115a05920bfd1470b7e44b20b8c809317258e408e4169901210f4b19845d0d2207cc33f83330da21b243a587510fbe62e4b1c8663023a15d41d48777002e0f7413c40538aca5a5a001c00300a50596001861c82ab000c6b84153800631d20a6c0031b21052e0018d82828f000c67b413b80062eda09cc00317f104ce219877c825b05443df85b0824f049c0968133050a42bc2df91cc826b18ac2d94133a32616fc852412da3c20a148cb4127a2fa56248bd412580ce5e22091c5030d5a141208fc62b2be9042e7c681ab20c5040e3409301005503ee93b935b24f90386312868f10bd02ae405880d048501c6340956e806f12ac01b801280df01bc62687ad18a501be3d78ab8805700ac055808e809301bc038402ba31a00ac32180250276012406b8091065101c65628f3f23da1fd4943406f8f52) (q (ReplayFast.packedGroup 6 0x444181807d09aa318460c97f111c6238445b8853064e0a5c14a82fd00c204dc25e8174826f0184088887b10fe21d4459813710020e2413244d58b0215fc8ab85f5223d03a653396648177026404780bb01d20c9a05dc507011e1a3c0ed81cf03aa133c97084e901c2024c10a84e30bde15cc1bf86590be61f3426a85b901320ec40d4807d0abe286405d80bd0a9a215c235454da6be305205dc5b901c2153405d80e72a66158e5c680c918bd157e53480e30a9915565c68c5f155e319a283c5070aa30ce4009450783b6141c2a841f583ee07d41bf4553818a0ca22a8c1db039e03e49ad9131212a16fc8a544e9811e073c0ed874309d213ec180882501f200dc21a94be85bb0b7419445238a4644b48a38437223d15367f99003200a05947fe45418882288cad14527897a07fc89545238a46121c26091188a4744ac239911c8a43599428dc64914ce589441245099c7a03e2283c4e309ba13a44e645038d1e1adca2384e3300d135634795a509ba0c042f744d38d1e0c044eb821a84c31a3c130966889a32bbc8fe44cf8206023a266c1cf0997023c348822108be59fcaa0417f82fe4242264c1ff246d00862698020898f135401044c5899a0082261c4cf0041130626580208117022c01044bf8c22008225ec607004112ae26480208953131c0104487898a0082241c4c3004111ce2608020886f12fc010441d89a200821d7c73500410b7e16f83ae8477107411d421b8c4e086a0b4c16901a910360eb8c40878713c41e1402bab0200aa1e6c1a9079904b6342812c85f31a1417c429985760a620c0c6f50301085e10b80d4858f0b1cc5c44018cf21d721fec1a9162d0a4e3bc8292862b02ac18a43bb87a60f241de8c8c85c70eec1718b2a87b71a04a0e804125f10f56a9b98e701d5056e00b815a84c319ec34780830ad64b1439085af2722002c13043c790b6000a16fc2df2196171c9374037806e25821e1c0030c5a09f21d7d0bf2462170491f43a795be198a1c5c50502da15646ee4089811200821c3c40d00410d8e85791e103663eba0dbc021079a0fbc05383a6835b32944c88c14833f01a4c1f947f033d062e0c581ad036d0d0632e8659299217841d7430b8f16277c93a43038e5e00820d7d7232721062e0c589d1035e06cc7ab42f98f6a59f2075c0eb0a1200820d6c1ad036a06c47ac4263a9d2098c25042c78cfe035212bc001274e579c29493ac84270084290912683ff12a401041d783520ff20cbc19707b20f541e18b5c832f0be47ca408d811a00820b6c507068200820aac503129200820a5c9c3004104e605b881881b7454405fc61b004102a6be986c680a72fc4603402183fe008406d8d43032e02a46718053017e25dc41d40a98042036c6a18197071604e421980c726223614b1c875503ad014e010838b02724b8462e81f30b8a055406d8d4301521ea40cb81eb08724c340b68985257a052c6be8213090e19dc029414b8042036c6a185c508be5f4c0aa80a90f52052c0cb8159056651da0ffc02102aa036c6a180a90f52052c0cb838b027224cc6c284370cf24c44671843925c231740f98eeb16ca095c4c2888b257a07fc7049767024202f43aa95a91946029cad180871eba3fbc7dc8327061a0c5c1b1425780420e2c09c819701b6350c4998d8525c231740f9931119c6171441a816d261a1e5a0aac0210716036c6a180a90f5204e40aa8ce304ae361421b8679058e26144c4888b257a25540ff8e092ece048405e87552b524cc465142c780420554671814b032e18b45b2861f1b0238fc62e81f30b8a036c6a1967315220e1c3cb425780420554671814b032e18b45b2861f1b0238fc62e81f30b8a036c6a196390eaa120cab6930d1a350556010838b0296065c3168b650c3e360471f8c5d0b8a036c6a181390866031c9888d85087a58e43aa848311761174b198d1b061651da06dc0210296065c1c5813901b617e4316861f16ca36043e7856d02ce05bc0b581551c72317206dc0a90f52065c010814b071604e40f582571b0a036c1818ce308824ccc36c84871afa38143aa82c6860704cc444888f25622554b08882e858f19dc286881281b7036c01080a90f52065c0a5838b0272048409492c5058e2d9212bc7af015300840548d851012052c0cb867b01b607cc34882570c3e15ac33182d5078e5b946a1830314762d921e3c56b0c3e1efc21e963908f214bc2434303832e036c12b80210296187c16a8155071604e4217845310b10b560cc84010f1a251c586400987a218243e7800884af00846c080db058e2d9430487cf071604e412b8d43085e04a41e88008858f0084293814a84af00840548d85032e1efc8a68021015236146c087cf0296036c3488197071604e42fc862d16ca095c356848308ba08840b3856d1a861efc8a042578042052c0cb862d16ca17e40548d850f9e036c348838b027224cc6a1856d02ce05bc71b815481b7008497140a984ae00840a58197015212ac6c040a9871604e497a89732562171433c84370042052c06d80a904b6055462e8d1b2ca207cc5b28e1d0606148c671425780420e2c70297c70271065e1c581390042065c6c28437078e36049708c5d1afe19cc0a587ad0a824bd40aa89792ca224642288b64832f11cc01083c71b02052c9708c5d0d2235fc1c58139032e05543ec87e30bfa) (ReplayFast.packedGroup 6 0x20c00c818d0d1e189c355821b02921e9474b9669104a010406a865902fa00ac07a80650a45086e041855d01d2189c1c0801905b901963a183e100ca086a074c08301d258742b040e9810606342c285610c4e0a54b3280e908e207942f6851b0fba5e949c84585810606342c285608a431074262921c896f16c47f14083a28a020c150c627011d086e09f862f0e75020e0c680830be6086c09f816c84370524041818d0be6006409f91d68107063404187a502930f8405d4083831a020c10d8840810717140c687dd0bca177c9c88015001604fc075808303be052429e853f074a21020a4d3770942182c2cc413f8e8601949b140839e0e3c2c20e8dd08033006441d808f0206189c3478019031a19fc40d881d0d621574041813f00b60a840a49723096e209202dc04500b505262b9808f0c4e0a84bf9803f02c63a5c1f08594827f023c313818d03be0e042c387432a7a5e94b9193910295020e04786270d1e19fc358855d0b8a063409f856b010659a43da87bb02921f74b1282430e76291428885ab0c524eb2150c08f0c4e17140c6858705425faa00cc0192c3a14841ef859b0f8914862908627298d1486313818d0a41035606a9665031a189c1ef87a501aa5b7c2f987db0d12157441d8351058d0a860c686270d1e0f7c3d285ef0cb217cc290868906da52bc09e83df0f16103c1509584881f5b5c207883b0ea60a6a2ced0c10b82491a2cdc67f2cc916163138520804b5bc40124507889a4a9cb524465884a220c25d88c511c21192263c585098d0e9e2cd95ee817302e41d343c1a69e608a0e6c1cd011d0eee1dd83b481a31a0434880d085471d0c39d8065854601921c2c679223501969ac80648693471c8e482bb0b39019637b850721c20ae437a86f30e721afc36e827f00ca12dc1e0834924160e148ca91b11f3e13148d491e50d2d0e167eb91db0e1a131493191e524990d2645788a30482476c1a4914080cb1bdc15c86f50de61ce413f8065115e228c15d869480cb0ae437a873904fe0aec1c280650d250e163438f9e80cb48a43458065127e52741c2837d0afe1f942ee8f6b090642da34bc7ef2365179e2f392108d2b43841e084cd2baa1a4e8e391c90b3b120c7d545078e721a4c28383930dea158435686bf06f6152c7c0892f090644aa2a5c59d098a12a488c45078e721a4c2b086ad0dea141c1c990251e9e131481545078e721a4c2b0855d0cfa0ae437a86f30d820e4c2e286ad0b26152c00986950ff63e044978e6d020a120c801912b0a0e5324c734695a2463e24262914c8a97442c7bc84c5220902be05b80af0a951a4e39c868da93e45a2345c68b240a3ef425491fa8d171a2c262848324491a2e7e484371fa11a1e8d1848323491a16a64889e8d071aac4ea46799efe120c894466d8f5e2bd2335c14719c919a62fa86ad0a45199e57c85990caf1afc3058015272115f6338857c8c97109c9554641a38e3eac26191d88c6f0c0c31b461b87ae186a31ed6b3182918de9a887930f9e253cb6a8c628c67429c0ef46299cda397426280da8c47428c7b78283215113369158fd9090648321d6c3ad099918869ad831e8c3b130c7ea461b884e5ac230cc81b2c3511262248bda8c2f3e348938483226d18563088fe11f8613047f246118c22485420e921a8c23130c262926a822f045c61340b98172198a1e0d0e131a200f47de43bd877a2e741e08bdc877b0f4c1de8b9a8c1f12ac7bf460b8d82126428b46078606456a213c429084e04ea2bdc57b1efd18167c084871ef916be9299211098a3f7206dcf830b5e3e0206ac0d50cfa146c00180db0d561aa405f913881b7035433e851b0006451435380da8a370354313818d07be146c0f245ed8c8e1924a0d85ec8c070c0c25e8804838b02240e24601a3b2471c23991c88bf7184c46445f5a252446c239913a8bcf3f74241922e8b9f16fc89c45c983fe44da2dac2c908b64c345dd4535800637fc54597e70a690d0e294859884cf0ccc4c9826706865dd404d954f2585111e27384e512ad09361268b18876f1a0c4844195a6a606520c1c18318da17042de90bc876b0b8c1da8c99076e323a1dac3b5088d16c67f484c11f8d16be2608f7a8b533f8c7f484871f9d16767be84371ef5165605d803f2fad164e99c91130fea45322c0c0131db21fd43f991468037006c07c457fa41e48b42418fda8a0f02cc283457ba276130c88d452d8a5a3dec7c184731ef915e616782c901b915b63d187de8ad30f8c05d455fa0161fdc80241398cf615acb3481390cc511de291804f08ed14b6296911f090644b2296c4ab09864462283c52d0a2d13a634793ac89ab027405d44cd9e560eaa23ec00b09450e361ca8358828f167c0a38e910005051e0a3810316e260d2170c38d05c2472c2e391e685c316fc17041b39ef2442c0d9908886eb11f407542958d020a5214bc1ff1ef90a5600d966501f109962ce837531621e9a130cc6102a7054cc2a8b1c83db0f74bd1415382a6040c99f8b928153116c05441d58ab24f4a0bac68f01f61a940f641378d6e07bc27786512ad10446a9b87e3006d02ee04781cf01760444aa084cd2fc1044605d84e925c2023c0e781db03aa0ec40d4807d0b8a0c0c7389059228e42441328261097a306c63181112fe2238c47088b710a60c9c14b829505fa018409b817484cb))))) (q (q (q (ReplayFast.packedGroup 6 0x1aac047421d8d4e023a108c6a5011d0836340808e83c719fc04741b78cfa023a0dad129086e446a0d9c4872275062e3e785068313023c33e8713031105ae2148af682c3483c7ed84c324b5050e35f84a281cb1f8c18540798872193c16340759d8e3b0c2de8ed4802b3c6477e85bd1e65004604786550c9a0fac20f86b2801f023c340843f08da023c00a800f087e0b24008845b13a6315a008c0150642003c21f801103e209ec365960f273100560478321004a0d7421f81f10832104c00a402f843a09e2007c85b011e00940c5877f0642004413781e307ca01ac03c800f06ba000c0d9862b01c9003e047843f0d0211b40478011004a003c005807900ea1dfc0b0861f1049003e047800f18ad00561f782c9018a108441d8015079a3b5a007c08f06420044012843f03e2003c00b857302860454017808f0d1e1c8c39285f6805f09ec2e285b48023023c0128011078d005641d85348023023c012801107d200bc0b5835d002a244c0da938d034258743bf4015802a20ea0dad83d14ba06f40da8f72832b59e404740e581123de2017c08f087e1a04072820d004a216c001816b002a004416b82fd03360fa47bc80890c5613dc19082ef005d039600a883b011e0044012832103c60f948ef402f8f8a255c07291811f6a47b48ce802f04a237920b5c08f004a10fc340816b0642029c315858f08d905ae0478011004a10fc0b5819506424f0c03681b683c70eec17141b7811e009400883e501f2005442d8003006e1f340db81bfa21642242df9106836f0ed41e983c92dc6325a0cac08f002205ac01286810d1e062c02081610bde17c451780592c49062e047843f2cf105ae0478025087e0d743408ebf272900560088015011e0d740b58321011e295c01280a71f66027c312806d090a20920b5c08f14ae00941f4819b06ba0c840538273013e01b40d9862b19d50056119818b002a05ac190808f032a18ac50581b703c626e20dbc08f0c5610fc34081f102aa048c35096812d8214cc1064195811e009400181950c7206dc35689e282d7023c00a818b004a00441f4819b0466000c21f868f0c3e18941dc8a0b064206dc3a186ad02d612145be82ff0bed0056047818b004a00441f4819b04660d740d98321002906ce07c81a10fc60b8200ac08f004a1a0400a8c4f037e23644d58b7c802b023c3478809004a1a040f8814b141626acc7f8211002a4b620c5c08f004a00441f4823300060d7416b868104c606cc50594b709b2125426b83211132255c02c83e9033603e40d087e3091a062c1b1870b233d06ce0478263004a00441f4819b0466000c1ae82d703661c1c35f87170e4212b419080f90342062c31581e3ae465fda0c5c18b10960d8c1d487cf0dca42c47db919f02de2b920d9c08f05ba098c012801107d2066c119800310120d7434081b30d1e12bc13b83b903c633aa13bc08f0d1e202434081f115c215ac17c97310cc6090c28a82768367023c01281a103650b760478263004a18ac312937d002e33aa131c08f004a00441f4819b0466065416e878704c50b760478195004a0fa40cd871704c715743204195811e10fc5058b7704c505ae047868102d61ab42368a9f0c8105ae047968113c65c8a008c321032a463422d82c9032a05ac16e8a9300220c7a16ec08f02d61c040128195076610fc34082dd16ee083424497f700ee564c2d5814a85bb023c0128b7c82d70654b9a808f032a00941f783ab137a08cc00183cd087e20240f882c908b6286c1be835d05ae0b742da8ae104aa0cd42a082fb0e0e1c6c5538755063e03e4bbf89570c7a05ac85290af1eca427c3728ae4866b023c0f881951012009421f82dd0b6a0fbc1d589bd0466000c1e683b308b60b2410e94b52fee16ac2d2837503661a94bbf8a950c410b768c68194829714140a542b3807a572a081c0ef020509e6950808e8463049c1478281215108964cb88231bb10656190885b0329086e227808e8347023c347861f027106560478025000620ec1fe417d8a963e04895848322390536044810c820f15747bf41039ebe1f240d9410183920652077c07d036606c413c405f80be50ba06ac0d525c2098206ac14d01aa361c10281011a3e0d745f740d581aa2da40a6869110b64ccc3bc8103046203bc3c582c9010229e419a835b06be0acc3ad8a5b06420c4c9fb806912ae329a077c14d01de03545b4913f0ab21ab405f914a8207057c0eb95ed2e461e1482e410181aa2da40a68691040a19dc68f845f0202351ca53842f1112175c95880e715224f2c1128d650332363a080c2051a3e0b2422088092c66359422997c90642329a077c14d088219fc6ff936b1b0e1d540778bef08c6240c48592b111263a8c6fd40ef829a37fc081826106ba04040778d1e820726446c340e9820605340838ec5020603545b480891a3e03bc0744107820603545b4808901ce03a60748bef0866031c08393430219040e1308459020603b40be410384c211640a68b69020630c45f7417d8112392a080c0e9256a0982074c14d01d2364c43785a71a3e1114a87964b1312361c966885b0202339a074c0e90346361a074c85b255a339a06ac0d5029a59441c38d6481ab053434882a91b0e1434b288d6508a6590410280e71d8a347a041c573104900ae92c920d0982493a00cc0190ac2020a00cc0e90b8a) (ReplayFast.packedGroup 6 0x58401595c529d209440aa86f126c60a8c3a1857f150e206c266815505721fbc1a4411f82c200acca3802b04a205840da811f150a029c154c2bb0be9047e89481b51efe19e4255911b2276047cc3885a12c8a0a8c38c90e106ea450416b870721ea1bb44ec837d15c906d61b181d130e215ec88d94710cf106ae2098457142d05860b0802b04a242340d58a852ee617d20d5d1290cf23dfc88d84ab2bbe44ec82a81ab0785058601591e504a206d407c89bf2a6e639c3e78160836b00ac128837530e206d403684b1054615ea0dac02b06ea61c415085cd070e09449d09391150e3504734857b30ce0a4a047c1f3083208840398ab508be160c2e9402b86fe00ac151855d0e2e06d2015c2a900c6023c1c1837f0aba03ac036962500550aa6047855d0551023e1bf855d011d0e0e1bf855d011e18ac1ea437f8aba61c419a843f0602186201dc03b27c90bf617e80da8473134411c85bd0b7e42ea11cc23921690db6a878ec92d4a30e2191c0db05fa1074261858685fb451c262911e812f181420e84ab225500ae05380a10056025c00180bf24a21fac92442d387520cd4550408f886e023a154c3d3137e0f52152c4ad08ba141c41d41b5836a44e20b2c091094e0a841d481b7055201242b58a970bee14542e2816480935dcc15080490122129c2914165875224742f1863080930a8402284a325d6060400c8091094e2aa472f8048812301840488165054a027404b82a105a6060497582b70e890b4e1e984530ad61574294859884bb19c4408416582ca018412e809d056e0a84b12858084bb0594030809d0542148a0b2c2bb00c104f615080bb03c20c8c09e958480c30594030862a82cb13bc150806900da024c00c864f0a45018615080bb00c201040f081650bd653842c04165872602ec04c82a108ed018605184e309f6018489681a90b720a8405d84ef039205943fe912a82cb47148e591cd02ca4192030c2a1014613ec27180bb03c20184afc825d239619fc8e6425d8cf6097491840618146018427180bb05a60bf49ac91ce859f0a84271808306fe17bc32d85030be602ec0f084fb03ea04041919585059e530c18a8705104220ea18ac36d2b050bf615084e30ffa4d6491942d38146138c27d912c80c30a84271808306fe17bc2b8865b0be613bc27d81f5020202ec33e82d323fe48c48e690bf0dde00f403091a7064656141d082cf2a1609763fd923c80c30a040308383062a097417e878b24750c5645788a30482575419f87c724790b4e15084e30be602ec34082d3062a472c3fb91d1285a473a18ac5ef0ae217cc9aa87fd24650b4e150850309c6020c1bf85ef0ae2196c32c86490be60ea427781f5020202ec1be87dd062a0b4c341867b295e542c3e3840f08b61e2a341c6e5238a472c8559193007a0a14a3987f7115e474445196050f8d1a0615084e301060dfc2f785710cb617cc27781f5020202ec191958507420b3ca85867b0cfe472a33dc7fd0cf519f615084e309f602ec8c1410187520a8419a83d30ad62a5454b85ed0202028a277c3a9054213bc1e98a952b4913be277867c8cff1fdc8e8467d8cea02ec88344ef830219d489687fd03020a8433a8045246219f483781c90bde0c0427792eb0cf519f61d482a10cea0604918804501760484beb8535146e19ee3fc92348ceb01140368ea48aa7154c41d466985125d7a327c5f30e2a19161d48aa4886f19149038437244d19160478487098247ea31ec427306918c60db81f7266d18be1d482a3027e2b1a316c56b0bd9156e151813f0ab518ae15083a90429189e1d48596811f481491284732491020e041808e840f081c04742c38586023a012c025011d1896341808e81a303440474621a6da023a30fc669011d140e281808e82eb05d40474137826e023a305d94b011d0a5614a808e8bef63fc04745ef904a023a0eac1d5011d17b6ab4808e89d313a404741398272023a1c5c38b011d0f0e1e1808e81c3038404743db87b6023a0cfc19f011d134e269808e8bcb4dbc04745dfaace023a2eec7a1011d16d6b40808e847b08f404743cf879e023a252c4a5011d0fde1fb808e88eb11d4047411f823e023a2d8d6b7011d16ae4e3808e845b08b404743018602023a114c229011d07be0f7808e842b085404745a7acca023a2d2c96d011d01c6038808e8247048c0474135826a023a1aec35d011d166e437808e8b3319d404742a98552023a2c7c92f011d161e47c808e8b0b191404745738fd2023a2b0c8b5011d156647d808e8a971e2404745418db2023a29ac85f011d14ce500808e80b3016404743a5874a023a28dc7ab011d14564d5808e8a0f169c0474085810a023a282cec5011d12b6561808e892b3b04047447988f2023a246d2c5011d1216c94808e88e35da4047446dadbe023a231d615011d1166a3b808e88a75874047444facb2023a21fd441011d107eb28808e883355040474413a83a023a1fed539011d0f4ea32808e879b516c04742238446023a1e4d445011d0f1ea0c808e87771f2c04743b5a88e023a1d9d375011d0ea6347808e870f1a8c04743818d42023a1bac61f011d0d8e316808e86bf18ac047435b8c4a023a19ac67b011d0c7e318808e86171a4404742ff8ab2023a171c6b7011d0b7635a808e84f31acc04742778d62023a131c6af011d0946356808e8467)) (q (ReplayFast.packedGroup 6 0x54dc10942a98aba0a5608882e306c60c7c14a84b1065a5dcc154432d865a0b8a154c2e3063e17d214ac2e306c6044407c832d052a4ff421a83f6852b0b8c196831f055206dc11685450a860b8c18f829505ee5dc2032c32700ca044615080910b4e129c5554065813a04441f083ad02220274032847507c207841ef8522822311d407c809d022111d604e860b013a11d41c983630a0e10d49fe821288eb027419682a906c64ff421a852088db0a8c38b8616870b0e141c1857a836754dc0d94449836e09da1efd53d0e89088e22487af169d05462f9814b1552122a09bc64d002211b2096c12d066a169c4e5883a825b03e45bd812d02a20d8c47683df107604dc979412d88fe11d411183632c7204b429b830088ff20ec23f4097812e3e0c8a384a9225911fe23f836302a20cd42d385970ad218cc2434597866a0d8c2d3847f25e654dc243d15122b6121c89b447f88ea0d8c0a8847f07c61d0a23fd2f30576079a23ac15106c60cd42f6865104f216cc3df883a844715741b1844f005658e421f4209a11206fc2e094e111a22734009411f823e04fc7f8404b841a07c402b804b032a29c410489a504450e4623a804108fe644c20c419f833e0e440638bfe833f0e4467c40178616644c050821f002e067a2c8c9e105a70dd416943458ad618bc1a2458385862acc999457f83c6313c194457da7ae5db22b8c78b063214121bccfa106f2107431141e783ce0114beb41b3a25206cc89c452d955a09da275c2a109d50a6614c85f48a430a84283c0f907ef0fdc0094503863e0a8423898e70af513be3e6820689a3062c07c44cd83c60162262c3d70af912de2e79128894b159c095839b0ce6377a24fd1290c1e44ea089c0170016128c24f86c30a52044a250cf1700ad126e0ff924288f70c2c71b43f78c76426a025c04b009e104a132d77504c90f4e04b8f8286f33db47b384c11edd0d161ba80eb05fe0dd406d42978ad60dd419a83a9152e2a540514227af8a23044d3420382f218e20d7c32908f60c9a0bcc36306ea0d7c0d781790026022404587cf166105e60bc836306be029c1ba94d723ca14b20d7c36306be029c0bc81af0af609447c6417986c60d7c10181790112022c596417982f20d7c3a182512275080e0bc835f04a20d8c0538f7e82f30d8c1af80a706ea03e40bc8003011226fc14b417982f20fac1c08e8913ed05e61b1820307de05e2101c36304060fb40cb91de8407080c24d81af0b461684199822706f2230c79d8001064e643c98686612775089e1b1835f014e100c1138287a4ba48bc2558fdc844f0dd41af8f2b23ca429c3bb420386c60d7c053800301123f720d7c35f0e8505e610c91de82e712441e44143806a44f202bc3eb043a0e04aef804f0b4614e4294817302c21b0c02b8119054215d2089c57502c100d67c28035022644bc2549148822709448b14057809e046497c98b0806b00d424083830c2a015c1288fed098609449414057870600d430e9254806b050c01a817900ae4e1c0d78203068a09fc08982872bce089c173848d2a7649fa1a2c3451cea0f5492a4345a70e46f40db8e7524d64954294824122c20d1485380f90b8243521a2ce750b720ea433185e121aa0e2411788b110fa534c3f690812a7a4a02101c1af028600d40bc8e7531ce4e84005989309d214a41e941af806a0e0c90d4143806a05e473a9121137e0ea40a184a5001a002c9c88a0d0d7e12742cb83f682f33ca477386f50689015e01a8fc31fca1bd438b80571b5e128202bc6f51bb639d4c7393a10016128c27485291fa900d673a872900ae3f0c6ed80351fc23f540bc8feb2a7a3d6c10181b70a5209049c391611f4a06bc2dc83a904ae198c08985e1129a3dc2101c6ff04061284006800b137e283431342bfa0fe0904390889f02864e4400584a4848306dc2948684835f03e485385c11ee105e601a87f71fc100d60bc85db006a577c15f84c4806b05e41ba95e71f2e1b942ed8f710bb245842e683a91bb61ca473a853f1e9a4e1c01a8fa5022608bc45788a304820cfc3f58feb292606ba0bcc47d0b4213347f54057896e022402b41438cce4dda02bc41d00ae492c0a189bf156a14e482081052029050e20e805724963c6c73a83a904ae46241488143066a15ac33185290cae1284006800b1419050e4a29387237203d480a83a90b723c6c73a81b70a52198ca6485e122c243341c4822f116221f4a69810520fa4104027810f82860dea02bce75098a0f5423884d10b720dd42ec85db2bce458486290e131a24e1c02b86e5052246b41c4822f115e22c4451887d0482534c0bc833f20ea043c4f544d19cea13141ea847d0b42497c266d1e51b7111f69cb847d096511c6150836308e24e5c23ec6bf08f913160018363054223f21eac21d070214a41ea81610b9a4e5c259801730ad12de39486112412094490f44b189e62782241c0a7057641ca239c48708e641b4838947b292e41e43fc906688ef488c92384831fe1115e1f7877707d9114e2b598b0886f494c7ee84a9245d0f5619a83810b22058217ece6d090e398a06dc0db05fa130c20e911c87071c5c151437f896e148493884c3243106d68ad81b51f19047e08f92412406130c7e7411f823e11cc2558fc6836b130c89341618c4a198c1f58278823f3fa4241921c805705840159947023e) (q (ReplayFast.packedGroup 6 0x1840318015060d01d6147828922ea55dc8b9406d80da08c414091b70b7e469a036d187230a16fc85140158122013c17f802b09fe124403081f5012629f40b280f900c609fc193832906120c3c1888a5b00da43843918015051e0b8403a8098802b059407c802b05be005404cc11b06760e92048c04f00c2015c031802b04fe079c2914061805605b417f808b07a5013e02780610922024417f809900da4cd204cc27f009e024405680610cea1c9404c40eb907608f2030c04f0122018417f83b327d2197c07582290e4a09fc015844707da0fbc194930d064d03ae027809107921dc499a40d3836e0162056c71709b655cc1e4409980c20d32048d335009e024404c87170ee2139417f80ac8133024402782ff0132139c17b80ad955a14d204cc09100c2013c17f80eb06b60262055c2250dae21941418eb2812309fc33a8061009e136c0db82ff01b2034c26c84910a62024404cd379069902461d4987d095e02ac540406d836e090c3b8991680c3013c13f806105fe06dc38b84db0dee090c2889293015a1792030c04f094e09fc048806d09ba010cb17806126fa1afc02882528123024402782ff04fe03ac24884932b42230c1d24091809e09fc26c832900a30bc417783c8809f01441c1804f270e09fc8cc8091013200ac8f299470756065c32082510e650266027838300a209fc8cc80da812309fc02891990706013c04893970966026400586bf04aa094c17882ef00f220ec1bf409184fe01448cc8383009e024401580da812309fc02891990706013c048994701b50246028827f07de0d5c1f6919900020e0c02780910c5205fc22d9520812309fc1f6938723ca060a028c383009e4e1c13f8051012200ac8f29947072e0fb40c1c183064d0246027838300a2129c13f81ad0122029a0d6c04f0706014407583a9036e0c8c13c41838032116c22b417f84fe0c9a028d38704fe54dc44f90a70132014407c40998056080a028c3791f4202642e084c1083a3f12024c0a7052e0122027c27f297a09fc33a9387009e1c74a9d952702fe002c02881831d3206b49ac84a2835b0ea424c8a110ad602ac29f41838e06579cad08a1080a3549c005953b075209fc33a938700a2121412b8dc32bd20b9c24640518a7222aca93807704fe19d49c38e9912ae090419495a308722c6c1f3404f84fe19d49c3818300a23a641ea8fa1009e227c85380f90132107422582850c1a3e62027d38704fe19d474c85390a6e14a40db83a906520b340d795a3080a28f435f840b09d2198c251834112ae09fc02781ad2cba13ac1f241ad84fe10e4ad14051830614a413f8001090a1c0c028825302f2268c1218721035a0ea4274890d299d06b655a827f270e06bc22283af0745060e13f8183035a1c0caf395a102f20e920d6d38704fe19d41a6418384fe19d49c3805d068d05fe37d8364827b02fc0e2413784a24152089c5010d150436c0194e48203192c6c380cd19cd037e37282a680c7073c012405783920092015c063063e00ac02b80df04a2651c24f40df854203e43e7831f027e004a031c31f054203e42e48057063e651a02bc31f0056018c3a182b900ae0772031c02b063e037c1288063036a0c7c238406381be0944015831f00c63e3206fc31f00560d8c150849f08fa15ea015c1d1005502667d086230b823f9c8df8283231d018e8ad84ab226d015e18f82a100ae09441c285032932127a02bc31f0bf23a247c6914500ae163c30b84c331ce456a012c02b0226024c04e809909aa00940b282ff01f2018c06f85812b3600da06fd37f26b610d4a5f817f0ffa452a031c20922150096089809d065200940158113013a02640c184d503c21d14afc858103ea0044031883b298a2074ad140638f360e9c6ee84cf01be02cc41d87df1012078c3908663042213fa012c02b0226027404c818309aa07843a28ddd036657e42c084cf004a004403e813701220404253831500c617bc041865902c60d8409e81ad037e1f7422683292b4602f4086886b11c611ac23484290e1106fea7194350f16103a0d9c113013a00ac26a81e10e8a57e42c0879b03ea024c00883072b0a1c8c13d839f074206cc1d48101062a085416782d0836700ac08984d50b0202740f087452bf20c1c39180f90366138c0df817f051e54fa0d9c113005651aa0c1c4fb2b360c0484685ef096e03e20a4c0c930862d8a089c113094e0244a9b4113802217140158113042208cc2ae816501f206cc0bf80370c3e0bf40c181e102921f8a0d9c1130aba059407c802b027e00da0c1c5290cc60d0cb6541138056134c089813f0365044e01584d3030603e2015c31f054254dc008825105320a8418f801104a2076c1b193fd28f64234a9b818101f200ac21a80128057171c5014025861611bc192802506161064033846f01fa034c185846f064e0094110801102261de441d402588320c2c110840300560834012978480570c2c23784190442004414a802b282e044c1934295861611bc04e832682270c9415682cc822334941028d8c80cb0c2c23740118022044414a84e3063e0f8407c4011852a00440328111055206dc1d683f706c6076c1c0832d27fa1f9423a95a500d61044089432d822204fc19644758aae1d3cb64863087ef044407c953707c3454489b85bf21350f7e2ce9238875b0444a9b8506865b) (ReplayFast.packedGroup 6 0x1b0cc3f406bacfe32ac09c810e80c30c2c03a40598ad60dd40d48089017e0c0c169862f1fbd012e073850480930d6c025403987ae11ac47188e1120212ec429861301120c0c0e384c7100d00d6286854e80630d7c52040298ace17fc2c4401188a617ba005c60924a10016008800b00a245140028011060626849424011800a0094a75400b800a004400280a7056e001402280a100d6249c00580292136012401885b90a36060497580350072120c8e0975f23e100e6002909b08e6477c33491b4806301240028031001600a484d90e100b251ec31c8577187e41ec01c926680b3002c1714049800a249c00580490b22577c63f80f88093002c0db85b1000a249c00580f913fe31fa01ad1d524821fe49224031800a00c415680a6806300440024029808a09fc33a80a70176028c015806b00921d0c07c806d00c1002e0028011000a249c005844f036e09e41d480588017001401589270016164402c400b800a51ec2e283931c623a24294821d070200ac4fb852b02c1001684d80350056001401886cb005212840058003002a0c0c8ad9459070604fc38c90832386490c94794671fdd00a6014846d22b500a601a80050bf200a47c640318546181a014c4c30b1d002e085909a800b00d40028729050e002c7ee84c32422479493487eb15ba499a005c0050e520a1c01a85c50e423f7426192111e2649a455d86bf0d9600ac2d097230f8218e424e81e30c4214bc2e940059fba00d484d925d000a526483d8ac10786002c917813f24d224c436587190052519c8da4005806a00ac84d85e70e2e4e1cc7391e506f646d42dc9269207e0e240188003011a08bc45880ed0009023613f80150d861d02018c0350bce479493498e70a364e1c8da93a1242200c4015909b011a06c4560822f23be1dfc45795db067e228c20d90e0806b00d421b85af011e494c92e841d1fb9023ec7383a90a36098c0db827c806b171484d808f06fe02647928fe324e212ac91c80ad24fa157429485370a724e1c01a901923760a2c11788af114608fc082918b208612142748ab4815b3f8c25592391e4a02ba04cc08f013202b42d4841d09524902056c0ad06fe02be2e282be815b37a420e8f348133023c1bf909b0132170407c83a90be6520424285cb01ea00d49c380ad0fe23fa2056c41d2322406c8e086e905b61c3a04ccff1083a4a22047c099015a156c07c808f027e49f2056c099213616fc2ad80f881330e0c2ad813f07be03e2005d3a131ce002c28d9892808f011cc6580dc811f171c2de90d280970ea4106802b0722171404780990ac2012c30b409980560e441ba8251107616341c2408f8bb6023a049c3a906b608f2048c79908a1022e22e83712b1501d60f8853908c6104c21d83430455017620c846f00e602bc07e40598b9203e2028c5230bea0944109404f825e04c457b4043824201c200ac01504fe1d0c021808b075e3e0a014c0290086013c24f402984fe1d0c00ac27f002a01441f683ef06660bfc02181b7064e0ca422d805d0052548402c865f0bca0bdc2ef4029808606dc33080290eaa36ec2a482ef034d016613f832706520b2422d83332a42031432a80ab1076293413140518086013c10d82ff04fe0164193832900ba014424880911b8601d2048c32708b60ca4526873d0e2a4edc2c1843e80eb09fc4ab80ab261a2262028c05904fe0c9c194805d00860bfc028828c80bb116c17f8043009e0c4c188827104de268c0ab8771048605cc24880d9022602442ef80270cbe097a02cc01504fe065c193832900b209fc021831300ba55ec4ab405d80860bfc18c82ef2021016613f8015032e0bfc8ed404384fe0c9c13f801500ba06dc053805900861414021801504fe029c02e81b700ea13f41e3407584fe0054033962f062201d41834043802a09fc053804309e613f403a8093007e548c1948051060d024e00a827f014e010c279805d0bca08b413f801500ba029c27985e50cbe151c6fc809109fa05e403a827307b60ca49ae984f0ee20bd4183837704e20cf49cc4043802a09fc053805d0126010c04c85470bca0ca43bc865301d502660db95110a59024e0278075002a09fc13985ad00ba029c27f8a7d2a46124407c80611bf256841d2407584fe0ca413f801500ba01d40db83c704fe005404c8093014e01740694099acba25a2049c01504fe09cc2d68075009e024c18b95451242115a049c05d01f20b5c05385191346024c021805107da0fbc870845b067e089c0d7951d0471024e02e80a709fe29f42489523048606bc393845b0fc501d613f801500ba029c279809107da0fbc03a93348123198414e85de80eb0b24199845b2612154c24a405d85fe029a021c4f5014d0056027802b002a010c17f805d09fe044c02882b480bb00ac02182ff002a09fc03a805d074901d600a827f321d01b6af3827f025a2262021c01504fe010c44c812d2bcd010e0278015005609fc3a1814b0086018c02b97d6802b01d400a827f00da024427a8742812300ac194809105ee08a42f24091836e00ac2964075809e005403a802b02261bd413f9757157901d600a806d84fe0bfc3a140158056013c00a806d02da14e40a5406d802a00ac0db827f007e018c02b802500d2165417f81f50a6a0f1c32a986f064e0ca41798a5b02364e641834061824e01d40364015809e)))) (q (q (ReplayFast.packedGroup 6 0x164c276801308f252fc11a948b0861026e10f802080d313ec2718069016600840f181a903b6026c15b80630652027c1f6843d066601e440d841481374b84010835b03c6076c0d48069021602cc0a981f90e8a160440e881b0bc61e6c0ef811b064a0ca404d819114d2400c7ff8ffb13063fe208dc21305f5042e156962e81670d6c0a980211012078c0fc8ee30362042c27d976f023607dc05985810bc60732085c02102a607e407182f703620bcc2a08d351dc60d6c0d481b3033a07943df851f0216069447a9777072a0e3c53041e5a5c207e40d486cf04c2072e30989b4836700840a981f901c60bdc179854106b606642b88095078a072c3df81b2839707e40d483e90a3e5ea20d9c1f901c600848a586131b4a03520d8c4cd0041054e0708111817e0224088814d84663e32088c1a9014e0aec05f822a81f7206c11597f30a8e094431740c5836604f2010d33f029a20ec04e81ef0041027641d8224804303146c9812b0042363404e8cad06420442062c1a9018a02fc019c089006608aa062d2e120762abc0628d8706be317c41d80fb0a962614548882f09de358a07dc0f90c121f3c07d40c5829a0bfc0a980f910761f3c062415381c2053605f822b011206a4019c83b29d63e32010c1f903ca072c0108aaf0066054c05f8059045603e41c1949f1076126a010c1cb03ca33b40d8817503ca33b406381cb060602fc044814d00b221a407c88ff0041072e0f2822d039606c63c081f901c6031c01981b1200d072e11680c71076072a116c1e519ce40ec67641cb83ca62ac0e5812b1b264c4467341cb83f206a40e5808905fe41ec023901283cb62ac955417f817e08b20a7c48f05fe0d7c0a741598f7e0b1c3a5835f091e25dc0ac83b70af255f20a4c5c505a60dd42b5814909d205fc7d681e50a520fa428d9639107505fe1ba817e847b02fc0448232844b06dc112423b836e072211cc95d147103a606a80e884673dfc118c2511f0108ae181915b0606451c128822a845f15fc39e420986ea08247c042278126089c0c0422d8112071a115c303227508a61289056844f059c09e422585fe0722042c35f0109088602484ac843f078c0e240e981d2339a019cd8d19ca2fb4019979c806b1434958937311aa20bc2e1803480d70354673401b803601aa10ec01b0af9017600d805c8437006c31840b9803602e210ac01b08a9084e00d823a8423006c4fb4171803605c20f7c01b03dd083600d82148413006c550420780360a4a101c01b082d07fe00d93c483eb006cbe041ed80365d820f3c01b2905079600d853c83c3006c3a6411d803604720efc01b268d077600d83ba83b7006c1da41d580364f5a0e8c01b27bd073e00d85f0839b006c33141c980360b720e2c01b04f106fe00d827683631d9416c41a18342199484d40678036019c034821e832f006c1908247059a5d82075cc6701d6317a04bc1f10361005e00d81b704ee14d40f9809700a214a402286633226005c2f1821e81ff03fc3c58a83206105f600d819681b705f405680da836b006c01582148367059c00241b1a61a003a0d7c7f722c906b641d84ac8357006c22441a7803614d20cbcab5214e087a05dc1870175062e17f808c830704fca7c805082a70d7c0a94181812600120bfc2d3068905e6070830282eb006c1e640239012008a0b9c24506e505b6033979882d70f741334161869218020abc33704c9054e17f8274829717fc252414986ea0b5209cc3eb079d04c62678b7c80c7018ca8d412d899e33aa06fc29101bd015e02b984e824f0d6c558411b80c625ba012c02503bd044e0f18df0821f1e741d3410b86ea18b2082c02b078d02ee01580ba81fb1f8c4ef801281af006c0f880d681eb006c98281f1188e34fc06bc45d278a11ec22c818f01ae06aa076c16708f5012e4c882052cc62e340258bbe81d71d84b2983f1275d03664878855257a262441a80d907e2574c5fa40d990124dcc4a7853b027621544c4890f118a146441788352d3208149e587cd08120fc41fc8b8d177e03e420f820703e6000c5f7930d179e10341a940af8a3210ac707931712fe1cc44738e910006107c3849879173502960528c1d177d0046246847906ea125c26b9449002102760438148803703ac00d84290752134200dc0eb015e0c2c06c83a9003600ac07c86530c8e19443e78175105e153425e85fd130a26244c5809d04c2215420080f518ce317c17f81d5091e03b445440f583d619dc28680350b7621c2076c7790a6503ae057830b01b20ea400d802b01f22e343e7844d2f924d440ba98e117060c0c2fe8b892682054a06cc3a90a1102ee01281e4815f02bc07680ba815f02ec0578ebd25d202ea069d5bb2df20862010c1ff004102ee05d83a901f21f3c185801326b6034c58c860902ea0e1c8b440d383163ab40b540bb875203e43e7830b01762c643048175070e0e04062d26926b6499205dc3a901f25a9c4c688e706163a44001885b049902de38b9573277e0b1a057c3a9067102b6270838280171f3c00540a38a3231545c685630aaa19dcb1c87551522236cb1b4099887a20240f69632812b4cfc6b182051a2602541f8804b0bad0256025964a811f5d646484077812a01dc0a5408d805618e203ac0f92e4a17ec5ee406d86660c2c22e92c702f207340f993d90c6a02dc331811d2806) (q (ReplayFast.packedGroup 6 0xa401880c91c52223425d8919038e11443d487f9005a16d48a386cf04a241ca018d2e1002203e4010801f01aa21e44048c5f1a8a07cc0184029802203e4010801f01aa21e40058111101213ec02681f300523514018c05330b6059c6b1955500464c3407382c125a63472014c00b022213f400f801101f2182406480770059007e00880f90c12002c00f8035005a01ec01f8584803f4b84064800b00fa004407c860903f24cfc2b1801f1a8a0f4409481c71f1e220200fc01101f21f3c010933f02220d7c0058609005201040a2801f0fc6374c5bf8d62803f07cc00f402980421efc0f9933f02220d7c005801101f218242ee81350aca15bc02289231ac6007e22e833302da2982005c01101f2007c571801f006e044400880f9004200a4005933300621ea404880d4801700a400f803503e6044400880f90042202400580c900ae004407c87cf0c12004c9ad914a80170084014801f006a00dc088801101f218240168069001501de00880f90c1200840fc81a901aa1b3c4da406980421104088801101f207e40d4835f01aa1b3c09580910f5204dc2da405786be035443c8c0730b635144448d63261a4ac412d8d1c8017002c02b80768017008400880f9022200d40f98029101203f4005845d148e15b41744029802203e430481f900520176071808f005b400c8078251200100a600f80370222004407c860905fe00b4339812b0ace301c444888d123e2464014848102aa129c370402d822200dc0188035002203e4304802d00ba1f3c6a383d101da18fa018c2ff00610176010843d022200d40088809005a01a4194402d802203f200fc429006a00dc088801101f200840f1801f05fe00b43bc8079017a02040aa80f100b90206088801101f20084240848f0296035203cc02126661ea46ff811108520fc400880f9029e0354339812b2d4100b60888433085210bc21183f307e200d400880f9004220246659673005a261c64188cf0daa3364034c0630649007e2198429085e108c1f983f1006a07cc00880f90c12008440481e3029a021c00f866b1a8a3294b398245130e233c36a8d6308ba0ccc1a78099021e02e200fc0c9006a00dc088801101f2008402b8b7b006a004407c845d08f611640b380e700a6007a02bc60903f206a41af900300f6038c771845d08f607d403c8b73010100d69708111002203e43048021101207e402b826106be05d47368035085e10a42198c4701fe317c613930d014500d6970811100ae09840ba801101f22b8c97081eb18be19dc01a88891bf5015e970801101f2182409588790dfa311c3e788d700a631540b38057180e222444692b109760db4c0981e91829015e970801101f221e437e8c4711ae31541998021087a04ac33983f1086600b4b508c27182a1ea40b940378222004407c860903f2015c17f84f7006e020c03b806881074b8400880f90c1207e413081e50dfa158c8014077802203e43048e6d02220bfc01081f9035201ec22e807708b2057c07390570256007a03dc7e303b2025203bc80908ba008c98682cb03d900de088805709da13dc17f801101f2182401081a905f200dc499807702261dbc39b83ef0432445a03bc1f901c6023c80c40378222015c27b82ff002203e430481f9006e01a6071808f200500de00880f90c12015c1188087022213b42c3802109ee15dc05682ff05ae0b0c15990e3055e52fc01b82f105de026a031c16b03d1014e3e7931b00a624941f896ee80af015c08881a709e2062489f4057a5c2044402b81dd04c21bf402640578ae244fa00fc01101f2008400f8dbf1b0d007e33b801f253a01aa026d2e103f206a42b18261200204ac3679054802300440448153020e004402c80bf02a607e40d4810d009a04ac11581a902a600442c880a700b200841c182bd01d215741eb8160809b157482a401186b600840268011024e08bc15d82b902050046026835b004220240f181f9035200440df84e30bee17bc041865d00ae512c15b806301e60ca2008c01106b6013410e831a80230d6c0268153004220240f181f9035206c40dc806900ee0c6c18b8313061a01ec1a5809f0e8a0d64008815e813f0e2c4e2940d1916078203bc0e305ee147cb1c86ce80d31e2c18d404d80421334059835b02a601a40268329011e01dc15c90031e9606f47fd407782a6023c1ad802103c601dc0e2881b0abe400a047c1f90192031c0a383fe80ef0d6c03b8079813e1d1203bc35b004206a403b82c72d9a31ea03bc35b0042078c0e28153101207e40d4881d00f237741b5817b00ee322c1ca838f069602e203cc02103c6071440e815303f202dc3df81cb0201013603480b306b6054c01081e303f206a4220808f0a82026c04f9509009a02dc03c83690642096408d878b053617842f18726816f4b840a980211012078c0d483e92d9a5c941ca838f27c22bcc05c812b0ad60982026c11506d6013204fc581034a12d41c5409b804211042a081e303f206a404d81a5022a027c026c15b0912322c026811a813f11042a0836f0f6e096439b95a281370ae403c8b24811f01a4059835b02a600840fc81a90eea1dbc04d881b011e027c0918b2505720fb41c7877513da02dc28a810a824745540d7914a8217206c17894ed05d6110440493d9030a600c006834b040e0e342f083ed0572048a04fc35b0e8a) (ReplayFast.packedGroup 6 0x5b340248550806b06a48a691130c120fa40cc80f8806326bc3d8805519fd00be0068001001220ec01782210ac212b40c587808047003400081a90022008c02480310067034421d85ab0ed6118a018c00d0046012407c8001002203440b380090f0200bc10089ae805f002407b4023801a00240d64011801a002400881ad00920232008c00d00120bfc41d8560801b0004005813b001a0f5c23588dd11be238c95892bd12aa00443b193ef0f2a1facb524011801a0f5c000800908d6238c4358111064a117c0088459034e039c0cf810880230004006811106b6186c07c400d801600040048bef001604ec9608bf48003002400683d70002030c09e816710760012000c00d0002002441d809300390036008800b17de184c00480010352027401940018012002c008800d07ae008c6028613000200e41ad802990764542011c9bb17f64c0c707400d8012002c0088bef17da2fd43d6876104ba25ec4aa8b43173a0c84052400181f200440f980090016008c22e847b08b2063c01487c53052371c21c833300020034ac3834f07324efcad19417005e02aca90402f973a2e840578ba4801b00440d486cf02ba568c0068196805311ec0b3845d03fe182400881a9005210e4199802f07ba0e64000803129d9000621c800104960852018c3b10872002400581a902421b3c2db83670386568c25d8a872ae623841a6846b173900be199977504d100a600880090016088c41d916c804700a4008c00906ba20ecb4a4009801210f401180310ae6004402484f88023008c0088a0b0062002421e85730c865cd401a8071028200bc01f81f11012078c1fe803701f20104bfb811d1412452a020c7e3083207540098073097100de1fe8071028200bc0678ac914b200dc2ae403f819e17e430480bf01f22b2452c8037895e04940938644806b008c018859b064900c697098550022317c130866f0062309c08b80cb0a4a1e42018d2e130aa004401180311872202404b8c550fa20c842a64031a5c2081462f40238022002c010d855002b2fb406c804a80134b8400581a900120984309801502be2e2402790550452418a00ac01103e220240f181a90c8646340968d23316604641dc851703990026004859b026204b46558418801361540058bef179e184c00440118016004400a8023004200c405f803517de2f3c004c0090f6201d201ac0bf03520f5c75680f92e4a0fa453b8251221100c607081a701f217e47568009801606a45f78bcf081a1f3c1e887b100120fc44694023a5c200540058b8d04c200e475682ff099a03e2010c43d002a20240108031006a117423d802307ba0ccc22c84df016a060c4c981ec806b202400a8021006202fc21e8011035200a401a805b00ce02848fa822b01f60af41244035847a0042018c089001606a4053803107da0ef47bc403183e611741999520804307cc00a880901c200a422e833300425482016c0210666008c23d81a701c20bfc21e880903c601b42498827080e206c2a34029801617a4494402181c207cc21e880903c6117423d802300c61164a54817102d21de4b9c401f8ef6220200ac443002a0f5c23588e109763ab407c819501c204840bf401d9d5a03e200ac32b25c206a41308613002a03e400e87a9003e232462a401f803e05e43c9401fa5c200743d4894f12a64ac4429882f2a1e1f3461c80e12e6a1e0c1818193100e0ec4069401da5c227f49998755184e1e44b29895107f60fc40e94015a5c2616c10593cb18aa26244aa80150f522f244fe4015a5c24f2c4c3885302ce1f3c2a681bb188e07a407f401183fa4b84008800b171a2fbc00a83b107b20f441e28b9d179e2f7410b86210f6e11741a8826d2dae26dc0b3820b01f10056008800b17de184c404801d03ae10f410b86210f6e1ea43aa8015173a007c0498303100e35543ca401fa5c2002c5f78613171a03e4c2d898117ba2efc1ee8063011a47a200ed2e1001600446ff8b8d02762fbc3098809003a10f410b86210f6e1ea400a83510bf62e745ee83dd04da26dc04591e9011a05ac192401da5c2002c5f78b8d03522f3c0af842d0f6241ac00483e901f206640c040119bfe07f421383d71d5a60d407c88e10976089a005d33f003e002c03e8111002203e43048021003a00a41e8842f025221e40e38883111607ec09980bd006e01aa00ec1a903f200840f188090022002c00f843d022200d40f980f90c12010401f801d006200b201fc1f90042004407c86090222002c00f8035008200c499980d50f5209ac1cd401d807e55ac02380dd003a144c10d80b104065b242ba842103a2055c158986480830bfc1af8085091e05644bb87bf029e008c5c081351ba6555c07240318042044400f80bd006200de0a780848063031c05e8021087a044400f82ff0016004407c8809035200d40188ce70256014cc2d816719b21174aaa802302da039c160831d25a6330c03185b720ed00c600f801101f20084999803101a900a600f8111002203e401081751a8e00a405e80c719964ccc018c7a900f20242014d2e1001600a401f8c47003e01f400880f90c1200840fc81a91a8e075c1cd888d097624640e381c108a2066c0b387a92aaa4ccca1c4029802203e4304802c803f004407c860903f2017400880f91b7e007c0108441001601f400880f90c1207e40d480d50256))) (q (ReplayFast.packedGroup 5 0x4fc032850501ce001407c87cf24c5001600081f30056000c0db85c5033217442858b6b0002083c5ae400180020cd40d4800d017e0224002820901f1001600280090016003a002c009001a022405f8005000206a41c88011107615742b04011a60a110c2b9819b07d23eac7d6825113c50036002800103520d7c0069305095a0a9441d819b07d221cc2cd80f90f1618248f1400f9d5a0052006c00b004200260048175000100260028001035202242e2800d001e00241c882210ac212b40be806101ae277c08f4009801e022405f800b00120f645ce822b05760532007c00d011202fc00281f3000206a41eb814901f2007c062400d8352000405f800503e6022400683d702920072006c83b0b8a0014000800b065600241d883d907a20f145ce8bcf17ba10f4b1c87bf0666232cb4487552eea009cab689c9177d0026000805901f21f3c28e8602800b4b84000800502ea016431b4005a5c2615462f800500162e34000800908ce311c006800f110d00369708c5f184e045c21696530f220fec11c895080134b84c2a800b171a000498292e101f26154002880900162e3462383d1135a315400480971872231c4c04009a5c21f3c62f8c27022e10b40048985105d00264ae823714710016970985501d64b8441d985518ce002c5c680010352021405f80890b8a016400280f90342059c01d820106fa03d47f14001a5c2002c004800104c2004400692e107ae184c23588df257a382c5cc804325c210ec1eb846b11c212ec088833f3026070c0e38c1f02ce008c1ee82b9053e0aac62d816f01f20d6c8a3872b08c643dc87180bd01be1ae445092e700bd008e88480ef04a2445a006c0010012003497080ea80234b84006800104c2002403780eb25c2184c1eb80230cde38cc629846b025e04442ea88df08ca070c3e6891702ce327c2c580f90aca0d6c0e7400da5c20024000800d00de1464130801100474b841eb861308d6118408888df11c225744628917257a12ec4298e0b100e2874629872b0e5a04bc48a82c5084a0d540e3832f06625f1401e807f11d623cc42289ef109e03049f34011a5c20024000800d00de1f14130861318ce311c3388ad907a219b407c830305fe0d6c927400da5c200041308009001600440068b9913762e32006c85b00190046970800d0002002c1eb8846801b4b8400082610012002c006813b173213145c6400d801a4b8400082610c260024014400d801220ec21d82e5047607c417f8251011a001423190870271000600481a900020034008883b04421584256808d05fe00ca008c023001a000400481a90f8a00bc00880d1135e0f440189113006a) (q (ReplayFast.packedGroup 4 0x1417f800f01f212f43e7817d0992001c00282ff001e05f42e2813f002d003e003800505fe0c0cb92800107824c3c5ae400d801a001417f8393045500360038001000a0bfc25e84bf01f20594169839116124cfc5b4400b800a0bfc181883b0d1a456a002c007000200140d5835b00161f8c22e935b036e041407c835f0392169441d8167073a082c01691db16d20f2c5aa400b8016004a004c1f3000f4b84003800d001e0bfc3e780f90fa2002401584cf0f9a004462a8b8d18be03ac0c681eb019a081440481e7039e309c61c80a904c215942878a9a8023167c226800707461fcc235400fa5c2002426780070fa21f3c07c801918aa4cfc5c540098002003400182ff00110036003800b800a156419c400780024b840038b19099e2e34006800b18bd003600682ff06064d42006c00125c2001c0da8b18801715340668205184e0c8461c400782ee11344188989259a0004970844d30be11a4214800700062c4c42d8af6800f4b84226846908520fd423583bf198e133c31e8b2117122e2c0038305170d001610680050606002c2b89256801700ac004c30300110016000802b000a0a8c38c8707293e04fc001874324c646bc9328325055e53ac3e8883b05ae1de48708fd705da050a002c02b06060014004c00125c20f0458c4005a93e) (ReplayFast.packedGroup 3 0x400983268003000c00083e30021000e0028015000e000c0b18015001a1714007800b0012001c0d14005801e00040028024800f003c2658006802b003465580138016000456980068023002c00380bb0001003e0058001030e001a006c00b00025c6c003400b89f2000420f8006800b00ac0004003899e00060028001000500160038009000a0bfc2e2800b04a2003407c808d02fa0844028813f0f9e0e4c23b400d801600ac007400b800e0024005800505fe17140068011083e004c00a971b030e093c56984eb0ab6006c0a84015800e001417f80f902fa149a009c00d000a0bfc06d4011800e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36304 : (runProg 6 (evenMask 217) (s36304,get4 s36304 0) p36304).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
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
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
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
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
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
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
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
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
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
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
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
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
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
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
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
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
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
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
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
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5950 := (m.poolC false [63] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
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
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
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
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [12] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [12] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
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
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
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
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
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
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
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
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h16 h39 h56 h60 h63 h64 h72 h80 h88 h96 h103 h120 h124 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u40 := (R u56 (R u39 (R u8 Z2040 8) 39) 56)
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u39 Z2396 39) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u55 := (R u63 (R u56 (R u39 Z2795 39) 56) 63)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s36304 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R u60 Z3074 60) u64 64),(R (R (R Z6938 u16 16) u40 40) u80 80),(R u1 Z5 1)⟩,⟨(R Z695 u16 16),Z4202,Z7739,(R Z695 u16 16)⟩,⟨(R (R u29 Z1483 29) u61 61),Z5172,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨Z2247,Z6096,Z2247,Z2247⟩⟩,⟨⟨(R u8 Z147 8),Z3432,Z7278,(R u8 Z147 8)⟩,⟨Z991,(R Z4470 u96 96),Z7834,Z991⟩,⟨Z1712,Z5314,Z1712,Z1712⟩,⟨(R u109 Z2359 109),(R (R Z6341 u16 16) u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3656,(R (R Z7421 u16 16) u80 80),(R (R Z351 u72 72) u103 103)⟩,⟨(R Z1169 u24 24),Z4909,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1866,Z5494,Z1866,Z1866⟩,⟨(R u113 Z2557 113),Z6592,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z542,Z3880,Z7519,Z542⟩,⟨Z1365,Z5049,Z1365,Z1365⟩,⟨Z2152,(R Z5711 u96 96),Z2152,Z2152⟩,⟨(R Z2784 u120 120),(R (R Z6786 u16 16) u80 80),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3199,(R (R Z7069 u16 16) u80 80),(R u65 Z30 65)⟩,⟨(R Z773 u80 80),Z4247,(R Z7767 u64 64),(R Z773 u80 80)⟩,⟨(R u93 Z1499 93),Z5208,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2270,Z6192,Z2270,Z2270⟩⟩,⟨⟨(R Z189 u72 72),Z3488,Z7313,(R Z189 u72 72)⟩,⟨(R u88 Z1021 88),(R Z4527 u96 96),(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨Z1761,Z5361,Z1761,Z1761⟩,⟨Z2466,Z6406,Z2466,Z2466⟩⟩,⟨⟨Z459,Z3719,(R (R Z7448 u16 16) u80 80),Z459⟩,⟨(R u88 Z1228 88),Z4932,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R Z1946 u40 40),(R Z5536 u96 96),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u113 Z2615 113),Z6644,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z561,Z4066,(R Z7587 u64 64),Z561⟩,⟨Z1404,Z5079,Z1404,Z1404⟩,⟨Z2176,Z5800,Z2176,Z2176⟩,⟨(R u113 Z2933 113),Z6811,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R (R Z3315 u96 96) u120 120) u124 124) u127 127),Z7153,(R u65 Z63 65)⟩,⟨Z907,Z4345,(R Z7786 u64 64),Z907⟩,⟨(R u93 Z1535 93),Z5230,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2299 45),Z6268,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨(R u8 Z250 8),Z3540,(R Z7369 u64 64),(R u8 Z250 8)⟩,⟨Z1042,Z4571,Z1042,Z1042⟩,⟨Z1821,Z5419,Z1821,Z1821⟩,⟨(R u113 Z2507 113),Z6496,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z491,Z3763,(R (R (R Z7465 u16 16) u40 40) u80 80),Z491⟩,⟨Z1309,Z4964,Z1309,Z1309⟩,⟨Z1969,Z5593,Z1969,Z1969⟩,⟨(R Z2678 u124 124),(R Z6696 u55 55),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R Z587 u16 16),Z4103,(R Z7622 u64 64),(R Z587 u16 16)⟩,⟨Z1421,Z5105,Z1421,Z1421⟩,⟨Z2199,Z5976,Z2199,Z2199⟩,⟨(R Z2993 u124 124),Z6842,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3357,(R (R Z7200 u16 16) u80 80),(R u1 Z102 1)⟩,⟨Z959,(R Z4426 u96 96),(R (R Z7811 u40 40) u64 64),Z959⟩,⟨(R (R Z1604 u96 96) u127 127),(R Z5261 u96 96),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R u109 Z2326 109),(R (R Z6313 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R Z296 u72 72),Z3616,(R (R (R Z7403 u16 16) u40 40) u80 80),(R Z296 u72 72)⟩,⟨(R Z1118 u24 24),Z4652,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1850,Z5452,Z1850,Z1850⟩,⟨(R u49 Z2524 49),Z6544,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z509,Z3854,(R (R Z7481 u16 16) u80 80),Z509⟩,⟨Z1343,Z4993,Z1343,Z1343⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),(R Z5653 u96 96),(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,⟨(R u56 Z2748 56),Z6765,(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨(R Z614 u80 80),(R Z4148 u96 96),Z7712,(R Z614 u80 80)⟩,⟨Z1447,Z5129,Z1447,Z1447⟩,⟨Z2230,Z6018,Z2230,Z2230⟩,⟨(R (R Z3047 u124 124) u127 127),Z6864,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u109 (R u93 Z3141 93) 109),(R (R (R Z6942 u16 16) u55 55) u80 80),(R u1 Z18 1)⟩,⟨(R Z719 u80 80),(R Z4210 u96 96),(R Z7743 u40 40),(R Z719 u80 80)⟩,⟨(R u93 Z1487 93),Z5181,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u60 Z2252 60),Z6126,(R u60 Z2252 60),(R u60 Z2252 60)⟩⟩,⟨⟨(R u8 Z159 8),Z3451,(R (R Z7296 u16 16) u80 80),(R u8 Z159 8)⟩,⟨Z998,Z4492,(R Z7842 u64 64),Z998⟩,⟨Z1735,Z5330,Z1735,Z1735⟩,⟨(R u109 Z2363 109),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨(R (R (R (R u8 Z377 8) u16 16) u24 24) u40 40),Z3677,(R (R (R Z7436 u16 16) u40 40) u80 80),(R (R (R (R u8 Z377 8) u16 16) u24 24) u40 40)⟩,⟨(R u88 Z1175 88),Z4914,(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1870,(R Z5510 u96 96),Z1870,Z1870⟩,⟨(R u49 Z2578 49),(R Z6604 u40 40),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z546,Z3884,Z7547,Z546⟩,⟨Z1380,Z5060,Z1380,Z1380⟩,⟨Z2158,(R Z5719 u96 96),Z2158,Z2158⟩,⟨(R (R Z2836 u103 103) u120 120),(R (R Z6790 u16 16) u80 80),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩⟩,⟨⟨⟨Z35,Z3207,(R (R (R Z7074 u16 16) u40 40) u80 80),Z35⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4272 u96 96),(R (R Z7772 u40 40) u55 55),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1503 29),Z5212,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2277,Z6212,Z2277,Z2277⟩⟩,⟨⟨(R Z193 u72 72),Z3495,Z7326,(R Z193 u72 72)⟩,⟨Z1025,(R Z4532 u96 96),Z1025,Z1025⟩,⟨(R u39 Z1770 39),(R Z5367 u96 96),(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨Z2473,Z6414,Z2473,Z2473⟩⟩,⟨⟨Z471,Z3733,(R (R (R Z7453 u16 16) u40 40) u80 80),Z471⟩,⟨(R (R (R u88 (R Z1253 u72 72) 88) u96 96) u120 120),Z4940,(R (R (R u88 (R Z1253 u72 72) 88) u96 96) u120 120),(R (R (R u88 (R Z1253 u72 72) 88) u96 96) u120 120)⟩,⟨Z1951,Z5545,Z1951,Z1951⟩,⟨Z2628,Z6656,Z2628,Z2628⟩⟩,⟨⟨Z565,Z4075,(R Z7605 u40 40),Z565⟩,⟨Z1409,Z5089,Z1409,Z1409⟩,⟨Z2180,Z5845,Z2180,Z2180⟩,⟨Z2946,(R Z6817 u64 64),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3319,Z7177,(R u65 Z67 65)⟩,⟨Z923,Z4351,(R Z7797 u40 40),Z923⟩,⟨(R u29 Z1555 29),Z5237,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2314 109),Z6284,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨(R u8 Z262 8),Z3569,(R (R Z7376 u40 40) u64 64),(R u8 Z262 8)⟩,⟨(R u93 Z1070 93),Z4584,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1828,Z5429,Z1828,Z1828⟩,⟨(R u113 Z2511 113),Z6510,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z497,Z3810,(R (R Z7469 u16 16) u80 80),Z497⟩,⟨Z1322,Z4972,Z1322,Z1322⟩,⟨Z1974,(R Z5602 u96 96),Z1974,Z1974⟩,⟨(R u113 Z2713 113),(R Z6712 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z593,Z4116,(R Z7697 u40 40),Z593⟩,⟨Z1425,Z5110,Z1425,Z1425⟩,⟨(R Z2210 u47 47),Z5988,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z2997,(R Z6848 u40 40),Z2997,Z2997⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3394,Z7241,(R u65 Z116 65)⟩,⟨Z968,Z4436,(R (R Z7817 u40 40) u64 64),Z968⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5268,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u45 Z2331 45),(R (R (R Z6318 u16 16) u40 40) u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R u8 Z305 8),Z3620,(R (R (R Z7407 u16 16) u55 55) u80 80),(R u8 Z305 8)⟩,⟨(R u88 Z1124 88),Z4668,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1854,(R Z5458 u96 96),Z1854,Z1854⟩,⟨(R u49 Z2529 49),(R Z6556 u55 55),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z518,Z3861,(R (R (R (R Z7485 u16 16) u55 55) u64 64) u80 80),Z518⟩,⟨Z1348,(R Z5005 u96 96),Z1348,Z1348⟩,⟨(R u45 Z2090 45),(R Z5658 u96 96),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z2754,Z6770,Z2754,Z2754⟩⟩,⟨⟨Z618,Z4162,(R Z7717 u64 64),Z618⟩,⟨(R (R Z1462 u96 96) u124 124),Z5136,(R (R Z1462 u96 96) u124 124),(R (R Z1462 u96 96) u124 124)⟩,⟨Z2234,(R Z6026 u64 64),Z2234,Z2234⟩,⟨(R Z3051 u127 127),(R Z6873 u64 64),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z3179 u61 61) u64 64),(R Z6984 u40 40),(R u65 Z22 65)⟩,⟨Z724,Z4218,(R (R Z7747 u40 40) u64 64),Z724⟩,⟨(R u93 Z1491 93),Z5195,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u60 Z2256 60),Z6142,(R u60 Z2256 60),(R u60 Z2256 60)⟩⟩,⟨⟨Z175,Z3456,(R (R Z7301 u16 16) u80 80),Z175⟩,⟨Z1005,(R Z4513 u96 96),(R Z7852 u64 64),Z1005⟩,⟨Z1750,Z5342,Z1750,Z1750⟩,⟨(R u109 Z2412 109),Z6358,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R u1 Z408 1),Z3684,(R (R (R Z7440 u16 16) u55 55) u80 80),(R u1 Z408 1)⟩,⟨(R u88 Z1180 88),Z4921,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨(R u109 Z1905 109),Z5519,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2591 49),(R Z6624 u40 40),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z551,Z3946,(R Z7556 u64 64),Z551⟩,⟨Z1390,Z5064,Z1390,Z1390⟩,⟨Z2164,(R Z5733 u96 96),Z2164,Z2164⟩,⟨(R (R u56 (R (R (R Z2864 u24 24) u40 40) u55 55) 56) u64 64),Z6795,(R (R u56 (R (R (R Z2864 u24 24) u40 40) u55 55) 56) u64 64),(R (R u56 (R (R (R Z2864 u24 24) u40 40) u55 55) 56) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64),(R (R (R Z7078 u16 16) u55 55) u80 80),(R u1 Z39 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4306,Z7776,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1507 29),Z5217,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2286,Z6228,Z2286,Z2286⟩⟩,⟨⟨(R u65 Z226 65),Z3503,Z7351,(R u65 Z226 65)⟩,⟨Z1029,(R Z4546 u96 96),Z1029,Z1029⟩,⟨Z1811,Z5375,Z1811,Z1811⟩,⟨(R Z2483 u80 80),Z6426,(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨Z478,Z3739,(R (R (R Z7457 u16 16) u55 55) u80 80),Z478⟩,⟨(R u29 Z1261 29),Z4946,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z1957,Z5557,Z1957,Z1957⟩,⟨(R u60 (R u56 Z2646 56) 60),Z6666,(R u60 (R u56 Z2646 56) 60),(R u60 (R u56 Z2646 56) 60)⟩⟩,⟨⟨Z573,Z4083,(R Z7609 u40 40),Z573⟩,⟨Z1413,Z5093,Z1413,Z1413⟩,⟨Z2185,Z5958,Z2185,Z2185⟩,⟨(R u60 Z2962 60),Z6834,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3331,(R (R Z7191 u16 16) u80 80),(R u65 Z71 65)⟩,⟨Z931,(R Z4378 u96 96),(R Z7801 u40 40),Z931⟩,⟨(R u29 Z1565 29),Z5242,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2318 109),(R (R Z6294 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z282,Z3585,Z7381,Z282⟩,⟨(R u93 Z1083 93),Z4600,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1838,Z5436,Z1838,Z1838⟩,⟨(R u113 Z2515 113),(R Z6520 u55 55),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z501,Z3827,(R (R (R Z7473 u16 16) u64 64) u80 80),Z501⟩,⟨Z1329,Z4979,Z1329,Z1329⟩,⟨(R (R (R u39 Z1999 39) u40 40) u47 47),Z5618,(R (R (R u39 Z1999 39) u40 40) u47 47),(R (R (R u39 Z1999 39) u40 40) u47 47)⟩,⟨(R u113 Z2726 113),(R Z6744 u55 55),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z600,Z4130,Z7702,Z600⟩,⟨(R u60 Z1429 60),Z5117,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2219,(R Z5998 u40 40),Z2219,Z2219⟩,⟨(R u63 (R u60 Z3006 60) 63),(R Z6856 u40 40),(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3410,(R Z7265 u40 40),(R u65 Z126 65)⟩,⟨Z980,Z4447,(R Z7822 u64 64),Z980⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5283,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u45 Z2335 45),(R (R Z6326 u16 16) u80 80),(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨(R u39 Z316 39),Z3639,(R (R Z7412 u16 16) u80 80),(R u39 Z316 39)⟩,⟨(R u88 Z1134 88),Z4687,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1858,Z5471,Z1858,Z1858⟩,⟨(R u113 Z2549 113),Z6564,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z531,Z3868,Z7490,Z531⟩,⟨Z1354,Z5014,Z1354,Z1354⟩,⟨(R u109 Z2121 109),Z5667,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2770,Z6774,Z2770,Z2770⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4168,(R Z7722 u64 64),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1468 29),(R Z5142 u96 96),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2238,Z6052,Z2238,Z2238⟩,⟨(R u60 Z3060 60),(R Z6883 u64 64),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3183 u61 61),(R Z7021 u64 64),(R u65 Z26 65)⟩,⟨(R Z750 u47 47),Z4232,(R Z7753 u64 64),(R Z750 u47 47)⟩,⟨(R u93 Z1495 93),Z5201,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u60 Z2261 60),(R (R Z6174 u16 16) u80 80),(R u60 Z2261 60),(R u60 Z2261 60)⟩⟩,⟨⟨Z182,Z3463,(R (R Z7305 u16 16) u80 80),Z182⟩,⟨(R u88 Z1016 88),(R Z4518 u96 96),(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z1755,(R Z5352 u96 96),Z1755,Z1755⟩,⟨(R (R (R Z2457 u16 16) u40 40) u47 47),Z6378,(R (R (R Z2457 u16 16) u40 40) u47 47),(R (R (R Z2457 u16 16) u40 40) u47 47)⟩⟩,⟨⟨(R u65 Z441 65),Z3710,(R (R Z7444 u16 16) u80 80),(R u65 Z441 65)⟩,⟨(R u88 Z1184 88),(R Z4926 u96 96),(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z1924,Z5527,Z1924,Z1924⟩,⟨(R u113 Z2605 113),Z6632,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z557,Z4055,Z7582,Z557⟩,⟨Z1394,Z5071,Z1394,Z1394⟩,⟨Z2171,(R Z5745 u96 96),Z2171,Z2171⟩,⟨(R Z2916 u61 61),Z6804,(R Z2916 u61 61),(R Z2916 u61 61)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z3311 u120 120) u124 124) u127 127),(R Z7120 u40 40),(R u1 Z43 1)⟩,⟨Z894,(R Z4326 u96 96),(R Z7781 u64 64),Z894⟩,⟨(R u93 Z1531 93),(R Z5224 u96 96),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R Z2292 u124 124),Z6252,(R Z2292 u124 124),(R Z2292 u124 124)⟩⟩,⟨⟨(R u65 Z239 65),Z3527,Z7355,(R u65 Z239 65)⟩,⟨(R u88 Z1033 88),Z4563,(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨Z1815,Z5401,Z1815,Z1815⟩,⟨(R Z2487 u80 80),Z6440,(R Z2487 u80 80),(R Z2487 u80 80)⟩⟩,⟨⟨Z484,Z3759,(R (R (R Z7461 u16 16) u40 40) u80 80),Z484⟩,⟨(R u93 Z1292 93),Z4954,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1963,Z5572,Z1963,Z1963⟩,⟨Z2670,(R Z6676 u55 55),Z2670,Z2670⟩⟩,⟨⟨Z580,Z4095,Z7613,Z580⟩,⟨(R u60 Z1417 60),Z5100,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2189,Z5968,Z2189,Z2189⟩,⟨Z2982,(R Z6838 u64 64),Z2982,Z2982⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3339,(R (R Z7196 u16 16) u80 80),(R u1 Z91 1)⟩,⟨Z936,Z4414,(R Z7805 u40 40),Z936⟩,⟨(R u63 (R u29 Z1569 29) 63),Z5253,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u109 Z2322 109),(R (R Z6308 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z292,Z3596,(R (R Z7398 u16 16) u80 80),Z292⟩,⟨Z1102,Z4615,Z1102,Z1102⟩,⟨Z1846,(R Z5443 u96 96),Z1846,Z1846⟩,⟨(R u113 Z2519 113),Z6534,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z505,Z3831,(R (R Z7477 u16 16) u80 80),Z505⟩,⟨Z1336,Z4986,Z1336,Z1336⟩,⟨Z2067,Z5632,Z2067,Z2067⟩,⟨(R u56 Z2738 56),Z6757,(R u56 Z2738 56),(R u56 Z2738 56)⟩⟩,⟨⟨Z607,Z4142,(R Z7706 u40 40),Z607⟩,⟨(R u60 Z1433 60),Z5122,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨Z2223,Z6008,Z2223,Z2223⟩,⟨(R u63 Z3018 63),(R Z6860 u40 40),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3422,(R Z7269 u40 40),(R u65 Z130 65)⟩,⟨Z985,Z4452,Z7830,Z985⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5298,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u45 Z2339 45),(R (R (R Z6334 u16 16) u55 55) u80 80),(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨(R Z347 u72 72),Z3647,(R (R Z7417 u16 16) u80 80),(R Z347 u72 72)⟩,⟨Z1140,Z4905,Z1140,Z1140⟩,⟨Z1862,Z5479,Z1862,Z1862⟩,⟨(R u113 Z2553 113),Z6576,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z536,Z3876,Z7496,Z536⟩,⟨Z1358,Z5027,Z1358,Z1358⟩,⟨Z2144,Z5693,Z2144,Z2144⟩,⟨Z2780,(R (R Z6782 u16 16) u80 80),Z2780,Z2780⟩⟩,⟨⟨Z671,Z4184,(R Z7732 u64 64),Z671⟩,⟨(R u29 Z1473 29),Z5152,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2242,Z6074,Z2242,Z2242⟩,⟨(R u60 Z3067 60),(R (R Z6933 u16 16) u80 80),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R u60 Z3075 60) u64 64),(R (R Z6939 u16 16) u80 80),(R u1 Z7 1)⟩,⟨Z714,Z4204,(R Z7740 u64 64),Z714⟩,⟨(R u93 Z1484 93),Z5173,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u60 Z2248 60),(R Z6098 u64 64),(R u60 Z2248 60),(R u60 Z2248 60)⟩⟩,⟨⟨(R u8 Z148 8),Z3433,(R (R Z7289 u55 55) u64 64),(R u8 Z148 8)⟩,⟨Z992,(R Z4471 u96 96),(R Z7836 u64 64),Z992⟩,⟨Z1723,(R Z5316 u96 96),Z1723,Z1723⟩,⟨(R u109 Z2360 109),(R (R Z6342 u16 16) u80 80),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R Z352 u103 103),Z3671,(R (R (R Z7422 u16 16) u64 64) u80 80),(R Z352 u103 103)⟩,⟨(R (R Z1170 u24 24) u55 55),(R Z4910 u96 96),(R (R Z1170 u24 24) u55 55),(R (R Z1170 u24 24) u55 55)⟩,⟨Z1867,Z5497,Z1867,Z1867⟩,⟨(R u113 Z2558 113),Z6596,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z543,Z3881,Z7532,Z543⟩,⟨Z1368,Z5057,Z1368,Z1368⟩,⟨Z2154,(R Z5712 u96 96),Z2154,Z2154⟩,⟨(R Z2786 u120 120),(R (R Z6787 u16 16) u80 80),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3202,(R (R Z7071 u16 16) u80 80),(R u65 Z31 65)⟩,⟨(R Z774 u80 80),Z4248,(R Z7768 u64 64),(R Z774 u80 80)⟩,⟨Z1500,Z5209,Z1500,Z1500⟩,⟨Z2272,Z6200,Z2272,Z2272⟩⟩,⟨⟨(R Z190 u72 72),Z3489,Z7314,(R Z190 u72 72)⟩,⟨(R u88 Z1022 88),(R Z4528 u96 96),(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z1762,(R Z5363 u96 96),Z1762,Z1762⟩,⟨Z2467,Z6408,Z2467,Z2467⟩⟩,⟨⟨Z460,Z3722,(R (R Z7450 u16 16) u80 80),Z460⟩,⟨(R (R u88 (R Z1250 u72 72) 88) u120 120),Z4935,(R (R u88 (R Z1250 u72 72) 88) u120 120),(R (R u88 (R Z1250 u72 72) 88) u120 120)⟩,⟨(R Z1947 u40 40),(R Z5537 u96 96),(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R u113 Z2616 113),Z6648,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z562,Z4070,(R Z7589 u40 40),Z562⟩,⟨Z1406,Z5083,Z1406,Z1406⟩,⟨Z2177,Z5805,Z2177,Z2177⟩,⟨(R u113 Z2934 113),Z6812,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z3316 u96 96) u120 120) u124 124),(R Z7157 u64 64),(R u65 Z64 65)⟩,⟨Z908,Z4346,(R (R Z7793 u55 55) u64 64),Z908⟩,⟨(R u93 Z1536 93),Z5233,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2306 45),Z6270,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z255,Z3543,(R Z7370 u40 40),Z255⟩,⟨(R u29 Z1044 29),Z4572,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1822,(R Z5420 u96 96),Z1822,Z1822⟩,⟨(R u113 Z2508 113),Z6500,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z492,Z3764,(R (R (R Z7466 u16 16) u40 40) u80 80),Z492⟩,⟨Z1315,Z4967,Z1315,Z1315⟩,⟨Z1971,(R Z5598 u96 96),Z1971,Z1971⟩,⟨(R (R Z2679 u120 120) u124 124),(R (R Z6700 u55 55) u64 64),(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨(R Z588 u16 16),Z4104,(R (R Z7629 u55 55) u64 64),(R Z588 u16 16)⟩,⟨(R u60 Z1422 60),Z5106,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨Z2203,Z5978,Z2203,Z2203⟩,⟨(R Z2994 u124 124),Z6843,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3359,(R (R (R Z7201 u16 16) u64 64) u80 80),(R u1 Z103 1)⟩,⟨Z960,(R Z4428 u96 96),(R (R Z7813 u40 40) u55 55),Z960⟩,⟨(R (R Z1627 u16 16) u24 24),(R Z5262 u96 96),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u109 Z2328 109),(R (R Z6314 u16 16) u80 80),(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨(R Z297 u72 72),Z3617,(R (R Z7404 u16 16) u80 80),(R Z297 u72 72)⟩,⟨(R Z1119 u24 24),Z4655,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1851,(R Z5454 u96 96),Z1851,Z1851⟩,⟨(R u49 Z2525 49),Z6546,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z510,Z3858,(R (R (R Z7482 u16 16) u64 64) u80 80),Z510⟩,⟨Z1344,Z4997,Z1344,Z1344⟩,⟨(R (R Z2082 u72 72) u120 120),(R Z5654 u96 96),(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨(R u56 Z2749 56),Z6766,(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨Z615,Z4152,(R Z7714 u55 55),Z615⟩,⟨Z1453,Z5131,Z1453,Z1453⟩,⟨Z2231,Z6020,Z2231,Z2231⟩,⟨(R (R Z3048 u124 124) u127 127),(R Z6868 u64 64),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u109 (R u93 Z3150 93) 109),(R (R Z6943 u16 16) u80 80),(R u65 Z19 65)⟩,⟨(R Z720 u80 80),(R Z4211 u96 96),(R (R Z7744 u40 40) u55 55),(R Z720 u80 80)⟩,⟨(R u93 Z1488 93),Z5185,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2253,Z6130,Z2253,Z2253⟩⟩,⟨⟨(R u8 Z160 8),Z3452,(R (R Z7298 u16 16) u80 80),(R u8 Z160 8)⟩,⟨Z999,Z4495,(R Z7847 u64 64),Z999⟩,⟨Z1736,Z5335,Z1736,Z1736⟩,⟨(R u109 Z2364 109),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨(R (R (R (R u8 Z378 8) u16 16) u24 24) u40 40),Z3679,(R (R Z7437 u16 16) u80 80),(R (R (R (R u8 Z378 8) u16 16) u24 24) u40 40)⟩,⟨(R u88 Z1177 88),Z4915,(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z1871,Z5512,Z1871,Z1871⟩,⟨(R u49 Z2579 49),(R Z6606 u40 40),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z547,Z3885,(R Z7551 u64 64),Z547⟩,⟨Z1383,Z5061,Z1383,Z1383⟩,⟨Z2159,(R Z5720 u96 96),Z2159,Z2159⟩,⟨(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R Z6791 u16 16) u80 80),(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R (R Z2837 u103 103) u120 120) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3208,(R (R Z7075 u16 16) u80 80),(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4274,(R Z7773 u40 40),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1504 29),Z5213,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2279,(R Z6220 u55 55),Z2279,Z2279⟩⟩,⟨⟨Z194,Z3496,Z7344,Z194⟩,⟨(R u88 Z1026 88),(R Z4534 u96 96),(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨Z1789,(R Z5368 u96 96),Z1789,Z1789⟩,⟨Z2475,Z6416,Z2475,Z2475⟩⟩,⟨⟨Z472,Z3735,(R (R Z7454 u16 16) u80 80),Z472⟩,⟨Z1254,(R Z4941 u96 96),Z1254,Z1254⟩,⟨Z1953,Z5549,Z1953,Z1953⟩,⟨(R u60 (R u56 Z2633 56) 60),(R Z6658 u55 55),(R u60 (R u56 Z2633 56) 60),(R u60 (R u56 Z2633 56) 60)⟩⟩,⟨⟨Z567,Z4076,(R Z7606 u40 40),Z567⟩,⟨Z1410,Z5090,Z1410,Z1410⟩,⟨Z2182,Z5855,Z2182,Z2182⟩,⟨(R u60 Z2947 60),(R Z6831 u40 40),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3320,Z7181,(R u65 Z68 65)⟩,⟨Z926,Z4352,(R Z7798 u40 40),Z926⟩,⟨(R u29 Z1556 29),Z5238,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2315 109),Z6286,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨(R u8 Z263 8),Z3570,Z7377,(R u8 Z263 8)⟩,⟨(R u93 Z1076 93),Z4594,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1832,(R Z5432 u96 96),Z1832,Z1832⟩,⟨(R u113 Z2512 113),Z6512,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z498,Z3813,(R (R (R Z7470 u16 16) u55 55) u80 80),Z498⟩,⟨Z1323,Z4973,Z1323,Z1323⟩,⟨Z1975,(R Z5603 u96 96),Z1975,Z1975⟩,⟨(R u113 Z2714 113),(R (R Z6716 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z594,Z4122,Z7698,Z594⟩,⟨(R u60 Z1426 60),Z5113,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R Z2212 u47 47),Z5990,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R Z2998 u124 124),Z6849,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3395,(R Z7247 u64 64),(R u65 Z117 65)⟩,⟨Z970,Z4442,Z7818,Z970⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z5271,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u45 Z2332 45),(R (R (R Z6320 u16 16) u40 40) u80 80),(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨(R u8 Z308 8),Z3632,(R (R Z7408 u16 16) u80 80),(R u8 Z308 8)⟩,⟨(R u88 Z1125 88),Z4675,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1855,(R Z5459 u96 96),Z1855,Z1855⟩,⟨(R u49 Z2530 49),Z6558,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z519,Z3863,(R (R Z7486 u16 16) u80 80),Z519⟩,⟨Z1349,(R Z5006 u96 96),Z1349,Z1349⟩,⟨(R u109 Z2110 109),(R Z5661 u96 96),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2759,(R Z6771 u40 40),Z2759,Z2759⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4164,Z7718,(R u45 (R u29 Z628 29) 45)⟩,⟨(R Z1463 u124 124),(R Z5138 u96 96),(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨Z2235,(R Z6028 u64 64),Z2235,Z2235⟩,⟨(R u60 Z3054 60),Z6875,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z3180 u61 61) u64 64),(R (R Z7015 u40 40) u64 64),(R u65 Z23 65)⟩,⟨Z741,Z4227,Z7748,Z741⟩,⟨(R u93 Z1492 93),Z5196,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u60 Z2258 60),Z6146,(R u60 Z2258 60),(R u60 Z2258 60)⟩⟩,⟨⟨Z176,Z3458,(R (R Z7302 u16 16) u80 80),Z176⟩,⟨Z1009,(R Z4514 u96 96),Z1009,Z1009⟩,⟨Z1751,Z5345,Z1751,Z1751⟩,⟨(R u109 Z2421 109),Z6362,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z429,Z3688,(R (R Z7441 u16 16) u80 80),Z429⟩,⟨(R u88 Z1181 88),Z4922,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R u109 Z1906 109),(R Z5521 u96 96),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2602 113),(R (R Z6626 u40 40) u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z554,Z4050,Z7579,Z554⟩,⟨Z1391,Z5066,Z1391,Z1391⟩,⟨Z2165,(R Z5736 u96 96),Z2165,Z2165⟩,⟨(R (R u56 (R (R (R Z2865 u24 24) u40 40) u55 55) 56) u64 64),Z6799,(R (R u56 (R (R (R Z2865 u24 24) u40 40) u55 55) 56) u64 64),(R (R u56 (R (R (R Z2865 u24 24) u40 40) u55 55) 56) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),(R (R Z7079 u16 16) u80 80),(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4314,(R Z7778 u55 55),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1508 29),Z5220,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R Z2289 u124 124),(R Z6232 u64 64),(R Z2289 u124 124),(R Z2289 u124 124)⟩⟩,⟨⟨(R u65 Z227 65),Z3505,(R Z7352 u64 64),(R u65 Z227 65)⟩,⟨Z1030,(R Z4547 u96 96),Z1030,Z1030⟩,⟨(R Z1812 u103 103),Z5380,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R Z2484 u80 80),Z6428,(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨Z479,Z3741,(R (R Z7458 u16 16) u80 80),Z479⟩,⟨(R u93 Z1281 93),Z4947,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1960,Z5566,Z1960,Z1960⟩,⟨(R u56 Z2647 56),Z6668,(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z574,Z4086,(R Z7610 u40 40),Z574⟩,⟨Z1414,Z5095,Z1414,Z1414⟩,⟨Z2186,Z5962,Z2186,Z2186⟩,⟨Z2965,(R Z6835 u55 55),Z2965,Z2965⟩⟩⟩,⟨⟨⟨Z88,Z3333,(R (R Z7192 u16 16) u80 80),Z88⟩,⟨Z932,(R Z4380 u96 96),(R (R Z7802 u40 40) u64 64),Z932⟩,⟨(R u63 (R u29 Z1566 29) 63),Z5245,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u109 Z2319 109),(R (R Z6296 u16 16) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z283,Z3589,(R Z7382 u64 64),Z283⟩,⟨(R u93 Z1088 93),Z4602,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R Z1843 u40 40),Z5437,(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R u113 Z2516 113),Z6524,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z502,Z3828,(R (R Z7474 u16 16) u80 80),Z502⟩,⟨Z1330,(R Z4980 u96 96),Z1330,Z1330⟩,⟨(R (R (R (R u39 Z2001 39) u40 40) u47 47) u55 55),Z5619,(R (R (R (R u39 Z2001 39) u40 40) u47 47) u55 55),(R (R (R (R u39 Z2001 39) u40 40) u47 47) u55 55)⟩,⟨Z2731,Z6748,Z2731,Z2731⟩⟩,⟨⟨Z601,Z4134,Z7703,Z601⟩,⟨Z1430,Z5118,Z1430,Z1430⟩,⟨Z2220,Z6002,Z2220,Z2220⟩,⟨(R u60 Z3009 60),(R Z6857 u40 40),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3412,(R Z7266 u40 40),(R u65 Z127 65)⟩,⟨Z982,Z4448,(R Z7826 u64 64),Z982⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5292,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u45 Z2336 45),(R (R Z6328 u16 16) u80 80),(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R u39 Z320 39),Z3641,(R (R Z7414 u16 16) u80 80),(R u39 Z320 39)⟩,⟨(R u88 Z1135 88),Z4688,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1859,Z5474,Z1859,Z1859⟩,⟨(R u113 Z2550 113),(R Z6568 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z533,Z3873,Z7492,Z533⟩,⟨Z1355,Z5015,Z1355,Z1355⟩,⟨(R u109 Z2122 109),Z5673,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2777,(R Z6778 u64 64),Z2777,Z2777⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4170,(R Z7728 u55 55),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1469 29),(R Z5143 u96 96),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2239,Z6058,Z2239,Z2239⟩,⟨(R u60 Z3061 60),(R (R Z6902 u16 16) u80 80),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3195,(R Z7026 u64 64),(R u65 Z27 65)⟩,⟨Z768,Z4235,Z7754,Z768⟩,⟨(R u93 Z1496 93),Z5202,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u60 Z2262 60),Z6178,(R u60 Z2262 60),(R u60 Z2262 60)⟩⟩,⟨⟨Z183,Z3464,(R (R (R Z7306 u16 16) u64 64) u80 80),Z183⟩,⟨Z1017,(R Z4519 u96 96),Z1017,Z1017⟩,⟨Z1756,Z5353,Z1756,Z1756⟩,⟨(R (R (R Z2458 u16 16) u47 47) u64 64),Z6380,(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R (R Z2458 u16 16) u47 47) u64 64)⟩⟩,⟨⟨(R u65 Z446 65),Z3713,(R (R (R Z7445 u16 16) u40 40) u80 80),(R u65 Z446 65)⟩,⟨Z1186,Z4928,Z1186,Z1186⟩,⟨Z1930,(R Z5532 u96 96),Z1930,Z1930⟩,⟨(R u113 Z2612 113),Z6636,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z558,Z4056,Z7583,Z558⟩,⟨Z1395,Z5076,Z1395,Z1395⟩,⟨Z2172,Z5772,Z2172,Z2172⟩,⟨(R u113 Z2921 113),Z6807,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R (R Z3312 u96 96) u120 120) u124 124) u127 127),Z7126,(R u1 Z44 1)⟩,⟨Z900,(R Z4328 u96 96),(R Z7783 u55 55),Z900⟩,⟨(R u93 Z1532 93),Z5225,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R Z2293 u124 124),Z6256,(R Z2293 u124 124),(R Z2293 u124 124)⟩⟩,⟨⟨Z244,Z3528,Z7360,Z244⟩,⟨(R u88 Z1034 88),Z4564,(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨(R Z1817 u103 103),Z5403,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2495 49),Z6444,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z486,Z3760,(R (R (R Z7462 u16 16) u40 40) u80 80),Z486⟩,⟨(R u93 Z1293 93),(R Z4955 u96 96),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1966,Z5575,Z1966,Z1966⟩,⟨(R (R Z2675 u120 120) u124 124),(R Z6690 u55 55),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z581,Z4096,(R Z7617 u64 64),Z581⟩,⟨Z1418,Z5102,Z1418,Z1418⟩,⟨Z2191,(R (R Z5970 u16 16) u80 80),Z2191,Z2191⟩,⟨Z2989,Z6839,Z2989,Z2989⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3341,(R (R Z7197 u16 16) u80 80),(R u1 Z92 1)⟩,⟨Z941,Z4416,(R Z7806 u40 40),Z941⟩,⟨(R u93 Z1590 93),Z5256,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2323 109),(R (R Z6309 u16 16) u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z293,Z3613,(R (R Z7400 u16 16) u80 80),Z293⟩,⟨Z1114,Z4616,Z1114,Z1114⟩,⟨Z1847,Z5447,Z1847,Z1847⟩,⟨(R u113 Z2521 113),Z6536,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z506,Z3832,(R (R (R Z7478 u16 16) u64 64) u80 80),Z506⟩,⟨Z1337,Z4989,Z1337,Z1337⟩,⟨(R (R Z2078 u72 72) u103 103),Z5636,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z2744,Z6759,Z2744,Z2744⟩⟩,⟨⟨Z611,Z4143,(R (R Z7708 u40 40) u55 55),Z611⟩,⟨Z1434,Z5125,Z1434,Z1434⟩,⟨Z2224,Z6012,Z2224,Z2224⟩,⟨Z3041,(R Z6861 u40 40),Z3041,Z3041⟩⟩⟩,⟨⟨⟨Z139,Z3424,(R (R Z7271 u40 40) u64 64),Z139⟩,⟨Z986,Z4462,(R Z7831 u64 64),Z986⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5301,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u109 Z2356 109),(R (R (R Z6336 u16 16) u55 55) u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3649,(R (R Z7418 u16 16) u80 80),(R (R Z348 u72 72) u103 103)⟩,⟨Z1146,Z4906,Z1146,Z1146⟩,⟨Z1863,Z5488,Z1863,Z1863⟩,⟨(R u113 Z2554 113),Z6578,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z537,Z3877,Z7513,Z537⟩,⟨Z1359,Z5036,Z1359,Z1359⟩,⟨Z2145,Z5700,Z2145,Z2145⟩,⟨(R Z2781 u120 120),(R (R Z6783 u16 16) u80 80),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R Z692 u16 16),Z4194,(R Z7733 u40 40),(R Z692 u16 16)⟩,⟨(R u29 Z1474 29),Z5158,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2243,Z6078,Z2243,Z2243⟩,⟨(R u60 Z3068 60),(R (R Z6935 u16 16) u80 80),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R u60 Z3077 60) u64 64),(R (R Z6940 u16 16) u80 80),(R u1 Z9 1)⟩,⟨Z715,Z4208,(R Z7741 u40 40),Z715⟩,⟨(R u93 Z1485 93),Z5176,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2249,Z6102,Z2249,Z2249⟩⟩,⟨⟨(R u8 Z152 8),Z3434,(R (R Z7293 u16 16) u80 80),(R u8 Z152 8)⟩,⟨Z993,(R Z4472 u96 96),(R (R Z7839 u55 55) u64 64),Z993⟩,⟨Z1729,Z5317,Z1729,Z1729⟩,⟨(R u109 Z2361 109),(R (R Z6344 u16 16) u80 80),(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨(R u8 Z354 8),Z3672,(R (R Z7434 u16 16) u80 80),(R u8 Z354 8)⟩,⟨(R (R Z1172 u24 24) u55 55),Z4911,(R (R Z1172 u24 24) u55 55),(R (R Z1172 u24 24) u55 55)⟩,⟨Z1868,Z5501,Z1868,Z1868⟩,⟨Z2574,(R Z6600 u64 64),Z2574,Z2574⟩⟩,⟨⟨Z544,Z3882,Z7533,Z544⟩,⟨Z1369,Z5058,Z1369,Z1369⟩,⟨Z2156,(R Z5715 u96 96),Z2156,Z2156⟩,⟨(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R Z6788 u16 16) u80 80),(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R (R Z2834 u103 103) u120 120) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3205,(R (R Z7072 u16 16) u80 80),(R u65 Z32 65)⟩,⟨Z776,Z4254,(R Z7769 u40 40),Z776⟩,⟨(R u29 Z1501 29),Z5210,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2273,Z6208,Z2273,Z2273⟩⟩,⟨⟨Z191,Z3491,Z7321,Z191⟩,⟨Z1023,(R Z4530 u96 96),Z1023,Z1023⟩,⟨Z1763,(R Z5364 u96 96),Z1763,Z1763⟩,⟨Z2469,Z6410,Z2469,Z2469⟩⟩,⟨⟨Z465,Z3726,(R (R Z7451 u16 16) u80 80),Z465⟩,⟨(R (R (R u88 (R Z1251 u72 72) 88) u96 96) u120 120),Z4937,(R (R (R u88 (R Z1251 u72 72) 88) u96 96) u120 120),(R (R (R u88 (R Z1251 u72 72) 88) u96 96) u120 120)⟩,⟨(R Z1948 u40 40),(R Z5540 u96 96),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u113 Z2617 113),(R Z6650 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z563,Z4072,(R Z7597 u40 40),Z563⟩,⟨Z1407,Z5086,Z1407,Z1407⟩,⟨Z2178,Z5809,Z2178,Z2178⟩,⟨(R u113 Z2939 113),Z6813,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3317,(R Z7167 u55 55),(R u65 Z65 65)⟩,⟨Z920,Z4347,(R Z7795 u64 64),Z920⟩,⟨Z1553,Z5235,Z1553,Z1553⟩,⟨(R (R (R u45 Z2312 45) u47 47) u61 61),Z6272,(R (R (R u45 Z2312 45) u47 47) u61 61),(R (R (R u45 Z2312 45) u47 47) u61 61)⟩⟩,⟨⟨(R u8 Z259 8),Z3564,(R Z7372 u40 40),(R u8 Z259 8)⟩,⟨(R u29 Z1050 29),Z4582,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1826,Z5424,Z1826,Z1826⟩,⟨(R u113 Z2509 113),(R Z6504 u40 40),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z495,Z3765,(R (R (R (R Z7467 u16 16) u40 40) u64 64) u80 80),Z495⟩,⟨Z1318,(R Z4968 u96 96),Z1318,Z1318⟩,⟨Z1972,(R Z5599 u96 96),Z1972,Z1972⟩,⟨(R (R Z2680 u120 120) u124 124),Z6704,(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨(R Z590 u16 16),Z4114,Z7688,(R Z590 u16 16)⟩,⟨(R u60 Z1423 60),Z5108,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2205,Z5980,Z2205,Z2205⟩,⟨(R Z2995 u124 124),Z6846,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3392,Z7239,(R u1 Z104 1)⟩,⟨Z962,Z4430,(R (R (R Z7814 u40 40) u55 55) u64 64),Z962⟩,⟨(R (R Z1628 u24 24) u64 64),(R Z5263 u96 96),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨Z2329,(R (R Z6316 u16 16) u80 80),Z2329,Z2329⟩⟩,⟨⟨(R Z299 u72 72),Z3618,(R (R Z7405 u16 16) u80 80),(R Z299 u72 72)⟩,⟨(R Z1121 u24 24),Z4656,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1852,(R Z5455 u96 96),Z1852,Z1852⟩,⟨(R u49 Z2526 49),Z6548,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z511,Z3859,(R (R (R Z7483 u16 16) u55 55) u80 80),Z511⟩,⟨Z1345,(R Z5002 u96 96),Z1345,Z1345⟩,⟨Z2083,(R Z5656 u96 96),Z2083,Z2083⟩,⟨(R u56 Z2750 56),Z6768,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R Z616 u80 80),Z4154,Z7715,(R Z616 u80 80)⟩,⟨(R Z1460 u96 96),Z5132,(R Z1460 u96 96),(R Z1460 u96 96)⟩,⟨Z2232,Z6022,Z2232,Z2232⟩,⟨(R Z3049 u124 124),Z6869,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u109 (R u93 Z3151 93) 109),(R (R Z6944 u16 16) u80 80),(R u65 Z20 65)⟩,⟨(R Z721 u80 80),(R Z4212 u96 96),(R Z7745 u40 40),(R Z721 u80 80)⟩,⟨(R u93 Z1489 93),Z5193,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u60 Z2254 60),Z6132,(R u60 Z2254 60),(R u60 Z2254 60)⟩⟩,⟨⟨Z161,Z3454,(R (R (R Z7299 u16 16) u40 40) u80 80),Z161⟩,⟨Z1003,Z4496,(R Z7849 u55 55),Z1003⟩,⟨Z1737,Z5340,Z1737,Z1737⟩,⟨(R u109 Z2365 109),Z6350,(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨(R (R (R (R u8 Z379 8) u16 16) u24 24) u40 40),Z3680,(R (R Z7438 u16 16) u80 80),(R (R (R (R u8 Z379 8) u16 16) u24 24) u40 40)⟩,⟨(R u88 Z1178 88),Z4916,(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨(R u45 (R u39 Z1873 39) 45),Z5514,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u49 Z2589 49),(R Z6608 u40 40),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z548,Z3886,Z7552,Z548⟩,⟨Z1388,(R Z5062 u96 96),Z1388,Z1388⟩,⟨Z2160,(R Z5723 u96 96),Z2160,Z2160⟩,⟨(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R (R Z6792 u16 16) u64 64) u80 80),(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R (R Z2838 u103 103) u120 120) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3209,(R (R Z7076 u16 16) u80 80),(R u1 Z37 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4280,(R Z7774 u40 40),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1505 29),Z5215,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2281,Z6224,Z2281,Z2281⟩⟩,⟨⟨(R u1 Z195 1),Z3498,Z7346,(R u1 Z195 1)⟩,⟨(R u88 Z1027 88),(R Z4535 u96 96),(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨Z1799,(R Z5371 u96 96),Z1799,Z1799⟩,⟨Z2478,Z6422,Z2478,Z2478⟩⟩,⟨⟨Z474,Z3737,(R (R Z7455 u16 16) u80 80),Z474⟩,⟨(R u29 Z1255 29),Z4942,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1954,Z5552,Z1954,Z1954⟩,⟨(R u60 (R u56 Z2639 56) 60),(R Z6660 u55 55),(R u60 (R u56 Z2639 56) 60),(R u60 (R u56 Z2639 56) 60)⟩⟩,⟨⟨Z568,(R Z4078 u96 96),(R Z7607 u40 40),Z568⟩,⟨Z1411,(R Z5091 u96 96),Z1411,Z1411⟩,⟨Z2183,(R Z5950 u64 64),Z2183,Z2183⟩,⟨(R u60 Z2958 60),Z6832,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3323,(R (R Z7188 u16 16) u80 80),(R u65 Z69 65)⟩,⟨Z927,Z4362,(R (R Z7799 u40 40) u55 55),Z927⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5240,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u109 Z2316 109),Z6288,(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨Z267,Z3574,Z7378,Z267⟩,⟨(R u93 Z1077 93),Z4595,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1833,Z5433,Z1833,Z1833⟩,⟨(R u113 Z2513 113),Z6516,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z499,Z3823,(R (R Z7471 u16 16) u80 80),Z499⟩,⟨Z1327,Z4974,Z1327,Z1327⟩,⟨Z1976,(R Z5606 u96 96),Z1976,Z1976⟩,⟨(R u113 Z2719 113),Z6726,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z595,Z4123,Z7699,Z595⟩,⟨Z1427,Z5115,Z1427,Z1427⟩,⟨Z2217,Z5992,Z2217,Z2217⟩,⟨Z2999,Z6850,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3397,(R Z7249 u40 40),(R u65 Z118 65)⟩,⟨Z971,Z4444,Z7820,Z971⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z5278,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u45 Z2333 45),(R (R Z6322 u16 16) u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R u39 (R u8 Z309 8) 39),Z3633,(R (R Z7409 u16 16) u80 80),(R u39 (R u8 Z309 8) 39)⟩,⟨(R u88 Z1132 88),Z4676,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1856,(R Z5462 u96 96),Z1856,Z1856⟩,⟨(R u49 Z2531 49),Z6560,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z521,Z3864,(R (R (R Z7487 u16 16) u64 64) u80 80),Z521⟩,⟨Z1352,(R Z5007 u96 96),Z1352,Z1352⟩,⟨(R u109 Z2115 109),Z5663,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2768,Z6772,Z2768,Z2768⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4165,Z7720,(R u45 (R u29 Z634 29) 45)⟩,⟨(R (R Z1464 u96 96) u124 124),(R Z5139 u96 96),(R (R Z1464 u96 96) u124 124),(R (R Z1464 u96 96) u124 124)⟩,⟨Z2236,(R (R Z6042 u16 16) u80 80),Z2236,Z2236⟩,⟨(R u60 Z3055 60),(R Z6877 u64 64),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z3181 u61 61) u64 64),Z7017,(R u65 Z24 65)⟩,⟨(R (R Z747 u16 16) u47 47),Z4228,Z7749,(R (R Z747 u16 16) u47 47)⟩,⟨(R u93 Z1493 93),(R Z5197 u96 96),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u60 Z2259 60),Z6158,(R u60 Z2259 60),(R u60 Z2259 60)⟩⟩,⟨⟨Z177,Z3460,(R (R (R Z7303 u16 16) u55 55) u80 80),Z177⟩,⟨(R Z1014 u24 24),(R Z4515 u96 96),(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z1752,Z5347,Z1752,Z1752⟩,⟨Z2435,Z6366,Z2435,Z2435⟩⟩,⟨⟨(R u65 Z434 65),Z3707,(R (R Z7442 u16 16) u80 80),(R u65 Z434 65)⟩,⟨(R u88 Z1182 88),Z4923,(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨(R u109 Z1917 109),Z5525,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2603 113),(R (R Z6628 u40 40) u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z555,Z4052,(R Z7580 u40 40),Z555⟩,⟨Z1392,Z5067,Z1392,Z1392⟩,⟨Z2166,(R Z5738 u96 96),Z2166,Z2166⟩,⟨(R (R u56 (R (R Z2866 u24 24) u40 40) 56) u64 64),Z6800,(R (R u56 (R (R Z2866 u24 24) u40 40) 56) u64 64),(R (R u56 (R (R Z2866 u24 24) u40 40) 56) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R u63 (R (R (R Z3235 u47 47) u55 55) u61 61) 63) u64 64),(R (R Z7080 u16 16) u80 80),(R u1 Z41 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4318,Z7779,(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1509 29),Z5222,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2290,(R (R Z6234 u16 16) u80 80),Z2290,Z2290⟩⟩,⟨⟨(R u65 Z232 65),Z3506,Z7353,(R u65 Z232 65)⟩,⟨Z1031,(R Z4548 u96 96),Z1031,Z1031⟩,⟨(R Z1813 u103 103),Z5385,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R Z2485 u80 80),(R Z6434 u55 55),(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨Z480,Z3756,(R (R Z7459 u16 16) u80 80),Z480⟩,⟨(R u93 Z1286 93),Z4952,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1961,Z5567,Z1961,Z1961⟩,⟨(R u60 Z2648 60),(R Z6670 u64 64),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z575,Z4088,(R (R Z7611 u40 40) u64 64),Z575⟩,⟨Z1415,Z5096,Z1415,Z1415⟩,⟨Z2187,Z5964,Z2187,Z2187⟩,⟨Z2978,Z6836,Z2978,Z2978⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3335,(R (R (R Z7194 u16 16) u40 40) u80 80),(R u1 Z89 1)⟩,⟨Z933,Z4403,(R Z7803 u40 40),Z933⟩,⟨(R u29 Z1567 29),(R Z5247 u96 96),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2320 109),(R (R Z6298 u16 16) u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨Z290,Z3591,Z7383,Z290⟩,⟨Z1091,Z4603,Z1091,Z1091⟩,⟨(R Z1844 u40 40),Z5438,(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R u113 Z2517 113),Z6528,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z503,Z3829,(R (R (R Z7475 u16 16) u55 55) u80 80),Z503⟩,⟨Z1333,Z4984,Z1333,Z1333⟩,⟨(R (R (R (R u39 Z2002 39) u40 40) u47 47) u55 55),Z5620,(R (R (R (R u39 Z2002 39) u40 40) u47 47) u55 55),(R (R (R (R u39 Z2002 39) u40 40) u47 47) u55 55)⟩,⟨Z2734,(R (R Z6749 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨Z605,Z4138,(R Z7704 u64 64),Z605⟩,⟨(R u60 Z1431 60),Z5120,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨Z2221,Z6004,Z2221,Z2221⟩,⟨(R u63 Z3011 63),(R Z6858 u40 40),(R u63 Z3011 63),(R u63 Z3011 63)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3413,(R Z7267 u40 40),(R u65 Z128 65)⟩,⟨Z983,Z4450,(R Z7828 u55 55),Z983⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5293,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u45 Z2337 45),(R (R Z6330 u16 16) u80 80),(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨Z340,Z3642,(R (R (R Z7415 u16 16) u40 40) u80 80),Z340⟩,⟨(R u88 Z1136 88),Z4703,(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z1860,Z5475,Z1860,Z1860⟩,⟨(R u113 Z2551 113),(R Z6572 u40 40),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z534,Z3874,Z7494,Z534⟩,⟨Z1356,Z5023,Z1356,Z1356⟩,⟨Z2133,Z5674,Z2133,Z2133⟩,⟨Z2778,(R (R Z6779 u16 16) u80 80),Z2778,Z2778⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4171,(R (R Z7729 u55 55) u64 64),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1470 29),(R Z5146 u96 96),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2240,Z6060,Z2240,Z2240⟩,⟨(R u60 Z3062 60),Z6907,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3197,(R (R Z7053 u16 16) u80 80),(R u65 Z28 65)⟩,⟨(R Z771 u80 80),Z4245,(R Z7758 u64 64),(R Z771 u80 80)⟩,⟨(R u93 Z1497 93),Z5203,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2264,Z6182,Z2264,Z2264⟩⟩,⟨⟨Z187,Z3465,Z7307,Z187⟩,⟨Z1019,(R Z4520 u96 96),Z1019,Z1019⟩,⟨Z1759,Z5357,Z1759,Z1759⟩,⟨(R (R (R (R Z2459 u16 16) u40 40) u47 47) u64 64),(R Z6386 u55 55),(R (R (R (R Z2459 u16 16) u40 40) u47 47) u64 64),(R (R (R (R Z2459 u16 16) u40 40) u47 47) u64 64)⟩⟩,⟨⟨(R u65 Z447 65),Z3715,(R (R Z7446 u16 16) u80 80),(R u65 Z447 65)⟩,⟨Z1190,Z4930,Z1190,Z1190⟩,⟨Z1943,(R Z5533 u96 96),Z1943,Z1943⟩,⟨(R u113 Z2613 113),(R Z6638 u55 55),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z559,Z4060,Z7585,Z559⟩,⟨Z1396,(R Z5077 u96 96),Z1396,Z1396⟩,⟨Z2174,Z5796,Z2174,Z2174⟩,⟨(R u113 Z2927 113),Z6809,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z3313 u96 96) u124 124) u127 127),(R Z7141 u55 55),(R u1 Z45 1)⟩,⟨Z901,Z4334,Z7784,Z901⟩,⟨(R u93 Z1533 93),Z5228,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R Z2294 u124 124),Z6260,(R Z2294 u124 124),(R Z2294 u124 124)⟩⟩,⟨⟨Z247,Z3531,(R Z7362 u40 40),Z247⟩,⟨Z1035,Z4567,Z1035,Z1035⟩,⟨Z1818,Z5410,Z1818,Z1818⟩,⟨(R u49 Z2505 49),(R Z6446 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z488,Z3761,(R (R (R Z7463 u16 16) u40 40) u80 80),Z488⟩,⟨Z1304,Z4959,Z1304,Z1304⟩,⟨Z1967,Z5579,Z1967,Z1967⟩,⟨(R (R Z2676 u120 120) u124 124),(R Z6692 u55 55),(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨Z585,Z4099,Z7618,Z585⟩,⟨Z1419,Z5103,Z1419,Z1419⟩,⟨Z2197,(R (R Z5972 u16 16) u80 80),Z2197,Z2197⟩,⟨Z2990,(R Z6840 u40 40),Z2990,Z2990⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3351,(R (R (R Z7198 u16 16) u55 55) u80 80),(R u1 Z99 1)⟩,⟨Z957,Z4422,(R (R Z7807 u40 40) u64 64),Z957⟩,⟨(R u93 Z1591 93),(R Z5258 u96 96),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2324 109),(R (R Z6310 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R Z294 u72 72),Z3614,(R (R Z7401 u16 16) u80 80),(R Z294 u72 72)⟩,⟨(R Z1116 u24 24),Z4649,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1848,Z5448,Z1848,Z1848⟩,⟨Z2522,(R Z6538 u40 40),Z2522,Z2522⟩⟩,⟨⟨Z507,Z3835,(R (R (R Z7479 u16 16) u55 55) u80 80),Z507⟩,⟨Z1341,(R Z4991 u96 96),Z1341,Z1341⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),Z5638,(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,⟨(R u56 Z2746 56),(R Z6763 u64 64),(R u56 Z2746 56),(R u56 Z2746 56)⟩⟩,⟨⟨(R Z612 u80 80),(R Z4146 u96 96),(R Z7709 u40 40),(R Z612 u80 80)⟩,⟨Z1441,(R Z5127 u96 96),Z1441,Z1441⟩,⟨Z2225,(R Z6014 u55 55),Z2225,Z2225⟩,⟨Z3045,(R (R Z6862 u40 40) u64 64),Z3045,Z3045⟩⟩⟩,⟨⟨⟨Z141,Z3427,Z7273,Z141⟩,⟨Z988,Z4463,(R Z7832 u64 64),Z988⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5305,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u109 Z2357 109),(R (R Z6338 u16 16) u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3651,(R (R (R Z7419 u16 16) u55 55) u80 80),(R (R Z349 u72 72) u103 103)⟩,⟨Z1148,Z4907,Z1148,Z1148⟩,⟨Z1864,Z5489,Z1864,Z1864⟩,⟨(R u113 Z2555 113),Z6580,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z539,Z3878,Z7515,Z539⟩,⟨Z1360,Z5042,Z1360,Z1360⟩,⟨Z2150,(R Z5708 u96 96),Z2150,Z2150⟩,⟨(R Z2782 u120 120),(R (R Z6784 u16 16) u80 80),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R Z693 u16 16),Z4198,Z7734,(R Z693 u16 16)⟩,⟨(R u29 Z1475 29),Z5159,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u60 Z2245 60),Z6080,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R u60 Z3072 60),(R (R Z6936 u16 16) u80 80),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R u60 Z3078 60) u64 64),(R (R Z6941 u16 16) u80 80),(R u1 Z16 1)⟩,⟨(R Z718 u80 80),(R Z4209 u96 96),(R Z7742 u40 40),(R Z718 u80 80)⟩,⟨(R u93 Z1486 93),Z5178,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u60 Z2250 60),(R (R Z6110 u16 16) u80 80),(R u60 Z2250 60),(R u60 Z2250 60)⟩⟩,⟨⟨(R u8 Z158 8),Z3437,(R (R Z7294 u16 16) u80 80),(R u8 Z158 8)⟩,⟨Z997,Z4486,Z7840,Z997⟩,⟨Z1730,(R Z5329 u96 96),Z1730,Z1730⟩,⟨(R u109 Z2362 109),(R (R (R Z6345 u16 16) u64 64) u80 80),(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨(R (R (R u8 Z374 8) u16 16) u24 24),Z3675,(R (R Z7435 u16 16) u80 80),(R (R (R u8 Z374 8) u16 16) u24 24)⟩,⟨(R (R Z1173 u24 24) u55 55),Z4912,(R (R Z1173 u24 24) u55 55),(R (R Z1173 u24 24) u55 55)⟩,⟨Z1869,Z5509,Z1869,Z1869⟩,⟨Z2575,(R Z6602 u40 40),Z2575,Z2575⟩⟩,⟨⟨Z545,Z3883,Z7546,Z545⟩,⟨Z1370,Z5059,Z1370,Z1370⟩,⟨Z2157,(R Z5718 u96 96),Z2157,Z2157⟩,⟨(R (R Z2835 u120 120) u127 127),(R (R (R Z6789 u16 16) u55 55) u80 80),(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3206,(R (R Z7073 u16 16) u80 80),(R u65 Z34 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4270 u96 96),(R Z7770 u40 40),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1502 29),(R Z5211 u96 96),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2275,Z6210,Z2275,Z2275⟩⟩,⟨⟨(R Z192 u72 72),Z3493,Z7323,(R Z192 u72 72)⟩,⟨Z1024,(R Z4531 u96 96),Z1024,Z1024⟩,⟨Z1765,(R Z5366 u96 96),Z1765,Z1765⟩,⟨Z2472,Z6412,Z2472,Z2472⟩⟩,⟨⟨Z469,Z3729,(R (R (R Z7452 u16 16) u64 64) u80 80),Z469⟩,⟨(R (R (R u88 (R Z1252 u72 72) 88) u96 96) u120 120),Z4939,(R (R (R u88 (R Z1252 u72 72) 88) u96 96) u120 120),(R (R (R u88 (R Z1252 u72 72) 88) u96 96) u120 120)⟩,⟨(R Z1950 u40 40),Z5542,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨Z2626,(R Z6652 u64 64),Z2626,Z2626⟩⟩,⟨⟨Z564,Z4074,Z7599,Z564⟩,⟨Z1408,Z5088,Z1408,Z1408⟩,⟨Z2179,Z5841,Z2179,Z2179⟩,⟨Z2942,Z6816,Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3318,(R (R Z7173 u16 16) u80 80),(R u65 Z66 65)⟩,⟨Z921,Z4350,(R Z7796 u64 64),Z921⟩,⟨(R u29 Z1554 29),(R Z5236 u96 96),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2313 109),(R Z6280 u55 55),(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨(R u8 Z261 8),Z3566,(R Z7375 u40 40),(R u8 Z261 8)⟩,⟨(R u29 Z1057 29),Z4583,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1827,Z5426,Z1827,Z1827⟩,⟨(R u113 Z2510 113),Z6508,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z496,Z3773,(R (R Z7468 u16 16) u80 80),Z496⟩,⟨Z1321,Z4970,Z1321,Z1321⟩,⟨Z1973,(R Z5601 u96 96),Z1973,Z1973⟩,⟨(R u113 Z2708 113),(R Z6708 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z591 u16 16),Z4115,(R Z7689 u40 40),(R Z591 u16 16)⟩,⟨Z1424,Z5109,Z1424,Z1424⟩,⟨Z2209,Z5986,Z2209,Z2209⟩,⟨(R Z2996 u124 124),(R Z6847 u64 64),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3393,(R Z7240 u40 40),(R u65 Z115 65)⟩,⟨Z967,Z4434,(R (R Z7816 u40 40) u64 64),Z967⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z5266 u96 96),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u45 Z2330 45),(R (R (R Z6317 u16 16) u40 40) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z300,Z3619,(R (R Z7406 u16 16) u80 80),Z300⟩,⟨(R u88 Z1122 88),Z4666,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1853,(R Z5457 u96 96),Z1853,Z1853⟩,⟨(R u49 Z2528 49),Z6552,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z512,Z3860,(R (R (R Z7484 u16 16) u55 55) u80 80),Z512⟩,⟨Z1347,(R Z5003 u96 96),Z1347,Z1347⟩,⟨(R u45 Z2084 45),(R Z5657 u96 96),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2752,Z6769,Z2752,Z2752⟩⟩,⟨⟨(R Z617 u80 80),Z4156,Z7716,(R Z617 u80 80)⟩,⟨(R (R Z1461 u96 96) u124 124),Z5133,(R (R Z1461 u96 96) u124 124),(R (R Z1461 u96 96) u124 124)⟩,⟨Z2233,Z6024,Z2233,Z2233⟩,⟨(R (R Z3050 u124 124) u127 127),Z6872,(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3158,(R (R (R Z6945 u16 16) u64 64) u80 80),(R u65 Z21 65)⟩,⟨Z722,Z4216,(R Z7746 u40 40),Z722⟩,⟨(R u93 Z1490 93),Z5194,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2255,Z6136,Z2255,Z2255⟩⟩,⟨⟨Z165,Z3455,(R (R Z7300 u16 16) u80 80),Z165⟩,⟨Z1004,Z4508,(R (R Z7851 u55 55) u64 64),Z1004⟩,⟨Z1749,(R Z5341 u96 96),Z1749,Z1749⟩,⟨(R u109 Z2409 109),Z6352,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z406,Z3682,(R (R Z7439 u16 16) u80 80),Z406⟩,⟨(R u88 Z1179 88),Z4919,(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨(R u45 (R u39 Z1885 39) 45),Z5516,(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,⟨(R u49 Z2590 49),(R Z6620 u40 40),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z550,Z3938,Z7555,Z550⟩,⟨Z1389,Z5063,Z1389,Z1389⟩,⟨Z2162,(R Z5732 u96 96),Z2162,Z2162⟩,⟨(R (R Z2839 u103 103) u127 127),Z6793,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R u63 (R (R (R Z3232 u47 47) u55 55) u61 61) 63) u64 64),(R (R Z7077 u16 16) u80 80),(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4296,(R (R Z7775 u40 40) u64 64),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1506 29),Z5216,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2283,Z6226,Z2283,Z2283⟩⟩,⟨⟨(R u65 Z221 65),Z3500,Z7347,(R u65 Z221 65)⟩,⟨(R u88 Z1028 88),(R Z4536 u96 96),(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z1800,Z5373,Z1800,Z1800⟩,⟨Z2482,Z6424,Z2482,Z2482⟩⟩,⟨⟨Z475,Z3738,(R (R Z7456 u16 16) u80 80),Z475⟩,⟨(R u29 Z1260 29),Z4943,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z1956,Z5553,Z1956,Z1956⟩,⟨(R u60 (R u56 Z2645 56) 60),Z6664,(R u60 (R u56 Z2645 56) 60),(R u60 (R u56 Z2645 56) 60)⟩⟩,⟨⟨Z569,(R Z4080 u96 96),(R (R Z7608 u40 40) u55 55),Z569⟩,⟨Z1412,Z5092,Z1412,Z1412⟩,⟨Z2184,Z5954,Z2184,Z2184⟩,⟨(R u60 Z2959 60),Z6833,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3328,(R (R Z7189 u16 16) u80 80),(R u65 Z70 65)⟩,⟨Z930,Z4370,(R Z7800 u40 40),Z930⟩,⟨(R u29 Z1564 29),Z5241,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2317 109),(R (R Z6293 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z281,Z3575,(R Z7379 u55 55),Z281⟩,⟨(R u93 Z1082 93),Z4596,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1834,Z5434,Z1834,Z1834⟩,⟨(R u113 Z2514 113),(R Z6518 u55 55),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z500,Z3826,(R (R Z7472 u16 16) u80 80),Z500⟩,⟨Z1328,Z4977,Z1328,Z1328⟩,⟨(R (R (R (R u39 Z1998 39) u40 40) u47 47) u55 55),Z5610,(R (R (R (R u39 Z1998 39) u40 40) u47 47) u55 55),(R (R (R (R u39 Z1998 39) u40 40) u47 47) u55 55)⟩,⟨(R u113 Z2720 113),(R (R Z6733 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z599,Z4124,(R Z7701 u55 55),Z599⟩,⟨(R u60 Z1428 60),(R Z5116 u96 96),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨Z2218,Z5996,Z2218,Z2218⟩,⟨(R u63 (R u60 Z3005 60) 63),(R Z6855 u64 64),(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3399,Z7258,(R u65 Z125 65)⟩,⟨Z979,Z4446,Z7821,Z979⟩,⟨Z1659,Z5279,Z1659,Z1659⟩,⟨(R u45 Z2334 45),(R (R Z6324 u16 16) u80 80),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R u39 (R u8 Z310 8) 39),Z3637,(R (R (R Z7410 u16 16) u64 64) u80 80),(R u39 (R u8 Z310 8) 39)⟩,⟨(R u88 Z1133 88),Z4686,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1857,Z5466,Z1857,Z1857⟩,⟨(R u49 Z2532 49),Z6562,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z522,Z3866,(R (R (R Z7488 u16 16) u64 64) u80 80),Z522⟩,⟨Z1353,(R Z5010 u96 96),Z1353,Z1353⟩,⟨(R u109 Z2116 109),Z5666,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2769,Z6773,Z2769,Z2769⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4167,Z7721,(R u45 (R u29 Z637 29) 45)⟩,⟨(R (R Z1465 u96 96) u124 124),(R Z5141 u96 96),(R (R Z1465 u96 96) u124 124),(R (R Z1465 u96 96) u124 124)⟩,⟨Z2237,(R (R Z6044 u16 16) u80 80),Z2237,Z2237⟩,⟨(R u60 Z3056 60),(R (R Z6880 u55 55) u64 64),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z3182 u61 61) u64 64),Z7020,(R u65 Z25 65)⟩,⟨(R (R Z748 u16 16) u47 47),Z4229,Z7752,(R (R Z748 u16 16) u47 47)⟩,⟨(R u93 Z1494 93),Z5198,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2260,(R (R Z6173 u16 16) u80 80),Z2260,Z2260⟩⟩,⟨⟨Z181,Z3462,(R (R Z7304 u16 16) u80 80),Z181⟩,⟨(R Z1015 u24 24),(R Z4516 u96 96),(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z1753,Z5350,Z1753,Z1753⟩,⟨(R (R (R Z2456 u40 40) u47 47) u64 64),Z6374,(R (R (R Z2456 u40 40) u47 47) u64 64),(R (R (R Z2456 u40 40) u47 47) u64 64)⟩⟩,⟨⟨(R u65 Z440 65),Z3708,(R (R (R Z7443 u16 16) u64 64) u80 80),(R u65 Z440 65)⟩,⟨(R u88 Z1183 88),Z4924,(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨(R Z1920 u103 103),Z5526,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2604 113),Z6630,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z556,Z4054,Z7581,Z556⟩,⟨Z1393,Z5068,Z1393,Z1393⟩,⟨Z2170,(R Z5741 u96 96),Z2170,Z2170⟩,⟨Z2893,Z6801,Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u63 (R (R (R Z3237 u47 47) u55 55) u61 61) 63),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u1 Z42 1)⟩,⟨Z883,Z4322,Z7780,Z883⟩,⟨(R u29 Z1510 29),Z5223,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R Z2291 u124 124),Z6244,(R Z2291 u124 124),(R Z2291 u124 124)⟩⟩,⟨⟨(R u65 Z233 65),Z3512,(R Z7354 u40 40),(R u65 Z233 65)⟩,⟨(R u88 Z1032 88),Z4556,(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨(R Z1814 u103 103),Z5398,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R Z2486 u80 80),(R Z6436 u55 55),(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨Z483,Z3758,(R (R (R Z7460 u16 16) u64 64) u80 80),Z483⟩,⟨(R u93 Z1287 93),Z4953,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1962,Z5570,Z1962,Z1962⟩,⟨Z2664,(R Z6672 u64 64),Z2664,Z2664⟩⟩,⟨⟨Z579,Z4094,Z7612,Z579⟩,⟨Z1416,Z5097,Z1416,Z1416⟩,⟨Z2188,Z5966,Z2188,Z2188⟩,⟨Z2979,Z6837,Z2979,Z2979⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3337,(R (R Z7195 u16 16) u80 80),(R u1 Z90 1)⟩,⟨Z934,Z4404,(R (R Z7804 u40 40) u55 55),Z934⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5248,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u109 Z2321 109),(R (R Z6306 u16 16) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z291,Z3595,Z7386,Z291⟩,⟨Z1095,Z4604,Z1095,Z1095⟩,⟨Z1845,Z5441,Z1845,Z1845⟩,⟨(R u113 Z2518 113),(R Z6532 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z504,Z3830,(R (R Z7476 u16 16) u80 80),Z504⟩,⟨Z1335,Z4985,Z1335,Z1335⟩,⟨(R (R (R u39 Z2003 39) u47 47) u55 55),Z5623,(R (R (R u39 Z2003 39) u47 47) u55 55),(R (R (R u39 Z2003 39) u47 47) u55 55)⟩,⟨(R u56 Z2736 56),Z6753,(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨Z606,Z4140,(R Z7705 u40 40),Z606⟩,⟨(R u60 Z1432 60),Z5121,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨Z2222,Z6006,Z2222,Z2222⟩,⟨(R u63 Z3016 63),(R (R Z6859 u40 40) u55 55),(R u63 Z3016 63),(R u63 Z3016 63)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3417,(R (R Z7268 u40 40) u55 55),(R u65 Z129 65)⟩,⟨Z984,Z4451,(R (R Z7829 u55 55) u64 64),Z984⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5296,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u45 Z2338 45),(R (R Z6332 u16 16) u80 80),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z343,Z3644,(R (R Z7416 u16 16) u80 80),Z343⟩,⟨(R u88 Z1137 88),Z4904,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1861,Z5476,Z1861,Z1861⟩,⟨(R u113 Z2552 113),Z6574,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z535,Z3875,Z7495,Z535⟩,⟨Z1357,Z5024,Z1357,Z1357⟩,⟨Z2136,Z5675,Z2136,Z2136⟩,⟨Z2779,(R (R Z6780 u16 16) u80 80),Z2779,Z2779⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4182,Z7730,(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1471 29),Z5151,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2241,(R Z6070 u40 40),Z2241,Z2241⟩,⟨(R u60 Z3066 60),(R (R Z6932 u16 16) u80 80),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3198,(R (R Z7068 u16 16) u80 80),(R u65 Z29 65)⟩,⟨(R Z772 u80 80),Z4246,(R Z7762 u64 64),(R Z772 u80 80)⟩,⟨(R u93 Z1498 93),Z5206,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨Z2269,Z6184,Z2269,Z2269⟩⟩,⟨⟨(R Z188 u72 72),Z3467,Z7309,(R Z188 u72 72)⟩,⟨(R u88 Z1020 88),(R Z4526 u96 96),(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨Z1760,Z5358,Z1760,Z1760⟩,⟨(R (R (R (R Z2460 u16 16) u40 40) u47 47) u64 64),(R Z6398 u64 64),(R (R (R (R Z2460 u16 16) u40 40) u47 47) u64 64),(R (R (R (R Z2460 u16 16) u40 40) u47 47) u64 64)⟩⟩,⟨⟨Z455,Z3716,(R (R Z7447 u16 16) u80 80),Z455⟩,⟨Z1200,Z4931,Z1200,Z1200⟩,⟨(R Z1945 u40 40),(R Z5535 u96 96),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u113 Z2614 113),(R Z6640 u55 55),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z560,Z4062,Z7586,Z560⟩,⟨Z1401,Z5078,Z1401,Z1401⟩,⟨Z2175,Z5797,Z2175,Z2175⟩,⟨(R u113 Z2928 113),(R Z6810 u40 40),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z3314 u96 96) u120 120) u127 127),(R (R Z7151 u40 40) u64 64),(R u65 Z62 65)⟩,⟨Z906,Z4336,Z7785,Z906⟩,⟨(R u93 Z1534 93),Z5229,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2298 45),Z6266,(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨(R u8 Z249 8),Z3536,Z7364,(R u8 Z249 8)⟩,⟨Z1039,Z4568,Z1039,Z1039⟩,⟨Z1820,Z5418,Z1820,Z1820⟩,⟨(R u113 Z2506 113),(R Z6448 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z489,Z3762,(R (R (R (R Z7464 u16 16) u40 40) u55 55) u80 80),Z489⟩,⟨Z1307,Z4961,Z1307,Z1307⟩,⟨Z1968,(R Z5587 u96 96),Z1968,Z1968⟩,⟨(R Z2677 u120 120),(R Z6694 u55 55),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R Z586 u16 16),Z4100,Z7621,(R Z586 u16 16)⟩,⟨(R u60 Z1420 60),(R Z5104 u96 96),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2198,Z5974,Z2198,Z2198⟩,⟨Z2991,Z6841,Z2991,Z2991⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3352,(R (R Z7199 u16 16) u80 80),(R u1 Z100 1)⟩,⟨Z958,(R Z4425 u96 96),(R Z7809 u40 40),Z958⟩,⟨(R u93 Z1593 93),(R Z5259 u96 96),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2325 109),(R (R Z6312 u16 16) u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨(R Z295 u72 72),Z3615,(R (R Z7402 u16 16) u80 80),(R Z295 u72 72)⟩,⟨(R Z1117 u24 24),Z4651,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1849,Z5449,Z1849,Z1849⟩,⟨(R u49 Z2523 49),Z6542,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z508,Z3841,(R (R Z7480 u16 16) u80 80),Z508⟩,⟨Z1342,Z4992,Z1342,Z1342⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),Z5645,(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,⟨(R u56 Z2747 56),(R (R Z6764 u16 16) u80 80),(R u56 Z2747 56),(R u56 Z2747 56)⟩⟩,⟨⟨(R Z613 u80 80),(R Z4147 u96 96),(R (R Z7711 u40 40) u64 64),(R Z613 u80 80)⟩,⟨Z1442,Z5128,Z1442,Z1442⟩,⟨Z2229,(R Z6016 u55 55),Z2229,Z2229⟩,⟨(R (R Z3046 u124 124) u127 127),Z6863,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u8 Z146 8),Z3428,(R Z7277 u64 64),(R u8 Z146 8)⟩,⟨Z989,Z4464,(R Z7833 u55 55),Z989⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5313,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u109 Z2358 109),(R (R Z6340 u16 16) u80 80),(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3654,(R (R Z7420 u16 16) u80 80),(R (R Z350 u72 72) u103 103)⟩,⟨Z1165,Z4908,Z1165,Z1165⟩,⟨Z1865,Z5492,Z1865,Z1865⟩,⟨(R u113 Z2556 113),(R Z6588 u55 55),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z541,Z3879,Z7516,Z541⟩,⟨Z1362,Z5045,Z1362,Z1362⟩,⟨Z2151,(R Z5710 u96 96),Z2151,Z2151⟩,⟨(R Z2783 u120 120),(R (R (R Z6785 u16 16) u40 40) u80 80),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R Z694 u16 16),Z4200,Z7735,(R Z694 u16 16)⟩,⟨(R u29 Z1477 29),Z5163,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2246,Z6094,Z2246,Z2246⟩,⟨(R (R u60 Z3073 60) u64 64),(R (R Z6937 u16 16) u80 80),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36304 ok36304)
