import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1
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
private def s29246 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 954863182198366262) (lf 57349) (lf 57349)) (node (lf 65424633258007) (lf 7822320306140008218676) (lf 65424633258007) (lf 65424633258007)) (node (lf 1810643) (lf 1098968479434702884) (lf 1810643) (lf 1810643)) (node (lf 1121531563521933496) (lf 9076545763175022510100) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 40133315338247) (lf 136353670520916) (lf 40133315338247) (lf 40133315338247)) (node (lf 1564831) (lf 1144026463994478656) (lf 1564831) (lf 1564831)) (node (lf 1925349) (lf 1071984265065775208) (lf 1925349) (lf 1925349)) (node (lf 3244303) (lf 1044949469739221014) (lf 3244303) (lf 3244303))) (node (node (lf 117110136283269) (lf 1144026463994478608) (lf 117110136283269) (lf 117110136283269)) (node (lf 7047028805) (lf 139653010145376) (lf 7047028805) (lf 7047028805)) (node (lf 108807456308923179341512744) (lf 8560117987306438590472) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3293511) (lf 7674737338654227218470) (lf 3293511) (lf 3293511))) (node (node (lf 57728185999399) (lf 136351521865768) (lf 57728185999399) (lf 57728185999399)) (node (lf 62128917192721) (lf 1130494775464869902) (lf 62128917192721) (lf 62128917192721)) (node (lf 13724904574675183108148) (lf 6051198666989325418510) (lf 13724904574675183108148) (lf 13724904574675183108148)) (node (lf 3416479) (lf 9003074085033454960744) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1597575) (lf 123156241842240) (lf 1597575) (lf 1597575)) (node (lf 1107989974220161190) (lf 1117009267900710964) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 8389402717) (lf 1130537658029604902) (lf 8389402717) (lf 8389402717)) (node (lf 16980484317) (lf 8560181044298291658772) (lf 16980484317) (lf 16980484317))) (node (node (lf 5033271307) (lf 139654621323390) (lf 5033271307) (lf 5033271307)) (node (lf 1728707) (lf 139654620758080) (lf 1728707) (lf 1728707)) (node (lf 7852597349) (lf 6789032397843495747592) (lf 7852597349) (lf 7852597349)) (node (lf 3522845) (lf 9076545771971115532324) (lf 3522845) (lf 3522845))) (node (node (lf 1515657) (lf 138555109113872) (lf 1515657) (lf 1515657)) (node (lf 128107132035209) (lf 1144052852273938544) (lf 128107132035209) (lf 128107132035209)) (node (lf 15906726091) (lf 8560226073697495678984) (lf 15906726091) (lf 15906726091)) (node (lf 3391835) (lf 8560172056890246201400) (lf 3391835) (lf 3391835))) (node (node (lf 129754989887628) (lf 123151745286184) (lf 129754989887628) (lf 129754989887628)) (node (lf 14430134419) (lf 1130494775867523092) (lf 14430134419) (lf 14430134419)) (node (lf 9298276040563618513076) (lf 7674584203072756809742) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 10939269136))) (node (node (node (lf 4630683653) (lf 1008918479804039244) (lf 4630683653) (lf 4630683653)) (node (lf 11585104751533025017898) (lf 7896107283534492270646) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 8523620447) (lf 1107986673805738040) (lf 8523620447) (lf 8523620447)) (node (lf 16980582625) (lf 1062939679260966934) (lf 16980582625) (lf 16980582625))) (node (node (lf 17043571204107) (lf 16643325968) (lf 17043571204107) (lf 17043571204107)) (node (lf 7822338331541218279556) (lf 1117010368754532424) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16443547845) (lf 8707529810309797806088) (lf 16443547845) (lf 16443547845)) (node (lf 3162411) (lf 8560181053094384680996) (lf 3162411) (lf 3162411))) (node (node (lf 1843359) (lf 8264961087021922041886) (lf 1843359) (lf 1843359)) (node (lf 59928551710733) (lf 1130512367248523272) (lf 59928551710733) (lf 59928551710733)) (node (lf 139104127590605) (lf 6789068428839538032652) (lf 139104127590605) (lf 139104127590605)) (node (lf 3178857) (lf 8781695115361749106744) (lf 3178857) (lf 3178857))) (node (node (lf 16308953267) (lf 14227767336) (lf 16308953267) (lf 16308953267)) (node (lf 134704470204565) (lf 101165472088086) (lf 134704470204565) (lf 134704470204565)) (node (lf 140204444672243) (lf 8560181040999756775438) (lf 140204444672243) (lf 140204444672243)) (lf 954852741804097566))) (node (node (node (lf 2617319431) (lf 1597552) (lf 2617319431) (lf 2617319431)) (node (lf 499765) (lf 9371909859828724056118) (lf 499765) (lf 499765)) (node (lf 1843423) (lf 1062958374113345606) (lf 1843423) (lf 1843423)) (node (lf 3350935) (lf 1044936275599491094) (lf 3350935) (lf 3350935))) (node (node (lf 1543675923) (lf 100063074762768) (lf 1543675923) (lf 1543675923)) (node (lf 8486466154191170060422) (lf 1144026463994773580) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16577798375) (lf 8707601867903835865096) (lf 16577798375) (lf 16577798375)) (node (lf 3408193) (lf 9076897052742051069988) (lf 3408193) (lf 3408193))) (node (node (lf 15369412773) (lf 138549069316126) (lf 15369412773) (lf 15369412773)) (node (lf 8707854109071898132676) (lf 747682759690207244) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 62129722695761) (lf 7674593209172499939340) (lf 62129722695761) (lf 62129722695761)) (node (lf 3195253) (lf 9076861041537218084932) (lf 3195253) (lf 3195253))) (node (node (lf 101716973625493) (lf 100067638165556) (lf 101716973625493) (lf 101716973625493)) (node (lf 1108007568553951430) (lf 828752499644497956) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 9372063017957968363734) (lf 6125057704176870785044) (lf 9372063017957968363734) (lf 9372063017957968363734)) (lf 819754099167117364)))) (node (node (node (node (lf 155655) (lf 963877534855512118) (lf 155655) (lf 155655)) (node (lf 93696104730989123407855638) (lf 918833287546896436) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1827027) (lf 828753601303609382) (lf 1827027) (lf 1827027)) (node (lf 2072827) (lf 8560117993903508357140) (lf 2072827) (lf 2072827))) (node (node (lf 9740061023700435124228) (lf 117660831318102) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1441187619047702584) (lf 917568) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1925351) (lf 1130538761970434152) (lf 1925351) (lf 1925351)) (node (lf 3277077) (lf 1108013059601661974) (lf 3277077) (lf 3277077))) (node (node (lf 47832446984211) (lf 917520) (lf 47832446984211) (lf 47832446984211)) (node (lf 5436416009) (lf 16913465468) (lf 5436416009) (lf 5436416009)) (node (lf 136904835915977) (lf 9076626821371245559816) (lf 136904835915977) (lf 136904835915977)) (node (lf 3342667) (lf 8560226090190170095654) (lf 3342667) (lf 3342667))) (node (node (lf 57727112224777) (lf 918834384642424872) (lf 57727112224777) (lf 57727112224777)) (node (lf 123709085556937) (lf 936833944174329870) (lf 123709085556937) (lf 123709085556937)) (node (lf 139104664576213) (lf 747675606019391502) (lf 139104664576213) (lf 139104664576213)) (lf 3359103))) (node (node (node (lf 1335443) (lf 918844280247222307) (lf 1335443) (lf 1335443)) (node (lf 35737953558569) (lf 1135006070466281524) (lf 35737953558569) (lf 35737953558569)) (node (lf 8389369933) (lf 1130511270958104632) (lf 8389369933) (lf 8389369933)) (node (lf 69826975227999) (lf 9002947938064399990804) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 13624270987) (lf 86865713807376) (lf 13624270987) (lf 13624270987)) (node (lf 97926090784102505085681668) (lf 7896125307828606435400) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7315693637) (lf 9076428662987640897544) (lf 7315693637) (lf 7315693637)) (node (lf 3522847) (lf 8560118002699601379364) (lf 3522847) (lf 3522847))) (node (node (lf 1269899) (lf 819741997224230942) (lf 1269899) (lf 1269899)) (node (lf 1044945627757707400) (lf 698139315229851656) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 68727060930667) (lf 9076734907762302648328) (lf 68727060930667) (lf 68727060930667)) (node (lf 3375457) (lf 9076680890955053170744) (lf 3375457) (lf 3375457))) (node (node (lf 1564815) (lf 954873077803057192) (lf 1564815) (lf 1564815)) (node (lf 5704933397) (lf 1130512368053829652) (lf 5704933397) (lf 5704933397)) (node (lf 9298276040562678857908) (lf 6789149494732342476814) (lf 9298276040562678857908) (lf 9298276040562678857908)) (lf 116561319460880))) (node (node (node (lf 11074084997) (lf 1135019264605519939) (lf 11074084997) (lf 11074084997)) (node (lf 2056381) (lf 9371864823832450269238) (lf 2056381) (lf 2056381)) (node (lf 8523603999) (lf 936856485035114564) (lf 8523603999) (lf 8523603999)) (node (lf 17047683296) (lf 828753594659684374) (lf 17047683296) (lf 17047683296))) (node (node (lf 1215988393071165446) (lf 98960341893136) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 1630279) (lf 123158993305676) (lf 1630279) (lf 1630279)) (node (lf 1892455) (lf 828737101985136648) (lf 1892455) (lf 1892455)) (node (lf 3424565) (lf 9076689887159191650340) (lf 3424565) (lf 3424565))) (node (node (lf 319523) (lf 918821190502973470) (lf 319523) (lf 319523)) (node (lf 59929625468997) (lf 1130531058946473992) (lf 59929625468997) (lf 59929625468997)) (node (lf 1135037413930598604) (lf 891789696731103244) (lf 1135037413930598604) (lf 1135037413930598604)) (node (lf 3309929) (lf 9076870042139403075640) (lf 3309929) (lf 3309929))) (node (node (lf 64324987412501) (lf 16912449576) (lf 64324987412501) (lf 64324987412501)) (node (lf 1098995421161226388) (lf 108862053597206) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 140204444672215) (lf 8707908115977032499214) (lf 140204444672215) (lf 140204444672215)) (lf 98966985670696))) (node (node (node (lf 4764852231) (lf 16912769148) (lf 4764852231) (lf 4764852231)) (node (lf 16980091061) (lf 1135007169977909302) (lf 16980091061) (lf 16980091061)) (node (lf 843877) (lf 1130537660177088582) (lf 843877) (lf 843877)) (node (lf 3547567) (lf 891820483057057814) (lf 3547567) (lf 3547567))) (node (node (lf 945853788618653843) (lf 112155286831120) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 4899528773) (lf 14227996756) (lf 4899528773) (lf 4899528773)) (node (lf 16040911047) (lf 6789149491433807593480) (lf 16040911047) (lf 16040911047)) (node (lf 3522881) (lf 8560118003799113007142) (lf 3522881) (lf 3522881))) (node (node (lf 30239321546759) (lf 9298122870339612098590) (lf 30239321546759) (lf 30239321546759)) (node (lf 8707854107422429315212) (lf 936833944040112140) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1990771) (lf 8707691942095406694412) (lf 1990771) (lf 1990771)) (node (lf 3342709) (lf 9002947965552190685254) (lf 3342709) (lf 3342709))) (node (node (lf 134702322458773) (lf 9297978767246163886132) (lf 134702322458773) (lf 134702322458773)) (node (lf 135254830145734) (lf 891802896575283236) (lf 135254830145734) (lf 135254830145734)) (node (lf 9372063017957162926262) (lf 7674584206371291693076) (lf 9372063017957162926262) (lf 9372063017957162926262)) (lf 12080930868)))) (node (node (node (node (lf 1106053) (lf 1135007172595253302) (lf 1106053) (lf 1106053)) (node (lf 135802102669479) (lf 117659824472116) (lf 135802102669479) (lf 135802102669479)) (node (lf 1728715) (lf 891803996086911014) (lf 1728715) (lf 1728715)) (node (lf 2072701) (lf 9076626827968315326484) (lf 2072701) (lf 2072701))) (node (node (lf 9740205152083120300038) (lf 1135024762163740739) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 175926223011896) (lf 116555749425216) (lf 175926223011896) (lf 175926223011896)) (node (lf 1990891) (lf 1108015261108060268) (lf 1990891) (lf 1990891)) (node (lf 3277079) (lf 6789149506826970382372) (lf 3277079) (lf 3277079))) (node (node (lf 47832446984199) (lf 116555749425168) (lf 47832446984199) (lf 47832446984199)) (node (lf 128106595147973) (lf 1117015867118059604) (lf 128106595147973) (lf 128106595147973)) (node (lf 128108541542600) (lf 8707745983091911983112) (lf 128108541542600) (lf 128108541542600)) (node (lf 3293521) (lf 9003056034351061729318) (lf 3293521) (lf 3293521))) (node (node (lf 1548453) (lf 1008906378532012072) (lf 1548453) (lf 1548453)) (node (lf 15034097868) (lf 1071941932995690510) (lf 15034097868) (lf 15034097868)) (node (lf 139104933028021) (lf 1044913185855029262) (lf 139104933028021) (lf 139104933028021)) (lf 3539327))) (node (node (node (lf 872488965) (lf 963880277192015907) (lf 872488965) (lf 872488965)) (node (lf 1405158271937331240) (lf 12214337590) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 15101305037) (lf 1130517868027969592) (lf 15101305037) (lf 15101305037)) (node (lf 17114783983) (lf 9076861015148939018260) (lf 17114783983) (lf 17114783983))) (node (node (lf 5167489035) (lf 1144001175226662928) (lf 5167489035) (lf 5167489035)) (node (lf 117111747322053) (lf 117661166649416) (lf 117111747322053) (lf 117111747322053)) (node (lf 6778560549) (lf 7674485120582419595272) (lf 6778560549) (lf 6778560549)) (node (lf 3309861) (lf 7305793448880598712356) (lf 3309861) (lf 3309861))) (node (node (lf 156136825651220) (lf 1134993975837786142) (lf 156136825651220) (lf 156136825651220)) (node (lf 15772262603) (lf 1130493675550572552) (lf 15772262603) (lf 15772262603)) (node (lf 68726792429645) (lf 9076842994153359736840) (lf 68726792429645) (lf 68726792429645)) (node (lf 3514795) (lf 8781541992974418231352) (lf 3514795) (lf 3514795))) (node (node (lf 130854635749518) (lf 1135017065582231592) (lf 130854635749518) (lf 130854635749518)) (node (lf 5704818709) (lf 1062934734143586324) (lf 5704818709) (lf 5704818709)) (node (lf 69826975162455) (lf 9076545759876487626766) (lf 69826975162455) (lf 69826975162455)) (lf 123156241842192))) (node (node (node (lf 13221601413) (lf 14228676692) (lf 13221601413) (lf 13221601413)) (node (lf 1466523) (lf 12214730806) (lf 1466523) (lf 1466523)) (node (lf 14967038111) (lf 1062957274601717828) (lf 14967038111) (lf 14967038111)) (node (lf 3195139) (lf 1044926379994693654) (lf 3195139) (lf 3195139))) (node (node (lf 9346855575561) (lf 136351521865744) (lf 9346855575561) (lf 9346855575561)) (node (lf 98531217821732469624815622) (lf 139651667968076) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7047274535) (lf 1062924286098063368) (lf 7047274535) (lf 7047274535)) (node (lf 3211577) (lf 9002947946860493013028) (lf 3211577) (lf 3211577))) (node (node (lf 1368227) (lf 109961766567966) (lf 1368227) (lf 1368227)) (node (lf 130305886871749) (lf 1130534357481406472) (lf 130305886871749) (lf 130305886871749)) (node (lf 13503584177088541573222) (lf 6789140486433576091660) (lf 13503584177088541573222) (lf 13503584177088541573222)) (node (lf 3260781) (lf 9002902928456405270596) (lf 3260781) (lf 3260781))) (node (node (lf 64324987297813) (lf 136353669611560) (lf 64324987297813) (lf 64324987297813)) (node (lf 5839151127) (lf 129752774836246) (lf 5839151127) (lf 5839151127)) (node (lf 136905775308983) (lf 828743699054903316) (lf 136905775308983) (lf 136905775308983)) (lf 112163272884264))) (node (node (node (lf 9597689991) (lf 17046683715) (lf 9597689991) (lf 9597689991)) (node (lf 4362592287) (lf 13422362688) (lf 4362592287) (lf 4362592287)) (node (lf 827427) (lf 1130531063778312272) (lf 827427) (lf 827427)) (node (lf 3293449) (lf 1071964470836232214) (lf 3293449) (lf 3293449))) (node (node (lf 3556941829) (lf 16643522576) (lf 3556941829) (lf 3556941829)) (node (lf 57729796874311) (lf 123159664394326) (lf 57729796874311) (lf 57729796874311)) (node (lf 15503777959) (lf 8560036922513145774088) (lf 15503777959) (lf 15503777959)) (node (lf 3227973) (lf 9076626837863919976486) (lf 3227973) (lf 3227973))) (node (node (lf 10847144912192639614982) (lf 1135043456143425566) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 62127843418185) (lf 1062934733606715404) (lf 62127843418185) (lf 62127843418185)) (node (lf 16577880275) (lf 7674737324360576057356) (lf 16577880275) (lf 16577880275)) (node (lf 3277175) (lf 9076843028238220197958) (lf 3277175) (lf 3277175))) (node (node (lf 9002839869819446395028) (lf 12080119860) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1549291054145634376) (lf 936838890701586468) (lf 1549291054145634376) (lf 1549291054145634376)) (node (lf 136905775554745) (lf 9076536755975767752724) (lf 136905775554745) (lf 136905775554745)) (lf 1008905283517022260)))) (node (node (node (node (lf 1597573) (lf 1597504) (lf 1597573) (lf 1597573)) (node (lf 9076653869361651925158) (lf 138550545711156) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1663131) (lf 1130531060959739942) (lf 1663131) (lf 1663131)) (node (lf 14020088513050138345532) (lf 8707745989688981749780) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 109960357789828) (lf 123158389456992) (lf 109960357789828) (lf 109960357789828)) (node (lf 680003) (lf 136353803845696) (lf 680003) (lf 680003)) (node (lf 1990819) (lf 1130538762373087342) (lf 1990819) (lf 1990819)) (node (lf 3391773) (lf 8560036937906308562980) (lf 3391773) (lf 3391773))) (node (node (lf 10256777044239291965446) (lf 117655261069328) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 128106595147913) (lf 1144050659156279382) (lf 128106595147913) (lf 128106595147913)) (node (lf 7449976939) (lf 8707754990291166740488) (lf 7449976939) (lf 7449976939)) (node (lf 3277145) (lf 9076870032243798425638) (lf 3277145) (lf 3277145))) (node (node (lf 1941693) (lf 109955995140136) (lf 1941693) (lf 1941693)) (node (lf 14430150867) (lf 137998641578004) (lf 14430150867) (lf 14430150867)) (node (lf 139104664461525) (lf 6125057700878335901710) (lf 139104664461525) (lf 139104664461525)) (lf 16644333635))) (node (node (node (lf 1409392645) (lf 954875284275494988) (lf 1409392645) (lf 1409392645)) (node (lf 16711622839) (lf 136351656181814) (lf 16711622839) (lf 16711622839)) (node (lf 16980353229) (lf 1130533261190987832) (lf 16980353229) (lf 16980353229)) (node (lf 9408965512754617893054) (lf 882795691481792534) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 13758472331) (lf 109955994943504) (lf 13758472331) (lf 13758472331)) (node (lf 117111478853765) (lf 138551887888456) (lf 117111478853765) (lf 117111478853765)) (node (lf 15638241445) (lf 6789068426640514777096) (lf 15638241445) (lf 15638241445)) (node (lf 3260711) (lf 8781532974780047196196) (lf 3260711) (lf 3260711))) (node (node (lf 52228882882575) (lf 810734801861902366) (lf 52228882882575) (lf 52228882882575)) (node (lf 1679437) (lf 1130504670667014152) (lf 1679437) (lf 1679437)) (node (lf 13429788193594314358860) (lf 9076897037348888281096) (lf 13429788193594314358860) (lf 13429788193594314358860)) (node (lf 3228003) (lf 8707800052675719594040) (lf 3228003) (lf 3228003))) (node (node (lf 12282405043) (lf 112157702848552) (lf 12282405043) (lf 12282405043)) (node (lf 134704470319301) (lf 90170355646486) (lf 134704470319301) (lf 134704470319301)) (node (lf 13798732086116386390070) (lf 7305793436785970806798) (lf 13798732086116386390070) (lf 13798732086116386390070)) (lf 810737553727979550))) (node (node (node (lf 7231862348606289805445) (lf 14362894422) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1548349) (lf 954863184077553718) (lf 1548349) (lf 1548349)) (node (lf 6510321745) (lf 936857584546742342) (lf 6510321745) (lf 6510321745)) (node (lf 3285391) (lf 1107976775717404694) (lf 3285391) (lf 3285391))) (node (node (lf 1225023080250851340) (lf 900819985864507408) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 127007083520135) (lf 9371900864724097204300) (lf 127007083520135) (lf 127007083520135)) (node (lf 7986798663) (lf 7231862342004387381256) (lf 7986798663) (lf 7986798663)) (node (lf 3391803) (lf 9076843009546522525732) (lf 3391803) (lf 3391803))) (node (node (lf 10773348921001831055364) (lf 116558836432926) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 130306960662733) (lf 698136016963354636) (lf 130306960662733) (lf 130306960662733)) (node (lf 139654017663206) (lf 8781388846397831544844) (lf 139654017663206) (lf 139654017663206)) (node (lf 3285391) (lf 9002947964452679057476) (lf 3285391) (lf 3285391))) (node (node (lf 99517816152213) (lf 16643915816) (lf 99517816152213) (lf 99517816152213)) (node (lf 7986667543) (lf 138005219033110) (lf 7986667543) (lf 7986667543)) (node (lf 140204310323415) (lf 1044916484389912596) (lf 140204310323415) (lf 140204310323415)) (lf 123158389325864))) (node (node (node (lf 13355835527) (lf 1008922875703066708) (lf 13355835527) (lf 13355835527)) (node (lf 8523341855) (lf 13690830912) (lf 8523341855) (lf 8523341855)) (node (lf 843811) (lf 1130537660848177232) (lf 843811) (lf 843811)) (node (lf 3244301) (lf 1062958370958917654) (lf 3244301) (lf 3244301))) (node (node (lf 14295408787) (lf 13422362640) (lf 14295408787) (lf 14295408787)) (node (lf 57729259986953) (lf 139652339056726) (lf 57729259986953) (lf 57729259986953)) (node (lf 57731139051561) (lf 9076545756577952743432) (lf 57731139051561) (lf 57731139051561)) (node (lf 3162439) (lf 8707745999584586399782) (lf 3162439) (lf 3162439))) (node (node (lf 31338833174565) (lf 900818886352863272) (lf 31338833174565) (lf 31338833174565)) (node (lf 62127843418129) (lf 1130537656284774412) (lf 62127843418129) (lf 62127843418129)) (node (lf 2007157) (lf 9076734909961325903884) (lf 2007157) (lf 2007157)) (node (lf 3187075) (lf 8781695128555888640080) (lf 3187075) (lf 3187075))) (node (node (lf 34638441930775) (lf 136351521964084) (lf 34638441930775) (lf 34638441930775)) (node (lf 189122443116616) (lf 1062939682415673380) (lf 189122443116616) (lf 189122443116616)) (node (lf 16712114409) (lf 7674593213570546450452) (lf 16712114409) (lf 16712114409)) (lf 1144013272338382900))))) (node (node (node (node (node (lf 90117) (lf 954870335600754742) (lf 90117) (lf 90117)) (node (lf 65424633159703) (lf 7896107282434980642868) (lf 65424633159703) (lf 65424633159703)) (node (lf 1810635) (lf 1130537657895387172) (lf 1810635) (lf 1810635)) (node (lf 2056315) (lf 7231952420594004721684) (lf 2056315) (lf 2056315))) (node (node (lf 22541129293829) (lf 1135023665269669972) (lf 22541129293829) (lf 22541129293829)) (node (lf 2089151) (lf 14227767360) (lf 2089151) (lf 2089151)) (node (lf 1990885) (lf 1130534363923857512) (lf 1990885) (lf 1990885)) (node (lf 3408145) (lf 1107999865461932054) (lf 3408145) (lf 3408145))) (node (node (lf 954862087049461892) (lf 14227767312) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 4899512329) (lf 2031728) (lf 4899512329) (lf 4899512329)) (node (lf 13282128667113555558440) (lf 8707691939896383438856) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3342663) (lf 8560181054193896308774) (lf 3342663) (lf 3342663))) (node (node (lf 57727112241161) (lf 1135006070465789992) (lf 57727112241161) (lf 57727112241161)) (node (lf 12396716473473078755400) (lf 828747553117241358) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 139104933028083) (lf 6789068429939049660430) (lf 139104933028083) (lf 139104933028083)) (node (lf 3441021) (lf 9076861061328427384936) (lf 3441021) (lf 3441021)))) (node (node (node (lf 1204363) (lf 16644333632) (lf 1204363) (lf 1204363)) (node (lf 1515577) (lf 9298113875234985246772) (lf 1515577) (lf 1515577)) (node (lf 794717) (lf 1107976778201088038) (lf 794717) (lf 794717)) (node (lf 16980484285) (lf 9002902902068126203924) (lf 16980484285) (lf 16980484285))) (node (node (lf 5033287691) (lf 1144052854756982908) (lf 5033287691) (lf 5033287691)) (node (lf 1613893) (lf 1144052852273938496) (lf 1613893) (lf 1613893)) (node (lf 7047258181) (lf 7305541231908302716936) (lf 7047258181) (lf 7047258181)) (node (lf 3359007) (lf 7231952429390097743908) (lf 3359007) (lf 3359007))) (node (node (lf 12349243528) (lf 139654620758032) (lf 12349243528) (lf 12349243528)) (node (lf 1044949476249747652) (lf 698134917183275016) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16040943819) (lf 8707800026287440527368) (lf 16040943819) (lf 16040943819)) (node (lf 3490139) (lf 8707746009480191049784) (lf 3490139) (lf 3490139))) (node (node (lf 1564839) (lf 138546787123240) (lf 1564839) (lf 1564839)) (node (lf 16309182611) (lf 828747553519894548) (lf 16309182611) (lf 16309182611)) (node (lf 9298276040563618382004) (lf 8560027918612425900046) (lf 9298276040563618382004) (lf 9298276040563618382004)) (lf 112155286855696))) (node (node (node (lf 4630814725) (lf 112157702848579) (lf 4630814725) (lf 4630814725)) (node (lf 1564861) (lf 918834387058524214) (lf 1564861) (lf 1564861)) (node (lf 6510338079) (lf 1130538758749208632) (lf 6510338079) (lf 6510338079)) (node (lf 17047716088) (lf 1071946878649925654) (lf 17047716088) (lf 17047716088))) (node (node (lf 17043571204103) (lf 138546786926608) (lf 17043571204103) (lf 17043571204103)) (node (lf 8412634141899923931268) (lf 9298122893429356281928) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16443547813) (lf 9002677715489687502856) (lf 16443547813) (lf 16443547813)) (node (lf 3244331) (lf 8707755005684329529380) (lf 3244331) (lf 3244331))) (node (node (lf 1835166) (lf 1116992773749653534) (lf 1835166) (lf 1835166)) (node (lf 59928820162629) (lf 936833943771676680) (lf 59928820162629) (lf 59928820162629)) (node (lf 16980484325) (lf 8707529812508821061644) (lf 16980484325) (lf 16980484325)) (node (lf 3211625) (lf 9003056044246666379320) (lf 3211625) (lf 3211625))) (node (node (lf 16308920467) (lf 14362001448) (lf 16308920467) (lf 16308920467)) (node (lf 1098999269653364932) (lf 138001057775638) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 136905775538391) (lf 9076689875064563744782) (lf 136905775538391) (lf 136905775538391)) (lf 136350381883422))) (node (node (node (lf 4764803079) (lf 2031779) (lf 4764803079) (lf 4764803079)) (node (lf 8389107765) (lf 1117015865104793654) (lf 8389107765) (lf 8389107765)) (node (lf 15101305041) (lf 1130533262130511942) (lf 15101305041) (lf 15101305041)) (node (lf 3416479) (lf 1062950674377408534) (lf 3416479) (lf 3416479))) (node (node (lf 12013707411) (lf 136351656099856) (lf 12013707411) (lf 12013707411)) (node (lf 1035945575395639430) (lf 9372081008709192351820) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15638257863) (lf 8781388844198808289288) (lf 15638257863) (lf 15638257863)) (node (lf 3440961) (lf 7231952430489609371686) (lf 3440961) (lf 3440961))) (node (node (lf 125906229436549) (lf 139648580960286) (lf 125906229436549) (lf 125906229436549)) (node (lf 8117504253868195217548) (lf 828747552983023628) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1657386792662171728) (lf 9076545758776975998988) (lf 1657386792662171728) (lf 1657386792662171728)) (node (lf 3228021) (lf 8560226107782356140102) (lf 3228021) (lf 3228021))) (node (node (lf 134702591025317) (lf 7822239241346715402292) (lf 134702591025317) (lf 134702591025317)) (node (lf 122060220809414) (lf 1130504672546062372) (lf 122060220809414) (lf 122060220809414)) (node (lf 9372063017957968363702) (lf 6789140490831622602772) (lf 9372063017957968363702) (lf 9372063017957968363702)) (lf 98966985769012)))) (node (node (node (node (lf 286727) (lf 1008906383028650038) (lf 286727) (lf 286727)) (node (lf 101717107957927) (lf 9298077846437966217268) (lf 101717107957927) (lf 101717107957927)) (node (lf 1827019) (lf 1130504672680280102) (lf 1827019) (lf 1827019)) (node (lf 2089211) (lf 8707691946493453205524) (lf 2089211) (lf 2089211))) (node (node (lf 9740205138888510980100) (lf 136353804476502) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1441187619047702584) (lf 2031680) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1990887) (lf 1071986464089030764) (lf 1990887) (lf 1990887)) (node (lf 3293461) (lf 1108015258624950294) (lf 3293461) (lf 3293461))) (node (node (lf 30238650327047) (lf 2031632) (lf 30238650327047) (lf 30238650327047)) (node (lf 57729796874249) (lf 17047683198) (lf 57729796874249) (lf 57729796874249)) (node (lf 136904835899593) (lf 7305793433487435923464) (lf 136904835899593) (lf 136904835899593)) (node (lf 3457357) (lf 8707800042780114944038) (lf 3457357) (lf 3457357))) (node (node (lf 57728185999369) (lf 12214255656) (lf 57728185999369) (lf 57728185999369)) (node (lf 123159329734856) (lf 1044920335231418382) (lf 123159329734856) (lf 123159329734856)) (node (lf 139104664576181) (lf 882783596853772302) (lf 139104664576181) (lf 139104664576181)) (lf 3383707))) (node (node (node (lf 1597587) (lf 918844288233209928) (lf 1597587) (lf 1597587)) (node (lf 35737953542185) (lf 1144013269855240244) (lf 35737953542185) (lf 35737953542185)) (node (lf 761933) (lf 891813891691561016) (lf 761933) (lf 761933)) (node (lf 69826975227967) (lf 8707908119275567382548) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 909811796654784651) (lf 918821190502694928) (lf 909811796654784651) (lf 909811796654784651)) (node (lf 97926681079912863791333380) (lf 918844282663174216) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315693605) (lf 6051171642093026263048) (lf 7315693605) (lf 7315693605)) (node (lf 3178789) (lf 8707691955289546227748) (lf 3178789) (lf 3178789))) (node (node (lf 6241296397) (lf 918821190502776862) (lf 6241296397) (lf 6241296397)) (node (lf 1044949476249747592) (lf 85221278138376) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 68726792478797) (lf 8707908112678497615880) (lf 68726792478797) (lf 68726792478797)) (node (lf 3408225) (lf 7674737348549831868472) (lf 3408225) (lf 3408225))) (node (node (lf 1958079) (lf 963880277192015912) (lf 1958079) (lf 1958079)) (node (lf 64327135158293) (lf 1130517865612050452) (lf 64327135158293) (lf 64327135158293)) (node (lf 2023543) (lf 7231871352502177021966) (lf 2023543) (lf 2023543)) (lf 117658683621392))) (node (node (node (lf 13221568645) (lf 1144026468625399884) (lf 13221568645) (lf 13221568645)) (node (lf 1564851) (lf 116560447045686) (lf 1564851) (lf 1564851)) (node (lf 15101321431) (lf 1130517868833275972) (lf 15101321431) (lf 15101321431)) (node (lf 16913465568) (lf 882796790993436694) (lf 16913465568) (lf 16913465568))) (node (node (lf 10671480971) (lf 12080021520) (lf 10671480971) (lf 10671480971)) (node (lf 12027736550504451858498) (lf 13691125836) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 7449944167) (lf 882780298318888968) (lf 7449944167) (lf 7449944167)) (node (lf 3359031) (lf 8560226089090658467876) (lf 3359031) (lf 3359031))) (node (node (lf 352291) (lf 10603724830) (lf 352291) (lf 352291)) (node (lf 59928551661581) (lf 1062934733338279944) (lf 59928551661581) (lf 59928551661581)) (node (lf 1957999) (lf 936825693675896844) (lf 1957999) (lf 1957999)) (node (lf 3342697) (lf 9076897063737167347768) (lf 3342697) (lf 3342697))) (node (node (lf 31339638464533) (lf 17046683688) (lf 31339638464533) (lf 31339638464533)) (node (lf 9003002017000365523092) (lf 138001997414422) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 140204444672183) (lf 9076861011850404134926) (lf 140204444672183) (lf 140204444672183)) (lf 100066497314856))) (node (node (node (lf 2617434119) (lf 16912449603) (lf 2617434119) (lf 2617434119)) (node (lf 2072765) (lf 1144014369366868022) (lf 2072765) (lf 2072765)) (node (lf 876645) (lf 1107994370387132486) (lf 876645) (lf 876645)) (node (lf 3178761) (lf 936856480001851414) (lf 3178761) (lf 3178761))) (node (node (lf 1220629) (lf 524304) (lf 1220629) (lf 1220629)) (node (lf 57729259987013) (lf 16644735060) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040911015) (lf 7231871349203642138632) (lf 16040911015) (lf 16040911015)) (node (lf 3547567) (lf 8707691956389057855526) (lf 3547567) (lf 3547567))) (node (node (lf 10846928731713944436742) (lf 9371909846634584522782) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 8707854109071898083468) (lf 1130517865075179532) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7986913395) (lf 9076626823570268815372) (lf 7986913395) (lf 7986913395)) (node (lf 3162487) (lf 9076734941847163109446) (lf 3162487) (lf 3162487))) (node (node (lf 6936804533563976614036) (lf 9371765743541136310324) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 6510272597) (lf 891802894427799588) (lf 6510272597) (lf 6510272597)) (node (lf 9372058511608756486326) (lf 8560027921910960783380) (lf 9372058511608756486326) (lf 9372058511608756486326)) (lf 12080144436)))) (node (node (node (node (lf 1138821) (lf 1144014371850010678) (lf 1138821) (lf 1138821)) (node (lf 135801968418983) (lf 123157382692916) (lf 135801968418983) (lf 135801968418983)) (node (lf 2056403) (lf 1130512369261789222) (lf 2056403) (lf 2056403)) (node (lf 68727329366077) (lf 7305793440084505690132) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 9740205152083120300036) (lf 1144031964036055126) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 565315) (lf 136353669611584) (lf 565315) (lf 565315)) (node (lf 1925315) (lf 1130538762238869612) (lf 1925315) (lf 1925315)) (node (lf 3293463) (lf 7231871364596804927524) (lf 3293463) (lf 3293463))) (node (node (lf 10256632915856606773254) (lf 136353669611536) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 110514274869385) (lf 136353669840980) (lf 110514274869385) (lf 110514274869385)) (node (lf 1117020816129425608) (lf 9076680864566774104072) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3424597) (lf 9076843010646034153510) (lf 3424597) (lf 3424597))) (node (node (lf 1351821) (lf 136351656099880) (lf 1351821) (lf 1351821)) (node (lf 15034097864) (lf 1130534357884059662) (lf 15034097864) (lf 15034097864)) (node (lf 136905641205973) (lf 1071934784021905422) (lf 136905641205973) (lf 136905641205973)) (lf 98966985793588))) (node (node (node (lf 1409359877) (lf 1135017065582231619) (lf 1409359877) (lf 1409359877)) (node (lf 1405158271937314856) (lf 954863182198341686) (lf 1405158271937314856) (lf 1405158271937314856)) (node (lf 16980386013) (lf 1044936279022436408) (lf 16980386013) (lf 16980386013)) (node (lf 17114783935) (lf 9076897043945958047764) (lf 17114783935) (lf 17114783935))) (node (node (lf 1140957189) (lf 98959536488464) (lf 1140957189) (lf 1140957189)) (node (lf 125907840344261) (lf 123158724870216) (lf 125907840344261) (lf 125907840344261)) (node (lf 15906709733) (lf 8559928836122088685576) (lf 15906709733) (lf 15906709733)) (node (lf 3326245) (lf 7674728330355460833316) (lf 3326245) (lf 3326245))) (node (node (lf 156136825651212) (lf 7527082316872943042590) (lf 156136825651212) (lf 156136825651212)) (node (lf 13758980235) (lf 747682759421771784) (lf 13758980235) (lf 13758980235)) (node (lf 13429788193594314408036) (lf 9003074032256896827400) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3539297) (lf 9002902921859335503928) (lf 3539297) (lf 3539297))) (node (node (lf 1466419) (lf 1144024264971190312) (lf 1466419) (lf 1466419)) (node (lf 7852433429) (lf 1130533258775068692) (lf 7852433429) (lf 7852433429)) (node (lf 69826975031351) (lf 7231952417295469838350) (lf 69826975031351) (lf 69826975031351)) (lf 123158389325840))) (node (node (node (lf 11074183301) (lf 14362001443) (lf 11074183301) (lf 11074183301)) (node (lf 2056371) (lf 16644489270) (lf 2056371) (lf 2056371)) (node (lf 17114587295) (lf 1130533261996294212) (lf 17114587295) (lf 17114587295)) (node (lf 3219847) (lf 1062940778772611094) (lf 3219847) (lf 3219847))) (node (node (lf 44531361898509) (lf 1135006070465789968) (lf 44531361898509) (lf 44531361898509)) (node (lf 12027736550504384708614) (lf 954875278705459276) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7986864231) (lf 1107960283042856968) (lf 7986864231) (lf 7986864231)) (node (lf 3277113) (lf 9076734923155465437220) (lf 3277113) (lf 3277113))) (node (node (lf 1466531) (lf 112160789856286) (lf 1466531) (lf 1466531)) (node (lf 112713566560397) (lf 1130537656016338952) (lf 112713566560397) (lf 112713566560397)) (node (lf 1648379043718709350) (lf 7231862344203410636812) (lf 1648379043718709350) (lf 1648379043718709350)) (node (lf 3309933) (lf 9076689904751377694788) (lf 3309933) (lf 3309933))) (node (node (lf 93091568025198314593337364) (lf 1135023662652096552) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6376054807) (lf 138004682096662) (lf 6376054807) (lf 6376054807)) (node (lf 140204310421719) (lf 882786895388655636) (lf 140204310421719) (lf 140204310421719)) (lf 116559171977256))) (node (node (node (lf 11208302727) (lf 17047249022) (lf 11208302727) (lf 11208302727)) (node (lf 8523358271) (lf 954873077803057216) (lf 8523358271) (lf 8523358271)) (node (lf 876647) (lf 1062963871671484496) (lf 876647) (lf 876647)) (node (lf 3326217) (lf 1107993268392067094) (lf 3326217) (lf 3326217))) (node (node (lf 5704687637) (lf 138546787123216) (lf 5704687637) (lf 5704687637)) (node (lf 44535120453641) (lf 14362214486) (lf 44535120453641) (lf 44535120453641)) (node (lf 9076870068535266164902) (lf 8707610875103090622472) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3260741) (lf 7305793449980110340134) (lf 3260741) (lf 3260741))) (node (node (lf 12282290311) (lf 9372080983420424912926) (lf 12282290311) (lf 12282290311)) (node (lf 44535388905489) (lf 1130533258238197772) (lf 44535388905489) (lf 44535388905489)) (node (lf 16577880243) (lf 8560181039900245147660) (lf 16577880243) (lf 16577880243)) (node (lf 3309943) (lf 9076861042636729712710) (lf 3309943) (lf 3309943))) (node (node (lf 9002857884217955877012) (lf 954862082686713908) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1549291054145634376) (lf 1130517866685792292) (lf 1549291054145634376) (lf 1549291054145634376)) (node (lf 16712130793) (lf 6789149498030877360148) (lf 16712130793) (lf 16712130793)) (lf 1008913530995081268)))) (node (node (node (node (lf 1138823) (lf 116553870237760) (lf 1138823) (lf 1138823)) (node (lf 1107989974287311026) (lf 139650057355316) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 9224371956932425629850) (lf 1062940781927301158) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 114852565098911132447113276) (lf 8781532965983954173972) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1138699) (lf 1135030262339436640) (lf 1138699) (lf 1138699)) (node (lf 1614019) (lf 138546787516480) (lf 1614019) (lf 1614019)) (node (lf 8929278100447367282850) (lf 1130538762775740532) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3440925) (lf 8707610890496253411364) (lf 3440925) (lf 3440925))) (node (node (lf 1220745) (lf 136353803845648) (lf 1220745) (lf 1220745)) (node (lf 128107132035269) (lf 9372081019704308629600) (lf 128107132035269) (lf 128107132035269)) (node (lf 7315742763) (lf 8781541966586139164680) (lf 7315742763) (lf 7315742763)) (node (lf 3293529) (lf 9076897053841562697766) (lf 3293529) (lf 3293529))) (node (node (lf 1941645) (lf 112155286831144) (lf 1941645) (lf 1941645)) (node (lf 16309199059) (lf 738675560972320788) (lf 16309199059) (lf 16309199059)) (node (lf 139104664461493) (lf 6789140487533087719438) (lf 139104664461493) (lf 139104664461493)) (lf 89620801110032))) (node (node (node (lf 2483134469) (lf 963882476215304259) (lf 2483134469) (lf 2483134469)) (node (lf 16711622837) (lf 1135007169977516086) (lf 16711622837) (lf 16711622837)) (node (lf 1135030266232471756) (lf 1071957876786708536) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 17114833145) (lf 891802890870751254) (lf 17114833145) (lf 17114833145))) (node (node (lf 13758472325) (lf 112155286634512) (lf 13758472325) (lf 13758472325)) (node (lf 125908377247941) (lf 139651399532616) (lf 125908377247941) (lf 125908377247941)) (node (lf 16443613413) (lf 7231790284410349322248) (lf 16443613413) (lf 16443613413)) (node (lf 3309863) (lf 9002893903664964468772) (lf 3309863) (lf 3309863))) (node (node (lf 1288081174635470870) (lf 1116991674238009374) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 44535388921925) (lf 882790748243132424) (lf 44535388921925) (lf 44535388921925)) (node (lf 139104127639757) (lf 6051171644292049518604) (lf 139104127639757) (lf 139104127639757)) (node (lf 3260771) (lf 8781587028970692018232) (lf 3260771) (lf 3260771))) (node (node (lf 12148170899) (lf 136353132675112) (lf 12148170899) (lf 12148170899)) (node (lf 117112149942421) (lf 137999715434518) (lf 117112149942421) (lf 117112149942421)) (node (lf 13798732086116386258998) (lf 8560172033800502018062) (lf 13798732086116386258998) (lf 13798732086116386258998)) (lf 819744752982736926))) (node (node (node (lf 1105927) (lf 15033172035) (lf 1105927) (lf 1105927)) (node (lf 4362575925) (lf 1117009268034928694) (lf 4362575925) (lf 4362575925)) (node (lf 1585320401457348688) (lf 1130517868967493702) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3293443) (lf 882806686598234134) (lf 3293443) (lf 3293443))) (node (node (lf 1225023080250851336) (lf 918834384642424848) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 1035945575462789314) (lf 9371909871923351961676) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7986798631) (lf 7305649318299359805448) (lf 7986798631) (lf 7986798631)) (node (lf 3506491) (lf 8781713118765142343716) (lf 3506491) (lf 3506491))) (node (node (lf 88255274414891845003001860) (lf 117658348077086) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 130306960629957) (lf 1130484879725854732) (lf 130306960629957) (lf 130306960629957)) (node (lf 62129856946281) (lf 9076536751577721241612) (lf 62129856946281) (lf 62129856946281)) (node (lf 3408241) (lf 9076734940747651481668) (lf 3408241) (lf 3408241))) (node (node (lf 134702322573477) (lf 138555109113896) (lf 134702322573477) (lf 134702322573477)) (node (lf 65426780905495) (lf 747687708499165220) (lf 65426780905495) (lf 65426780905495)) (node (lf 140204310323383) (lf 1062930883167830036) (lf 140204310323383) (lf 140204310323383)) (lf 10939662376))) (node (node (node (lf 13356032135) (lf 1008922877850550356) (lf 13356032135) (lf 13356032135)) (node (lf 1564855) (lf 954875276826345536) (lf 1564855) (lf 1564855)) (node (lf 942147) (lf 1130538760359821392) (lf 942147) (lf 942147)) (node (lf 3293453) (lf 1071965570347876374) (lf 3293453) (lf 3293453))) (node (node (lf 12147925125) (lf 109958679560208) (lf 12147925125) (lf 12147925125)) (node (lf 5436416069) (lf 15033303136) (lf 5436416069) (lf 5436416069)) (node (lf 62129453998121) (lf 7231952413996934955016) (lf 62129453998121) (lf 62129453998121)) (node (lf 3211591) (lf 8781532975879558823974) (lf 3211591) (lf 3211591))) (node (node (lf 22542605918217) (lf 12080021544) (lf 22542605918217) (lf 22542605918217)) (node (lf 62128917192777) (lf 1107970729880502284) (lf 62128917192777) (lf 62128917192777)) (node (lf 68727329415221) (lf 8707908114877520871436) (lf 68727329415221) (lf 68727329415221)) (node (lf 3219847) (lf 9003056057440805912656) (lf 3219847) (lf 3219847))) (node (node (lf 31339772698647) (lf 1135006070465888308) (lf 31339772698647) (lf 31339772698647)) (node (lf 778333) (lf 1130533259848810532) (lf 778333) (lf 778333)) (node (lf 16712114361) (lf 8560036929110215540756) (lf 16712114361) (lf 16712114361)) (lf 100066497396790))))) (node (node (node (node (node (lf 155653) (lf 963870386754863158) (lf 155653) (lf 155653)) (node (lf 93694038668630720082395158) (lf 112162266251316) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 2056413) (lf 1107975678689460260) (lf 2056413) (lf 2056413)) (node (lf 1024123) (lf 7305739396888977145876) (lf 1024123) (lf 1024123))) (node (node (lf 40134925950981) (lf 1135023662652096579) (lf 40134925950981) (lf 40134925950981)) (node (lf 17114325151) (lf 14362001472) (lf 17114325151) (lf 17114325151)) (node (lf 1876163) (lf 1130537662458789992) (lf 1876163) (lf 1876163)) (node (lf 3457297) (lf 1062977062656868374) (lf 3457297) (lf 3457297))) (node (node (lf 30238650327059) (lf 14362001424) (lf 30238650327059) (lf 30238650327059)) (node (lf 57729259970569) (lf 16912449648) (lf 57729259970569) (lf 57729259970569)) (node (lf 13282160193960348811304) (lf 8781478916191355863048) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3162443) (lf 9002902911963730853926) (lf 3162443) (lf 3162443))) (node (node (lf 31338833158153) (lf 100059853537320) (lf 31338833158153) (lf 31338833158153)) (node (lf 12396644407632368042000) (lf 1130511268139532302) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 136905641320661) (lf 8707529813608332689422) (lf 136905641320661) (lf 136905641320661)) (node (lf 3506557) (lf 9076870070726705397868) (lf 3506557) (lf 3506557)))) (node (node (node (lf 1335435) (lf 138549404860480) (lf 1335435) (lf 1335435)) (node (lf 35737953558581) (lf 9371900851529957670964) (lf 35737953558581) (lf 35737953558581)) (node (lf 8389369941) (lf 1130538757541249062) (lf 8389369941) (lf 8389369941)) (node (lf 9335178535360133824700) (lf 8560226080294565445652) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 9597722763) (lf 1144052856904466556) (lf 9597722763) (lf 9597722763)) (node (lf 46734412161093) (lf 112163608428616) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047258149) (lf 7674476113383164837896) (lf 7047258149) (lf 7047258149)) (node (lf 3408159) (lf 7305739405685070168100) (lf 3408159) (lf 3408159))) (node (node (lf 1302683) (lf 1144052852273938448) (lf 1302683) (lf 1302683)) (node (lf 936859236700815496) (lf 698136016694919176) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1126030764565946570) (lf 8781587002582412951560) (lf 1126030764565946570) (lf 1126030764565946570)) (node (lf 3539291) (lf 8781532985775163473976) (lf 3539291) (lf 3539291))) (node (node (lf 1368207) (lf 918844280247222312) (lf 1368207) (lf 1368207)) (node (lf 8929188018558074372242) (lf 1130504671472320532) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 9150688575524852891828) (lf 8781388847497343172622) (lf 9150688575524852891828) (lf 9150688575524852891828)) (lf 1597456))) (node (node (node (lf 9463472261) (lf 112163273179212) (lf 9463472261) (lf 9463472261)) (node (lf 1548467) (lf 1117004869988352054) (lf 1548467) (lf 1548467)) (node (lf 8523604055) (lf 891820488761327684) (lf 8523604055) (lf 8523604055)) (node (lf 139654890193120) (lf 1098968476816801814) (lf 139654890193120) (lf 139654890193120))) (node (node (lf 9961376916589078724614) (lf 139646432772112) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 8412670170696942895236) (lf 116561923440716) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15369543845) (lf 9076464691784659927048) (lf 15369543845) (lf 15369543845)) (node (lf 3309867) (lf 8781541981979301953572) (lf 3309867) (lf 3309867))) (node (node (lf 1335331) (lf 9297978755151535980574) (lf 1335331) (lf 1335331)) (node (lf 44535388872717) (lf 1130517864806744072) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906676941) (lf 738667307118805004) (lf 15906676941) (lf 15906676941)) (node (lf 3228009) (lf 8781713129760258621496) (lf 3228009) (lf 3228009))) (node (node (lf 8929043885775664726162) (lf 917544) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 990909030104334484) (lf 107762541953046) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 136905775538359) (lf 8560226076996030562318) (lf 136905775538359) (lf 136905775538359)) (lf 1134996726899245086))) (node (node (node (lf 1543626759) (lf 2031683) (lf 1543626759) (lf 1543626759)) (node (lf 1024061) (lf 9371954895824997842998) (lf 1024061) (lf 1024061)) (node (lf 1843421) (lf 1071965573368102982) (lf 1843421) (lf 1843421)) (node (lf 3482023) (lf 1098979471933243414) (lf 3482023) (lf 3482023))) (node (node (lf 14161191059) (lf 1135007169977434128) (lf 14161191059) (lf 14161191059)) (node (lf 1646665) (lf 117661971955796) (lf 1646665) (lf 1646665)) (node (lf 15638257831) (lf 9002749773083725561864) (lf 15638257831) (lf 15638257831)) (node (lf 3473729) (lf 7305739406784581795878) (lf 3473729) (lf 3473729))) (node (node (lf 1026919682161262724) (lf 1117009266424315934) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 8707800064226900869260) (lf 1130511268005314572) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1657386792662138960) (lf 7231952416195958210572) (lf 1657386792662138960) (lf 1657386792662138960)) (node (lf 3277173) (lf 8707800060372300988486) (lf 3277173) (lf 3277173))) (node (node (lf 134702591025301) (lf 8264961099116549947444) (lf 134702591025301) (lf 134702591025301)) (node (lf 135254830145746) (lf 882795697320525860) (lf 135254830145746) (lf 135254830145746)) (node (lf 9372063017957968232630) (lf 7231862348601457147924) (lf 9372063017957968232630) (lf 9372063017957968232630)) (lf 900818892459933748)))) (node (node (node (node (lf 548871) (lf 1008913531129298998) (lf 548871) (lf 548871)) (node (lf 135802102669491) (lf 9371864822732938641460) (lf 135802102669491) (lf 135802102669491)) (node (lf 2056415) (lf 882796796832153638) (lf 2056415) (lf 2056415)) (node (lf 2056435) (lf 8781478922788425629716) (lf 2056435) (lf 2056435))) (node (node (lf 79791760605864921497911300) (lf 136353804738646) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 175926223028284) (lf 16912449600) (lf 175926223028284) (lf 175926223028284)) (node (lf 1892547) (lf 1130534364192292972) (lf 1892547) (lf 1892547)) (node (lf 3162391) (lf 1108016358136594454) (lf 3162391) (lf 3162391))) (node (node (lf 47830836371463) (lf 16912449552) (lf 47830836371463) (lf 47830836371463)) (node (lf 7047028745) (lf 139654889193596) (lf 7047028745) (lf 7047028745)) (node (lf 1117020816129425608) (lf 7674728314962298044424) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3178833) (lf 8707908129171172032550) (lf 3178833) (lf 3178833))) (node (node (lf 10920724715757726105608) (lf 954863182198259752) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 123159329734856) (lf 1130531059349127182) (lf 123159329734856) (lf 123159329734856)) (node (lf 139104933028069) (lf 891790796242731022) (lf 139104933028069) (lf 139104933028069)) (lf 3408255))) (node (node (node (lf 7158066364012550996100) (lf 13423370312) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1405158271937331252) (lf 9372080995515052818484) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 1024093) (lf 1130512370469748792) (lf 1024093) (lf 1024093)) (node (lf 14093884496544902398014) (lf 9003056024455457079316) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1155085) (lf 10603446288) (lf 1155085) (lf 1155085)) (node (lf 97926681115941660810297348) (lf 9371864833728054919240) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7852564549) (lf 6124958618387998687240) (lf 7852564549) (lf 7852564549)) (node (lf 3195173) (lf 9002839860469435924516) (lf 3195173) (lf 3195173))) (node (node (lf 156134677839884) (lf 10603528222) (lf 156134677839884) (lf 156134677839884)) (node (lf 1044949476249731208) (lf 137997836271624) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 68727060930661) (lf 8781695088973470040072) (lf 68727060930661) (lf 68727060930661)) (node (lf 3473761) (lf 8560181064089500958776) (lf 3473761) (lf 3473761))) (node (node (lf 1958031) (lf 109958679560232) (lf 1958031) (lf 1958031)) (node (lf 6241820693) (lf 1044920335634071572) (lf 6241820693) (lf 6241820693)) (node (lf 69826975260759) (lf 7674593210272011567118) (lf 69826975260759) (lf 69826975260759)) (lf 117653516083216))) (node (node (node (lf 10000375941) (lf 14228414548) (lf 10000375941) (lf 10000375941)) (node (lf 1564827) (lf 117659958689846) (lf 1564827) (lf 1564827)) (node (lf 17114603743) (lf 1044942876092203076) (lf 17114603743) (lf 17114603743)) (node (lf 3162371) (lf 891803990382395414) (lf 3162371) (lf 3162371))) (node (node (lf 10671480967) (lf 954862082686615568) (lf 10671480967) (lf 10671480967)) (node (lf 12027664485213765386246) (lf 16644669516) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 7986815079) (lf 936823494652641288) (lf 7986815079) (lf 7986815079)) (node (lf 3424567) (lf 8707800041680603316260) (lf 3424567) (lf 3424567))) (node (node (lf 417827) (lf 136350045569054) (lf 417827) (lf 417827)) (node (lf 100344237589254090412032012) (lf 1130533257969762312) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 69826572574827) (lf 1107962482066112524) (lf 69826572574827) (lf 69826572574827)) (node (lf 3195245) (lf 7674737355146901635140) (lf 3195245) (lf 3195245))) (node (node (lf 64325255864357) (lf 963886874261880872) (lf 64325255864357) (lf 64325255864357)) (node (lf 1098999269653250196) (lf 127553751547926) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 136905775440087) (lf 738671705165316116) (lf 136905775440087) (lf 136905775440087)) (lf 10939269160))) (node (node (node (lf 4764917767) (lf 16913031292) (lf 4764917767) (lf 4764917767)) (node (lf 1564735) (lf 1144050657008795702) (lf 1564735) (lf 1564735)) (node (lf 942181) (lf 1130538759688732742) (lf 942181) (lf 942181)) (node (lf 3211529) (lf 1044942872669356054) (lf 3211529) (lf 3211529))) (node (node (lf 3556941843) (lf 116553870213136) (lf 3556941843) (lf 3556941843)) (node (lf 40136939708425) (lf 138552693194836) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577781959) (lf 7305658325498614562824) (lf 16577781959) (lf 16577781959)) (node (lf 3178821) (lf 8781478932684030279718) (lf 3178821) (lf 3178821))) (node (node (lf 10847144904496058220550) (lf 1008893185466564638) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1712209) (lf 1044920335097200652) (lf 1712209) (lf 1712209)) (node (lf 7718199347) (lf 7305793435686459179020) (lf 7718199347) (lf 7718199347)) (node (lf 3211639) (lf 8781695123058330501190) (lf 3211639) (lf 3211639))) (node (node (lf 9002857885867424759972) (lf 900818886352961588) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6510272585) (lf 1130512369127571492) (lf 6510272585) (lf 6510272585)) (node (lf 16712130805) (lf 8707601874500905631764) (lf 16712130805) (lf 16712130805)) (lf 954870335466537012)))) (node (node (node (node (lf 1204357) (lf 1335360) (lf 1204357) (lf 1204357)) (node (lf 135802505322663) (lf 12080513076) (lf 135802505322663) (lf 135802505322663)) (node (lf 1728667) (lf 1130517866820010022) (lf 1728667) (lf 1728667)) (node (lf 14020088513050675347516) (lf 7674728321559367811092) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 13490004103) (lf 1144031966183538774) (lf 13490004103) (lf 13490004103)) (node (lf 581699) (lf 1144030862041055296) (lf 581699) (lf 581699)) (node (lf 1925283) (lf 1130537662861443182) (lf 1925283) (lf 1925283)) (node (lf 3326231) (lf 7305658340891777351716) (lf 3326231) (lf 3326231))) (node (node (lf 10256777031044682629126) (lf 1135023662652096528) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 128107132035271) (lf 1144030862041284692) (lf 128107132035271) (lf 128107132035271)) (node (lf 136355080093896) (lf 7674737322161552801800) (lf 136355080093896) (lf 136355080093896)) (node (lf 3178841) (lf 9076861025044543668262) (lf 3178841) (lf 3178841))) (node (node (lf 1941669) (lf 1135007169977434152) (lf 1941669) (lf 1941669)) (node (lf 1728595) (lf 1107970730014720014) (lf 1728595) (lf 1728595)) (node (lf 136905641205941) (lf 1098956382188781582) (lf 136905641205941) (lf 136905641205941)) (lf 100066497421366))) (node (node (node (lf 2483101701) (lf 13691543628) (lf 2483101701) (lf 2483101701)) (node (lf 12416639157) (lf 1008906378532094006) (lf 12416639157) (lf 12416639157)) (node (lf 14832804045) (lf 1130531062167699512) (lf 14832804045) (lf 14832804045)) (node (lf 17114718431) (lf 747687700647411734) (lf 17114718431) (lf 17114718431))) (node (node (lf 5167521805) (lf 100059182333968) (lf 5167521805) (lf 5167521805)) (node (lf 112713432342661) (lf 13422690376) (lf 112713432342661) (lf 112713432342661)) (node (lf 16443580645) (lf 9076437670186895654920) (lf 16443580645) (lf 16443580645)) (node (lf 3162407) (lf 8560172045895129923620) (lf 3162407) (lf 3162407))) (node (node (lf 1302559) (lf 98966650126366) (lf 1302559) (lf 1302559)) (node (lf 15772246155) (lf 1130494775062216712) (lf 15772246155) (lf 15772246155)) (node (lf 13429734148749317144652) (lf 9076861008551869251592) (lf 13429734148749317144652) (lf 13429734148749317144652)) (node (lf 3162467) (lf 9076689898154307928120) (lf 3162467) (lf 3162467))) (node (node (lf 3691421747) (lf 13690830888) (lf 3691421747) (lf 3691421747)) (node (lf 64327135043605) (lf 1130537656821645332) (lf 64327135043605) (lf 64327135043605)) (node (lf 65427854778423) (lf 7674674275065304383502) (lf 65427854778423) (lf 65427854778423)) (lf 138549404860432))) (node (node (node (lf 13221666949) (lf 14362632278) (lf 13221666949) (lf 13221666949)) (node (lf 2056347) (lf 138550679928886) (lf 2056347) (lf 2056347)) (node (lf 1843297) (lf 1130534361507938372) (lf 1843297) (lf 1843297)) (node (lf 3227907) (lf 1071947978161569814) (lf 3227907) (lf 3227907))) (node (node (lf 44531361898505) (lf 1144013269854748688) (lf 44531361898505) (lf 44531361898505)) (node (lf 127008023060679) (lf 1117009269511323724) (lf 127008023060679) (lf 127008023060679)) (node (lf 7449927751) (lf 6125057697579801018376) (lf 7449927751) (lf 7449927751)) (node (lf 3309881) (lf 8707908128071660404772) (lf 3309881) (lf 3309881))) (node (node (lf 1351717) (lf 8265060166213724373022) (lf 1351717) (lf 1351717)) (node (lf 130306155323589) (lf 1107970729612066824) (lf 130306155323589) (lf 130306155323589)) (node (lf 17114718443) (lf 7305649320498383061004) (lf 17114718443) (lf 17114718443)) (node (lf 3162479) (lf 8560226106682844512324) (lf 3162479) (lf 3162479))) (node (node (lf 101716973740197) (lf 136353803845672) (lf 101716973740197) (lf 101716973740197)) (node (lf 7986667591) (lf 138005084798998) (lf 7986667591) (lf 7986667591)) (node (lf 140204310421687) (lf 891794094777614356) (lf 140204310421687) (lf 140204310421687)) (lf 116561319460904))) (node (node (node (lf 13355786375) (lf 963886879429279828) (lf 13355786375) (lf 13355786375)) (node (lf 4228309023) (lf 963880277192015936) (lf 4228309023) (lf 4228309023)) (node (lf 942183) (lf 1130533262801600592) (lf 942183) (lf 942183)) (node (lf 3178765) (lf 936857579513495574) (lf 3178765) (lf 3178765))) (node (node (lf 10182981059645083369476) (lf 139646432968720) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 7047028807) (lf 16644751446) (lf 7047028807) (lf 7047028807)) (node (lf 1908841) (lf 8781397851398063046664) (lf 1908841) (lf 1908841)) (node (lf 3293509) (lf 7674728331454972461094) (lf 3293509) (lf 3293509))) (node (node (lf 15503646887) (lf 819754091852234792) (lf 15503646887) (lf 15503646887)) (node (lf 62128917192781) (lf 1071941932861472780) (lf 62128917192781) (lf 62128917192781)) (node (lf 16309182643) (lf 9076689873965052117004) (lf 16309182643) (lf 16309182643)) (node (lf 3342711) (lf 9076897071433748742214) (lf 3342711) (lf 3342711))) (node (node (lf 9002857885867424645268) (lf 1008905279020466228) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 189121772027976) (lf 1044925283906158628) (lf 189121772027976) (lf 189121772027976)) (node (lf 16712130745) (lf 7231871355800711905300) (lf 16712130745) (lf 16712130745)) (lf 136351522775092)))) (node (node (node (node (lf 1204359) (lf 116561319460928) (lf 1204359) (lf 1204359)) (node (lf 1107986675685277862) (lf 7896161325630509187124) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 6510321749) (lf 1130533259983028262) (lf 6510321749) (lf 6510321749)) (node (lf 16980549869) (lf 9076680871163843870740) (lf 16980549869) (lf 16980549869))) (node (node (lf 1006739467) (lf 138555109433468) (lf 1006739467) (lf 1006739467)) (node (lf 1630403) (lf 139646433361984) (lf 1630403) (lf 1630403)) (node (lf 1876069) (lf 6051162634893771505672) (lf 1876069) (lf 1876069)) (node (lf 3473693) (lf 8781397866791225835556) (lf 3473693) (lf 3473693))) (node (node (lf 1515669) (lf 16643915792) (lf 1515669) (lf 1515669)) (node (lf 114912455598217) (lf 138555109113968) (lf 114912455598217) (lf 114912455598217)) (node (lf 7449960523) (lf 9002902895471056437256) (lf 7449960523) (lf 7449960523)) (node (lf 3342681) (lf 7305793459875714990136) (lf 3342681) (lf 3342681))) (node (node (lf 15906152589) (lf 524328) (lf 15906152589) (lf 15906152589)) (node (lf 14295916691) (lf 1130493676355878932) (lf 14295916691) (lf 14295916691)) (node (lf 139104664330421) (lf 7231862345302922264590) (lf 139104664330421) (lf 139104664330421)) (lf 98966985670672))) (node (node (node (lf 4630618117) (lf 963882483530252364) (lf 4630618117) (lf 4630618117)) (node (lf 136351858475188) (lf 109963377180726) (lf 136351858475188) (lf 136351858475188)) (node (lf 1826911) (lf 1130534360702631992) (lf 1826911) (lf 1826911)) (node (lf 17114833121) (lf 936838887815544854) (lf 17114833121) (lf 17114833121))) (node (node (lf 112159649513604) (lf 327696) (lf 112159649513604) (lf 112159649513604)) (node (lf 117111747289221) (lf 7896161336625625464904) (lf 117111747289221) (lf 117111747289221)) (node (lf 15906676933) (lf 7305577260705321746440) (lf 15906676933) (lf 15906676933)) (node (lf 3326247) (lf 9076680879959936892964) (lf 3326247) (lf 3326247))) (node (node (lf 1288081174635470862) (lf 819741997895434270) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 59928820162635) (lf 1130511267736879112) (lf 59928820162635) (lf 59928820162635)) (node (lf 16980484331) (lf 6789041407241773760524) (lf 16980484331) (lf 16980484331)) (node (lf 3309923) (lf 9002947957855609290808) (lf 3309923) (lf 3309923))) (node (node (lf 16308936883) (lf 1135019264605519912) (lf 16308936883) (lf 16308936883)) (node (lf 134705007206597) (lf 91269867290646) (lf 134705007206597) (lf 134705007206597)) (node (lf 13798700558169410289718) (lf 8781532962685419290638) (lf 13798700558169410289718) (lf 13798700558169410289718)) (lf 10940039198))) (node (node (node (lf 1006706695) (lf 15033983072) (lf 1006706695) (lf 1006706695)) (node (lf 532541) (lf 9298113876334496874550) (lf 532541) (lf 532541)) (node (lf 15101321425) (lf 1044943975603830854) (lf 15101321425) (lf 15101321425)) (node (lf 3318163) (lf 891813885987192854) (lf 3318163) (lf 3318163))) (node (node (lf 1225023080250834952) (lf 12214255632) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 963880284776317062) (lf 1117015866581188684) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 6912794663) (lf 7674584199774221926408) (lf 6912794663) (lf 6912794663)) (node (lf 3350935) (lf 9003074047650059616292) (lf 3350935) (lf 3350935))) (node (node (lf 10773348927598900822020) (lf 10604118046) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 121509793800333) (lf 738675560435449868) (lf 121509793800333) (lf 121509793800333)) (node (lf 62129856946257) (lf 6789149493632830849036) (lf 62129856946257) (lf 62129856946257)) (node (lf 3457393) (lf 8707908145663846449220) (lf 3457393) (lf 3457393))) (node (node (lf 103916265447589) (lf 1144052852273938472) (lf 103916265447589) (lf 103916265447589)) (node (lf 135804116164807) (lf 1130494776941264932) (lf 135804116164807) (lf 135804116164807)) (node (lf 140204310192311) (lf 1098959680723664916) (lf 140204310192311) (lf 140204310192311)) (lf 13087146024))) (node (node (node (lf 1122313) (lf 116561319690324) (lf 1122313) (lf 1122313)) (node (lf 12819292319) (lf 136353132675136) (lf 12819292319) (lf 12819292319)) (node (lf 106994141370981130044981282) (lf 1062977065811017832) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3162383) (lf 1098987168514752534) (lf 3162383) (lf 3162383))) (node (node (lf 14295408773) (lf 13690830864) (lf 14295408773) (lf 14295408773)) (node (lf 57729796874309) (lf 16644833376) (lf 57729796874309) (lf 57729796874309)) (node (lf 13282160193960349040712) (lf 7305739390291907379208) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3227975) (lf 9002893904764476096550) (lf 3227975) (lf 3227975))) (node (node (lf 57727112241189) (lf 954862082686615592) (lf 57727112241189) (lf 57727112241189)) (node (lf 53331750363153) (lf 738675560569667598) (lf 53331750363153) (lf 53331750363153)) (node (lf 68727329300533) (lf 9076861010750892507148) (lf 68727329300533) (lf 68727329300533)) (node (lf 3375485) (lf 9076843033735778336848) (lf 3375485) (lf 3375485))) (node (node (lf 65424767508519) (lf 1144013269854847028) (lf 65424767508519) (lf 65424767508519)) (node (lf 12765696389844770111562) (lf 1071946881670430756) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 136905641238713) (lf 8707610881700160389140) (lf 136905641238713) (lf 136905641238713)) (lf 12215148598))))) (node (node (node (node (node (lf 286725) (lf 963870381587324982) (lf 286725) (lf 286725)) (node (lf 93696104730989123407855654) (lf 7822338320538517733428) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1810587) (lf 1130538757407031332) (lf 1810587) (lf 1810587)) (node (lf 1040507) (lf 7674674278363839266836) (lf 1040507) (lf 1040507))) (node (node (lf 40134926016521) (lf 1144030866671910996) (lf 40134926016521) (lf 40134926016521)) (node (lf 1441187619047702584) (lf 15033172032) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1876131) (lf 1108013062084804712) (lf 1876131) (lf 1876131)) (node (lf 3195157) (lf 1099005860212703254) (lf 3195157) (lf 3195157))) (node (node (lf 47830836371475) (lf 15033171984) (lf 47830836371475) (lf 47830836371475)) (node (lf 7047094345) (lf 17046683760) (lf 7047094345) (lf 7047094345)) (node (lf 13282160193960214593576) (lf 9002839845076273135624) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 3244363) (lf 9076689888258703278118) (lf 3244363) (lf 3244363))) (node (node (lf 57728185999397) (lf 900819985864507432) (lf 57728185999397) (lf 57728185999397)) (node (lf 12396716465226405969936) (lf 1130512367651176462) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 136905641320629) (lf 738668406630432782) (lf 136905641320629) (lf 136905641320629)) (node (lf 3539325) (lf 9076897092324469669996) (lf 3539325) (lf 3539325)))) (node (node (node (lf 1597579) (lf 138546787147840) (lf 1597579) (lf 1597579)) (node (lf 31339772813353) (lf 9371909858729212428340) (lf 31339772813353) (lf 31339772813353)) (node (lf 761941) (lf 882806692436803640) (lf 761941) (lf 761941)) (node (lf 2089087) (lf 8707800032884510294036) (lf 2089087) (lf 2089087))) (node (node (lf 13624254603) (lf 86864103194640) (lf 13624254603) (lf 13624254603)) (node (lf 97926681115943860034904130) (lf 7822338331533634011208) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7852630117) (lf 8559919828922833928200) (lf 7852630117) (lf 7852630117)) (node (lf 3490079) (lf 7674674287159932289060) (lf 3490079) (lf 3490079))) (node (node (lf 1269907) (lf 810734797835272222) (lf 1269907) (lf 1269907)) (node (lf 8560226109437932765320) (lf 1130481580922486792) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1941613) (lf 9002947931467330224136) (lf 1941613) (lf 1941613)) (node (lf 3318163) (lf 9002893914660080746552) (lf 3318163) (lf 3318163))) (node (node (lf 1958055) (lf 13422362664) (lf 1958055) (lf 1958055)) (node (lf 1744981) (lf 891797948303196180) (lf 1744981) (lf 1744981)) (node (lf 9298262528114529304756) (lf 9076536752677232869390) (lf 9298262528114529304756) (lf 9298262528114529304756)) (lf 116559171977232))) (node (node (node (lf 10000343173) (lf 136353133649996) (lf 10000343173) (lf 10000343173)) (node (lf 1548443) (lf 9298077847537477845046) (lf 1548443) (lf 1548443)) (node (lf 6376054815) (lf 1130512371275055172) (lf 6376054815) (lf 6376054815)) (node (lf 17047716064) (lf 1107975676205760534) (lf 17047716064) (lf 17047716064))) (node (node (lf 1215980696489771014) (lf 819754091852234768) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 8412670172895966150788) (lf 117661435084876) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 9003074085041038983332) (lf 747672307484508168) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3277107) (lf 9002902910864219226148) (lf 3277107) (lf 3277107))) (node (node (lf 303139) (lf 9371765731446508404766) (lf 303139) (lf 303139)) (node (lf 59928820162573) (lf 1044920334828765192) (lf 59928820162573) (lf 59928820162573)) (node (lf 16980484301) (lf 882782497342144524) (lf 16980484301) (lf 16980484301)) (node (lf 3260777) (lf 9076861034940148318264) (lf 3260777) (lf 3260777))) (node (node (lf 1482805) (lf 2031656) (lf 1482805) (lf 1482805)) (node (lf 1098999269653364884) (lf 138001863180310) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 140204444672231) (lf 9076734911060837531662) (lf 140204444672231) (lf 140204444672231)) (lf 1144003926154002462))) (node (node (node (lf 2617368583) (lf 2031811) (lf 2617368583) (lf 2617368583)) (node (lf 1548469) (lf 136351656575030) (lf 1548469) (lf 1548469)) (node (lf 1843409) (lf 1130534361642156102) (lf 1843409) (lf 1843409)) (node (lf 3514795) (lf 1107986671322202134) (lf 3514795) (lf 3514795))) (node (node (lf 14161436819) (lf 1144014369366392848) (lf 14161436819) (lf 14161436819)) (node (lf 44535120453701) (lf 123159530176596) (lf 44535120453701) (lf 44535120453701)) (node (lf 16577847527) (lf 9076536749378697986056) (lf 16577847527) (lf 16577847527)) (node (lf 3506497) (lf 7674674288259443916838) (lf 3506497) (lf 3506497))) (node (node (lf 1368103) (lf 9371900839435329765406) (lf 1368103) (lf 1368103)) (node (lf 8707854109071898132620) (lf 1130512367516958732) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1657386792527921232) (lf 7674674273965792755724) (lf 1657386792527921232) (lf 1657386792527921232)) (node (lf 3309941) (lf 8781587036667273412678) (lf 3309941) (lf 3309941))) (node (node (lf 103915996881045) (lf 819754095744565300) (lf 103915996881045) (lf 103915996881045)) (node (lf 135254360342726) (lf 1130511269615927332) (lf 135254360342726) (lf 135254360342726)) (node (lf 9150697582724241866934) (lf 7305649324896429572116) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 918833290969448500)))) (node (node (node (node (lf 77978150488493595035746308) (lf 136351656992822) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 135802505339063) (lf 116560312827956) (lf 135802505339063) (lf 135802505339063)) (node (lf 1826971) (lf 1130511269750145062) (lf 1826971) (lf 1826971)) (node (lf 2056427) (lf 9002839851673342902292) (lf 2056427) (lf 2056427))) (node (node (lf 9740205152082650513412) (lf 1135024764781297750) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 175926223028280) (lf 17046683712) (lf 175926223028280) (lf 175926223028280)) (node (lf 1892515) (lf 1130537662727225452) (lf 1892515) (lf 1892515)) (node (lf 3211543) (lf 1108019656671526934) (lf 3211543) (lf 3211543))) (node (node (lf 47832447049751) (lf 17046683664) (lf 47832447049751) (lf 47832447049751)) (node (lf 114912455614661) (lf 9371909876321398472788) (lf 114912455614661) (lf 114912455614661)) (node (lf 136355080093924) (lf 8560172030501967134728) (lf 136355080093924) (lf 136355080093924)) (node (lf 3244369) (lf 8781695105466144456742) (lf 3244369) (lf 3244369))) (node (node (lf 1342130965958639626) (lf 963870381587218472) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 14027423944) (lf 1062934733740933134) (lf 14027423944) (lf 14027423944)) (node (lf 139104933028053) (lf 936826793187524622) (lf 139104933028053) (lf 139104933028053)) (lf 3506559))) (node (node (node (lf 1089541) (lf 954873077803057187) (lf 1089541) (lf 1089541)) (node (lf 1405154423445291048) (lf 918834384642506806) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 15101305045) (lf 936849887965347896) (lf 15101305045) (lf 15101305045)) (node (lf 14093884496544365527102) (lf 9003074038853966594068) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1140957195) (lf 1134993975837704208) (lf 1140957195) (lf 1140957195)) (node (lf 97926681115943859833552900) (lf 116561655005256) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7852564517) (lf 6789041405042750504968) (lf 7852564517) (lf 7852564517)) (node (lf 3260709) (lf 9076626836764408348708) (lf 3260709) (lf 3260709))) (node (node (lf 156136825323532) (lf 136350045372446) (lf 156136825323532) (lf 156136825323532)) (node (lf 12175328511995280900106) (lf 738675560167014408) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 68727060930637) (lf 9003056017858387312648) (lf 68727060930637) (lf 68727060930637)) (node (lf 3490145) (lf 8707755016679445807160) (lf 3490145) (lf 3490145))) (node (node (lf 16040386703) (lf 136352864206888) (lf 16040386703) (lf 16040386703)) (node (lf 7852433477) (lf 1130531059751780372) (lf 7852433477) (lf 7852433477)) (node (lf 69826975260727) (lf 8560036925811680657422) (lf 69826975260727) (lf 69826975260727)) (lf 117660831105040))) (node (node (node (lf 11074117765) (lf 14227767363) (lf 11074117765) (lf 11074117765)) (node (lf 2056383) (lf 123157516910646) (lf 2056383) (lf 2056383)) (node (lf 17114587351) (lf 1130531062973005892) (lf 17114587351) (lf 17114587351)) (node (lf 3187075) (lf 936839987327189014) (lf 3187075) (lf 3187075))) (node (node (lf 86871016292486) (lf 98963563118608) (lf 86871016292486) (lf 86871016292486)) (node (lf 12027736542807803314182) (lf 138552156323916) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7047274567) (lf 1044909887320145928) (lf 7047274567) (lf 7047274567)) (node (lf 3178809) (lf 8781587017975575740452) (lf 3178809) (lf 3178809))) (node (node (lf 1351843) (lf 1144001175226941470) (lf 1351843) (lf 1351843)) (node (lf 114912724082885) (lf 1071941932593037320) (lf 114912724082885) (lf 114912724082885)) (node (lf 69826572574823) (lf 6125057699778824273932) (lf 69826572574823) (lf 69826572574823)) (node (lf 3244397) (lf 8560181070686570725444) (lf 3244397) (lf 3244397))) (node (node (lf 64325255864341) (lf 116555749425192) (lf 64325255864341) (lf 64325255864341)) (node (lf 1761367) (lf 138004279394326) (lf 1761367) (lf 1761367)) (node (lf 136905775440055) (lf 747678904554274836) (lf 136905775440055) (lf 136905775440055)) (lf 112155286634531))) (node (node (node (lf 4765048839) (lf 17046986878) (lf 4765048839) (lf 4765048839)) (node (lf 4362592311) (lf 9372080996614564446262) (lf 4362592311) (lf 4362592311)) (node (lf 827459) (lf 1044949473161969744) (lf 827459) (lf 827459)) (node (lf 3260681) (lf 1062957271447273494) (lf 3260681) (lf 3260681))) (node (node (lf 5704425491) (lf 7516717072) (lf 5704425491) (lf 5704425491)) (node (lf 5436416071) (lf 139652204838996) (lf 5436416071) (lf 5436416071)) (node (lf 16577781927) (lf 7674593206973476683784) (lf 16577781927) (lf 16577781927)) (node (lf 3195205) (lf 9002839861568947552294) (lf 3195205) (lf 3195205))) (node (node (lf 88859811120682653817520134) (lf 1144001175227334686) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 53331750395977) (lf 1130531059214909452) (lf 53331750395977) (lf 53331750395977)) (node (lf 16577896691) (lf 8560172032700990390284) (lf 16577896691) (lf 16577896691)) (node (lf 3252619) (lf 9003056051943247773766) (lf 3252619) (lf 3252619))) (node (node (lf 9002857885867424759956) (lf 918833285130879028) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 6510256201) (lf 936838892849070116) (lf 6510256201) (lf 6510256201)) (node (lf 136905775554793) (lf 9002749779680795328532) (lf 136905775554793) (lf 136905775554793)) (lf 963869287243235380)))) (node (node (node (node (lf 1335429) (lf 548928) (lf 1335429) (lf 1335429)) (node (lf 855785096552530086) (lf 16644472884) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 2056395) (lf 1044926383417786406) (lf 2056395) (lf 2056395)) (node (lf 14020088513050675216444) (lf 8560172037099036901396) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 13490004101) (lf 123156241973344) (lf 13490004101) (lf 13490004101)) (node (lf 614467) (lf 117655261069376) (lf 614467) (lf 614467)) (node (lf 1990851) (lf 1108016360619688046) (lf 1990851) (lf 1990851)) (node (lf 3375389) (lf 7674593222366639472676) (lf 3375389) (lf 3375389))) (node (node (lf 10256777044238822162438) (lf 1144030862041055248) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 114912455614601) (lf 1144031961552912470) (lf 114912455614601) (lf 114912455614601)) (node (lf 136355080077512) (lf 8560181037701221892104) (lf 136355080077512) (lf 136355080077512)) (node (lf 3211609) (lf 9003083055948826001446) (lf 3211609) (lf 3211609))) (node (node (lf 1548429) (lf 1144014369366392872) (lf 1548429) (lf 1548429)) (node (lf 5839167571) (lf 85222083444756) (lf 5839167571) (lf 5839167571)) (node (lf 136905641074869) (lf 1107963581577740302) (lf 136905641074869) (lf 136905641074869)) (lf 116559171977283))) (node (node (node (lf 4630585349) (lf 13691805772) (lf 4630585349) (lf 4630585349)) (node (lf 136901614297269) (lf 100063074844726) (lf 136901614297269) (lf 136901614297269)) (node (lf 16980353237) (lf 1062950677531951160) (lf 16980353237) (lf 16980353237)) (node (lf 17114718399) (lf 828752495148040214) (lf 17114718399) (lf 17114718399))) (node (node (lf 9887797105876965343236) (lf 4295294992) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 125908377215173) (lf 16644636744) (lf 125908377215173) (lf 125908377215173)) (node (lf 15638241477) (lf 6124985639985762959368) (lf 15638241477) (lf 15638241477)) (node (lf 3211559) (lf 8707745998485074772004) (lf 3211559) (lf 3211559))) (node (node (lf 34636696838159) (lf 7822230222052832739358) (lf 34636696838159) (lf 34636696838159)) (node (lf 1053954476615417994) (lf 828747552714588168) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 13429788193594314408012) (lf 9076870015751124008968) (lf 13429788193594314408012) (lf 13429788193594314408012)) (node (lf 3195235) (lf 8560226100085774745656) (lf 3195235) (lf 3195235))) (node (node (lf 92487031301390908245950482) (lf 954875276826345512) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 102762974726246480931749908) (lf 1130538756333289492) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 13798732086116386390102) (lf 9076626824669780443150) (lf 13798732086116386390102) (lf 13798732086116386390102)) (lf 138546787147792))) (node (node (node (lf 13221798021) (lf 14362001475) (lf 13221798021) (lf 13221798021)) (node (lf 1126004373065187482) (lf 139650191573046) (lf 1126004373065187482) (lf 1126004373065187482)) (node (lf 6510338129) (lf 1130538759554515012) (lf 6510338129) (lf 6510338129)) (node (lf 3260675) (lf 1098969576328445974) (lf 3260675) (lf 3260675))) (node (node (lf 44531361882121) (lf 100059853537296) (lf 44531361882121) (lf 44531361882121)) (node (lf 118210990497927) (lf 9298113888429124780108) (lf 118210990497927) (lf 118210990497927)) (node (lf 7449927719) (lf 6789140484234552836104) (lf 7449927719) (lf 7449927719)) (node (lf 3359035) (lf 9003056033251550101540) (lf 3359035) (lf 3359035))) (node (node (lf 10773132748219717271556) (lf 9371864810638310735902) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 114912724033677) (lf 1130538755527983112) (lf 114912724033677) (lf 114912724033677)) (node (lf 17114718439) (lf 7674584201973245181964) (lf 17114718439) (lf 17114718439)) (node (lf 3244399) (lf 8707800059272789360708) (lf 3244399) (lf 3244399))) (node (node (lf 134702591025331) (lf 136354475016232) (lf 134702591025331) (lf 134702591025331)) (node (lf 5839052823) (lf 135250333057046) (lf 5839052823) (lf 5839052823)) (node (lf 135805995245751) (lf 936830091722407956) (lf 135805995245751) (lf 135805995245751)) (lf 117660831105064))) (node (node (node (lf 11208351879) (lf 963886881576763476) (lf 11208351879) (lf 11208351879)) (node (lf 8523341879) (lf 109958679560256) (lf 8523341879) (lf 8523341879)) (node (lf 843843) (lf 1130534362313244752) (lf 843843) (lf 843843)) (node (lf 3195149) (lf 1044943972181000214) (lf 3195149) (lf 3195149))) (node (node (lf 12147925139) (lf 918844280247222288) (lf 12147925139) (lf 12147925139)) (node (lf 4899528713) (lf 138552827412566) (lf 4899528713) (lf 4899528713)) (node (lf 62129454227529) (lf 9002758780282980319240) (lf 62129454227529) (lf 62129454227529)) (node (lf 3342661) (lf 8560172046994641551398) (lf 3342661) (lf 3342661))) (node (node (lf 1035927981061849222) (lf 98960341893160) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 53331750395921) (lf 1130534357749841932) (lf 53331750395921) (lf 53331750395921)) (node (lf 9224480056519836713138) (lf 8560226075896518934540) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3449251) (lf 8707908152260916215888) (lf 3449251) (lf 3449251))) (node (node (lf 1499191) (lf 98963563216948) (lf 1499191) (lf 1499191)) (node (lf 189122443133000) (lf 1130531060825522212) (lf 189122443133000) (lf 189122443133000)) (node (lf 136905775456441) (lf 7305658332095684329492) (lf 136905775456441) (lf 136905775456441)) (lf 1135006073083625524)))) (node (node (node (node (lf 1335431) (lf 117653516083264) (lf 1335431) (lf 1335431)) (node (lf 1107989974287311014) (lf 954862084565925940) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 6510321741) (lf 1130534359494672422) (lf 6510321741) (lf 6510321741)) (node (lf 16980549821) (lf 7674737328758622568468) (lf 16980549821) (lf 16980549821))) (node (node (lf 2885787659) (lf 139654621061246) (lf 2885787659) (lf 2885787659)) (node (lf 1663171) (lf 138555109113920) (lf 1663171) (lf 1663171)) (node (lf 7315726437) (lf 6124949611188743929864) (lf 7315726437) (lf 7315726437)) (node (lf 3490077) (lf 9002758795676143108132) (lf 3490077) (lf 3490077))) (node (node (lf 12416360585) (lf 139646433361936) (lf 12416360585) (lf 12416360585)) (node (lf 128106595131529) (lf 139654620758128) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040960235) (lf 9076689871766028861448) (lf 16040960235) (lf 16040960235)) (node (lf 3359067) (lf 7674728341350577111096) (lf 3359067) (lf 3359067))) (node (node (lf 15906349197) (lf 116553870213160) (lf 15906349197) (lf 15906349197)) (node (lf 16309215443) (lf 747682760227078164) (lf 16309215443) (lf 16309215443)) (node (lf 9298276040563618513108) (lf 7305649321597894688782) (lf 9298276040563618513108) (lf 9298276040563618513108)) (lf 100066497314832))) (node (node (node (lf 2483200005) (lf 1008918477656555596) (lf 2483200005) (lf 2483200005)) (node (lf 516157) (lf 7822320307239519846454) (lf 516157) (lf 516157)) (node (lf 6510338135) (lf 1130537659237564472) (lf 6510338135) (lf 6510338135)) (node (lf 17114800353) (lf 1044925280483049494) (lf 17114800353) (lf 17114800353))) (node (node (lf 1171471) (lf 116553870016528) (lf 1171471) (lf 1171471)) (node (lf 8412670172896167502018) (lf 9371900862525073948744) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15906676901) (lf 7674512142180183867400) (lf 15906676901) (lf 15906676901)) (node (lf 3457321) (lf 7674737337554715590692) (lf 3457321) (lf 3457321))) (node (node (lf 999903581552459918) (lf 7527091324072197799966) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 59928551710789) (lf 891797947497889800) (lf 59928551710789) (lf 59928551710789)) (node (lf 15906726093) (lf 9076437672385918910476) (lf 15906726093) (lf 15906726093)) (node (lf 3342691) (lf 8707908139066776682552) (lf 3342691) (lf 3342691))) (node (node (lf 12282388627) (lf 1144026463994478632) (lf 12282388627) (lf 12282388627)) (node (lf 121510330671253) (lf 137999849668630) (lf 121510330671253) (lf 121510330671253)) (node (lf 13798732086115580952630) (lf 7674737325460087685134) (lf 13798732086115580952630) (lf 13798732086115580952630)) (lf 10603749406))) (node (node (node (lf 1543577607) (lf 917539) (lf 1543577607) (lf 1543577607)) (node (lf 8389140541) (lf 9371900852629469298742) (lf 8389140541) (lf 8389140541)) (node (lf 15101321425) (lf 1130531063107223622) (lf 15101321425) (lf 15101321425)) (node (lf 3326211) (lf 936849882931986454) (lf 3326211) (lf 3326211))) (node (node (lf 1204243) (lf 954863182198259728) (lf 1204243) (lf 1204243)) (node (lf 1035937878814244998) (lf 9371954907919625748556) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16040927463) (lf 8560027915313891016712) (lf 16040927463) (lf 16040927463)) (node (lf 3375425) (lf 9076861023945032040484) (lf 3375425) (lf 3375425))) (node (node (lf 12148056197) (lf 16644292638) (lf 12148056197) (lf 12148056197)) (node (lf 130305886822541) (lf 1130493675819008012) (lf 130305886822541) (lf 130305886822541)) (node (lf 62129856913489) (lf 7231871351402665394188) (lf 62129856913489) (lf 62129856913489)) (node (lf 3482023) (lf 9003074065242245660740) (lf 3482023) (lf 3482023))) (node (node (lf 134702859493557) (lf 819754092523339828) (lf 134702859493557) (lf 134702859493557)) (node (lf 135804653068487) (lf 828752501791981604) (lf 135804653068487) (lf 135804653068487)) (node (lf 135805189939383) (lf 1107966880112623636) (lf 135805189939383) (lf 135805189939383)) (lf 16644333608))) (node (node (node (lf 22541129293831) (lf 136353670258772) (lf 22541129293831) (lf 22541129293831)) (node (lf 17114325175) (lf 1135019264605519936) (lf 17114325175) (lf 17114325175)) (node (lf 1892581) (lf 1130533264412213352) (lf 1892581) (lf 1892581)) (node (lf 3211535) (lf 1107994367903711254) (lf 3211535) (lf 3211535))) (node (node (lf 14295670933) (lf 112157702848528) (lf 14295670933) (lf 14295670933)) (node (lf 44535120437257) (lf 138553498501216) (lf 44535120437257) (lf 44535120437257)) (node (lf 13282160193960349040680) (lf 7674674271766769500168) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3260743) (lf 9076680881059448520742) (lf 3260743) (lf 3260743))) (node (node (lf 31338833174537) (lf 1008905279020367912) (lf 31338833174537) (lf 31338833174537)) (node (lf 62127843385361) (lf 738668412469018638) (lf 62127843385361) (lf 62127843385361)) (node (lf 68727329169461) (lf 666610811652964366) (lf 68727329169461) (lf 68727329169461)) (node (lf 3391869) (lf 9076861048134287851600) (lf 3391869) (lf 3391869))) (node (node (lf 65424767508503) (lf 109963242962996) (lf 65424767508503) (lf 65424767508503)) (node (lf 1827037) (lf 1130534359360454692) (lf 1827037) (lf 1827037)) (node (lf 16712016057) (lf 9002758786880050085908) (lf 16712016057) (lf 16712016057)) (lf 954863187500105782))))))
set_option maxRecDepth 524288 in
private def p29246 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1de43b585b88b4716a424185a2a0e30e24218836aa0df133c281506d8776106a835c56f0b4141a62b784c10b413cee13d82169e033cdc79d855b1e71056626784d11e0100ee0a3803b02b11dde2b790668c8b182c30486448bd315bc2d245e58bca122c2f446cd8eee1b32833c4e70c62178a832c3e30bc1418e05280bca0c304a405e505f873615da82ec6fb0ec31dec3b0505b814a033a82cd03d012140fe031903ea0af07f40b7505589ba414e14a82cea0a30a5403782d08ecb1d643b2504f8372095a826c15109d6126a825cf9f0cd541260a7849aa08f0234356c6ad208b1dec33650439f3e1d02388c7270e214106801870ca07f0a54167808d207b1be43bc866aa04b0074812503b86160bc45a05039987e072c5da47138eee1c4a2b1c6050ac540de02582c4a06b126c3068571083540ce02a82c4a063137c287502f828e3f340ae502d85260aaa802c2950595400e3bc86f89ff3051c0ac46158c0a18527fbc29309460bf41554fc78396129401f815a9caf128c18085028d9f08bc35a87790d9d3956228813e9b2b10d415883628b1316642c4849a9b27097c210843f1b23116c146872f0e621b9a6c5c609086e163c3124d89876604c26bfc14f0092130c0f18164935f01541604653801e194c32847558a460cda39ac45b0c5e1ace3c48728801b003400090028d170a0c31c465d896e0afa327c4b90a21154625281588017017c005806300c2393402e81a51b19002e06b805f00c201740058ff881031974345400b80be018402e86b31b12002c0d68e5480170184359805f00b601746c4900d1ca2132c03f808103521cd44d78fc71c960c3c7fb8ff51ca613b428c855b093e002c72c85070ad61d0472b864f0eaa154431384670bf619224d7c06100be016c8068e51043e13b44d78ff48e6b0184359805f00b64034728873500fe02044c389af861e3f1c72546b38d66017402f81a5034e364a364c3150a291ace0d2807f0102017c02e86c90d66084408e82391b2e35fc4d784d3062a0c3c6c88d8b07624012359c1a509e2054403f808100be017403e805b201a3fd46c8830f0996048c6c590050d660ebc6c38d9500a6130c0f48164a0570ee41de841aa05311540a150278b7a11b428150258046033a802c00d0002401280cc4b50a1d3fbe21a83669f23119c0a14719a0261b42005c4cb001a002c28c855b093e11f47c885048cb3196438c83f49b5b05440bb46398c1618e2369c7590da51cd606b805f00c2018c02e8dad0e6a36340d28e4c8e6b017c030805d1ff2017c030805b1fde392c1878ff509d213b472a8e591fee394c030805f00b64034728807f01021cd27f7c05f00ba016c27890191fdd408e14d814f00ae00b2810c3990835407e1d383f4a03b0c448054ff786aa0e3a364c05b1fed002600480010d911a1e3bd868697271de43aa47678cba1d9a5c8cb931722106a80dd0130e8540661878ff4a02f131402b82c28e6b134c006800b093e156c28c85030e82193c39a875508fa16bc2a846c981ea1b241fa50158e2e404e3bd86aca0230f3c1fa4fc780fe020402f80611f8e1acc1a58e35032a394a807c45507ed403618a900b89c63fd2359c4cb0946002c00085030e960564330c6610d6540262728176815704a405550078346095a7efcfdf055936b66d680d700be018402e8ff8a00b128c2818fc50559400e1fa8fc9055936b66d68467072140063a38fff8eb21c627fec0a9019d3fce0e78a209b5b07dc06b805f00c201746d68ff31ff13fee14e82dc9ff3363c0d28e4e9fe705041c98339054601fc040805f00c2018c02e807d00b63fcc6c48e4d035a0c5472a8fc71ca13fd614e82de9b5b07dc06b80ad028610c4151807f01020184031805d00b63fd41b18333019e36fc6d68ff782a23f527fac389134d3fce0a88ff29fdb0a747f64ff382ee139427883289fe3147c2ac4fef834a362a7f6c4f105bd3fae07c80fd00593fa621a83c49fcf13b47f2c29d05c53f3e7e7845a9fc70a7427882e29fc310c41c483628cf31dbc33c4fc789963f1a7efc0f50de63f763ac86888e9f1dbc3a74fdb8ade167a7ecc43106c51b2636486869faf1dec3774fd589e205da7e9c74f0ede1bc27e8cfb50e553f3e3bf872a9f9b1bd439386b09f970fd47e4c6ef0d931dec38b469f8d921ddc34d469988fa1a7c37646638cc61a640984fc7801a000425182ab0a063f16377877b0e851e0e0928129019d145e36487770f05145628a847f0a2d3f0e24584910ab13f0623f84810ab11d7614887848ccb19943ae4fbf8f121df27dec15304ad3eee199841a9f73182413585470c493e8e3028fa2841309bc1044fb78dc23ed63c086989f673e9414446c18c9e1b040c74fb1853e0a8420d4faf8176057c0d04fad81d615e41e34fab83723ea613382569f4f10b40984fa58efe1b82104c1b504113e8e21686169f4313041624f9f8ef21ad27cec7910dd30a24334c6690dd13e6e327873508f93e6614186428eb70e641e345638ac618643ad877f8f021dfa7cbc071019d3e56138828d1f2704f43c7c6df0d471e2c35146a78f1e1cc435347898f161e227c8c7410d3f1de439a4683851a199e3c4878b0dbd0a46333869e81b30364147c6990f021a0a11fc291047e0a3a7c7c42304ba04c27c6c44304e204ea7c5c33106c13e2658183751599) (ReplayFast.packedGroup 6 0x18c85851198c3a190a5f8cbf12173138c85c510f8426085412b50b9893a143a5f8cebf00c6024423784690ce61b7438190b881bf3b2c5f880dea20b0c442884bf197e24414167c2cf213d440602f9100a1ff136487f42cf896605fc74b84e5034a14446d0805d059e3afc188910f1d6544165f884b3220a445e271850ea22b1b743ba510597e2441476984b300fa3afc03184d921ee12342728e9702fe3a9c28a832521621c0437c87270ef21aec3359115047a022c0178033211a37a41af80ff058d44560a481f702e11cde3bd873708f9444e3938772a20b12cc86cc4e10a1d2fc65f890d922091d9e3b386f4a2231de43b550d9a1b22fc480ec1a51b420174887901d1d65443e01b808b0cda1dec37790a121f50b8e271829d0bee3a9c0bf8e9702a205dc2e882e297e34364271910d1d6600dc8838e9700c2143c25a8bf11da1443627191098622144e25b8512a20f06946d0805d21be12dc25a8eb31da2440601b8bf1a1422fc404550d99d7e440486c51059d2e05fc84f5101859e427a86ccebf1d9a43e475391011d2e4364245847f09be138476785191da613740a48063052a42c437d86f90ef61de439b866b08fa022c2b5803700663b447598de903cb0f040f285a4a1b3018c88391011d2e1374884806321b24412885c4b71d65436614a86730dba1c0c88190d905a144260fb90ff1c79441e76990b10df21de43359105811600dc75984b70a1d43fe031829507ae43fc16851038906143a880c063052a054427281771c7a07dc1088ed321120f6c87fc6f90dfe1de43ac866b0d22022c87ec005022d43e675f82cf80c60a540bf8e97034e06947678da109aa0b3c37c86fd0ef21dbc3358681219b031c001808a81bf3b2c06f90f92199427e2ff8ea6a067138c81983111d660a4c01b909ea0670a741709011074e40ca87cd0f9012219b43bd86ef09c612cc28883111d6600dc14982ad075e43ee2fc8ed0a1f3138c87bc4b30a1d415e26d9056812707dc0bb40918122000404950eb842205da866cecb219a3afc03180910ce61b7438190b121d543367658ebf00c6037c04886730dba1c0c14a84b31c7a0f5c16884d520623b3a851d0a30a9108c62b7861d0b3d037e7658ecd219a08c474b806101be3a9c04885ff21e319b43bd86ef21e2402c1888eb321de43d676990f3840638f2877c29321dd43c603081490cda19c43bd87270dde1aec0b7847709b63b4c80583111d6643be01b82ad21420ec42f48ed103ca37a206fc061012219c439386bb01be43a40a4816f21db136c875c5f31da5037e71e8061012219b43bd86ef0ce21c9c33587790d1a1b5433986dd0e3a07ec11781c701bd43a60fd8e3c82d705240b5423189c605441188ea71c7a05dc02f81f704220244769866b07b21de4346811701c2439e08e8de88463054476682311fa940ce1d783b31d6640cc6f446a59f6a1a92118c2311c794116759831105bd2fc682286ee846307dc02f80910cda19cc338866b0ef61b7439387790dde1c743ba86d50d1a08c411781c701be439476983d90b7f0fd41fb8119083a110c13887348b7716fc23a85ba8e6b2fc42fc8ed10ad616f42dd84d30e694396271829d0ba217bc1708ed106223acc155c0372141037e02f822300fa43947598293006e0ab415585e9074e0ec41a58ed31bd2355c1ec804d01be045a872c4e3053a0c4417083cf02460fd408b8055074e037e06f81028bd300dc15690a1074e3b4425a85e8a1c7052426d820302dd438625a85a4a1bf139428750dd829213740b750db829207ec869c16f21a61ad286cc3cf0bcd435e26e90d5829219c439386bb02d941660318ed320b242c2869c7790cd60242866cebf219a3a5c031809121a319cc36e870320a9433e11c89d4a19b3afc0318091219719cc864c6dd0e0642ee71e829507ae0b4426a90c8a1630a5426c83d505a1429e02a812282b3016c8538cdd00ea01cc75f8e3d1d2e056417a90b1052a0f5c85482d0a14f3b3485d8183010e3a5c865807b1d7e133c14a8e3d00b60f5c85382d0a197156c864c1a71d9d42ee18690baa11f423c35e50c383f6073c3679080a1773b3402d90bb00f63a5c71e84d1218637a401990c7811e431633986dd0e96140a861d0bf2183047475350bf89a207ec8409043215542f6335808ea1773afc267829500b641bc3a087790df242e616883d71c7942de0cb8256a16b0a4c08e8de907ae0ec416882ad21673f5c37d50b18302048475350af8e4e1aea853c701214e13f2856c49f03363b32855c49f0a0542a68528502a14f1c9c3a450a5a0061d02851c4910b3d428614984ad213f0ebc1565037852a1bfc16643e9853a0c4c81b43e787ce10241f4509d80f63fb284dc39907c942662b784c10935425e08d8de8a12b0ec4156508ba112422c08b4fa185363e82849c05f022e0014047509184064202847c6dd0e9613fa846c0350062355a845d0730dfd422626c83db05a1421e8378063210b1d2404790838e4e19c210fc4ed00ea0b8210ec21d0496087a7e3c1471f8d42060a4907ca0ff1dbc340504b829205fc0b6904b011d41f6268806b02dd41ee2b785f10bcd41e614e82daa0ef052407081fb02de045c83ac6b920e71d6434841f580f20b7a0f8c1f5048a07c2353c6a702753f5603d8fd48b7311441f245a9899a12842b584fd0e82)) (q (ReplayFast.packedGroup 6 0x11a1e6c29308d9011e0058cdd1d9604847538ebf008e38f41e683d700da0c7c5f88eb2879b07dc0fd83cc808f38f40368099002e012c0238eb31bd217a474b83d709ca05dc0fb876aa0670a74271831905bd40760a88fd4a01f04dc2b590098b7a445435e4fdf8ba208721e6ce9702a240221e4c3c908020f32236c3b100820fd438b871b0ef61c9c3778773055a11b42de4bf1a12e1dae07083b1022e0fd4344c6950dba1c722f4cea703f6137403682950b770f5c16886ff0eb21a4408b80e1212d144e2e883e688e30a6c16242e3a15e0b420d1c0c720fe1bf206fc3d705a1032618f8512810701041d880e1055a045c376807f8ef21a32005cecb01be03242718083093a002c2f485fd1da212b48828eb28017032482280831d4e01fc6ab800b223e3a5c0bf808f0ce21c9c35d85bb1c7901fe75385e90192020c238807f02fe3a5c0a882e31faa068c71e81f71da611b423483d9043616f40dc81bf0ed61dd43bc86dd0e2a1a541fa8117074e03846f4804d020511c60649045010611c423486891d2e018404786710e4e1aec874816e8d1317a4064808308da11a471e904500be023c33986dd0eea1a2476981ff0e6b0f642de46898cda1dec377815121ca3f522f4c083217203222ddc47108d204660fd816e819304642ff8ea71d7e020c23684690b76032476945bb8be60462109c29b00a22fc209cc701222616f208cc11921ea3a5c0bf8ea71d7e018c09c8ed321620f5408e86ff1bd238f43ac80e104061a4408b4139a0b2020a08ccebf02723a9c80e81188273020c24e8119000a437c81b8e968233018c04781190ce6432474b411980c6434404740c980c642c41ea87010e4e1dcc2de81ff1c79020e2f485ff01923a9c0bf8e97034e3b3c2f4911f1aae01fc04181191d7e0b8c76984d309ca05440bb81f71c7a0f6487d856b0b7a1db43b5877b0ef21bbc38a8688823313940a8817703ee069c76781a321761c0437c87270ef21dcc38a81191da60f541fa83f70b761074314862b0e6904665f98bef042642da064c5e9222e427c0648ebf208a17a404786710e4e1aec7ef8ed3026e046474b41378292415a08cc5e901923afc822808f1fbe3b4c33587790d1a19cc36e87750e3a138c0a88177034a07dc6d08e3d07b2046409b813907ea0fdc20e87349fbf19cc36e871d0cda1dec37790450bde3b44344d0332142442a064c5e900c617cc76980c90d123a5a37acda101a2355a064c5e90be63b4c03181a52176368437c86fd0ef21dbc33587150d02018c0478003019204d41ea900f02851a260fe90dd220e1af2328c6ef07621dec38b83f88bd317a403f80830d12355c068911f1b423a5c0a4817f1d4e1944271910d1d663f7c0fb86f51da6136c0d68ecf224e143a37ac17f1d4e052487786f50e4e1aec0d6817109ae3b3a85ac5190a6919463448d570bd2447c74b817f1d4e0524041807f1d7e137414a811d1bd238f41eb80e105a21bec3bd8651015e003a344c5e9010601fc8708e9702fe3a9c85a86892245449e14984b509663b44766856b21421a6628c8698a2473a5c76984db221a3acc14981491fbe07dc0b886b70ef61bbc15683b121cd3f7e149823d038e04746f48e3d01c20ec47ef46898bd242d48868eb309c6438474b817f1d4e020c5f98bef21de1bcc3ac86890a1e12d476883af224e08f40e3811d1bd2448c71e5127841a083c85b50b58bd24384041807f1d7e3a5c26e829502fe3a9c08e8de91c7a03841eb90b505a23acc37f84b70eb21a4408b820321b23b4a892c0e1022d448e07080f4a1c317a4041815109ca05dc13d81a71d9e43d48868eb322463b4c2698bf317de438410590b6a1c338f476983d903ee086c0dc81c1224a1bd437787270ef61dcc38b85bd07ea15ac87051258526428415690e19da20e9c870512389ca05440bb8bf317de44860cb910e8bd317a488bc05f1c7917a62f48ebf222e4116271829d2089447e068911d834a368288bc5e91d7e023c8868eb309c619b43bd86ef2142406476851098336423287cc48d091e00b22f4c0630bd23b4c87c8e971c7a0a54101908921ba42be8578700a20f1b74381911aa1f30b2487ac07d21af1394865c50f0a2a12dc1924bf186be0b0a2f4cbf11d2e432c75f85e9053a13845f98bef005e00dc8468eb3096e0c4417082c307ba0f7c1aec35d06a6106a2f4c0610bd2435c75345e980c2023c33686710ef61c9c37786bb0daa43a4030814909c205bc1178477038e17a48848eb2a08b00dc82250f187ba106a86bd0f1011d432e5f88e9700c2435c03090cb1d4e434e08e808f006637a2865c061011e001481bce3d00c207ec1eb81170d221d6481b501d8066439a5f8c4e117e62fbc0a88bf11d7e05dc88682131d6638f4149803700be023c336877b0dde17a485082ad1da20e9c25a856f0b3e09a48034bf182a21384031817703ee38f45f8808f000a0f5c08b86910eb21bfc85d4bf180c6432a167c4d520a5037e76580df17e2434c80e82cf1d9940768698bf1094e3b442fe8ea702fe3a5c80e90f8a1a7127488b9059220e3a5c75f8ed300c211c423490b10e021c9c35d90f502e1416624e90d897e311c42348bf1223a3b4c82c8e97213e01840fe90d2a0b32fc482c8ebf09ca127428883111d6617e42568ed0a0b3416488ec5f317e117062e0849aa237) (ReplayFast.packedGroup 6 0x1bf43b786810df21de433581e503063a5c35a807702b243346d046b5801633740f281831d2e062c75383db07cd05660058cdd03ca060c74b807702b21bd2338c6711c791a366f4800b19ba07940c590c082ef05440bb820b200d19c60058cdd1d7e0be486543db82a20f6a0f2ccdd00160c3466e90271d2e018471e90591bd2337434690271d2e002c26890851d661ad428190ab09423b34768819b211a023c33887270d76424476985f103c91ad600590271d2e13440a487410ef21ad40b6505999ba409c74b800b09a243547655027a0f61a3482c83cf211633723efc29309464252346ccdd222e41640058ea720f6337471e90271da61f7c2768123053a1a3484984cb09a23b3c0d38e96a127002c84290d11d651a3683d800b19ba38f482c83cf0e821d243bc87270d1a1ad43388119219e424a869c13502851f7e75381511d2e43a43ef85d10f95433e74b81f7203941ee66e800b20b20f3c27a8ebf06560a54267806305a2421438086f91d661c9c3bc87490cd6140c855808f093a3b34109908ca0b338f486790591d2e337402f907b21a542067db8286a0f7002c26886730ce21b74393874b0d76140c84884a11da641ec7685059a19e002c27a90591d7e0cac1eb89aaa0f7002c86b8e9709a219cc33886dd0e4e1c0c35d908103ee41ec2768ebf01bf0a5406f50d789de084483d5085806e421472b50cf99ba3a9c0058e3d00be433c74b8119217e1ad476687790cd64424047502787b2409a011c0230205433e11690cea0db0efc83650d180aa002c28190ab093a12847668ed10ade0f0484c82c70a7617b42cf50cf9c7a3afc00590cb89ea0cac84fc3d71561409e0ff909f099a409a156c293055943260a4816e823305242688118a17709a412b50b98c621782856c0d10119056600590ad03360562118c4bb0461409e3a58775204d422e005830d02a23f540fb908b1c7a427e36e86730d2a424a845c7750e96002c0fb82111da61334813505982a23f541088ed307b2433a765c033011d1b5e03c8fe483cb15bc26081e487b713bc87542c58a42106a116c07b1fc5002e71e82c51d9608b42fe8ed10bee3b4c2b586d709b601ac1ec82030b7a1dd436e8695224a37a4005811f19b9002e76583db09c6002c17283032115403e1ef90f09aaf0a7485c46d79d960f6c271829d00160b9436b8e9685bf01ac83b42db886a0f1a162c3db1d96138c00582e5053a0b1403a82de858b355c74b8ea707b60a7400582e51d963374030817f20b2004471e81fb05b63b4c26d83d90606403c83b8eb31da237a425b83c105890b6e82c801f0022427c66e8ecb07b6138c14e800b05ca2fcc5f783031d6612dc16282c3086a0b6c1ee83df0b86106c198849a85b70f6c14e8ecb00160b9416d50b985ca0b7a84fccdd00163b2c84f84b706063aca84fc3db1d96138c00582e50a19403e0bf806109b6403a82cc3db00160b948058eca9aaf3b2c1ed84e3053a002c17286d780f60b7a1edcecb1d7e0a546ab805b045a416466e80731c7a3a5c26e83db1d4e17dc2fe8ed31da20f5c101856b0b7a1dc43ac86ff05a50f6e75f8d5720b233740398e9709ba052471e805b052a3b2c0fd909f09c23b4c1ed86d6a13f3afc00582e51d960ba4845ceb3096e144282ccebf05ee002a3a6c77b0e99355e75f800b05ca0bdc1748cdd1d661d5e02580988daf05c485782d28d9f12b41da85808cfb05fc0fe86cf026d16ee3bc867c88db1dbc3ab422d80160b9428a8eca841f41dc84b420d8f161b5c120400b9d96002c02d822d00f63a5c71e81490b7608342fb85fd1da63b4410184db07b215ac2de87710eb21ae40b8420d8b7601e46d0807519ba38f403d8e9709c6016c8868eb30a2a0b5c1068ed304060f642878293093a020c873420d97e62fbc287848308da179c068820d041e42dc6ab45bb80f63a5c03a8cdd1c7a016c0108ea70b7643b482c42db89c60b6a82cc1fb02fe0524271816f0d6a1ae43bc87590cd61a440479093006e0f3c759831105b516ee74b8ea702fe38f40fd910d1d6600dc04786710e4e1aec0b5422d80163b2c11681210b75415e07090458762010407a503787660fd22ddcecb0b76002a3b9c26703e51b562b785e08b773afc2dd8e9709ba337411686d50bee17f47698ed122360f542b587010e4e1dcc87985bc8dab16ec74b822d00b638f475f84dd052a0f5c16886ff0eb21a4408e8de901c2045c1018ed309c2432a2ddc5bb0459068e0d182ce8b7738f466e8ebf21ae17dc2fe8ed31da20f5c88d86f90ef21c541fa83b321cd08b675f822d00e63a5c26e8ea71c7a07ec14a805b0b75011e1eb80468b7f15ac09c42e383ee044a166c295059908b666e8ea71d7e016c008801d00362fcc71e903705c6048c19283d7096e011c74b807721ae36840688d57017a065c0cd82b106a6040c0e390451da6446c0ff87010df21bfc39387790eb21b543b987150d2216fc116504589ca007c01085ef03da15cc0d385250935011e14a80468bd30f6c0ff908a85c73afc71e8cdd1d4e016c2f48ed30be63afc66e82e321ae3a5a81bce3d19ba3a9c75f829500b60f5c81b8e97008f05fc02350379d7e38f41eb85150be63b4c1f381ff02e629022f4c1ff21fd11b625b84b51d66440476842e382fe137486d404789ba0b8c0fd90dc80173b2c0058cdd2066))) (q (q (ReplayFast.packedGroup 6 0x1d5684a8d4483f3002c05080c903f2425a354c3d707b23b221d4c70f0de107e600580a1019201d410f875f0236048410e813700ca1aa41d480d31aa635446ad81f91a9d1aa676c8e99040642a21d4c3a91d46378c7578e910526128c10186a887530ea47498de11d420a4c25181ff0d530f6404143a983f6236209bce3f1c6e38e47238e350946019c09b41f9894604da064c77900ea1d643aa40a1a132361c69d80c9001602846d1908b213e367a050cd8716fe29046cf829500da0f5c267883105a21bec37f90731ffe0fdc22b8459023604846c08d9b01c200e489281150ca607e41fa80a1027a0ea435483fc9483361c03a821f0ebe369c6cc820307b229045608239043942a61ec8a40a133415406490970015141e28384690a09425e5589097212a0f5c6a250979aaa425606988f8a12706040fd83d70e9511be0a481fb0232060404986b708de194a846c3c11f41415603a8ffa8193002c82a80c921160bbc6cf508b80ea1d62064c75700ea032482a508582360f1a064c00b2116034c08d8121210a41dc27085ef0191422e1778d54a0ef41dc1778ec907b22412844d07705de3b241ec89c2a10f114c09f5085a0f607c41778d551bce3b1c06981cf119541f61779064a0f70bbc752507785de38ea82ac00b20aa01d43b75075866602aa832cbe917da106a82fd073001d416613d81b0a0ab002c7fd876ea09738dc1018eaea06f07ec0fe8e46a04f0d1481650179f8a3ee23aac30705f63ad2053c0a706a61d527f6cfb9094601043a18fd705593f561098ec29f8f133c8294fb9894614027d1ce97215e3b32769c3451fed3b461d881cf14011dee3bd8e969b1312f4161478b89be1454288863f1f811e067e186f48ef71c0c3ba816c8ef30bec1778eb08ee33f74007476f860e0bbc760475f89e20b823acc4e305c11cfe2118d888e7b13bc832473b80c2412a39cc2f9210d04de26881368e6313542a9467d80c219f2023c06f008d1cbe0c090be8d230a6c348472789be1442392c29b21311c8614a90888aa3051c2a8461b8c0a186a0aec14702b9055e0a3815682b7051c0ad42a785260a9a154c29305510abe14982ae841308941044171829205c2168c29505a105b60a4816c8c5b181c31646178c0a185a169c29505a5186630286188c5f181c31746eb86023b42118c5ed04611aa637586a88d431bac35046dd8e621cba32fc6dd0cbd19ce36e86728cb71c9c32d471b8e4e1c6a380c7270e011a4e39386928cf71c9c33d470b8ebe1c2a35fc75f0d7d1a163af86848d8f1e0436342418f02090236cc78b0db11b2e3c586ca836f1d640db471f8eb21dc2362c76f0d89195e3b786568e1f1dbc38746778ef619da361c7790d8519363bc864c88fb1cfc23e47098e7a11f2383c73b08f91c1639c847c87fb1c941fe46d98e3e0ff2363c72107f90cbe384832e8d8b1c1c19746c38e0a0cba120c6d9048106de36381b6831f1b140c746578d86063a007c657001d195632a800e8c9b1934007465b8cb6003a32fc65f001d3b3e2749078859f01a41674ecd80de437210fc29d043d3ace17b911a83eb0a740fa4ea78c1a417a01dc4ab00753a5e03790549cab049472a4755853e1d5271ec1871f8d26be14d89ae8cbb0a6c32e464f89ca193a074c12701d115de3068576866f0a7c19b4165829e0592160c29b05810b1e14d82c68a4b183c29242e1853a0b820e2c15303890e9615083a4827f049409f46258c1218926abc2651f450b0e14d82c2857f0a6c15f4bf38536405a5f8c4391f711af674a8eb109a205ba34ac06900de3662348c35705850b2e267829521520b2a0b7c3010d290566324858f0c8d024e26881490d1205ba005ce3d0126002c032911c81271a440ac800b00e6024c35e84f11aad2fbe1898ff480171a4400547df826a033a391c55b09f91b6e1fe82410db61c8a3a5c06b0292449483a907c8ddf0c043ef42dd89da3fd2107c29d079e0b72005c1591c7a3a5c03580930016134475386bd03020b94107829d17de056235ece3d01260a740ac800b1d4e1bbc74b814909a206040fd907d0d7a1b7438e874b1cae140c759849d06260fa41d383f517df0f3c1ec821f1da51bbe0ac809300ea13c47fa8151012605647ea81f71c7a0c4c7598bf10016128c0a8809302b2069c76784cb1faa2fcc5f7910f1d9a13f437787429d9b002c2ad81991d992fc676983d917e11bbe3bd86ef1da2425a7d5c0751fe93b4602087de9d7f13a47fa4de980ea3fb26d0c51f0a91084e25e821299bb09ec7d546db8e621b6a3bac6dd0d7904660c081188127056408d80928df30ccc1b3420b8416095a37ac4e721711ad682185008127024c348c12102b117a6227868a812737a40058ebf099e3a9c0498e9703021ad2049cebf00163a9c17a8de9099e0a540ac815100e638f407083d70bd20b4476986ff09de1d64348809322491ad671e83d720ed1a560208e571f8a1f7a346c181218504de0c081370d13410c28145e9852a17a2340d0a50a0119c632986fa82b3337488b815883cb0cb47fa41df8d12045a0acc68d03ca3374005818b1d4e060c74b815900f60f6c7698e3d07b20c340a884f1099a3f540fb8bef17e605dc892876b0d2a3acc36e871d0eea40dc1fa85bd1da20e9c2b484c103be187c2d3415980163afc267829519ba0be433883cf05a2) (ReplayFast.packedGroup 6 0x3b261bc85610abe3b6c7218d5906be0f5c563470f834e24141eb8e3f1c86157c484470d83823a9a1c3c12100160e1c06980c900e6069c3878be917da3b047628e3b1aaa157c3868ec909de44846d6470d87b22bca1c3c0c900e60e1c7f18ec0870f03240d380a105ca002c38783231d8a3a94025890b117a157c08d88eb0e1a08ac1c388cb067207c42cb8595058d425671d86a91209424e03482cf059a0f5c7215041a082414a1e0c3c1058d08c611883f4972712242a4470f819201cc7f1470d89961c343878b930e8a40de2a9846b09f938d63548e3a9ab73f1427e491d89be43da48dc3d71c691b561c08af28d2b0f5c5208dcd09c2356c28743a986863fda09bc3a9070d032605082e501920c6418f81371b32367c6ce869509ba361c1eb82d10dfe3ffc08d83f5076236021fcc3f91f920aa209bc0a101920c7c18c82e5026e3a5474980691c6a0f5c16686ff1ffe046c1fa83b11bc104de05080c905ca002c09b86d50242046c74b87030eea1bfc7ff86fb1fae1374033891b206e378c6e681fb02e1246e48e83d712360fd41d783b10bf237ba48ecdcd00820ec485083f9055239141ba891ca0fb0ec415446d581420b9474b86ff20e6019c18f812102361b5471c8de520f70f5c89250378dfe3ffc37d8fd700820ec41fc837705513e8e25a84e11f4524762fc891c9f4717bc28741378142032418c831f1d620b9471d80670242046c7528de703f601041d8876b21261aa41fc84550be6192414186310361032609b80a105ca03246cc8da31b3e1af434a8d8707ae0b44381877502323e8a76ecfff0dfd3aae85883d505c5353e7e185ea8193028409b832300960b9400580c91d323a5403484cf20a61bfc8018fff0e822f8474d84bd1c6a0f5c75580d31a9e0d7c80f82c69d57194474a40c9824203226a2cfb51f1d08c61d382c7097a13046f683b31db9032609b80a105ca08c47548ec11d2e1bfc8398067023638fc6f583d701912f8624f856109f908c609b80a10236019c35e82e500162f840698d451d4a378c71b8e9707ae1bfc80190731ffe1d0489283f507ee080c1d383b307023abc75684fd0462127c7554d4585ca060481b87411a8a1dbc0fd907b1aa9351683e8d44a06f019c7cf900302323a5c71d4be1826e22f40c08ea51c6e19461eb890485c71bfc7ff83f6826f04dc74c82e302423a42171c0a106263a4c6cc82e505c6046c6f042e38dd60ec432886ed0de6115403f8fdd1ffe0fd471a83d900ca038482b8ea1039e13b474f81430bda15bc09a82e30bcd04de0508313026e368c6ce8be11f4704846cd4ebd89d23f925f0c4d10302395c3a08f9f1b0e115e0358118826f04840508313026e40dc00582e508ae046c7548e3f03f6019c0a48deb01c201041d8876b1f46424c1fc8be106ee0aa475e86ed018201fc089509380ce1c5c38a8fd71f3e0ab4234817097c30ec402080e108aa2f84376807f21a6044a5f0d0a105523b5c1ba85ed1239115e00580a105ca04dc189903700ce05240c0811b1c6e2f841498de301c2010437583b10dda1bcc3268fdd1ffe028c04e905707f20fd413084230266115c1e890898db21a5a328c6510dd540de75a81811d4504de09081369d7b0a4c07083b10c9a263e37682a88deb080c1ec874a8dab38e40fd8ea2826f0284033814906260b9400581370dea1b547548eb51c7e0a4c0fd811b1bd60384020816b0d6e1ae432990730182044a37ac06711821b5408d8eb51bd60ec445f85ed07911b5626886f50e823e7c08d84d10daa046471c816f1b9904de033831305ca04dc7578ed91d7a40dc7ea413786260b9409b821d04060f644c74ebb885e0f1237ac5030a0e1284251855f1d763ae42b785ed0de941f617290ab0336390283dc19b00ce024c864849f0d763b0c3808e968dab3aa426886d4a0ef10c41b04fd58946024a769c03d1da53e8e1ec8ed89da3090c11041f983f2031a69dc04b16ff12dc16146bd89a2137476040c983f64492050c0c920aa1af408d80a1024201144178b7f213e1af40649055023602840908045105e2dfc6e68e371c6a3a5c37d8fd71ab61c9c4d38d3b045229c26adc4b7096a38e47228d51808242825bfce3b1d4a3a540fd8b7f0e4e34ee82c8a3c96ff3a946f384b7096a3ac41e481f11da23b1a35ec6bd00e60284554c045013129061ea8e468d7b048482a80c90142046c35e8d871b02366c6d18d992126367a414c3d705bd1af635e8e37213e3a9235ec82915621af41eb8e948d7b01940fd86bd03023b046f58e9707ae236637f907322491af60fd8fa31d82379c3978fd50d7920a671d8dcd1c7e38d40c084d11d2e05bc8018e390e82084c8558e408edf07ec7d146d59d46378c0b78ea88193002c064800b0236048482a907b10520dfc36a81f111b2271236ac00b20aa0284022876f096e0b0c238843506a60ee483e812110520dfc1be8afb089a0114005876f0daa12dc2388a410b2e1452520d07b2112236650a822b151120be03980989053002c3b790770be6242a36ac4e10bde1b523aac1bf01d107e683f86548143028400580c903f234ec6ce8d87068a29046cf83d71552046c6c083b110622af20fcc00b014203240fc908b02361d54032800b213e3ac46aa8de7052600f404e834501c20ec415486ed0c9a20a44178831886a1de61e2841106c5)) (q (ReplayFast.packedGroup 6 0x41ba6d3c1b904f6086a6d2c3ff07c9367e02184b11b0e072c37b866102b5361e1d882ac9aab3dfc7b0876b896e1a4237ec3d705de0b4219dc4b11ff23f3415642d39b5a33740b24137898a0592051c0a31b96046c71882d31e2a01cc09b82e5067611bc04c8f610092011476f8d7d028e027418082e91f063dcc80e86c904723a2c7a38065039620a219dcf7f0ed604de1698f15034e3e140518dcb026e3dcc03482cf0dfa41fc19d8d7d013a35547bf80d3018d35561698f1500e611bc7b0811b1c620cec6be80390146372c0d38f85026e3dcc16786fb1fae0ec437782ad1f06127427286a986421442237c04b063a026219dc0a31b960b4c78a81a71f0a04dc7b982cf0df63f5c039811b1c62011404c833b06420c747c186eb1ec10cee1698f1500e6069c7c281371ee63dfc23787311f06157c74583e7067511be3548e8b0146372c1698f15034e3e1409b8f73059e1bfc839811b1c62038423746a985a63c540398045013204dc0fb8dad09ca0c8a237c06907ae045a09bc2d31e2a069c7c28073023638c409b8d7d008a02641898319062e3d847c18f7f0996157c2518d5b0dd504de1698f15203a07dc039811b1c62028c6e5809d007204dc18b875f01320f3c02580491ec23b7c7458293028e0194070905f022d04de1698f15034e3e1408d8e310146372c7bf80d31bd20c4c18c8f611f061bac1a2855f026d0b4e2378f831d160b4c7b9869580ea40ca169c11b1c620b4c0518dcb00ce137406f83d70dfe41cc89281fb0d2911be169811b1c62028c268846f030205f47a38edf1afe01247c383b30d523dcc745875781be0f5c32cc6590dfd19c6070809d007219c2354c07501320c4c3544671852a19c406f446f85a6028c6e58067023638c43ab8edf1aaa3d1c0c98d7d013a00e474580e108dd35560518dcb023638c416987571dbe01242688067029235fc7c383b3094205bc2818f610e8613143b081650326071c6be8581013a00e423d865301c23a2a3abc067007e154426882e385c61aaa169c2e505a63e0c17a83011ee63d8403a875685a70b940518dcb00ce052408d8e3105a63d841748f7300ea138c04c85110092011425a8edf1afa3e1c0e8809d1d1620a6020829301c21dc482b42d38ed63dfc17280a31b96019c0a4811b1c62012c25b87310d22144403a8d7d09923dcc745809d00720a5407083d70cbe1c0c169476b85ca0c1c1778f831ee601d480540a380e2028c3b58f610e623e0c0908d551e8d1dae34a80a30ed63b7c4148f831aab06046c0482990520b940d2831906423c547b98f7f09ba064c6be83451aaa046c7184d5587a6263e3c086ec9053028c038809900923b7c0908f470ed705e46c0470f9fba1aba051c071023638c43878f830e623d8402080a300923b7c25881211e8e072c0ad86af1fba415c74540a380e2026417280a28e63012c18f80988e1f1c3c08d8e3102de3d84038804b01320c4c7b987311b01028e03880a31f06069478a809906323dcc398c4dd0242046c7a38e8b105238c2051c0a30e1f13446c040a38e1e1cc40518f7e8e631cc47b98071062e0262398c4cf0ed51c3e6aa898f1efe1c3c022807101320b940c98edf094a1cc47b083131ee6133c28087810e811cc6038804501320b946aa898f1efe1cc46c0c1a51e29263e4c78d559aaa35660c98ede9aab061c34a498f80e201144c7809897d7129428087431483404c7fc498f835a3e1426582e5062e0c747b98f610ed71dac3c0d00301be3a2a3b5c4a30e8241ba398c4d10e621c3c7dc47318e861d047eb8f9f0dd638c408f8f4708ae3a2a051cd7d01461c3e2af81ad1f091aa67b086a91b96019c0908f471faa1b0e0fd8e8a8d53060434ac1211e8d1166268818302d90dae03081831d950d961b2840306d50fe6318878087a7010483e42e39f3e05b2166c3eb122503261eb8a408147405c76940a1874615cc0744083819201cc05180831fc6367a041c0a30192028417280831b4a13546c3806d07ae037c37f907300e6046c0908d811b3644940fb81ff1b5a13bc6d342319dba4012041c29500e60b942758dad03ee046c6c08d8700da0f5c89290730dfe037c23484cf0106368c18f8d9c81bf01b406f419f8ad642842de871f0de5028e064823100e613946d681f701420c7c005811b07f2034c05181a705ca01a4166819f05ca424c37d86fd1fae11b4171833b87ae2bca171ce431b9a1cc402083b108d60ab20cfc00b0702424c22c82e2814701cc2728dad03ee0c7c18c82e51d62379c71d829300820ec403281a70ed63b141e9819f0a3a028c19d86c3131d0ff61eb8e3687f303240d383f8859b38e46f283fd05990fe61fc811b014208c4172890508b30f5c84984590df63f5c34a44598be629021fec3d71c710fe608d80a104620c7c18c870e833f35545f68beb17d207dc3b586a907a2443c12c83f90686067c76143f980820ec41fc845907fa1a84099470f9bce3ac41d890951216240c2f783c88463048411842cd91b20b321c3c1b903d508c6064807302360e1c16481a700160284172832300961c3c03490930dfe41cc1188ea91c7e37ac1eb912503ee07fc6d684ef1db108c60698ec91ab2034c76484cf2126400c3a086ff1ffe1bf42368be109fa11ac2a98e431db60f5c1af82309ab3133c84990030e821bf423690371ab1) (ReplayFast.packedGroup 6 0x41f2107d07f1ec20c3c107507f8cda3f5c81e80a31a6a031c6be803100063e0c2518d87214238c47c381e980a607a4721420f8cde3ffc2628057041e11c283ec1e302c9083e1d3903d041e0fd282fc05708e140fe0018f83094a028c69a805f207a031c6be80311f0a132c02790c6a07b000c7c1902781460c3469a4d5580063e0c0518d3500f6409a063c0031f06028c69a830d014634d46aa80031f06064c76f80c7009e028c69a808f0aa319b48098550818f028c0638d34a04f116478a46818996157c340431b896e0c6c348500d80aa4232348c0510d213b0e25b901a948312e44c7c1e102c91b260e686c88f0312d42fc850c860b028c0448d3485db12c48164003809e000c6be80a31a6a0bb47bf898f06120c1425b8f85200a425a364c4af02b50c167bf8d7d014634d47b0836505fe3b0a176c0a31a6a0c140518d35000635f4018900d009e0bb47b084b7207a132427187811ee50bb63648edf0962028c69a80031afa00c4806804f05da2904336498f8d923b7c813898f1efd409e17280a31a6a000c6be8031201a013c7c280d7011a19b47eb9027207e3d82813c4b1204d263e172898e8d93028c69a80031afa00c4027909f0d9213242718f73201a028c3c08d348d9312e428886c91efe427c4c7c0a31a6a000c6be8031201a013c7c283151ee613543c0c78121791b264c78f61014634d40018d7d009e0db4364498fa13e12e40018d7d009e3e140518d35131e40f47bf80d7117240fe1888f731d631354758503d863614424c7c4b900ae059484f80031afa013c0518d350992138c2728f731e2a3ac47bf831b131d3ac601880d7207d263e28a823b131d360607f81ee9ab30cc4292476b8372086a364c36501ae193e1a288ba85db028c69a8031011e022417282ed01a23dcc6c08dca8007028c69a8003018f00d46ac4003800640340278f85014634d43278f1509ae1b24335808f05ca031c7b984e30a2212e476f876b02d91b267c284d70d923d1c0278eb08c9f1b247a38003201a013c7c280a31a6a13940d28dcb207a023c335866f20061b4c1678f73062a4074327851103ee3b7c25a822f039a3e1a81ec4e505ca031c32785111ee63b7c24e84b5203a3e1c0fb81cd02b61c6638c822ea01b028c69a8d5580c2017483e8f148edf028c69a8305a1320c0c18246c9823a38c474581931dbe028c69a8033009e1b2407085fd1f0e12bc1d9870f83a23fe438780f48d93028c69a805f0006013c7c286c90a2a3dcc17284d5011e40f406f433b85ca0cea3b5c0a31a6a00d435d9083011e0b940bbc3031ec201443b540c7814634d46aa82ed00a23d82001cf7f009e3e140518d3502ee1dbc78a84e5034a372c02e80d50fbe0244336866b1fae400c2dd82cf1ee6031c001900d1f0e42847b083111171403625a8ecb8bf2143a3b7cf8509ae028c69a80611e8e013c3ef898f0ede3dcc1888f61006e023c3358eb19f3e3ac4745476f809e1dbc7454d8180f2402a4c7c1671e8e3a2c10e81fb130d1f7e05183091a6905de7bf87df1f0a028c69a8c931922064c0cb8edf006a263c78a84e5034a05dc6e58f7301aa3b224c7c0a31a6a3dfc3ef81931dbe00d40278f8500c2135c04780a31a6a018401a866d0cd6404c7cf8ff902ae432425781c703ee3e1c2fe823c82ef01ec0bb47df814634d417f9099060b12dc7b0411389ae018406a90d50119013e7c280a31a6a324c6488d8100220c147c190a9022635f40278edf02f6061478a8f4709ca065c0bb43d39ec2028c1818d3482270c147c1802f0022028c69a8ecb1e2a05ec26b817f1dbe3d1c02b80531ec238c41e98f7302263b2c78a84d7014634d4030808b0cda19ac7eb8f9f21423e1c2fe81e302e207dc11e4113814634d40bd8edf00a638c402b8f61097205fc7a38061005e004400a8013192632440688dcb0352057c0c88257131e122c0e281f702e23a2c35c80e120e61f7c089498f8a1e17f47c3898f21410f4e0518d3509c60f4c06b80d11efe372c18a81f487a7028c69a8061011619b47eb900d1efe0d141e94ecb814634d40d2905e860b00440518d350306062478a8edf00ae013c7b08d7d060a3b2c7b980a31a6a405c83ec1a51b953b2e0518d3503123b7c0c58f4703063c546498c9120f936060518d35192632447658d7d1b02424c76f90a91f06060c0c582f91e2a3d1c83f8f72a153424c76f909f8972426617280a31a6a0bdc84bcf73212b138c2885093814634d4172818902f63e0c78a90931ee601ec805509381460bdc69a4d81814634d40188d8120bf372c02e80d1011619ac2dd905ea0ff01ec83ec4f1032205da82fc0a31a6a034404e903780ba031a80dc311058536066c0901b1f0540ce8508f609b03028c69a81831b01406e0518d35192632440d28f1502f605fc76f8f47097205940c881d50352095a80bc03101a23b22802c4d500c600c406b8edb9d8a414a765cf85014634d46498c9103263b7c0c4817b030a00d47c18f151e8e06942728dcb1d16065c0bb807b1ee6355416786fb0dfe3f5c8098fff1d9203547bf81731d96143c11e849d038e0572765cd550bfa3e1c1eb90a107ea3d841d3835706360b026aac0a31a6a0b9417982ed1aa93b2602e82cf1d8b40f40454ec3868a2692340c68120a53ac603581fb2191390e26181649bd3010c175815b2036)))) (q (q (q (ReplayFast.packedGroup 6 0xc42078415034e322c8758c6105e63b22062c67f206d013e018805d01a602741b68419080e02b41b38c1b02922f44027817f21ea05ec61b8bf9207a2ec407081f9052611dc628404f86120274069805d18362f44018804f018a19aa23bc407082a015c262850502d741f40b2810583c20f1a062c1490b763e7c0b6816b018a11dc082864ca1f3112409e50f59836060c63e50f3893e060c28050f1885a099430c50ef885a18626bec42d1af943b6207841521d701ec2788c819fca2e261ed83e496d32ff40c48c8096b32d645b480d101a62d0a5b4cb2301aa2da25accb2516b2035c5c450e9824a050a873c2f5167d43960928f908ee31dc407a50e18966144286ec5c907c1430625e804b063a430286dc29d081e101c20a811b02420f145d183e31782309c61583b121af0f5c43b50d38ba2086a868c12702520a6c025802ca19f0bdc1818c44a19b00d40188b5ca197137c2ac47af8f5e0fac3d450c78206048a862c06305a1430e2668502a1830d5416150bf80c6023e0c2808ea17b049c09490f89d8b3b1475950bb83fa25d2600c5f9180142e685c805700962cba85ccb3b00922f92857c05f224942b6138828aa1570f5432c90b0a15313c403d8d54a1430a8414e83e2a13f12f425d83c2a13310846be46e388a217441f2420584de081414586cd8d9a1b8a84bc60f0a46106a849c4410c0e108c363508d87320f12845c29b053e0d822cdc58b0b36126a83fc48b08fe169282fc32d064a138c7f2503f9fa2116a813c2d50645406e208840b07c93a6e1c9836499c3338476a81831d3540462ee821a9f0f199c3164f85874203a27c1c279089218ba385c0eb0e153dfe21486189ee715c41d24f618afe145a226c44d0c713d1e0b98f3a9e2b196c3844edf8af2355a765c2730c593a2e131857f0c2d395e0d7821c9c6306e40f74dcb88160d9a6c3c4bd08e135f61448fa50c31353e1e38d3588220d9a649c0ff078d145e13185170c2d290626082c28fbf0e74074473b87320f8a385c57903dd1b6e07581f08d87139c6a7469d89da41e228bc51703a519be1cc83c28aa316cc316434d8aa20d322fecfc10e4d1546385869c87a713b47d543bf866e106a1b5c5ab0435082e13d820b03610c6e1d880411f960ab218ac31921150c1636481cd0e31022625a8088841f12d425b8f5e8233010c3648fcd2141031e2d2859f037242ea051c3970db5022626f8eca808f01e475f4003808e06b40014047814634d41078f150112011c0bd80c700a63b7a023c089023a011a048c4d11cad011e7a38305014634d46e5805d01223d8401b8047011a19ac7cf820f0bfa3c52023cdcb014634d406a8f7f08ce028c69a8dcb01aa3dfc044830501223d8401b820f1e2a0174047866b1f3e04747a38e8b008e04647b98f83062a0e4a182c3d30123022402a80c7012105de01a8550818f02241078f15014634d40bd817f03063b7c7a38a411f0502460bb8d7d1b96028c69a80c71f060c6c7bf80d50fbe0242063c30502ee35f40518d351b9601741868193018d02460488305841e3c540518d351b9601743358f9f077e3e0c268830521923e141b58f46877f19bc7ff866b200605dc6be808900aa083c78a800309be12dc18d8f7f0fbe3a5c7b9831108e20e9c8089078860b420c3a4820f1e2a028c69a84d1061a140a0bbc08900aa083c78a8dcb014634d40bb8f8303061344182908d1f0e128418690c5009d0c161078f15014634d40bb8f8309a2372c0c182e5009e19ac7cf805d21920dac1828f4686d7083c3618f14860b04740444177814634d40bb8f7305ee372c0688031041e3c5402e8ec51d2d05de25b80890006137c02a831108e20eec0bb840b07ca41e20bbc089096e01541888471077e406c00184df015a324c648836720da41e42258392811302242348e31014634d41b58f47041e3c5401981770e75055e0e5815682ef022424e800305ca409c3938f82811338c40518d3506d63d1c1078f1502fe00cc6e5805d01123e0c0bb830d011d05de1078f1501123e0c0518d3506d63d1c6e5805d0cd63e7c08c8e8a811302247bf8e31014634d41b58f47041e3c540bf80331b9605dc3358f9f1b0d05de0518d3500ba0c1404780d105ca05dc6be4d87841e3c540518d3502fe372c02e85fd8d8605aa044c0a31a6a0c241b58f47041e3c540518d3502fe38c40198dcb00ba0354044866b0cda17f47c1800309be400c7eb8e971ee6361c7b09033896e44122fec0a31a6a38c4019820f1e2a0dac7a3817f1b96017406a903301110dae0518d351c62083c78a8dcb00ba17f47c1830d06d640ce3358f9f08b13e1624e84a509423b7c83f8f868edf0e9c356c4c520bd17f61078f15014634d47c28edf02f600cc6e5805d0bfa1dbc04745fd8ede19ac801866d1fae083c78a85fd1d2e3dca2fec0a31a6a00cc2fe849d096e1ab22fec00309be40c428885fd062240cc7c34f85800612e47c246ad9b0e3d820adc6ad02b540f60298a409f0b17fc8184d55898a015c16940918146024469a4505898a015c163420f834e000a063cedf006a023a027c03100ba42b2001ce8b207a028c69a80c71afa00c4027805f011e40f47c280031f06132c02790830e92083c7bf855f0a09083e33590031f3e40fc76f80a31a6a017c81e8f8500063e0c26580df1ee63554107507f80ae) (ReplayFast.packedGroup 6 0xc340a88419024e103c203841502520b8c016906500ee133c3bd80df0e0619cc04580d103362d72387c4bd05360c3420c840f080e105402a82e320ca133c5dc83d701be1bfc7ff901f1b0e0b1c1aa832a8c9f062433b8be50c9e04745cd464f861a062420c840f080e105437583b10dda1bcc8018fff0c9e30141ed807b00ee069c832877b059e2da2327c30d07ea0f645dc431b81020654327831b0e1d193e59b864f168d19463288b471666060459b46ef8e422cbc5998179166d19de3778677168d1d9e2ee82208d9f1d9c367477b971606245be467f979a06245dc46518ca219fa390c721030a05fc5ed4721981205ec5ef470f986606245ef431b83160c6a377c6ef182e05ec5fa46ef830606245ed467f9866060c6044677966605f45974651831605fc60b464f830e062c597431b968e06145fa42e789ca4382040c11b01020b9c0908127081e1054094831b0cee0c8418f831907c6193c0a88073005a1bbc33f8415080e0f140908b97178a0ec412382510ca11bbe20a8407078a04841238251174e31141d88651832a19440f581cb0fd919fe094812700e6054401683d710b119460ca81a50105193e207841507c604841268251042e194432781fb02f21bbc1eb80950cfd1bbe20c840f080e10540ca90648cff049c0948805101200b2327c415080e0f140938129173e30443278c0c8cef0b9c417809900e212cc12681128ca32ef40bc819517710c6e328882f06363022328cba31782049c2078407082a04a418f8319078a309c1f18c2b0c9f0ec41eb887710ea0254016431b978201ac0a48ba3081e105404c807100ea2e0c1f18c2b07ae137418d90c1042630bc5b182ef0ce10c6e5d18407082a0f1461383b105d22af2173c12100960c6c1738bc11746309c604806b0762025c08490e11856138417490ab18810c6e25984e5012e1442173c415080e012c1e28045048e0944090804903d601f420c840f049a085c1738bb917362f6c85c83b103f6025c0848a3f05d24192173c415080e0f14092814702f22ef45cf8c0d16c2072c1d889e3119a24dc08580af1051020609082e70092020418d8c3317ea05e460b431b8636061c0c08bda86372f7c0be8c0881030124025802f01020c6c5e08ba30022069c61d84cb0096309c01786ef06021bb4801807f01be30ac80e8fe3034a07dc1e78b830bef0194892431b8022012403e818717722e6c85c84a306020c6c1e783d71fc62fa2040cbcd175a30cc5fa80e1039631342588bad208a0204358815c85cf04840938247080e094420a812905ce2eb4619819503d62fd40bc81cb182e054403990d1005a31341e283b10fd90bfe191809885cf04840938129032a0b9c0c3817d1812054403990d121b600b2173c419024e103c203841502522ee45cd8bdf03022f6c0a8807321a200b41e28be5053a42841d890d720c905de2fb90d8821312cc84a40c5824e04a42498495005902c6261907c809f12bc387403180624394639403180622dc40628051021205dc04c8177021202c4062824d00e6013c63e84b702271c9c0d8404f821201cc60d8177022631840278bf905e205f44d34177822631842078109018a013c5fc8415063e31f40bb90d100e6306c5e883e302fa0f5c4e1417785ca02c45c7811318c201a408480c5063e31f426790530e061dd40278bf902a2306c0be816c822703140188b7100a204241898075217a3fd2084cb4b0612031414d803116e2014417382e318362d2c08480b1171e017406a804f17f200d4046811302ee322c63e84e920650b9e0588b8f1696017406a804f17f200d463082f31db6135426e8c8b034e306a171c1270252054403d802c818b0db4203841906c200c45b88129018a011405e40c598a2031463082e701622e3c1b68b4b01aa0c9447c4109809e04245fc40c586da101c20c836118a202c45c7804f17f200c45b89061008a2d2c06a82ff00ba0314084c17b0312061460d8c7d0b7630da062c4b10086411c7fc40b1809e2fe40188b7106da106420380c5016231441b081ad034a010c25890611916306c02284d7169605ec03082e31ff103160278bf90f0601c45a58077183605ec63084dd00de1e0c0388b4b05e61dea058c03116e2014414d804f17f2049c0948079005a42f40d681a51916306c8198c7d02fa157c3ed404f8062064c5b84031809e2e3c3288677018a2d2c0308167176200c406b804f171e02c40bf90f5186e12e4084807918c22f4404590050cd6322c80184df0e42143c2fb8c908213013c3c18b8e81632ec40628b4b01ae013c5c7836d0832101c0568367024e04a405890230c9e3142058c03100c2023433590031f3e19b40a48419080e02b41b3812500f231845e8829509ba3b34168810f021224ac05886528cef069460d4651818a0c245a5447782f60232062c04f171e04a40928f96809f013c5a580d3081e1054062807518c22f441f18650818b034c1b68419080e02b41b380c5015a049c123812920460682062cc51068a23f2027c04f0062034c04e836d0832101c056836708ee30dc33f8c8b018a19dc5d88c81031631f47588c51068a02da758cbf305ca0c447648c6099030db420c8407015a0d9c0938129136a0d146288bf320460b9403d8eb118c12ec60568247034119fe0d3804e8b771394207841500f6320223bc0d3009e)) (q (ReplayFast.packedGroup 6 0x3ac5e68941051a1b847da812c8bd317242f449558112099c325895504a2103c20c85250d16172c2f687d903da053c2e049558c160a0c133825f19ba3ea47de87d903762fa44a0828d0dbe1b84351877f12aa2ccc2e0868b087a113c5f24b3384ce122429284110806102c19a868b072217cc2e485ed16962f1416380bd16660f1a5f4c283173617cc2e385c90b82149419a8391178a00b4066908697cb04ec527810f15e11f6612f8899101a21043ec8b5d1f4a1f6a4b6c39116962f14163495592da2d744aa4bdf837600b2263c1610a1616542634bdb90ba2f42044c5550aae0a0c305864b0c62099c42e8bdb0112142c5e8841504a215dc82481ec97b743a45e885950c012f461338fa91f7a06f424d4bcd809a0a0c2299063027d176e21a82b116c20f0a2eac5db0ba92f165a5801100963f9419541d59602075450945e78c161a2c20d84ed0ae20f742f3494184e209bc4a04bc180f20ca25decfb7047d2ee60de825697631b845d6cfb50e1d2e9e02882c6974715c424d41d583aa2a1a5a5c32d064601d47f241d58446097c0ea852716952e2e158836083ab088c11f86e11f6a182c141826721d23ea40ea8b8b03412e7e0ea82569737114c1428638972f155c24d45d58baa126a30ac6150af218025a5cb4b047d2e561378fb2971f355c075857907912e2e056870e970709c409e4b7d85161b845bdcfb50d692dd62aa8d5896e319a41464b6d84fa095a5b4c10f16c7111c09d4b6188220d825aec52f1efd2d5607f83c8898f0acc2634b4f85620f225a5c6e10efe43ba59bc49b063605d410c4b3383b206822e7c0eb1f4d0c6e2e285cf09350bc6178831a965f13448794b2b84be4262594c2f7217d2c962588de88ce30c04338467f899619fa591c4a121852af613f9010812306040484157807e055a37ec06d0df906de0a681b6831f052c0c746c182961b0232bc14b0cad1b1614b86c4865f0a5c1974919889224622a8c2770aa11c3e132870e85db010c176420f8966083a51fc4251d152846271903285570c0c15543c189820f02171c29d05c51d7e18f8d3a80f701ec3af49c38f12112448c85ab07c924de20f837508b5246613c862c8e1709942168fb50efe04c43858d568aa311142a8487588921a8c3c4813b03fe18b235ac42b0d6920a627683dd05c120262cb83c6900b09f40dc82350436172c32547db845208fa3bdc453050a18e411c8e570d111dc604e80390ee11ce6359862c8e47165c649472184fa085a387c42d02651ad605a81328b83171c2e04689850a421a1adc35106b6106a340c03709461ce222cc06108b10f0602a83c08cff127c391467183023f522ddc07309de3552203c4e90ab10f6e25d90a2863701bc34042e780223fd2126c54d0b6d091e158832c82db1ad40b642218d1205b2049c1fb0125068e0d18c5905f631120d1c2e905de3122045c04309623fe203bc30f00ed02067e7861880ef0d545f94033806200cc03b8415081e091c27183e10442068c0ca80810dde17fc126817b1846022c608424d8832103c203841520ca022c60242478346065404086ef096617fc2874077834612cc040817700ed068e11081a3034e093412385bb187606140ca8bfc849b069c0d184b3044216ac0ca824c848f068c0d38c6505ce066c20c81a5080e103c20a8b9105ca08840ca90cd00ba2dd464b80d11d89068e0ca84b309ca143c17381a50442068c0bb824700f640742e88fe4848f0b9420c840f080e10540cd83da8347091c25984e50a1e0b9c17281a5044210642078407082a0c6c5be805d0ce2066c8328b5d01a202740d14671980a134c17284e5053a01ec1888fe505c62f941e7802f033e300218dc40f09ca105418d807b07ca3f9218dc2e7033608840c284b309ca143c17281a50bfe0c6a123c2e705ca069411084b303ee40740d38195048e09343388b9518d6405c0cd8b7a8ce312cc272864f8be6143a1edc31b030a2df4832901716b90c6e5c18c2b202e2d8a126cbfd192e06140bb8c3a848f065417382e5044212cc04084e503ee36b402d8011203a143c1238bb9030a17fc5e04247824e091c12881ff049a17fc85585f9074e07b4863424d8bfe30aa110c4b30442139428785ff01022cac0408b3709660884272850f048e103c1288415049a07dc11381ff203a2d5459f83e30bde0f5c0ca81ed142109361108081081e1054126901d167e0f8c1eb8a4c849b12cc11084e50a1e093412885f3043508860408b2b166612cc207824d04a210540ca86ef02ee0f941108b5504060f64526408b87aa2bd203bc1950ddd00ce01881950636020433b8033165e2d1c0a3808b01022cac0d28b2500ca01dc0408b2b081e10541ed81a716aa0f945a783d921ca24642af8b428117020404581a51649022e040819b017e43945ac407780f6066c59f90e71646133c338811d165100ce04086770cfe00cc04580770ef6193c04086770cfe00cc045807b18ba0bdc03b877b17ea00d476481a716d1022e18d80810cee19fc0198bf5006a017c207841507b6321c1f2870f0e4219ac04582e505ee1d7c62e4721a0063acc7f18c5c8e1f020433b867f006606943bd864f81a2066c5b640338312020433b831b0c9e0c340198051034e2d745b4870f21da2fa2387d017034a2df2019c05f0312020433b831b0c9e1c3c5cd80330536) (ReplayFast.packedGroup 6 0x106a880cdf31c1205f46f145738ae6071287fc437078543ee25d85a69b03165c6c0428f816a0a3c35a50f982fa34820e9c1b503a543d651f8ae6a06b0e84074825308352d7627690348c37098c30d46cd8efe2d72103c1b504de3b7c36682068f1f1e3c76f50f384d6095a822c2db0822439a7d3d0451f4d439e21a836921ce0d9a877c4c10b4912fe25f854883a709840e940c78982031a0e9c1d3207943b60548336a1d7172484d45cb8b9618e2873c2b10725439683483c696d309945b44eb184e63ac21d1c3a30aed08160da82250409038e0718122a1b70e6c1e350d784ba0a32588c25d162143462c78bf0a12b3e9c6ab80eb2129433681e875d147d1e46132878d0f221ba664b86e883a703cc0e950c7837e086a85fc45121352996137827314c942e62b785e28a7309fc29c50a389c6126a84cc27d1ca942562bc875a992f099464b508781da03c432f477b8b961dea83ec4b902c9418e0e085851d4d418676284111b2941262c98585172d411e28d8c4ca08b07446ab503d84c2109c07981309ec310b40798f6096d331843ae8b5c84eb09d45b450378b563b2a819c1d11be504de02b8136992f3ed43bf8fa7039e355a51ac25f13cb325c143469f8d3e27941158a348d3f089c11489f483a71a7c0e950218b26126a619c0ad085a0994619870ea03f0a8414d83c29b6b359c67f80d11b692e5e2aa8b9689d713ac2ac5011a0b601e4038832690eb21d434b5005889209e409d4fe384d2167421b86249fab01144174fd384f243e2080c2bd02023fa27e7c43506d210441e542ed85ca0bb27cec48b0a1d3dfe16a832a9dbf09bc14346db8af21b6a76dc4b9096a07c2764c3991d8b0ac47f44eb19f3a18ba74dc44f0c713a2e038905a9caf06e42ca8587166d37a61cc843505620f0a100c27708922464100813a977318345dc4dcb886a40826aac3a10835353e13e90d2908320fc420802c86d71e241b54d3b83d6130c0f74b6d83722db206dc07d01b532be139828c992f3e946ab4c9386860bb2648c43506c1322e27685e298671a846194c8799d233540c38cf09903104c20283c498fb035c6574c7388a63ec2147c28f01b9300612e8c008e8b1d3c3a24c6b891a124c2ac4c6589c2440c2f1412f816a04ba630c2650d6931760f58c5998b21a843c38ede98b303ac628c2651f4d103e1cf85c30b0e103a626c6570ca930ee61d8c45835a1a2261dcb9b0bea192a61bc1b9042d305e0568c1686b30994216835898671e1c30d4c2f8b3e07b2615c0eb03d5309e1d2841a8d4f111c13c8551021e1a9a60dc1d904ad305e148870e811302245434c1180e636b25fec2e50a052fe61408fa896fb10a41a3861895bf06e40b08cdd0c1a2b7a367c4351a9d198e12f86168a73177431c408997fa2bf42c88bf10112097413986ce8a6f198c370446b8a7211ac29b4b1b84ba2df256fc1b919ba09ec3078b3683b7165c07f81f08113076c5fe863b01122c6c56f8bf914c92b7e2c88bf115be2f1612e8bc50d692ff60448afe83b7076c0dc808915fe09a458d814304f6049412b4b118b8e1ad256ec4471f29076e04481db15fe2c6c3248283044608fc3708fb504ba050c35a81251f52075c5f88adc900b150431241db81122c6c32482830c96099c40290e91f52076c2ce80ff086e07c40ca862483b708fc3708fb504ba099c5fe8b1117e2151c21381db026602b40d04c0d816a0362367c28d0dc23ed43674b1b8c16182458d4c0584ba1ad2600c42702652ff635a8adc8113022411d86110c952fa616b83e686d70dac48c4bdf880210441b44bdb81fe06ec3ef4bc584de171a4aac15317bd189e137908081130224313880c928309cc5f440898112203630886468fb30d2c78f43598c321d7438740898c2202241ac826f050618444a0880b101a25540d690868113182c5fc825f051a1b8404481428b9f0ffc6e540898efe3ed412f8edf0b9e1844141860b024a192c0e38089178a07c40c981950fb2155c2aa8bda8fb3182c1338283024a3ef4308895505363a6c3ec4bf9a1d233725fac60f04ad058613381610b2a07b25f4c77d0f0e21d43744be580e202625e8c5c71f4d2f36370828c978b05845c5c59503e12dd61438b718f1e04ea531c77f0c31275e09381bb1f51225e2168265112e04c24aac125050a182c7d481bb08a62e6c32585ed113204fc263c0cd098d22660af80fb03e1225e3ae8d56900b275c1148a628d9f1ad456446159fa614d22e3cfb70519170621a8b8a898f032c016440f837a15da0eac6cf1aa102265808a1303aa02221c8c26f05190d664028142825b225c44c849a81130224096864b04ce0e441ac85450a7e149c12f860b12aa14242e3868b081e33744a0828d0dc21dfc30a43598a8a14fc2f482830c1604942298b9b1f7a17cc2e385c105363ec41ac8b4a8723131c12f839116ea182c4aa85090b8e1a2c2078cdd12820a34370877f1dbe18024aac85d0506182c4aa868b0bda099c141860b17a21704128814f03d925562078bda87232dd413382830c1604945cd8fbd10ba1702096c089025a192c4aa847f097a12cc1c84b338c3225b65b88786872317a41c88b4a92ab0224096864b0a92122429081430bd2182c0928453173617b42f98391169625b4836819503e104b6133825f12aa05840d080ad0c9616540f681f10372))) (q (q (ReplayFast.packedGroup 6 0xd0c1a291a4a34f064c5b951a5832606545b951a3a0760b241914d7fa0760be43e8805b134a0b24307860d029e0c8c25c8d3b893614244dd4599a0760be4164805b175627544d28c810b3226dc19283af1afe2ed24eac343068a1f5e5d9819d16b5166681d82c900b609243048253029e32042cc84c3097234ec5da832320f51666164860f0c1a103420991a307c22edc1ea87d7135627542cc849aa347468c164860f0c1a103420983e30fae26ac24d84e10645468e1eb8b98a2ff45fc28151a1898607a48c7c1e31902169a8bfc7412006037c5e3400987aa0024855400d87aa0034855507b936226a42bf8978a0771824305898f88ce191a275c60f0c1613aa089c053131d01de284849a80b7016c03b82e502261ab48c442f9882e10141b1819d06c1044e17c811300a603fc83e47518ea22d041848c5a85f3044c17282f90a291d4617b82ef16890be602d807705f204dc8c442f9880a104c40441138226016c03b8b4905ee317a089c05b00ee0c3417a8b40820b40ec5a282f918b5016e03b8049020a41f409b805b2306317a082c07700b604140898c5e820b45fc03b8bcb00e6304c1278253020a088c0c081fb042e262a02dc2f500b5041603b82e5080a104c8c191870d5a35fc082405ba2fe01cc02d811318322f3c3a884dd03f605c435c9073023641ec5d74113a2fe01cc03882e5049e12e4089517f8092421e17280988ecb0c1c1778c5e83c3078417d82e918b5078662382ef189501de17281e1221201da3a8c121186919f620b8405032a064c1b341e1861a467c8438c4f081a0a740a784050c1e105c12a84c516ba322489f8c1905ca1ab45f981370cfa0784642467d838e078c33e41e1838e104c2bc82db03c219f633e8c3489f314642ad853489ef065463a447b832a314a03bd087233e0b945a48b3d026e1ab403b84f9094213dc5a9859713b101de8cf8b49232a01dc23d9087167a45fc2748b51029e131489f8b3505ca1ab41d384c9026e071c8cf8b4923421d443a6918f0eca1d0c27f81810b022ce40f18b5280ef053c8438b3d098a44fc59a814922fe13a45a8840d053a1014307841704aa2d745ab84c9026e071c1728057233e2d241838b4500ee46845a687510e9e146436987050ad62d4c0588b39030207f411751a1a2fe13a45a88bf30672467c5a48077169a463c85a50878602468223ed08708f946868cf830316920b94884519f829e12e4851519d8c1e466e305840683ab15ac0ea5199806e0ea289fc60f0c1a0a7489f51978c1a182c27785e0991718343058c8aa32b0c1c5a251939f8a45ba851c60f0c1a0a748514c6b8c1631aa8c8c34b2059463e2ad918d832a2d328c5c49f0ab613fa8c4d189167a0bdc623518985d20c0c5a0518785ea30b28c2c301060e312a8c1c2f50602311a8c0cc1500de316a8bfc60f0c1a053c14d84c5093545f625383af06860a9a8bdc4cf09a2304a8bcc6ad07121412882c073220945de2609152a2eb0dd42978080a2e7128c175906ea2e30ebc256858089b30f5426c85bca2df1344281516d8bde41aa0eac1cf03a905b6268816ca2d709c42218d90855f12c415751698b021d8438b43df87be1a728b3c1cd0f9b0ecc4be47cb86620d9a3e4c7cb0f9a08943e44477806a11da828c4dd20a145960058f3d22c70744703415d808605728b0cead075e3a8a5e8c25f17a1457e2e38f8e9f0f09cc2228f87225545767da8c50a2b733ec1d78d06a2b310bc1e14aab82f233ba47fccd905d2336a201c41108060f0a47dc44b0e750dbe55588fb06de23fa555c37d06ee2aaa8abc11b07911ce62208738a05f10d41e142afa05e0aba47bc37b070223da8aac07b0ba240728a9c42f0eb50b1684f85490c1e0b12352cc510d4a04ea8a8c2230c01453e2c88268a29b138c83c45998a120c8a29dc53b1ab115062a085990c49452e1308130a29319a411f412f885604ba594c5fb22311f7e01a8b288eef17b43bb43a381f21f7a0e1c1c307450206210808097b70ae45ed802ca28709748a15147a01a07aa8a2c243043524f649e8551129d298e12f8a6283b708ec0ed5143a10204ca88ac0f72229450626082c6a27f13c424d513d80a20b0a5d3c35f174d44ee0c4817b1e1127364e689a907d626aa4e6c3ef07da273289cc25d1b2144de2088403078d09a613486248e731ce422d513588823b2a899c24b048607b2898c44104e636425b6c12516d944be356819306c944b612e8132a257097c657511587424452894c943047d449e1818118a24712dc2384a998b662a62890ca81016a23d288fc27312d9166e134859b0c49447621c8360a23706ec12981bd184d445e12e90aca22b06ec074511384e20a32887c39f0ba60f923ecc7d91e71442e25e82be974f12f45d3494d8496090c0f94943929a250c497405981f60162884c075220b012404c4b9f80922f920eec1dd173d34060358092990f3404883910502fa062464351079a02062c0c08c86a20b335c0c18e909a0344146808179030a321a680cee902f63402882cea91d3205fc66f5021837603dc0744fa59f4a08fa617c14f02a630ba7dfc071024525b612f896d0cc530be24c8487185d250e11489429343007400881028b0b161481049919f7e18620b9c173043925fe1d085728d3f1a7c4c8897f044a2682881c0130022033a5d1cfb11746) (ReplayFast.packedGroup 6 0x3072034c06900ee0654631407780d2311c03b8c5f000e0db401e807d064e0be402d8343233226947eb81830e86304c0d3867f18cd01de01e8069188e00dc03e800706da0be402d860f0c1a053c25c807718c612a41a1902d0de21d3c08f8c6709be126c192882a823f157485a4077800e0db417c91ac807b00f4034919f188e12e4003836d05f2016c307860b029e06540c98c6316ce12a41a191910de21d3c08f855d00ed047e307860d216a319c26f8845093500f6003836d00d2047c5a08c5f0092064c5b382ff00d206546318071170e001c0348c47068600f476980d3013a1bc433c80b6823f047c1a4918d054e0654307919b19190a9e23d84cb000e157c02d84a309fa1d0c7eb8ed30dd60a9c5bc81e90fad0a9e02d84cb000e157c25184fd0e863f5c6a883af054e046c4ea4349823e065463f411f853a001c02d860f0c1a053c1a484bf023e313c64184e90936130c642917d0de63f7408d8121179e2ebc61a81cf20ad047e08f8c5500b6069c607812118521cbc5e3411f800e01d41b682f9049e10141298413029e0d0c08f84f1203a44fc26183c3034e32541d78fe515aa434c20684131711047e02d811f183e04845e9872f1879047e00383430ac2127c14e836d05f2183c306814f09d2126c261811f067f3084202841307860ebc569411f800e0db417c84d1023e06044dc411f829e1834307829d09d2126c261800700b6047c6ad8ff6823f016c0208d5b00b60a9c1d78bb5023e0cfa25fc349053a001c02d860f0c1a053c5a48b51167a13a424d84c316a612fc5f087431fae45f225fcb4909a2069c59a43498692064c24f800700b612fc5b283470cfe1d1427c44bf8996127c003805b068613e43a6874317c10d26003855d0a32016c62784a90686064c2cc8b6e800f40ec003416d830601840b6433f985230fc37581e917490aa63068609234108462fa8c8a8147046c5d44077a196319a003c4f7189601a462d919f18e2128c02d8615000e30c40348c5b233e31c462584a300b601dc0c981a716d630548c99190800f01a462d919f18e20aa463c8c4b00b6180c25f8c15203a07dc1088c7b000e069c63b4007899a15ac25182930a32156c33f85a90e861d0431586290e9a3f5c39b911109f214cc0a58007029a16f419f83490c26028c15644bf80d2316c1548c79189612fc8cf8c710946016c34c87431fae46443e74699a2de060c08f8b44897f12fc8cf8c7100b6182c5d58d511fae1d0c33f8fc118ed12fe8cf8c7109a205242518293053a016c30784170c1a09542068405029e2d74089849b18f62eac274856b1aa21a6463b42a980d2316c8cf8c71053a312c307860d0c12053c26181e9227e126c5d584c9231e3054618818102dd01de0c081a7182901a60ca806920760aa425f8c710946016c63a80770c2b31dc28c855b03262dac1a585998c2a464203bc2a9207612fc6388077034e30540c18181168a048461844bfa0760be425c91ab09720aa4034903b0592016c307860d029e31d425f849b09c2139463d91810b321f3e0c98b6a8b3312a48c886ed200642c225fc2a9207631d403482f903262dac1a588368553183c30582a9219601a42cc8343068a40ec17c91ae85530aa481d806905f2469464683430952016c0c98b77007a464437686f1200619e40c98b77082e10342028413097e2e44069809d016d12fe0d28c1f09ba1bf45e942a9a07601a417c82a9097e469463f855f159640ec17c8069097e4694380c345234d166681d82f90592016c1918aa48553183c306814f09720aa424d883706860d1430786090a92469a154c4b900b6183c306860909ca152425f8c1d1d2e1bec7eb819316e600f41a282a9154a40b428483a7095a167c64744bf868615745654069a0760be4307860900d2313c25c84bf0a92314a25fc069189e40ec625860f0c1612fc2ae90cb18a912fe81d8c4b05f216645654069a076312c02d84cf097e2e1403487010e9206545f08c52897f13d403b903b059212fc59e8183034a303a25fc04900e20bfa034c0691f8d01de25f847b207612fc62582f900b601dc2cc89a480ef468c02d89a7097240ec25f8c4b0c1e18340a780770aba315426f8c6b093516661a3819316c901de3ee807713b112fe81d82f900b6183c306814f097e1f3c25c8599068634ec4d245998f9e12e425f859901d640ec17c805b029e1f44640860d0c12167c2d385ef038e31ec1d880088fa303ac307860d080a182420983cb18f246a41da8d3b139e274a3e7c4bf0b320104075903b05f2016c202860908261f3c26183cb0fa2133c6bf8c79076a274c4db852f1fd935fe1d48fc51f711f466388c8506860ed44db47cf897e12a42cc804120760be414a805b0c1e1834304860b029e35fc6388343137a1f443e789bf205a26e4294849b0dda15742648f9f19063e6c82684e7183232242d78ecc9aff12fc81d82f91afe0d0c2b089b89aff12fc254903b00b6064c5b591911fae1d0c8b944bfa0760be430786091afe12fc63a4d7fa0760be46bf91afa34a469a6bfc3451369166620284130b3207a41e18d7e9f73133c2b08fb896f3323c0ce8b78a35b12e48d5c60f0c12152269dc7d11a7546a61d789a89aff35fc2cc903b05f2469463a81e918f218241d789d3136e273e29789cea32300f48c851a58c1e182425f4d7f9afe)) (q (ReplayFast.packedGroup 6 0xa762b584af22e21da4330815c853709c412e84230b8e04ca043c3811b2100ae2f98514804308d46d340198032050c242802110da20640158455071a0084043827304ba0a6c075915e810f229404388a0805720640a0885d084600ac1b48493053a09cc1aa87330cd2435a150c27321ad0a7642e889507d6221a015c29d0542114c1f1814110ba00ac22e44f784fa08d43b544bf89ea454224bcd450e550e3642e838d005610dc32543b984ba0ee219fc441067d117622e88808927110421f8894891b001c5f383af1805121600c885c88f709cc31786672255118e4c88f8288bf09c486b443d844a096c3c78274877b108c1de43938d9a1b82015c393010e00ac1f58850805700ac42c43ef84b6107c8b543bd84ba45aa1b7c36f06ea23da1d5c26f1b250e36092838c8727008443642d3800e0b4a1c6c60b18e50da614e82a107150d8e1318fb3147d0a6e14d82a1086e0f121aac47b08b50cfe1bb845a8617165c5aa42ff8b5644d217ec25d1f290066246801905fa1214320850e80330064185886c85fb0a6c14e82fd08ce0c8a17ec0191059009e22583e28033006401342af85ee0c341818f4e853f0ba417a8d0e810f163c04341e180860aba043c29b054243fa015c44f06a9009e172802707260a6c14e9189004e021c17482f7167600aa0d1c3011a2d021e013829b053a46240438b3f0055021e013829b053a4624867802b853e0a84015402185fe008414e829b010e0ef423381a2810f0a7414d846703c100ae231845f0835009e015829d05360bf2010c2ff004e006600c8021210d009e01382ff053a0a6c04382fd85fa342c1778d0c85fb0bec1748d14810f009c17f802b86060bf2013c087067e006401580270042124c420433f810e0cfc1b4887a869b0d8c6284087867e0db414d834d071a1cac7da877f18a21c3c6ab90f101d602b42bc85271f9e1f541b6833f069a0e343958fb50e1e02b43bf90f10a4e3144075829b1aae15e47e787a90e6619a417f80871102006401082ff05ca02647da877f1aae3144242829d05360eac3f6816503a223fa1dac235186d0e3617f842d08b60fb421e844106d2220443b8355110d0d3617f82e507190d261a68c608683052c0a68240867f0bfc1f7885c85ff0bfc42e830b86820c2c416833f069220e43d48b6910f90da614d82a11fd231642804355853a0a8486e434985fe0d2442e42ff85fe10b41da849706d20d0414d872b1f6a1dfc1aa8c510e1e355c87880eb015a15e42938fcf10a1125e1a084970e563ed43bf870f069643c224bc2ff085a0ed622d843d087e0a7415084be86d30bfc21683b5108e116c21e8368876b0d0414d872b06aa13da1b4c29d0542116c21f8441107a4374425434190ce0bfc24b842d05360d041b483b50e56166442e434d816a0d321b4c53306d20d0443382ff092e0994216887b107213e422d872b1f6a1ad43d4453386d20d0443382ff092e20b421682a10a66355c3c282910dba31440758ec510f6166627c845a8a670da42bc88510a0310d480f43ab8476099c38587d5037220743ed880286d30d0443382ff085a140427c845b0e563ed43bf8c510766355a1a0c2ff085a181414f829b07fe10f4280845b0e521cac7da877f18a21c3c6ab90f1015a149c1b4853307561b641a088368a670a7c14d843d05fe10b41ff850108b61cac3bf90f10a4e3ed438780ad06d20ed441c80b50f51140617f849710b913e614e82a1087e110442c90dd10e513de1da8838897f0f8c42c449788ce0a6c6258c4907790cfe1c4833e877309cc145433f88620cfa17fc36d0772125c19f8431097e433417f887a892f13dc41b44938926123424284970f662da409644f78f4a2da443044bf8f6602243f943bd88c211947d843b986da0ef41dc82ff08f712fc23d8888897f0fac43e847b87021eba22ec3eb11190ef61b683b9067e0ffc85043b9906e0dd443043b59f6a1dfc5c78c50871711441f143638eba43c21aacfb50efe31441da8d5686930a6c150842f069231641e2434985360a848ac433f853e0a6c84583630a4e0c9e056835886170ebc1d8889685ff0a7c14d82a1086a0f0c64883630af2149c61942fd853a0a6c18482f71e990be676982fd1ab5023602e80d506160232047c05f011d0aa62528500811f00d404742a7878a29041e341e5863e12dc393416d86aa12ec15f83bd07721874162845d071505ae02182ac806f13b43924007800e40ec01b407781be2f0a034c2651af9016e63383d5193100f62b590b120ba160201bc67d0a0a04dc12486090c16094c01b8d810c8500de00384c500ae1014209816a800f01a401b919f007a01f4003836d065a427201bc07700d2467c01e807d000e016c0a7816d189e306401b84a906860524030902d0dda1bdc33982a7011a05fc61a82a9190a0bfc64182f909ae079217fc29d0c1e183430584e91f82126a17cc24f0361079662784a905260db403c81ad190614647cd856b191213b40f242a780d2467c01e800701ae064c5b7416d80ee00f4003805b0ac2127c153816d181d0a9e00380770ac200f41b682f900b60d0c8cc8fd70e862cbc153818b18160aa419f42a780ee001c2b0834306da0be44dc4077832a001c03b870118a501de01e807d00d2467c003836d065a01a48cf803d000e0db417c805b134a065463f8183213a) (ReplayFast.packedGroup 6 0x19c02d80070c16023c4d9860913620924127840504a6104c0f58979044215e40498219130e09dc4cc82251469023e003808f053a2f8a047c007030e06045ee408d80ce016c047808c812717b42d190690789023e047829d0126302c5df812b02362e82095c6090c1638f40e586af0da6190c11785ed0255024e129808f053a001c30682490c1213440498bc3023607ac5d2816f098216842f686f5188505be5d2816f1851024e04982dd02362e6216ec6090c1638f40e586af0da6190c11785ed03fa2f62049c4a5081a1824305841300d6115c04986b705ea404c71e86430bda0f9416e900d20aa2ea216ec6090c16263c8c2408f800e09241298be317ba060404781eb201a2f9c5dd84a306023402047c00717ba2f8c5dd84d10302001c306860903f601ac3388be7201a13045ce85a105be17b41ec8c06811b019c02d8007082e10342028413011a023c5f18bdd030213445dd81fb00d6115c33880931f3e2f9c18382f50e82002c83284ff233a43045ff855b17f5023e02d8067011e13d403a86090c16190c16e8600811f016c1278253042e019c14e808d09ea183420684050c12182c20983e30c8618042f5847f011e11648c1408fa2f6140c3a08f9f200612340478c2d08ae2f2a246c08f18250a760c3817d1815023e06f8e97177d019e02d808f00ce14542fc829d02360882242cc69039a30b214ec08f00ce14542fc840508260a7425b84598096421423842f197ca020a14ec253011e019c28a85f3049e016c2fc829d0432001c12481ed081a1014305841307860bc44be8a2513c6116408483e1143a27cc2d982291885116620984050786001c129824903da105c304860b090a1162178c253049e0864003824903da123424983af187e30841788c9a8927094c12782191852303c1788c56890b287c511852f140e263c1b04459882610141e1800704a609240f68c3918a6323c5fd8c1d075e05e44be429d84a6093c272821b1821019e047805b000e0924129806716722cc428a802b0bf22d5c0f68b53039a11642728511096e0a7459e445996ae001c5988b39049e094c59a821905e305e485d4067811e016c28a802b0bf20bc41b684590612001c129824903da105c202841300ce284408483c306c212140c2817b213a302a242c609135a26c483d89a50a5e323a033c413081a0f840038253049207b4033818512f226ac0e68c9b07aa31a2033c413081a0f840338c43185a018c8554067800e094c12481ed074e019c61f83b3075e2e9461480552245019e304818520f6273464d806718d111660038253049207b420b840d080a18242098c03180e0c2422c83e120ca018c1ea90ab140615fc561445986da001c20b84050826284408483c317ce12341b08bfb06862a9a178c0070c12182c178898f00150bc617884b7142214442728459134e06140bd8c0a88b31824305898f0ea10bc617886090c1606141b4c98f18610bc628a85f9000e094c12481ed0c12182c178898f18f2449c62542f1882610141e18609187e41ec614830316710886003822117c6300c0e78b9c844340e40e681d1174908462728c10825707fc6124105800e301c0e58bb6811f001c5fb805b186a093c129812b169206140478c19042204141108c89043207f44c542219832001c5fb8035186a0614306824f0c16094c2768bcf042e07ec2f185ed060a3212108c05b186a04ac0038bf7169206144d3408f8032001c5fb8b49006a30d40c2860f0c1a18243058151179e017c108808f0cda19ac7eb90132006263c3648c71190a088489f849b18be13248294221800e2fdc26084bb189e324c63f4211969240ec1848c70820b1824305898f020904ae0038bf700b630d41248253207631c408d81eb175e00fc0e5821116de0bc484e812b04410bc65e7840d08261d9462f83e307ae280a110cbcf000e2fdc61a824f0c12182c1298217183205e40fd89eb13d2277c139830512d9084661a800717ee072c5e7824f0c12182c12980ad1faa085c60c81fb13d627a44ef870f1f6e44aa033c06305ee3aaa02dd03b000e182c1b4805b094a127c0468b2917f5016e02d835500ce08841b4821105520bc426885030e823e7c22c42f18552001c5ee8c15183e00d42af84cb17d50aa6003818303122f72108c12106d208841aa805b00ce001c5a28b3516a22cc42af84a502fa0bc45a0821100d62cb2108c007166205f426882a90e823e7c86481f704222d5c8488b2c86d30d541b4848488bb153439b436986aa31c402d800717ee30640bd82210c12182c4cc89b1136622e489580d7176108861aa845c80cf182430586430bf617d409081ad00cd023600384a50942300a033c00708ba0da40468b5716622c9c59a84cd094a019c0be8220811b124c2528035031213e43a0808d1f3e116460a44f9a2de140c2668c24811b1d043a48f9f210611640468b808927001c5ee8c03180e060c22c904316450da60038bf718e230646448b8d09b6019c5a4817b01aa0da222ec45d18e20c24242c12116911176090838d861a465202dc4eb08ba0d541c6840d0c12182c209909d0c8617d41f0805b18b631ec23bc3d51561016e209840d07c218243058abb157229c45588f8700b6157c1ea8c5e88bb0d5455a838da13a0484082c10518e22d241798c5e833f010c0cf4369a1aa11da1aac5ff0a29))))) (q (q (q (q (ReplayFast.packedGroup 6 0x11f631f847c86d315e4370836903e111f62d8822308fa007c43485e184ce16622d8c47d0bc2053c00f823b0c2616c444981410f8e111c2c481531026043c3528267185517862f0801e8c2705042c4801f04ba223c45187c5088a2dd42f0810f1021178611d815102a63cea2d8c27304ba10b44f286db07c111f624784990bc219ac44f888b0cda111444e842d0f3209cc12e814502821f0c8568b7500d227941f091430dbe043425386a30f12184c09e89191f061fd404e85b10b5a146423e466d82a2088c10e459b82a6053c2cd466b913e2274445880f0b663e1a315c17d1669185e112825f172a185a314c44316e9185608e91528c2705440a9814f046a30dc121859a8c07108433145f184fa05440a987668bc709c413787ba8bab31442e9c0eb22a5171e210896c8b3707ac07f8c2e8b33054c0a78c5d03d914de317855d08b50a1e44e87f50afe21fa012cdff075e37d200fc641004a088c00f879d0f6a166411c811d0f421e7c0da8f610f4e0a1c36f86a304ea1eac249c44b09250a1e13190ac803f05043de8025023a08e440a859b04be088c138801f050d124e21783990eb617c41f2401f8dbe1a8c3708fb5091e007c3f487fd0a6e40f43878275109a02b442a849308963fd439d459b8c8221a2012c641004a03ac0a0859b0fd116a6112823e8b37205431f825b0b120a343708fb518a221a2012c641004a21a22ccc1410f3500963f481410f7a20541388263003e053c01280cf0c7e1184233828d0dbe1b843c48fb50efe21bc51f89190b562134091909b1f4e020a2cbc9190ff1162613882730f8d16160da8f608a6f1b847da8c05106903260648e348a67089c11587fa842f05440a98275042e1f8228fc58f0eb5145e22790ea8a07072c38c8e3c8a03090c10b41d3844a074a27fc4e30dad13e647c837d86fa0dec48444eb8702257201ec4a70079131e14f8d0a817b006c00880bc894b0c2c5f981da893706e47a34493885e0ac47f084110789123607f9152890b06e411a81ee88b309c412e8682876f0a8c1db440d896a3f6a202c3a107c90fd62ec85d301190ee633383b887e3097c59943e184ba14dc1dc438d9f6a1dfc84a436981d645721b1cfb50efe31447d686168637025c04a802c82d712c41d8816a85f301e47fd42df8a3e13a404642dd84be444a148c77d0f0a1a8c148813d059731443b8870e84a7094c3048249000e07ac2d3429d80a22e9c16382898982189200cc01917b5093e00c859a846300644aa422f80321612110c0191cad086600c8b9682df0064824416d8032131a095c01915bd046600c85d4820b006459b40df80320c6a051c0191fd5023e00c8588811b006424d402d803200b2045cff509120cda03bc07517dd019e024816480b7012c160403b8032022c03b803b011a054403384f500b6183c306840d0826028c082860109de455424d83e3023212f4267812b011e2f0c61e8c3901be429433f412b8c163f02082c151081a104c26085ed227e0f840828119800e30b40c38bec820b023c23b8c42811f061c0478ab0814700ec55b408b811a427400c8077007602340a8806709ea016c003860f082e183420684050826022c83284cf0146071c08284ef0936127483787412006037c5dd41058826105c003840d080a4194047860d0c120f8456086010982169c1d3823107e9028e0458413082e001c206840520ca023c02d806700ee00ec27a824904a6028c2d583e11582280c8a3860081470064046808b0826105c003840d080a4194047806700760544307860d180e13bc24d849d0595023e00383d71775022e02d80770076001c1248253011640340f589790032019c252805b011a00ec306860f02a201dc04584c109364034277808f01460f5416540a3985a072c5d4408f820a310a045c05b00ce129401d808b090a133c83787412006037c5e181cd17a9022e00382530492016c0f6803b12f101de01d808d00ce016c047812b094a01dc6148c47030e133c8bf4077894a1824305808b185a133c0d38c3d00ee13f42af836880ef133c3a0900300ed022e252860d081a182c20981870232028c0b6868118d2022c0b7416d894a2d0483787430117404c04540a3830e05b4051416f8e86430c63685ed0e79028e6cf80a282db061c6cf8119094a2c9483781c70e863f5c0b583a702363f543068609176a2d6c2d3919109762eca095c007082e1034202841317c62f9c83284cf2076002c0b6812b166105b60c586808257128c0038fd5034e2d7c5ff855f05f1023e84e808c80770234033808f00b6019c046812b000e0c3417a8307213a2fb45a08c5b030e430463184eb18ce132c8c58743202600ec7ea8b66825742748c3408fa13a460a046c06700b6001c12a8249011a04ac1c6816f0432023c1868b5306022cf4260816d0d22068210cc30d167105be1868b34811f001c12982490af207b4047824f061a2cc40e68217165a07ec4ba412b8c12182c323806700b6001c305808f136618244d8824904a6190c4cc812b12f207b42cb85791352109488f412b80ce016c305808f136609cc30489b104be115409580eb02de08644c381b5044a145c60583630512128426886df0a061e243a385511ffe0fc210cc06700b6182c04789b30c1226c41278253043217442d58f87135505be304805b00ce023c21689b08257) (ReplayFast.packedGroup 6 0x17e42ff84950a12139426f84e30b7e046c29b81f10bc3099c0f7824b173e06c229bc0670a6e3ccc7028ea503a227fa29bc1791d8e14dc6f345bf8bfe146a29bc1cf13fd146e27184e109ca3c1c7728e4d043a07fc24644998dce1b7436f878904e6110421085370319125628489a6805314bc014448f87aa16fc858448d8a1228f2243ce5d07aa399a1fac56b0e690c6e2bb8ea7080210441b38504802f005c18d42df802e0b7a148c01707e900de00b8036849f005c8514019802e0062117c017049d088600b8ba28433005c1174207802e08820edc017043105be00b816e82db005c0b6412b802e04aa08cc0170231041600b810481bf005c06f40a3802e028a0b4c0170e49023e00b808e811b005c046402d802e00b20a9c06b21c5054602b80b0809f0ecc01f804e829f096c898412d99c204b4786817b1a5504b60c4817d19e500a621483f0802f005c1038868803f11543234017902a081c00f84550c8e007c22a8143050243a4103815102a6182c7d48c3b0e4200a412f84550c96005c13787fc803f081c24a848f090e12640a9801f0c8e43a4410812d0f62226c044864b0c160a0c12f8257028612340b48b69216e0664148880b107e08fc137843521ce1b844f284111f6a15e462880eb078d007e103801f029e209200fc1db040e190c00f823b0bc1076e31f820703b6208a00bd15f01e203b4075828d0dc21b7c2118605031a25b40e485790afa15ec0e7820d2286146c00b46a58502166a350c4390c491a660af8230809301cc02484c305a51a4607080650c9907e6032809d03f1056e0df8f84806b12bc01a87df039a06140ad4113898a044a340c74f0ec5013e070804e8cff01c4398467d8b8a070410d43e181e60f8233cc9410cc5088611b822084a718341294673800e42a2338c12517f10a7e17b829e85230a443e4466f85f645f22ddc0070b75147e21b851e880b1144202466d885e19ba2a0c4390a810576258815c8cd712d48b640678972019a314c53f1ab118560038b308be3001c5fb410584f60412110c27b0441178e128911a8bab0654897412b846e04aa0eec00703b9174e11191068b6308ec6c045a1838215da2cdc60921e5166605a83588b2f0a0c12b442b8856450a1dec25d04e2110c1de828d01a63e4a2c4c4230a670974898436984ba03cc8af4207840e1824135836921d23ef21b4c28106d1133612d808688fb04741e243d1a1ce03ac89b4369840e050a19ec2610d690a4629987e304521f8210bc379181a3012103c64110c508161388b10831b10841f8414f83b6226a014c0290fc5051613381ea802f097c308877f1f6a3e9c0e38017219a063404f814f079238dc0a7848f028a048c75780770be63a9435e8ea905ea1d5a0a2c06b028a136c10187951e29017e11c8fde8053005c1d381db0fe21fdc3fa820500521ca439586a31f6a1dfc7c7860301d615e414887ef087e1e4c0a281690f7209c409e8f8d00ca041c1654029840a0e9c02f80290af2081c301405f82a203ac7c7823902d21a5c7ef87b90d461e243f78f8d042e0f6413f859680530814302842304ba00a409986970d421a8c3c3829121e21fbc21f845b07da1f940b48b4f0f721f9c7c6833d07a21b62014c20504ba00a4350878700be0a461cc875b0ba23692014c205074e097401482078f2605440a2877d0d4608e40b48fdf0f721fbc1388443027a3e340328107052100a611c8028840b108c12e87e104de0814111896d051a457c2bc86e10dce03ac7da877f0dba1c3c014c02900bf017c3f7420584de108c12e89e51dbe01a48a185790dc2149c0568fb51f1e03ac10287e7086a3f3c158838d0fca0fb43f7420584de2c6c3ce405f884610fc1f6845b0fca2df45a787e6805342541ff848f02460f2403b873a802f0da424384990b4e09740a8848d002e220c3fb903d1f6a1b841f5888f08fa0a2c11182251fbe204200bc7e90052005c081805e82d305440a982390e41017e866805f0fa608ac0c68169177a3e3a0b4c22b219a1e5c302825d02a205140a9814f01e203b41028ead039208fc36f86e11f6a1dfc38790f1040e1c843d387ff015e09bc106851b02d1081e3518797028a1f0413884430c5204f4106806b013a411a102c22b03a23e94301418d82a2053c74890331ddd017e86687970c0a108c12e8151028a053c11185ff04721f4c3ff826f1dbe06d403489e522861b7c37086e5041a129c2bd8fb50efe1afc04f851b1f1e3e9c01c80ed02d2081c102818d1d32017c2668f1482d305a4626448d83b6226c3f890cd10f111f6138827304de1f1445185f110210a1e2bc85d283b711f40ed82870446162411a85990b3612342bc825d13ca22722cdc47d050e076c2c482350b32088c12e84870932167c2d08883085a166a2d0c48703b612642cf847d050e162412e8427044608d42cc859b85161b847da813101d616c22ccc1410bc5162624384990b4218541b4c89d0fea433443f428783b60da423e8153028221a41438589157a178a143c42d090e12642d0825d051a25b437082871f6a17521b4c15103b6166c1218c370282178c0a78869085a0974146836912d9076e0a0815108fa007c11d8fdf029e076c31f82670bc609740a9814f03d6166407588a30f8a220c408842707c221d4098447d88fa218a309cc45173516c60a9814f0ee5)) (q (ReplayFast.packedGroup 6 0x196637386dd0dc23ed424a8423104e224412e912d1f1e10fc1f680ad01d6116c419836d20c2212435a87b68527125421183770525178611e81228b7b130415f424d849a050a150c817092a0a6414b90930dc20a822dbcfe50b3b01e434445658b9a170c046447785320a5c23b45378a86189228dc4451d6113661ec8f52897f1cac39687330efe199433486630aca08fc2bc84be895b207c1f5881a892b093442d4349850a3952126c24d102d0a4e14982970691123e101874a891b0cc4046447798a210b484442878efe3ed462882871aad1176225909a878b028c01682bd0789107e2ce8bf080a301447d044098076106a126c14110ca102412686de8813117c3df424d8f7e0a6414b863f10e2093430386d9085a19044354403a0f23fec23f801105850f36161866c867f13b40fa43278bba42fa167c1b91a9d018e15880630af2176c2018527064e3652155c5dd07cd0a5636f845e849b112443841d58a5e43c20cfc4510e7501de276807682d705b409f4139804a04167e8833c80c710d444b8d5701d61e1460b8778807b01e43ac403588661892012c41f067d00361ec83d51cb9002608281d5052a17e42ff84950a12138427284df08fe1324006803500123bbc7a5806f07aa42c437d86ff1fae1c7c0128ead02d61174793804b08e20e9c167402580de42ac1d383b10d5a3c9a004c00d020a17e42ff84950a12138427284df00123c6c0bc817f1dc234e42f08066801312542ff85f9020a003401a81d50a12138427284e309920f5401e800903e23a7c0e583e7140500261ea80350a121394012822700120e9c1d886ad1df9009627284c9091a0f3477e8025026d00f61ea806f03fa4144381877502e100d627084e51c1e37fc719817902fe07f46f78cc3091a019c012c1911c61003608281d50bf217fc24a850909c2139423f84c9006a003401280631be6384465c806f02f6378c09b81950d5a071c70583a70079018e0318e0102fe3312031c139196e018c0c28de10ede42aa012c75f009611c41d382db073200943ab819f08ee38020cfcddf027301bc1ea856b03fa04e2012c4771c21003601a810503aa0a542fc85ff092a138427284df09920094006814900de067c7088e0d1c060f542b590b1095a09320cfc4e102f2067c1d78de51c3a019c0fe81911c6212320cfc17900de138428d8067215637c2012c19f001b0094700800d1be9067e037819f075e10247088cb9216242cc155440980de05fc8558cc4833f32ec0bf8e02806b04140ea85f90bfe125428484c907661d5c01a840902f2067c0e784d9079228040f88a73091e08a4246451b83e2142427284df0bc1136608284e10d7a391a204c03507661022257cbf10c8d102627085ff03aa1324167c75700de42ac7334035876607542ff84e109ca00d477882cf001a3b8a167c4e509c23bc41ea83b30cb2137c2728eed099243141678ce90cfe36a201ac1d50766041424a819f039e17e42ff850909c2139426f84090452123424781f1006a28041e4827b0cfe06c2247c509032238c409b83c91401102620483c914e5102624784090d59123e0f889ec881344dc4f681f103262fcc0ca82db17e210d40c88408833f0ecc0e78008827304e4858400d895a0032082c1d5052a17e42ff84950a12138427284df09c611fc264811b091e13640828035033e3bbc6748e9107aa1b220cfc5370d5e335467b81cd07aa15ac257819f0b7a33ac3b680550ec21afc2c0410589be13942708509092a17fc2fc81d50236123c26c803b09c6064c28d810503b2079c24685b70a6e33e46118d6304ae405c0d48db08b6f30246ae8257035236a480b8ce88a6f08a41f383d514e9136678c8f170a6e33d403190ab074e0ebc3568efa891f046c0ea85f9092a132426c817902fe16dc0fe848d020a01bc2478ce4820b17fc244847f0916146c0ec81048b6f125426c817f02f2142408d803b09c2137c6738d37032a146c00181d90aba19c47c88d2889b3142408d81d5007617e42ff849509c2137c26484d90326146c0ec81e70b6e31047a48d091ad6095c0d490171b6d16de0ea806f099242c4381877502e2075426484df09c2142424a85ff0bf2046c26c851b00de080c07f90ab1cca1ab41d78e5a89b301bc14a85b721620f5437d86ff0e3e1174756856b0d9a13622dbcd0902f63aba22ec14902f63414683856b095e11742db46cda09605ec684820319911b262b58eb3028e12bc126c6fb0dfe1cdc38f824c8d7f0e9c1d7847119d51abe031818521563a7c1d383af1d260154238403599f23a8477880351e3514de7768cf5030a3a7228dc05320f907562ff851b0d7e138c24a85ff0a6e0754284803b09be1abc0bf817b1d4a06540298f2f20fa15740ec8f2b08ce19c40a146bf89c6139424a85ff0a6e0754284803b09c22cfc67e8ced1a3e05e40fe8cdb091a014c66e907c83ab14dc2fc85ff092a142427084e509be138c35f8ee519da3c147838df7030a075474a8ef303262fcc09b86ad032a2fc421a82db226e099c204c367081207bc1258639131d1afe29b85f9092a138427186bf02f205fc68e8d1f197a336c0ea86bd1a151afe2718509092a17fc29b85f919fa3ccc702817b07663a9435e83c9155d1af60c985f90a122fcc3568195086a44dc1b3846721cd1abe798817f1a3516fe12581b08a6f) (ReplayFast.packedGroup 6 0x10141b483271612294c187826f044a2c6c566436995d6433458442ff81b2285a079c5dd0439036620280d901e60a6c27540f387020db422a842307d20bfc31d86cf0a9609cc1b4854717e22ba42578579207a03cc2dc901b0d360e5488e8713076d0da61bb836915890bfe1f4837707020db425f83990a2e152c17f806316090bfe1398acf0f220bfc2dc454b87022c1a25fcae9219a2c121f4c3811429036622a80d902850c3e6f48c591d91036625f840501b21b3c211830f088204e422d872b1f6a44b47c7903d015a03ac1f48ac4861f18ec577903d1f6a1b842d48a570ba24264371851320361c1c1cf82d500be14dc0468659035e149206cc423029e108c06c83990dc6145c5868a5704de185c1128579163637a456840d981b22c348668aee81b3108c12d85c906922e6c05f854b01b22bb4079915f04de1dec52a40d984b643345748b6901b2158c56280ad0a4e16e41f3901b0e0e2f7c187836687d3147c2a3843917e214dc2f685fb0b720f9c09183e917bd12fe202842304ba0a6c49a86dd097e1cac22d8441143617241a48b9b051a06bc137805f13c112fe211829b126a09747da877f180a3e3c502873f1432198c2bc8de9141e12fc373473f8c76286c2208273010e285225fc4551432191c2e48b9b142a152c25f46e788b60ecc2208603143618ec50c46dd88461b843738fb50efe1b746028f8f08b628142208a1b0c7628643318579076637a45074689915a2434866890307321b8c46e85a90dce1b7428b845b0882243a202c455080a050a2b9c9a10245101622a84050ae6192219fc4510b720cfc1f14573880a17341a4826b08a2049434485d90bba07d41f183a10ae6165a2e6c4550c95101639f8451024a0a0472a859b080a0f9c289897f07c5101684e805f03ea122c2e6840503890df61be838115691cfe22a86470b921a2239bc737122d1cf60258d888d9f09ac36747058e0a244a39bc8d5219a249239ac1271aa912be2e485ed095d189e12d903d044a189a29bc26b0b1a14da397c6590c491c0638080b900591c9e484837511f91c9622188ac8b2f182c2cb46818e4a1a044594725845608a446342578906071412b47219af234a40688dc68d130f9c5cd80470d111c666908d250ab6348a348c69112c91c26289909d00bd0b3e11b82ce8e0f10046d24705924215fc46847038a8a14fc0464701a0ea00b237dc59117e11bd61c08377159507be2f685f503dd1bce0038c1a8a171424285808c82d70a040b546ed873e0f92367d0bf0d9e362a36dc08b08351b5684b86288da71104012845b07022b2a367c5430a7a1592366c45101961b340b64577873e15da366c3a1077d1b261c08a088d7f06fc2cd46bd86ee29e2357c37715991a462bf893a8d03089445a43bd877a04ac3208af48cff0e2415883248a6718a404644ad9fa200921decaf1120a19fc1de8a970daa108c12e84ac877b19fc0958905150a0e0413585330872151c3248d8b229e16245138423077a1a02299c381084614cc211838115b630141decfb50e560ef2340d03d161d19fe57a863b0255197e839800e8cb3150c29e808c8ca7116448c45c7894e195a099c261026504ae57b812b0b8e2a1412f8905085a050433f83f112da0a3425386df0dc23ed43878c510d2202bc059851915e619fc14686df0d221a8c57c878912b6153c7e990051232214c06180e10bb715ac2ed45c78c7e2bd2095caf10286194c54290e9120a097c210812b0daa44c458c412b84be108448286d50b8e44c41de86810e561ccc0958669144e325c11f4653950a171c137864b0ef629322e3c25f031a171c14685270af21b847da8af30052457c3878ac701d6194a1e8c0ad07a1195e32f90b48ca702b41d9904515c9176e2db865288db11b422d453188da0092295c6570cb111b63958fb518c110a62248271005210a412f83f112da0a34298852b0dbe1e247658f8309a615ac23645538712176a236c55308da1962348c78915f23e0c4ad468184e609bc530467f84e609c44b5461b8e3e186a32fc74f0cb10936126869083f309340fc42cb849a0b2a32ac24d0ca9003e126800e8cb7093432f464d849a193232cc24d0e09194e12687088c37093438345b7849a196a2c0c24d0ca51096212857f0c35036606c870e895b44c458b44998e561ccc64b9148892b02b4873447786da018a131c26322e90ef622d844115f10e4685a86810b010a6e1de829a854305645f8429984ca44c214bc6e105b90a4e24c912a849b0934432428589da16da126c2a110e20a4c427824d050a0a5c72a85c9173616e41cf84050c7621ac86687eb02da076c11d816381f6058c5c54297852e0a4c24a829907d618ec4424299852e18ec448429788ee0a4c32c849504ca0a5c21f881f0722201a14bc2650c0a12542118299052e1b6425686970efa355c39f8391100111de3bd824c85271abc24a842305320a5c30282650a2e11dc35e8293087e1b6434b87290efa1c3c5be845a85270a4c3d64477892a19fc1328605092a108c14c82970db211dc34b87290efa03ac387845b1aae1864056836d0af2149c36746bd8c0a12542118299052e20ec21f86d90e52116c42183810f45196632c86af8c7621aa32cc6590dc21dfc7da8d5718a20ecc42746598dbe12542118299052e145c31d86590c0a1b6433fc43f10ad))) (q (q (ReplayFast.packedGroup 6 0x163440242cb8dbe1b847da86a30c0a04f40a582ca8e7f25144b9855112d11c9e28586008e4b036c14644eb89d6063a389c10f0b911bee80e8dad09ca0caa263d01d098e36b207bc1b91e8e03dc30bc1290c2d062e04b812282ff05fc0c58f088deb0e0448646f3a03a3044263c4ef07cd0abe7c58558853f06e430b800703d9068e26382af053e068a373c4011a6916562ca85870bda076c5cd410187320402371cb070702243a313c45b126e189a36ec3eb0bc10a5e7da82968597019416581308aeb08d42ef821d09e20f9a0e2c57503891b261bb86c8850b0a1475e8b9a8da70fac54146cf87d6240a1e5c4390a8e0f2a366d03f18091afe1f58aea8b5b09bc14cc42304ba021a0c6c27308420a641f583770319129e2e2906287230fac48b418d84be10fc146896d031a1b7c3c484a71f0e18bc2d683908caf146432b43c5886a0f1234dc2710299060e0c18d98891b0d947f782bb0919198e3318ce51dae060c74f4689848a3b42331c66302fa062467b46639e2205ec69746358c6a198c0c0818b19e5198e786817f1a55036634480d90cc51a2617d83070612343a31acf3f1a06060c77545cb9a420bd468a455780aa0b0a23ec11d21ca11f2280c6c50ca90e8e1228500837f06fc1d143e1884e0f822aac62d011d0f2e8a7864884a3150421c86090aaa155c31881db011e0e6c75386350d420f2c128835a8a3f147c28a414d84ba1a2207dc27f0b9503de07b80fb0059052e0a5814d0419057e0af802c872b1124303839513851a6621783c686c709941b14689a07a08ac8404639823218e2338c4671e6d150e1358543096a1892331cf5506063482322c27b0d7d131e15784c68c5b0cb42718324859703841654627870222aa0b0c1b904fa04941338bf5046e058406f876a8c432a6451c461b84e609c44ab4395872a1b6230bc27b209d184e39a802c8c0715ac30d83f48bdf0ddc29c44f9824e40d21bec37d09f117a637a872683cf079c37940db84e2036a2f0c077077910362f7840c8b9309c45ba4503830e140a2dcc187060907e607081f88533108414c45a1866a14922c8c5f507cd15962fa83e48ac7012c163454b97d21c0229cc91f06ea24021a5c1cf0766278a0f0c34b03c1147e24b850e89d7030c06085b6897f07348b143bf8c4214f41df44afa0fe143a24bc2d509c20f9a228c44f0a7110ee1958325096e40c2215c0750e7510762eb808c87730e7c1dc4405a13a0f4c10e43b98bae1682049c093078d0ede00583b519fe05ec77343b5830a2aaa1c6cd27076632fa1c5c38b075e0ec408d8e2887173d6408d83b31c290da61b4838b071a05e467583af19ed0e3667283af19b10e2e0c2817f1d3e0ebc7494369a2c20da40bd915a86d33bbc1d78ee28693012c8a0432780160c3e187818702f23c22187cf3702fa3b9a16dc70303c50b3e23f8b9281b30c341808d0c80ef01dc22a864901b2191c2c886092052114414089d704760a4e44c816a80ef01dc2f4828308aa06b472a814280ef01dc54541e384ce3eba0ebc40116c1067e07f8ec882b30cd4807407788aa050c14080d91caa099c88a845102d6057c0ac80bb034a0ed48748bb903421c0c2a2853f0a8e01dc0eb85d90aca067a0ebc2811caa06b422a8b9b0c8d067e2d5819f11c608a4460415988aa050c06c911508a205641cc80ff21360f8c276828102d63954009801103ea005c00c8123079232040eb8670833f248c1dc913482b3056403b890a82c713b4270832a82b3115406c81590476050c88a845102d622642c8864682b308ec207814321d2182c31d85c9069210ec5cd81db0aaa058c36640cb8c62056203bc0cb00ee11540a180d9086a0e6409284510daa0e6407f85b91fd20b6c01b819e80ef115403b80cb02860e6406c8455024a1144322864b1fc610dc324853d083643b41a4407788aa050c06580d9073203fc185823b0b72067c03b812281971154065814281b709cc13789468197115406d864901b6115412e80d90692032c37a80bf159a303435a40db81b2078c167830f0df60a4c12e842301b60c9c1c0828d226209bc52b4327960e44ac58240db8dc21b947da877f0d0a3e3c1d9860301b60e04582429395da2bbc1498ae8861f0974211830f088209cc36980870e562dec565430f95a22f1452b41e3869206b42f440cd83c60682065c281024a099c30583490b2e275c06680cb02da1a6405d81a10a8e192a06dc281222a08ec72a816d017e03ec06d812282b318a414840d981b223ac06c890b01b2232c193840508aa0c3c39288ad0a2e0da40ac851f11fa03ac4848497126d0da6487827104b624343c8862d0b561c1c1c68bcc861f03644658405064e0e6421181350d9e1b8c344890d11ba0c3c137822511fa10ac1a38b2a864f0364465890304b6433481e890d1f6a1b84485863b195e243a06cc40501b20c9c1c583b71296110c211841d1f6a1cac1b4441d867a452c53c80eb1d9105660ac8de8876f0e2c06c840515161b3c546830f14f22da4544438b864e0364541841d219a40f45468fb50e562a2c31d8a8f08820da622d838115110c9e06c89f085ff0e0458140d988aa050c06c84550c92114409280d9080a182c1a4836905fe0e641938437083602a41c582d70146423418985e085ff0bfc06c83b70bba184a1dbcaeb0c4e294a1b4c2ff01b2) (ReplayFast.packedGroup 6 0x4942f0843f0846009400482a10d92116c08c872a8273002446541058bc210fc21180250012020446a8a2b0e8e0412092ca290b1227ea08ccfb500120a844f88589180a2822082c08111aa28b44fe8c0505422832012c01f00121b7446689f30b12287a00fc0811436002600f8009023200942f083eb0436041409290d1029e04e42c48a42829f086c46e412591be162452c41058436238c211833d14cd009608281190012098421184410bc201dc0a784370b1e43440128125038a0f1c07581310bd240fa012c15f02721d2c012415f91ae1a9c454414f8bc20fac51982930ea204ce13b85b307021ce2004c423023209ac09982390012057c21b90d11b16163c29b853d01be1c34393836f029d057e2f083eb15d209cc22082991205002611c85e107da09ac0af84371b16163c29b853d01be1c3430087270cb2002453b415f847217841f683eb0c8a108c13d844111da0bfc5488a7308722fc41c085ed08b605cc3958fb5229603ac0d78123012e1c02099c5e10232041409982a104e6108c2208f89227104ce1f58423059a0cf458941058d5e0a8408241198bc204cc1f5815f07d610fc0998261084605b40b58125038a046421b858f078e03ac098836d207d046621f808102320ddc54a8b1504de13320b6c423010229b4550892304de133458f415f887e108c09a837b02be43440b7829b06c5057e040811904b62a52099c5e106fa10fc1f583ed04ea108c040823904d605ac1b6845b0e563ed4099914b015a03ac091815f08720a842a38537157e068404b816482bf08e4211914b01d6048c09980ad0c8a0984040815f0d6a2b64556858f012e005c89b816d015505ae04088b112ce25bc86886271fa205aa1bec081026a110c2f083eb06fa0a6c48b82a106c50df6040816f05422a521bdc08115420a6c491437781020fac52f436d81021b8a012c081129224f4359802484b709c421f808104b613343898a6a86c7020447a88b10a720fbc480433d888209cc26642ff827229ea150c08108aa0a82149c5e107d623b20b7c08102dd09d60408b0a82df23d404091211502108c32d813282d70cf44ab401f8102007a0afc081121d04661c880818c161154141808113ae05bc0af860b01020a0c4eb80f70bc218ec13a816b02321cac3998fb50cd2078c54487db13b1078e4708a37180a290a0afc60b01020a0c4eb845502be05be814845302dd057e0af860b01020a0c4eb80f70bc210fc31d827502d60a4c08c416b8506114c30589d70a8e078c0b542938bd20a4c2d6872b1f6a301452242938846238c137913884eb020431d815f0bc209d41f58119083e2baa13ac63b0c160a0c4eb80f70bc21ca439986a30cd2294c13a912882bf182c040828313ae1154814845302be05be325823b0b2a0a4a0afc63b15150466211875e81ef099c11a861701ee06e41c38f4702bd020604082ff0bc205bc514811907d20d8c1d589e686c7020417f816f119e046414d893908aa03ea17fc2ff023202040b785e107d240a46c9826f0b9a1dec4f042ffa05202040b785e1087e046422a88d3053209bc4f480fb988a03ea131c8d3180a282a0b7c0810c76285a08cc9f10103178421f90290232115417f825b0c76108c3bd8081160a098c1bb837d02de0db422d872b0d4a3ed43bf826f229604cc30c8a4301d602b421a42638bc20fac211843f12222384137837a810304643bd84230c76096c2f0843f08aa0e7413183630d9e05bc1b6808108b6149c39586a51f6a09bc8a5813307a2236a1cec1190ef6108c2f0843f08a61bd422d872b0e663ed4334903d229616a407588e514ba0e743ad44358a4e41121bec1c70e810dee1b686a508b50db61b6837c85ff046431d847704c2108c54484950bc210fc22a8499086a0dec04082ff08b512662f0843f04c629e224ac6d30bc111de08c863b15190e760b7839c86c710841c0849885ff1cac2938fb506c604cc208849484a30cc41484119960640a435f87611516108c23b854704d6242c17f85e1087e096c22a845b010e1cac399826f1f6a19a411f822b229604cc07580ad21ce0cc44c98541023209445cd4761820a01dc1de84230ebe1cac3998fb50cd2242c11f822b180a26ea082c077077a10fc21188f1020a29f235fc0770d7e0ef2357c6dd152511de5848077077a10fc54584771216108435784998932116a23bca8b00ee0ef41f58aeb161201dc1de8499087e10841f6845b08ee2ada3afc43f1f12116a3adc33d148d1d5e13a8a52848b09148a246218c422a8207dc45301f6192a3a8ca9107d62a5a3a5c6a7145d1d0657490cd14291ba6502869b158916c613385b08d4b098439586e90e650dd61ba8738878b1d041e240f7846a03da310c3cf0c4117be19c85ee8c8b049c3224125824a1a920e2c0e7038911b605c9074877f18241df437786ee11b21b6c36d00c617a2275c6a304f23f4c275820c8cb70ddc81f432f865e030c32d4747870240fa3a2ca17147e2baa1bdc36d0e8a0dea082c37702091d160318a8c86f70dec538474182521d02389c2250e250f2611c817304f6431c016416f8bda05bc5cd439d886a0f1c1e4839d057a05aa3a0c43508360ccc1e24105820a116a2c4c3810b11199e27686d687d30fa4465453b9d060f5c7b5421b8aa2199c2d441af847219f410e821b035e05d4122853b011a)) (q (ReplayFast.packedGroup 6 0xbbc1748f58889f3d440a78f68854f10bc153444d9d820ba475a4443a0421d5411e442387ae0f5474742e585ca13f2166c2e505990b2e17282ca855b0b9415643ef85ca40b2168c2e505a10c0e172850685270b94149412f860604ba1e6c4fb025d0c06180812e810b0214097437386e604ba1bfc37f025d0c26184812e85ef0bdc09742f585ea04ba177c2ef025d0bae175812e85d30ba4097430d861a04ba183c307025d04662c6811887230e4421142f389a20f3202ec2f300b9096e227825a845f0fbc117436d896e0db2134c3ef04d1110632081f8835f09ec0d743bf8a8e0efa110c21b04410bee25b8556801318fc004414f85f604ba07dca91142a433454d40098a2e18ec2208143029e03ec004414f811218ec220823f0dc21dfc0a744418c7e07e221fc2391b5910e62e186ec886f3dd473e83e7086b0f641de442589c2193a211ce7707b23dc2210c05705c619ca20ec6e70b9e0d9c1f2833108390ff674083d91ef90e4e6da839318fa34f21fbc497204d0b8617080d981b20cb409743f3825e145406c437186e204ba1a3c3470fb10fbe21981f887db001c5f986ad069e372a1c9c0d501a63282162c32b072604ba152c3451aca0d0c6b341a3834604ba100c2a5025f04bc538414d87320b12097c14d15762adc31f812e829b2ad41f788f9134e09cc303825d051a1b7c37086a30f12052c7da83f712a211245c1813b1f0603042a683f3155e109c0a6912d026227fc05980e107da080427543f387e6434455b43f792a209cc12e828d0dc21dfc7da86070dbe052c3c486a308922e0c09d89191f062ae406180c10a9e15343878c5121e2355c05980e10a5a176a1f9c27311f22c4455243ef828204ba1f6ca3d039309ec01d81b793ae03da086ccf907b2331a007c42d088e09c412f860515ba00a41468bd107e225b436f86e10a521a8c0a58fb502761c3c0868107013a00e400785b70caa063c36282410d8e15b40e481b687d70b0c8bb82c087d3235c47688f30b0a23221e8c283089905a67d084c102d240ac19882c2879b115c0c0908e879740f43ae84248543285458e857f162509d62eb81c1213609d2130c26104ba0a821e3c9db13a215fc4c04055879a19b402a915285130afc885828886c70ec41b143ab8096429a09ec4490c0e04f2170c50f0c5a14520f6cf0103da3d142b08f4083db3c040f6855f1e7d07b62ae8f008313099c0de858703d9017626a805c8307060c6598daf02f6368a0c1c183195a05f465541838312060a02ec05d20820b821cec00b227643e4677439387260c2418382ef1a2d0b7612f82dc8727172c18682f71ec50b8617982e0801b003479a427f84fe18e21c8c3d507ae3a221c2ceef02fa0a621c1c24303410e06219854283ab14140f984bd03a90d167918f39068a35a21bec57f0cc50b761c982dc86f708d409143779b0e0b047d086a0827b14bc09e428f86f20a3a157cff1055d0dd64d18977219a267a0fcc0810249075602a82c6827b09940ea834d06b21df401c86a3029604ec0fc813c86df0b3c8704297852e31421b6c31f009611c21b1c3011f961baa19ec5190b8d0026004869e85ff002453242e180120e12166c00907e50b2e00483f6854300244fa429380120e0a143c2870f1a24642d5845c85030a04149817d1cc20f5c796429b830e060474f42999e223b5c0bc8f4285273b941eb8e4885030ff4752407180e22f0213bc6010c8509d62d1857684b717741f2421b8c1a183c046420d80ea0b8204fc42d04be181488b9143146a01a436f86e10a5214bc7da8c5101e20724106809f016e1b0433a41e380122bea0c6c00915cd05be0048ac882db0024509416b84e210b412e9117059617220b0c00915f9057e15885c10c3a0f0a0a7c00915fe43d450941398c621684148413384e20a34370877f0e8a2c22097c0091565049600489068233160c30e852501190416348897081bb002457f408980122a1a043c0d519ad0206004808880ef00245274025960e243c1bf8aba803f2c04004c0090bc210fc0e3802501ba09cc00f842104be0414043818c803f009406e82730bc2097408c802501ba04142c4800900ee40a4140801f0102115453483cb148612b40f1410581ba097401282730bc2041408cc6830aa10416004807720520a0400f88dc81bb020422a880d004a002403b90290502007c2f0842301ba041454d81331475041606e8423004a002403b90290502007c2f0843f010211541e586bd08b61ca43c48551146103762118025001201dc8148281003e1784040845511de23cc46b83cb04ee16cc1ba88e8804b020422a880d0bc210fc0408423004a0974082826f01ba0094082826f04ba108c00485e1087e020422a83cb0232021c57085ef0d990466004808108aa0f2c012810504de097421185e1087e14e46c84105804a108c004807720520a0400f85e1087e020422a8a6f11ce29ac1e583810d9a292206ec925010e2c82012c4230012178421f808108aa2a8c47a8a9d07960e04540912108b61cac3968fb50d0a04bc07580250476037403e8122804b020422a8648803f099c0b08b6d046a13dc8cb8c368013041400485e1003e04e4012818d13ed009600f8105027214c42f0843f0842009400483810b12116c4f7872b1f6a1dfc6288d5701d615e45a783ed13d9041600481050272) (ReplayFast.packedGroup 6 0x3ec1f08ae88053047411181410a4e05341458009070a08e411d81d50051095656580fb01b62c6a0eac1d504aa29fc4f783cb14f509562cc8a8c83ab036c11f86e11f6a2c6c0348ae304c60f8456b402991fa242439b83e904e607540148915115e1a6c46941d587fe229a0a6c11d0242050417f814d04aa1874311837103aa0a2414e84bd058e004c1ed8659073e440c1df8b5912150f6e24b8f7e851304840a68623023a18741b881d501b20fdc87b41d584aa0a241f9414d82420bfc0ea8515048a0364885829f0299075616781210282119406c82c5097a0b5c10d85490a42119c11a901d03aa0a7c1c482b9018a403a0eac267097a36841ed82c703aa440c2df44678242119406c84bd1b4208f4228864288cb0b3c87b4461929a3a6a22ec2ff2055090622e82ef0481117678f82e91e5502a6054830705ea3d9a054cf6d05de3de200fc0a9003d062e0c5801e88b7160c00f41198232007a225c553003d10ce2ce801e87030e0400f44318f16007a217c477003d103647d801e804f009c00f42a7854e007a205cebb003d101624c801e87f73f6400f43eba0ee007a1e8c699003d0f1e1f5801e80ab015400f4287850e007a1d0c671003d00d601a801e8713117400f43858926007a1b9c66d003d0dc68a9801e867b45e400f433ba0e2007a194cfe1003d0bfe225801e853f10bc00f42998c7a007a0a0c141003d0a461c4801e8517190400f426f8c7e007a134c465003d0986230801e84ab10cc00f42518862007a120c14f1e390896233801e84130f4400f41f9803e112c2f9909a83c707ec0c0898a819b099c0668268836b40045fe407180e2416a0d1c0751d79063e1b9829911f9063619481a282df05e4663416d80860cea0b0c281030e05e472841438c2a18ac5a441258a82007a088c67f003d03c672f83071cc103b6148909a81bb097c139828b1d621b841fd8a62803f007c09240898eb202060088b7e80ef43c419e8d56803f0224040816d0286007c03b81610b820ef40f180dd04ba089476f86e10efe3ed436f86cb04de06d43028d5721e23144387814b048214a407880ed015e05bc08885b7031d05be2be857b036a09741378605048208242da852a82c305bc31d816082df07e41308143003e0bfc588816f051a1b847da864902da40f4868818c849301e47fe42378d16094480740a9815202947f042078c1e09541248237040e0a7a0c5c3a1004d014e029818a853708e4321429986e20dcc4844217870a0a6c14c41af842e119c0d7427d8756448a0d7c70904fa06bc28a82c487730c24177814f1a150dee1bf890a86ef0ecc7f9433f9ed20bd47bd42a19e5a0db478e41af842e048413e83e70bbe0aac0d783b90e12116c1508073220a026402284950c850a861d1872f0c8509f613e8121080909f610b909d067e087411a827d01b204dc1118689035e1c240a0845d06f63fd40088377078e198c1ce870506fe0a821e3c375078e24bc1388a3513910ffe13888c3013e22ca1bdd09d08fe13a4238910320b10cfe1ee87090bba0cfc0a184650bbe06bc1dc864304d61cba13ec7090a2906be01d82170896119c0d7845d0e76177c1e98ff500221e040b4c0d902d209161228c6f061a2d0a122c309060e2d1a0d7c21708ce112c38481af07ce0f9484e839f043a08d409085a509820fca0d7c27d0c3e085c23385df0f0206bc1e98ff501b200441bb41af842e09f42ef87810bae187c30e84670e12009c1628411023609140d7911d0b4a130c0d080bd155109f638485a304fa046c13381ae84fb1c242d18235042e119c091900d01b2080420683e6848b012c1bb4217803e050a100c4b509c614320d7c23503720dec1c391051e7504fe45d8201117d04661b386e706ca406c1988037004d007e13e81af027e42641de81f90a9e192411c867d0c8e0984044801f0472091410e817508160ffc0d381190e5d06be0f181250a9e191c32480bf0b8617442a88089035e085a2e1c3bd03f2153c324823904c2022400f81a50439007e2d5801f088b111413986831d950e161c28eac8b83192c00486468b5b4004172459d88621be21b9c37f06e62b2a2cacf1f025e33fa211c4db0845163e2c78d0d05ee3d322c7c12f05d234522c6d00f0d3916262ab906d0b0b11fc19bc33700363fd22c1c46701b115fe73d83d51d1915de3ab8af48adb427476790588aab38fc667817b1ca10d1e5b88724868b3ddc17a8f64854b0d141a382a4866f120415d83368aa31744383433f867e426210bc21702dd153e0b0877b0285150e004823c850b1674142454188ce0b12007c6a7001d14f609080d88a7714ec1ec83d51ce914de29b83d907aa363229cc1cb1c5114de6e183d71b2d14c61eb8f2a8a5b0c1c6534517994a0c346bb45079ae20bd46bb44fd89fa37141778dc089fb0c1c17a8dbe89f713ec6dc83011b8113ee17482f51b7513de27b8d7305d235ba27bc2f5060235b2275c131112e1a5c2bc8789206e1802266c7750e3912b6318840683bf077c16544998896372a243c4cf086f0b2c76e82d08847054c1019008801b121c1eb800c8787108c21b40878016020c0438d9a836f09ec0db415f856218240af83c507860cc404a8554824f04a40938016892b09ac32c81a088ef012c1f5445b88021c1c1e9802688ab375c1eb8e1e88a70f646a4444f889e)))) (q (q (q (ReplayFast.packedGroup 6 0xb2c38b87150d0e404c7cf807f1c7a00e475b8e6f01c2115c77c84c7009207dc7af9125039e0ecc00080f480730f3c165871500fe3e7c18b849f0072156c2b080a31cd6115c77a4039879e0b2c38b90131c7a1c6c3a4871500fe0c0c172818108f2132c0518e931c963bec07081ad1b5617dc0328229022a03b412680390326357a076c0c111d5028e03a83cf098e07dc05185f7034e39c2051c1a5034e36f2048ce151c2e374c70c8561093e0bcc1658df50e361d2417284cb034e386a002c02b062e0054093809706320b5403a811b02820f3c02080a309460b2c38b871b1fae404c3a4809101da04e400282ad07520e2c00580491bf100161e782cb0e361d2404887170e9a0004002814b1bae37e40ef81f7098d052e251856106860b94239853482730f3c16587171fae128c7138dfd1bda376c76984c70092350c0fb8e2f00e20ebc6c282ad00ca00140ef40ed8946061c0218ff881470f3c18c8097062e0054020811b1c4a38ac1a180ed1bd6028c17641339ffe0b2a076c11b079e0c6404b8317002a01047128e2b026638b41a18dd9024e01d426180ec8267028c33740ed9c5612a416a83cf05a637ec0fd806b05961c5c38a8fd700fe43f41f7404187620d8c02082cd0e2e3f5c34382ad093a12c42548e8502663b52015c02b01da08941914133a0ae071c0b2410584ba0a3a076c3e70be6147c07682ab0702190a076c02b012e0c841f38027080217cc047907d082a10447d1801506c2104c08d817718ca071414c8633216e04840a08133054a26ec09c86e9020a03b209cc1d5071629ea099c943034209640998a8a80570f9c01580cb844a031606583070189032e06582ef029e3d3a065c0cb1ea9006e009801b013104a609482e906023882094ce1705ea384a07ec2f51e3903b649989591292074c49f409385fe0a7c1cc811b07ca0064404809281970ba47b140c585ea0c047a640a39f920b2a047c08f014612dc76d8121064a1452051d0d907cd023e047801505fe046c01383e70802104420a839f09c2419c28a8325096e1494110408f835e023c08d8325096e147a047c575046a3b6c287403785fe05dc1b980ff0cd6426a01ac29f054e091400986da80330a7c17f80cb0032046c07e909b081a13b401a803b0a2a09140b4900f01b20cdc02a40358032103417f909b01fa03fc08d80cb002a0b5c051803701b20f0415b81390c8609ac01a4037825213b414f8ec306e619ac3048159011d00661cc840b01da0ae41b884c1053e0bfc01382d506260b5c10d8389006e0314091902b066a0064016847d02b60a6485c4101959a2c245b48b0281db0e64205837101960bfc01d8515085e0a9c013824500260044045902a81970e6417f80cb1d920dc4205803b0a2a0af484d802709da3eac0b440cb87320a7c17f811b01fe03e484d80cb1bd20ac40af866b01b1032e20682ff213613b407e811b002a00ec28a8169048a42740fa80d9080a0aec198808d01da3f0c3218035048606c200ac2ff0052052c0808015073237a48178371007614541ad811b048900560a58547029615140a580290c86032c131817507ce052c0088015002600a42748ff5002e0ad4170417582960bfc065860b020209cc16f839f038605d2139c14b01960f9a131c14b0052190c065820882eb067c01482ff005a0f8c16b81750a2a361c06c419f84a204a47dd4101805212ec30e864302020a242cf410185fe052c014861d0c86182c25d8399213617648359115033e04041e28515085605a20a5c14b00522a2a0eaca7911d60de4544414b80522b340ea820502950756014890a82eb0bfc1e983e4829700a40a0895e80530504145802912c200a4004828b161a09e4303802903aa0bfc1458a8d04ba2c4422f86df0dc21a8c3c489c302963ed47e98f8307322c1457680c301821534213912d072a04c405986c501de1952014c1d50a4e00a40ba8263050e10b413282790c0a0bfc1ac834d21e2166423180af01661df454186a3072a052c0778fd30a3a0cba131c27904c505d601480090a4e2a3c13882628053075400480290282149c139896f129e2da4216895707e209b406d805f0cfa05d438142738282252c293827304c710b41f841d5851605042938009121a099487887870cd223ac8959113116105de1cc840a829b16540a7830919f501a61ce818301a603546538c9d02fa327a014c17706aa00a40a6890a8053048406c8029029a05dc01d824506a210140d782230282149c145800904760fa406d8069121905de17f802904a2047409083db02ee03641628351097a0ad416b84f9043600b4094835b073e1c0a0bbc5ff053905360148547029a190c30581d505fe00a4128811d024210341c483991fd20dc484f8ec909da05dc15e816883ab053401482510c860a24305811d0242075411a829d01b20b141318351097a0b7c3568245201e167c230429d8966147a0eac14d00520754321428985fe443a13acdc5061a32c2131c2c501b212f416f825105fe0d441ed82d7056a023406285e683ab048417f823d035e0aac13a8451123a0b7c15980d8829b0bfc014811d0242088c1458009070a08e411d84390bf617fc2c880d9203a04dc0a68375047e1b9433289c503aa0f6c38141d58a4e07542b3830d071a27020eac37f13890536111839d0e060b541bf8025142a) (ReplayFast.packedGroup 6 0x90404185f90be6087429d844f03e200940e689e10d4e24d2037c3b90b1d01b6496899d138a272c00789c880d739641eb8f0680bf017c1748f2080bf0b2417580fc808301047964047897e14e2020c3011e39009e4c4899712522614214899480030014021840d00be0c740c58017002a019400080470082009c1cf841508260db41f3812102360f3c03586f3042a07dc28980c703e201b46f383771d8d01b60368e211ede072c038406d8a06061c71181cd130101ae7818df71d2a38f480a82ca80cb141405c843280bf00040238041000a010c206836d0096046c0d786ad1f421bcc74a8f051c9a3c0c6fb8187009d00060238041000a010c206836d0096048408d83cf0002019402f86ad1f4207c417a8e991e22072c1d98a0e80bf0f3c08d8005008610341b68041008e0004032805f07ce0c7400a806d1e123944035846908ea135478787771e220b2c0e783b322d101ae03586fc80db133c16587150e36400c3a482d100da393c7298561093e0b92032cdcf1bf601b424382f480bf00040028043004e0e7c200840d03160f9c090811b035e017c1d180f30bbe0c7400b801500ca0e1c87786250c850196262850501721072000c047000a010c013839f082a104c1f3840d06da062c025812102360f3c2dd80730de6085404c846f005a07dc28980150136031c0f8806f099e0b2c38a900305a20004036807f0a06002c7228e410ac21284032407f9b9a16e46ee406f879e01bc7168deb039a285a037c06f1c7e01b403f406f839601bc743807187662882037c06d01c201c2023c0050086062c0238017013601040138415081a0db41f382a30242046c1e7806f05423ba47048e610b761bcc070806d1d5207dc038d125028e00fc32f406f800a010c0208027073e105420983e7081a048408d806f1dca38142dd86f3042a3a9428980c703e23ccc1d981d1144101be0028043008e0c7400a818b002e01040138415082210041f3840d0242046c1e784cf00de1bcc0fb80710692158c24e80911e7a399470786fd00da2362048c4cf090e01b472f8e631ba21584032407189de0bfc1598221034e1682037c3cf1c9201b4243404780820014021840d06da04840d786f31dca0bd47744041800a010c206836d0242011c020806f05de0bd41d0406f808e0f3c26e806f086d010602384dd00de0f3c21b804080d704cc37f4041808e0014021840d06da012c090811b035e0bd43568fa103e201046ec8e3f1d0e072c0bc87cc808307c40b381fb008205e410b834b1bd5011e0028043081a0db402581210236011c03581af0d5a3e840f8807103c638847608f6f02f2013a038cdd51cee38ec73e818122cd01ae0238005008610341b6811b079e0c7400a806b1cee39e42688181093e06d4165406b881a0db41e7806b03f601c4710807f81c2077a038c457099a0b2a023c0050086009c200818b081a012c151812102360f3c7028e5d05421344023831d002e00547958f2f093e15840328f33069202e408c4065876616b416640478d5a3e847528f3302fa013a021c04b00ea0c4c04c40398b021adc0b8402b85fe104480d8523095a0f8a002c12102360f3c0158005035e407401c80431c06396c771804704060f4c794404780d64424751814701c201d404c80451aca00bc892868f0d26160435d809d1b66011c0388f24808700e40158075000a0264022802f035e4074884811b079e010c0328e931c72354c0a4806b01c207ec08b868f0d26160435d809d1b3a011c75c807189ae05c2032c141023605dc00281af0056442480e80750132011401c8043005e04840e58065128601241d98071130223044c980ef03e201fc0fd81fd1a8e39cc05a84ed0ade0b6c4dd407f828e392c6af810b015e1934355815680e3061c0bc8ef704023bf2032c1772212407402182ff001210e4032818702f21a5477b4065839601d404c8045005e4424032807f12fa22fc4cf81f1088215e44e9842d00e101fe03a8099005e01940e583b3075a01fc11986d12026055a03fc07501320a2c03f88c3114e2314132867880ff0a2c022807181b601fc88f8071130501fe4b689dc80e3407488f8931089201c40fd81ff1abe3bfc05a84ed05b626f2038c25d1262036c1a34065839626344ba8985060a265c1d68441223e2652021cdd31bca37d40bc804183f6262a01cc02b00ea001404c8045035e4074884811b0072010c112804080932a4c4e8822914b50106180814f035e05dc00a83650016010471240438d2a00aa020c14f0762072c0208d6103c23c2a020c179027e26dc4c680b503f6352a01cc02b0d2a0014180814f02420e82002c02b0242046c0a083cf0632025c18b8015000a00e40208e071c160d0c0248d8300ca382425183430326378c17680430de21bdc3a78661023e3fe470681a72201019619d8d4101a623f2024ce0b1c12381c2b0807106762b2a01cc00500560c5c00a83190242050478f8f211e46158401c8db300e20cec1528aca80730014090802b06323c8418b80151e46127c08d8e031cb6038478f8561079e019416581df0e3607dc3a4901d05ca1344771400580560c5c00a81270632046c1e78005012200e473680e100923bdc0fd806b03bd01261e7811b00560c6418b8015000a024409380391cda038403a84c703ee06946dd806503bd00e616a8075079e)) (q (ReplayFast.packedGroup 6 0xa4412884e3062212e404683311f1606741fd4033800600cc18980148067000c148825101b2108415981370ca2064c0ca86e70df2173c36a808d05b24084811402b84ba0a3436f86e10d461e245b1870b0e7d00560ca81930675004611283648007000c884802a8007000c0088015000200ae001801108b5005684e90550d3a0ef402f811907b20c041868d1280230894001810901ea1452001ca110086427400184e91d9e3afc0a98011002a00cc33b805108e20244128836700563b3a048c0430076029c84e839d0cee3b3c128900f060e0c2404d8fc119e215540048203035e04ba028c2ff057612341cc821b06b900ce35681930919005675f80111d9e0bfc021909d002a0cf41f686510162044c1b8401586ae46741a78ebf00223b3c021909d0cee321c05a840508e206847e082670d12150a001c22504a2005400181370d5a064c20f848d0dce13b439182090c85000e00a8043213a0e7401d8307061234b40ab80430546000c28c909d073a1574184830719e2135c66f84ab0cee0bfc01983dd09da0d740fa80a3121100ce1ce83070aaa0bfc1848cdf028e33c404d909b07ca080c37380510c06198a00ac043213a06541ce85270066084c00a82f90d3a028c0488904802b0c24021830716920d44128900f0a8e024400a812a82af1a7404883bc82a712f416f415184360acc01d406f864a01ba0a7c99b052e24aa070c1370a0a08ec070414b84a2086c7f2808d003a0cc4613413f8ae63f9a09ec29101b104e67db8c008267249c49485a90dc23ed4602903d12560ac44ac412f91c60dfc533411f905200747b941198aaa0f646988f1302f63b6208bc6432232187c0d04105822e0414495411784e22c4432989be8047008c58889b4804723f446188a7027a2312010d01d07920084011411582420872085c4831f39040611d8514806b036401a82c481fb270486689c881eb0d941f5800500aa4532079c381095e2fc2043c08700723ca41ec8e5a81e303c41ea845281e335341eb8d7480bf017c186855481230c24048830707b2333a051c39d0146060a077c50705de0c1c6b940ed81da35c417b8ca481db0c241778ca281c303fc09140d784c20d72063c2ef061233f4676817919b502be05e8ffa81531a0446b88b7044e2322051c0d301aa14b204fc3850031024e47688f3116e0df4464408b8e42034c06b8cb48103016c040828b159a0de4485408183aa05045658909040a257202dc08103aa2b2c47e8acf04be05044a9805b22261b847da870f01a62b74095800902010206040814112ba242410281d481030de40ea8141007d016e1bc861b159e254c568842d08920fc422c855d0c5d00fe47e8909115a0b744864025810209bc01f8001028204841de805b004a2574000804b15120ef43538a510ca616ac0b9809880b70504137837f004a22b447582790d4e237414581c9121a232c45e822b013d00fe00083bd04de012c29d803f08fe138427384ef08e205040908be500b627142df83270b6204da02dc061079a013e145806c807f0ef429d826f02360484049804f014600fa027c04b0d5a0db47d0847103e2022a01fc05b04de0ef429d85eb03ee046c090809308aa050402582bb091a06fc0468e8b0c521c0403985fd03260bc419385ed007e013a049c05b04de012c6c38ff10125013e19f804f060a03c2051c39b0ade0f42049c2510c521c0c10c90da80b7012c02d873d16fe2fcc16184a5051611fc2c9826f012608341de811b0242063c045c00b008e28547e08085868a02a42ad80619ec60f5c7404047808e459202fcccb0602333a01cc2ed1f9a0572018c25109d20aba009c01305ee00c2009c013044a00c41848f648063004c1128d1905de348a009c003044a053c0978d228007004c02f80c7015e427404580a31e1a05240308031010a04b431a86ad02a2044c0c983711c5635ec83c82f90d3a13247428dc90006080c070809d007100c684e8f0d00620c247bb80b5000603b41de83d91d0903b626d83cf1d0a080c0a986b920e61c7c85783f51c5640347c040a38116004c02f80c7006245348058011224610141a780550031022e02f8f5d09c639bc8a683cf015e427477c801304a2031c018851500aa403c00185110972083c75b856b02f6108a02ac5f32035004e02f80c7015e00c4009838f06123d5a009c40305fe028c1e3801300223fd4045847f057e40ac02a40c798fe314c25b824e815f017c6888d2b096e4534805801108e207e4886405f806213d41868d11169a0c1c691805f1a66403466080c7016a42740018cf3015e0f3c17f83ed025a123c66840c7898216f416180130022100c045845c80bf0c1c6918b4d0062017c00183df016a13b434e80a31fea00441e340b584a20d3c2c6405f860e348c27a8031213a33cc05783cf05fe0fb4096805f19a102be1de83d919a1028e2c489ae813702447be830d1a51024618383091a61017e2b584228083017c020407f80fe0f541eb8e7280ff1364734407180fe01c428a807f00e20a2c1b7407f844a042403f80818002415203fc03501b101c611280c50e7a049201ac0350102402a01ac071080600ec1cc82ff053e091420d85850586155c008803480e3197415f805b058211fc17382c4800b01bc002807104de1452038c06f008a0ef40a08e8b105e048408d81930a2a) (ReplayFast.packedGroup 6 0xad4128800302160b1430684830c863e64130801b003a08b417181a7046d00762d182c5000618342458677190e198c11e82890e0a070436b90b700d1006e30681bd036e3ea480e8676800f000c24182e10922122c09b8195045e3e641288015032606540c8813706ce10645dc40059a520f5468a4003800a006c00a801b052200140038003098a015c09b8267003a11b400f805100720b14000811b012a049c1188597008206dc0f785e4808304dc13380071f5206ac80384f280730014262801b003a007c148805109ca137c0d8801b05220014262801f00a204dc284831f032a3e645f880cd03d2048a019c721011634fc06a8ca8803f064c002401d80360ac400281370522050400e8065019e064c1288367083206a40f381dd1f7d00760ca800480370014001801b173e007409286ad026e03fc5cf810102450076112806e803700140018225003601bc062851500ce0c2c2ea401b844a001400184c5026e1ab420f801b04de1454092910503b6028a00dc1370d5a03fc321823b004a048a002c01b003a001403984e50e62007c28a90e1044a03d200fc01d00360014108814100e61cc4272811b0522025c00687030e02075c3aa400d803e3e5a002c01d0036000c112803900661384002831f004a1452002c14100020ef408d8121000a066c0cc83fb06663e5c2df8537022a14ec00680f103d6034c05440058282046c0eb83651d1602e400285bf01d2005a019c1410066023438184b707020d9474580050362142c7cc4039806600041de8121067210c40d684df03ca142c0418559203218c403f83c3001a073401c40338902122419886290a7e1aa40f283ea803b000c00e811100360894019843b00de12dc86f842504a2050410486430c122fc40798117011e06dc0568353077a032413085e3008a0124020826d01b6166c3108bd6809306140b74045877a10d403583d702f6347a020c3bd0412190c2bf80410a6e06a42cd8bd707aa2f22020c3bd0a760ce40208621228601142138aee808b16cc529404199a639fc06a805c8067006c00e850b0066069c31440338036000c112806f096e0074284821b0bfe142c21282b502221bbc3148051035606b485b80d701ce152c1d2401d8036000c112806f096e145428884e50bfe031c1db401b8006006c00e82c506ae063200ec001077a048400d804500060504745801d00e60264148832301060acc1af8033001a13bc04681a71ab100ce00083bd0006061c1c881a709de14ca00dc003024a000409083bd0036007600e8281030e060448d8e94803b04940908001077a0a04092812100020ef400e816102f20f5c781401d9d820f5c71f401b8036000c14883230566049400083bd02420694028808309de0074017c1870019007600083910779006e00181250236048419c801b12120f3400e8073013200bc02584f7008204a422681cb028e069427d809d016e19d433d824d0d620574736401d803624241e68003024a00041de8121003a0894030802506f500760208033030e060474a82eb1d25006e0018125003600040a08f97044a0072019c44d02f23c0c1748ef6803b048406280ef09fa020c02580d3105e0c3a001c25100060a44019801d0282021c27484f100920d9c1c182490361012600182910066007402480750086021c278809b05b20ad485e82d502820ac4048890900d240941d2809384c20d6a048c08709da00cc27880750086000c16a83bd003a0124643829105620ad42a3811906a20e742e9809b05b242f427482510282157c10482611652190c20d823b074a409403480930e6e243412f851a810f000c03a82b3003a0a44028407580060074024803305220ca419d833300ea13a427680d9010e046c1048547033220c4321860121f607ac0dd8016810f0a4429e407580060074024829101b200045a5404989c60c44194833b0662142c87b401d8066000c1488251012201d4271870303ae3e2c285808d07020074116901d04b6190a00ec29103ae0fac34a80b90176007416b802d07021064321825b0092065c07185968093445411e401d896a112c1c0829107d6105c20c8695015a13fc82f83bd003a190c05382850c6218dc0cb90b70366012411180b101ee112c0568aeb010e27e47b08a9e8163095c0e380b112b2111c541816b15d902c65458087827208fa024c29120be0ce41b48123043a26840e38049010e240a053c4ff0702190c051c283036101d604880b90176000c14880a300ea00b408d8001028208b40d190110362066c12581d701d1028e048813d0005024605c80bb00060a44128804305660c441a9805f045a024404dc143055217c40bd8c188123010c01980030622094414880bb01720acc1a9805f045a19dc158809105b209840a5409184c209440018291017602e402182b306220d4c02f8fe50912132475e8fe7005a00cc1af822d025a0e742e98c870cee0ef415880ad0672106c07280e70232127c2b0809101360a2c17280fb0e8608fc3a686e1175a11aa04dd0ef047a2fc413f829a8123158401980030672099c0f985fb0b3e184423587530e220a4a02fc2ff1efe0b5c10d86128067064c02f800305660a4402882d900650146128808d0e061f2a019c05f000601440198113026e0ad4148823b032a094437386f9088600b202fc0030522014429e803280a3))) (q (q (ReplayFast.packedGroup 6 0x5e188800902460a2c82f8029013600dc046901b0a16039400b805300b201041db81a70a49005e01685a1035a02aa009c3110012142405e8fe502460134075828b006e008410e819301b60edc00b400980020c641de80810a75001600185f3044a011404e800500020c5429d83bc800b01c4022809d000617e42f985ff044a0124009800500de00241de80af007a002e01983d9199a363c03b8d4a8013012402282250006002407585ff0be617e40388013000a01bc271814d013a09bc14581af01b6144425c800b002e40741da4017807e053c4de40098bfe048a002c09d05162fcc25b865d05f6002c89e8371094a011c1de805d14320014076825f0a5e01dc56e89328007089402280030076002401a801f013a000408d8025077a032c03d821f00ae0c041fe40098012000401290550195002600f826f04d2049406c8009002e180403283bb0245005e806812280130364122809d0146024c06b83310492145c13a8077080e1c62001c225051601240228009002e0cb4195801b010e048c07583ab04de008c1de802700ce000c0158277004207a42c38c87008100ae2d585c501b600ac12e805a8057111c12e82fd051a01ac04586e1021e3ed46008a4a804f03ac1e0825d0c0216ac2228957052e2b8a001c3bd04de019c00189c1139624b4224800e8047026c0408067000627044e5892d1392109c2248072803701241128009002e0cb41d5832b024609bc134828b008a006c1de802901360b5c1ed802700560f0430085d101b61bec643802280570acc0a8807f00a20d4c048402780d2064c26280508037089400b8045079e0024196832b024609bc145822d00da321c03481e900ce180419583cf045a002414581631fce199c09f849b0bd61b0c0c48193032a026438c817f00d9005e0248225008a000400d8043077a0024137828b004e00ac040801d00da054400b82770b0e04dc1c8802f0191005e2f68016805709bc004807d077a010c0138127012e0254030853b0b5617b4015803902a20acc00b85eb0e06014413d807f0112035a00bc11b0ae201d404f801680730a2c050804f030e00e409b800a805714c472f40278516122c23f8489003a14ec2d584e701be01b40018549009e07b200ec081000601b200dc001077a025413782250516017c00d80811fca0074036401b844a017c00083bd012e046c004826f0516006c1d3830b22ae390c116800b00ae0c9c0b6401b80be012400083bd008a025408d80271fce3f94116801b04ee0874245847f01b60e942d380e704ce05140ca801503da013c1ec802a80af3c7c7358f551c2a3bd41ec868d1eb617b47ac402780920114000826900be025408d8fe71fca08b400d802704ee122c23f800d002a169c2df8144804f017c1de8fe71fca08b400d8277043a122c23f82cf03da036c02785a704a6099c01383d90b7e00aa007c057001d028e130840881430414007409f84c2067a04ec37f001d026e1308438806700cc00740998726003a048c2610e69023e13089c2811b09841f2408b81a6003a043c379001d01de068800e809f036c011822904ba111401f8a48804f09843c18026808b01240228b0280970814007404592ba0114137828b160e112419c885f160a11ec0258a51047209ec33e80031389012e32984d304ba25042d78076808b003c138804480932a24545828b12962a340078b6914f2021c5458049077a1a9c0278a3100962a0a024c287150643344f8840f0091021e547826f151500fe588800f91d6021c0a0803f001e09bc4854019844a0062044c0e7216d01fe0168701014a10ca007c14100fe23ac4878087121222b44868287001e2412041c26104a20a4415881d702be03e4205407f810601fc48140878516242a041c0831216103c00188bc81070504456890f1206241403f86a711d6237413d823503720dac14a407f91964334485828b121901d605081c280e7097c275406b826a0d1a034c04301c1011e0aa804680cf0a44123406587ba047a02fc32301890176188808880b711144b14057872e09e4303845f1622097421386df0dc23e541a084590d461b647da80c301823e0c09d8c010a9a041c0598500809f1a9c51890cd151600e44f8404b894e0126001899c808b2c445654039840e06da013cffd08350026145823902420b1480e823b01b204dc00483bd003e00e402d800b073a051c4bd826f0282009c4ce88bd087a04ca01cc28b04720484162901d0476036409b8009077a007c111833904de091c2fa85fb00820e7400181190cc6122c2b48fc309421b5c01c89090e6e0fa42b0855f01ba243201cc183073a01a406a8ba7021a04b40a4817d09a2158432b8ce280130a2c004805b024200e2004c1210516002400f80d9058a3dfc16b8239047610fc09b839d0072088c08e8141013e267406d802304aa242201cc029058a036417f801f04a20ad415985f50aca406c37380b900bd007e2ff801f044a0484162401f807217fc02283bd04de41e400f848b000605040274045a0aa00e611282ff007217d4145823b213610e4001804181fa25ea01cc5ff000200d200fc38f006900762458002803703640d18322800f001c001848305c20ad408582c50c1a1244245825100360a641358bf10ab2162c08b83530172017c11686d70cee321c105823c8037000c24182e10562) (ReplayFast.packedGroup 3 0x15dc0008006801b117c36f8449011e003c1de400980062b34024804b000b257c001c225000617fc2f98005001200a41f3808d0712075c188827c80130114112826f000617fc2f985f9000a002414583bd0a760c548a68311002a08b41db806c8013027400483bd013a14241458013001a0c5409183bd013a00c47f284ff045a00740d885bf002a3a9c89989a0801b0274037811b012a025c006801d00ea1c02009c09d05160ac415a831f024600740e18103031207640c9819506350026014805507ce0c441f540058092089400180050be617fc13780810012002e29d83e7077900260048013002e2fa403c800b0779)) (q (ReplayFast.packedGroup 2 0x2e13381a0800f0114000809d0092001422f86df0d46097400183bd0aee2b7405f856d0a2a089404283f900150006004800305220004031808316110006004829100920014022845f0dbe1a8c370877f1f6a09740018aeb084e40f46008131142e02b407582670dce003458582991612355c2bc8485138e) (ReplayFast.packedGroup 1 0x50402480050012000c22f86e10efe000429390f10a8e2c22000c049000a117c3708fb50012000c000800700322bac81e8c01142e02b400586ad0021))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29246 : (runProg 6 (evenMask 217) (s29246,get4 s29246 0) p29246).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3947 := (m.poolC true [41] [16, 32] 1 0 (by decide))
  have Z3963 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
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
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [60] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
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
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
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
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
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
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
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
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h14 h24 h39 h44 h60 h64 h72 h75 h76 h80 h84 h88 h103 h108 h120 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u96 := (R u128 (R u88 (R u80 Z1652 80) 88) 128)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have u87 := (R (R (R u88 (R (R Z1252 u72 72) u84 84) 88) u96 96) u120 120)
  have u86 := (R (R (R u88 (R (R Z1253 u72 72) u84 84) 88) u96 96) u120 120)
  have u85 := (R u93 (R u87 (R u86 Z1070 86) 87) 93)
  have u22 := (R u86 Z1095 86)
  have u23 := (R u87 Z1148 87)
  have good : Claims4 f s29246 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4487,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1376,Z5610,Z1376,Z1376⟩,⟨(R u109 Z2314 109),Z6390,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3102 u108 108),Z7225,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z148,(R Z4664 u60 60),Z148,Z148⟩,⟨(R u93 (R u87 Z1593 87) 93),(R Z5724 u96 96),(R u93 (R u87 Z1593 87) 93),(R u93 (R u87 Z1593 87) 93)⟩,⟨(R u113 Z2507 113),Z6658,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3385,(R Z7371 u75 75),Z3385,Z3385⟩⟩,⟨⟨Z505,(R Z4875 u72 72),Z505,Z505⟩,⟨(R u44 Z1832 44),(R (R Z5831 u39 39) u103 103),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨Z2651,Z6833,Z2651,Z2651⟩,⟨Z3649,Z7597,Z3649,Z3649⟩⟩,⟨⟨Z998,(R (R Z5349 u60 60) u84 84),Z998,Z998⟩,⟨Z2050,Z6120,Z2050,Z2050⟩,⟨(R Z2970 u60 60),Z7039,(R Z2970 u60 60),(R Z2970 u60 60)⟩,⟨Z3875,Z7834,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4534 u96 96),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1412 u75 75),(R Z5635 u60 60),(R Z1412 u75 75),(R Z1412 u75 75)⟩,⟨(R u45 Z2332 45),Z6440,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u128 Z3198 128),Z7259,(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩,⟨⟨(R u1 Z201 1),(R Z4728 u60 60),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5751 u60 60) u96 96),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2524 49),Z6720,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3458,Z7499,Z3458,Z3458⟩⟩,⟨⟨(R u80 (R u76 Z608 76) 80),(R (R Z4901 u60 60) u72 72),(R u80 (R u76 Z608 76) 80),(R u80 (R u76 Z608 76) 80)⟩,⟨Z1863,(R Z5871 u120 120),Z1863,Z1863⟩,⟨(R u113 Z2713 113),Z6857,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3735,Z7691,Z3735,Z3735⟩⟩,⟨⟨(R u86 (R Z1146 u85 85) 86),(R (R Z5368 u84 84) u96 96),(R u86 (R Z1146 u85 85) 86),(R u86 (R Z1146 u85 85) 86)⟩,⟨(R u109 Z2122 109),Z6184,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2994,Z7087,Z2994,Z2994⟩,(R (R Z4006 u72 72) u96 96)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4604,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u29 (R Z1483 u13 13) 29),Z5666,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u45 Z2385 45),Z6526,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R u128 Z3302 128),(R Z7315 u75 75),(R u128 Z3302 128),(R u128 Z3302 128)⟩⟩,⟨⟨Z302,(R (R (R Z4796 u60 60) u72 72) u84 84),Z302,Z302⟩,⟨Z1760,(R Z5776 u60 60),Z1760,Z1760⟩,⟨(R u113 Z2556 113),Z6759,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3517,Z7533,Z3517,Z3517⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z5253,(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨Z1934,Z5996,Z1934,Z1934⟩,⟨Z2777,Z6906,Z2777,Z2777⟩,⟨Z3793,Z7719,Z3793,Z3793⟩⟩,⟨⟨(R u93 Z1293 93),(R (R (R Z5390 u39 39) u84 84) u103 103),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2182,(R Z6250 u75 75),Z2182,Z2182⟩,⟨Z3026,Z7139,Z3026,Z3026⟩,Z4226⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R Z4636 u39 39) u103 103) u120 120),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5697,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u128 (R u80 Z2471 80) 128),Z6582,(R u128 (R u80 Z2471 80) 128),(R u128 (R u80 Z2471 80) 128)⟩,⟨Z3328,(R Z7347 u75 75),Z3328,Z3328⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4845 u72 72) u120 120),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1815,(R Z5813 u120 120),Z1815,Z1815⟩,⟨(R u113 Z2603 113),Z6801,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3615,Z7564,Z3615,Z3615⟩⟩,⟨⟨(R u86 Z927 86),(R (R Z5290 u39 39) u103 103),(R u86 Z927 86),(R u86 Z927 86)⟩,⟨Z1971,Z6050,Z1971,Z1971⟩,⟨Z2852,Z6963,Z2852,Z2852⟩,⟨Z3843,Z7761,Z3843,Z3843⟩⟩,⟨⟨Z1347,(R (R Z5590 u39 39) u103 103),Z1347,Z1347⟩,⟨(R Z2236 u108 108),Z6359,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3046,Z7202,Z3046,Z3046⟩,Z4422⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4492,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1383,(R Z5621 u120 120),Z1383,Z1383⟩,⟨(R u109 Z2318 109),Z6406,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7242,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R Z162 u12 12),(R Z4680 u120 120),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R (R Z1628 u24 24) u64 64),(R (R (R (R Z5728 u39 39) u96 96) u103 103) u120 120),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u113 Z2511 113),Z6668,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3417,(R Z7386 u75 75),Z3417,Z3417⟩⟩,⟨⟨Z528,(R (R (R (R Z4879 u39 39) u72 72) u103 103) u120 120),Z528,Z528⟩,⟨(R u44 Z1836 44),(R (R (R Z5835 u39 39) u60 60) u103 103),(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨Z2662,Z6837,Z2662,Z2662⟩,⟨Z3670,Z7606,Z3670,Z3670⟩⟩,⟨⟨Z1005,(R Z5354 u84 84),Z1005,Z1005⟩,⟨Z2067,Z6138,Z2067,Z2067⟩,⟨Z2978,(R Z7055 u75 75),Z2978,Z2978⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4553,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1418,(R Z5648 u120 120),Z1418,Z1418⟩,⟨(R u45 Z2337 45),Z6496,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3228,Z7269,Z3228,Z3228⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4773 u72 72) u96 96),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1734,Z5755,Z1734,Z1734⟩,⟨(R u49 Z2528 49),Z6729,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3467,Z7516,Z3467,Z3467⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z5196 u84 84),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1868 u108 108),Z5962,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2736,Z6861,Z2736,Z2736⟩,⟨Z3758,Z7695,Z3758,Z3758⟩⟩,⟨⟨(R u88 (R u87 Z1182 87) 88),(R Z5375 u84 84),(R u88 (R u87 Z1182 87) 88),(R u88 (R u87 Z1182 87) 88)⟩,⟨(R u44 Z2140 44),Z6200,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z2998,Z7096,Z2998,Z2998⟩,(R Z4024 u72 72)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4615,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u93 Z1488 93),Z5679,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2398 45),Z6538,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R u128 (R (R Z3315 u96 96) u120 120) 128),(R Z7321 u75 75),(R u128 (R (R Z3315 u96 96) u120 120) 128),(R u128 (R (R Z3315 u96 96) u120 120) 128)⟩⟩,⟨⟨(R (R Z326 u23 23) u39 39),(R (R Z4827 u72 72) u96 96),(R (R Z326 u23 23) u39 39),(R (R Z326 u23 23) u39 39)⟩,⟨Z1765,(R (R Z5791 u39 39) u103 103),Z1765,Z1765⟩,⟨Z2575,(R Z6768 u75 75),Z2575,Z2575⟩,⟨Z3566,Z7537,Z3566,Z3566⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5259 u96 96),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1941,Z6008,Z1941,Z1941⟩,⟨(R Z2781 u120 120),(R Z6923 u75 75),(R Z2781 u120 120),(R Z2781 u120 120)⟩,⟨Z3799,Z7728,Z3799,Z3799⟩⟩,⟨⟨Z1317,(R (R (R Z5395 u39 39) u84 84) u103 103),Z1317,Z1317⟩,⟨(R Z2186 u108 108),(R Z6258 u75 75),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3031,Z7158,Z3031,Z3031⟩,(R Z4262 u84 84)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4642 u39 39) u103 103),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u93 Z1533 93),(R Z5703 u120 120),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2490 49),Z6592,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3339,(R Z7353 u75 75),Z3339,Z3339⟩⟩,⟨⟨(R Z455 u75 75),(R (R Z4850 u72 72) u96 96),(R Z455 u75 75),(R Z455 u75 75)⟩,⟨(R u44 Z1820 44),(R (R (R Z5819 u39 39) u103 103) u120 120),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u113 Z2613 113),Z6807,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3619,Z7582,Z3619,Z3619⟩⟩,⟨⟨Z944,Z5301,Z944,Z944⟩,⟨Z1975,Z6070,Z1975,Z1975⟩,⟨Z2893,Z6987,Z2893,Z2893⟩,⟨Z3849,Z7773,Z3849,Z3849⟩⟩,⟨⟨Z1353,Z5596,Z1353,Z1353⟩,⟨(R (R Z2240 u75 75) u108 108),Z6366,(R (R Z2240 u75 75) u108 108),(R (R Z2240 u75 75) u108 108)⟩,⟨Z3050,Z7207,Z3050,Z3050⟩,(R (R Z4438 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4506,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1395,(R (R Z5626 u39 39) u103 103),Z1395,Z1395⟩,⟨(R u109 Z2322 109),Z6414,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3158,Z7246,Z3158,Z3158⟩⟩,⟨⟨(R Z166 u12 12),Z4687,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R Z5734 u96 96) u120 120),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2515 113),Z6682,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3427,Z7490,Z3427,Z3427⟩⟩,⟨⟨Z532,(R (R Z4885 u72 72) u120 120),Z532,Z532⟩,⟨Z1847,(R Z5844 u60 60),Z1847,Z1847⟩,⟨(R (R Z2677 u84 84) u120 120),Z6843,(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩,⟨Z3694,Z7620,Z3694,Z3694⟩⟩,⟨⟨(R u88 (R u86 Z1132 86) 88),(R Z5358 u84 84),(R u88 (R u86 Z1132 86) 88),(R u88 (R u86 Z1132 86) 88)⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),Z6154,(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,⟨Z2985,(R Z7062 u75 75),Z2985,Z2985⟩,Z3886⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4565,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1438 u12 12) u60 60),(R (R (R Z5655 u39 39) u96 96) u103 103),(R (R Z1438 u12 12) u60 60),(R (R Z1438 u12 12) u60 60)⟩,⟨(R u109 Z2357 109),Z6504,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u128 Z3242 128),Z7285,(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩,⟨⟨(R u14 Z256 14),(R Z4783 u72 72),(R u14 Z256 14),(R u14 Z256 14)⟩,⟨Z1749,(R (R Z5762 u39 39) u103 103),Z1749,Z1749⟩,⟨(R u49 Z2532 49),Z6740,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3495,Z7522,Z3495,Z3495⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),(R Z5206 u84 84),(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u109 Z1905 109),Z5976,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2751,Z6872,Z2751,Z2751⟩,⟨Z3763,Z7701,Z3763,Z3763⟩⟩,⟨⟨(R u87 (R Z1200 u85 85) 87),(R Z5380 u84 84),(R u87 (R Z1200 u85 85) 87),(R u87 (R Z1200 u85 85) 87)⟩,⟨(R u44 Z2151 44),Z6214,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z3016,Z7105,Z3016,Z3016⟩,(R Z4030 u72 72)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4624 u39 39) u103 103),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u93 Z1494 93),(R (R (R Z5683 u39 39) u103 103) u120 120),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2421 109),Z6550,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3319,(R Z7326 u75 75),Z3319,Z3319⟩⟩,⟨⟨Z354,(R (R Z4835 u60 60) u72 72),Z354,Z354⟩,⟨Z1789,(R (R Z5795 u39 39) u103 103),Z1789,Z1789⟩,⟨(R u49 Z2579 49),(R Z6774 u75 75),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3582,Z7543,Z3582,Z3582⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5269 u39 39) u103 103),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1956,Z6016,Z1956,Z1956⟩,⟨(R Z2809 u23 23),Z6948,(R Z2809 u23 23),(R Z2809 u23 23)⟩,⟨Z3814,Z7738,Z3814,Z3814⟩⟩,⟨⟨Z1327,(R (R Z5400 u60 60) u84 84),Z1327,Z1327⟩,⟨(R u44 Z2193 44),(R Z6274 u75 75),(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨Z3035,(R Z7177 u75 75),Z3035,Z3035⟩,(R Z4280 u84 84)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4647 u39 39) u103 103),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u29 Z1556 29),(R (R (R Z5709 u39 39) u96 96) u103 103),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2494 49),Z6608,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3357,(R Z7358 u75 75),Z3357,Z3357⟩⟩,⟨⟨(R u14 Z476 14),(R (R (R Z4856 u60 60) u72 72) u96 96),(R u14 Z476 14),(R u14 Z476 14)⟩,⟨Z1824,(R (R Z5823 u39 39) u103 103),Z1824,Z1824⟩,⟨(R u113 Z2617 113),Z6812,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3635,Z7586,Z3635,Z3635⟩⟩,⟨⟨(R Z962 u23 23),(R Z5310 u60 60),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z2042,Z6082,Z2042,Z2042⟩,⟨(R u113 Z2933 113),Z7001,(R u113 Z2933 113),(R u113 Z2933 113)⟩,⟨Z3855,Z7785,Z3855,Z3855⟩⟩,⟨⟨Z1357,(R (R (R Z5600 u39 39) u96 96) u103 103),Z1357,Z1357⟩,⟨(R (R u44 Z2263 44) u60 60),Z6371,(R (R u44 Z2263 44) u60 60),(R (R u44 Z2263 44) u60 60)⟩,⟨Z3082,Z7213,Z3082,Z3082⟩,Z4450⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4524 u39 39) u96 96) u103 103),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1408,(R (R Z5630 u39 39) u103 103),Z1408,Z1408⟩,⟨(R u109 Z2326 109),Z6428,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3182 u64 64),Z7252,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),(R Z4696 u120 120),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5740 u60 60) u96 96),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2519 113),Z6696,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3452,Z7495,Z3452,Z3452⟩⟩,⟨⟨(R Z537 u12 12),(R (R Z4890 u72 72) u120 120),(R Z537 u12 12),(R Z537 u12 12)⟩,⟨Z1854,(R Z5861 u60 60),Z1854,Z1854⟩,⟨(R u49 Z2682 49),Z6851,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3729,Z7628,Z3729,Z3729⟩⟩,⟨⟨(R u88 (R u86 Z1136 86) 88),(R (R Z5363 u84 84) u96 96),(R u88 (R u86 Z1136 86) 88),(R u88 (R u86 Z1136 86) 88)⟩,⟨(R u109 Z2110 109),(R Z6172 u75 75),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2989,Z7082,Z2989,Z2989⟩,(R Z3963 u60 60)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4596,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u76 Z1449 76),(R (R Z5660 u60 60) u96 96),(R u76 Z1449 76),(R u76 Z1449 76)⟩,⟨(R u109 Z2363 109),Z6516,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3263,(R Z7310 u75 75),Z3263,Z3263⟩⟩,⟨⟨(R u86 Z283 86),(R (R Z4789 u72 72) u84 84),(R u86 Z283 86),(R u86 Z283 86)⟩,⟨Z1753,(R (R Z5766 u39 39) u103 103),Z1753,Z1753⟩,⟨(R u113 Z2552 113),Z6753,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3503,Z7527,Z3503,Z3503⟩⟩,⟨⟨Z742,(R Z5243 u120 120),Z742,Z742⟩,⟨Z1924,Z5988,Z1924,Z1924⟩,⟨(R Z2760 u22 22),Z6881,(R Z2760 u22 22),(R Z2760 u22 22)⟩,⟨Z3769,Z7707,Z3769,Z3769⟩⟩,⟨⟨(R u93 Z1281 93),(R (R Z5386 u84 84) u120 120),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2170,(R Z6238 u75 75),Z2170,Z2170⟩,⟨(R Z3021 u60 60),Z7128,(R Z3021 u60 60),(R Z3021 u60 60)⟩,Z4202⟩⟩,⟨⟨⟨Z87,(R (R Z4628 u39 39) u103 103),Z87,Z87⟩,⟨Z1500,(R Z5689 u120 120),Z1500,Z1500⟩,⟨(R u44 Z2446 44),Z6570,(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨Z3324,(R Z7330 u75 75),Z3324,Z3324⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R Z4839 u72 72),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1801,Z5801,Z1801,Z1801⟩,⟨(R u49 Z2589 49),Z6796,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3591,Z7555,Z3591,Z3591⟩⟩,⟨⟨(R Z906 u22 22),(R (R Z5285 u39 39) u103 103),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1964,Z6030,Z1964,Z1964⟩,⟨(R (R Z2834 u103 103) u120 120),Z6955,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩,⟨Z3823,Z7745,Z3823,Z3823⟩⟩,⟨⟨Z1341,(R (R (R Z5412 u60 60) u84 84) u120 120),Z1341,Z1341⟩,⟨(R u44 Z2199 44),(R Z6288 u75 75),(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨Z3042,(R Z7182 u75 75),Z3042,Z3042⟩,(R Z4296 u84 84)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4654,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u29 Z1569 29),(R (R (R Z5717 u39 39) u96 96) u103 103),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2498 49),Z6620,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3375,(R Z7365 u75 75),Z3375,Z3375⟩⟩,⟨⟨(R u76 Z489 76),(R (R (R Z4860 u39 39) u72 72) u103 103),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1828,(R (R Z5827 u39 39) u103 103),Z1828,Z1828⟩,⟨Z2644,Z6816,Z2644,Z2644⟩,⟨Z3642,Z7592,Z3642,Z3642⟩⟩,⟨⟨Z991,(R Z5342 u84 84),Z991,Z991⟩,⟨Z2046,Z6092,Z2046,Z2046⟩,⟨Z2946,Z7014,Z2946,Z2946⟩,⟨Z3866,Z7804,Z3866,Z3866⟩⟩,⟨⟨Z1366,(R (R Z5605 u60 60) u96 96),Z1366,Z1366⟩,⟨(R (R u44 (R Z2268 u12 12) 44) u60 60),Z6382,(R (R u44 (R Z2268 u12 12) 44) u60 60),(R (R u44 (R Z2268 u12 12) 44) u60 60)⟩,⟨(R u128 Z3089 128),Z7219,(R u128 Z3089 128),(R u128 Z3089 128)⟩,Z4466⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4488,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1380,Z5611,Z1380,Z1380⟩,⟨(R u109 Z2315 109),Z6392,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3105,Z7238,Z3105,Z3105⟩⟩,⟨⟨Z153,Z4666,Z153,Z153⟩,⟨(R u93 (R u87 Z1594 87) 93),(R (R (R Z5725 u39 39) u96 96) u103 103),(R u93 (R u87 Z1594 87) 93),(R u93 (R u87 Z1594 87) 93)⟩,⟨(R u113 Z2508 113),Z6660,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3393,(R Z7375 u75 75),Z3393,Z3393⟩⟩,⟨⟨(R Z510 u78 78),(R (R (R Z4876 u39 39) u72 72) u103 103),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u44 Z1833 44),(R (R (R (R Z5832 u39 39) u60 60) u103 103) u120 120),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R Z2652 u60 60),Z6834,(R Z2652 u60 60),(R Z2652 u60 60)⟩,⟨Z3651,Z7599,Z3651,Z3651⟩⟩,⟨⟨Z999,(R Z5350 u84 84),Z999,Z999⟩,⟨(R Z2051 u39 39),Z6126,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨Z2973,Z7042,Z2973,Z2973⟩,⟨Z3876,Z7835,Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4542 u60 60) u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1413,Z5636,Z1413,Z1413⟩,⟨(R u45 (R u14 Z2333 14) 45),Z6442,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨(R u128 Z3199 128),Z7262,(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩,⟨⟨(R u1 Z207 1),Z4730,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1712,(R Z5752 u96 96),Z1712,Z1712⟩,⟨(R u49 Z2525 49),Z6722,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3460,Z7512,Z3460,Z3460⟩⟩,⟨⟨(R (R u76 (R Z615 u75 75) 76) u108 108),(R (R Z4902 u60 60) u72 72),(R (R u76 (R Z615 u75 75) 76) u108 108),(R (R u76 (R Z615 u75 75) 76) u108 108)⟩,⟨(R Z1865 u108 108),Z5954,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u113 Z2719 113),Z6858,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3739,Z7692,Z3739,Z3739⟩⟩,⟨⟨(R u88 (R u87 Z1179 87) 88),(R (R Z5371 u84 84) u96 96),(R u88 (R u87 Z1179 87) 88),(R u88 (R u87 Z1179 87) 88)⟩,⟨(R u109 Z2128 109),Z6190,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2995,Z7089,Z2995,Z2995⟩,(R Z4015 u72 72)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4607 u120 120),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u93 Z1484 93),(R Z5676 u120 120),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2386 45),Z6528,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R u128 (R (R Z3312 u96 96) u120 120) 128),(R Z7316 u75 75),(R u128 (R (R Z3312 u96 96) u120 120) 128),(R u128 (R (R Z3312 u96 96) u120 120) 128)⟩⟩,⟨⟨Z305,(R (R Z4797 u72 72) u84 84),Z305,Z305⟩,⟨Z1761,Z5777,Z1761,Z1761⟩,⟨(R u113 Z2557 113),Z6761,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3521,Z7534,Z3521,Z3521⟩⟩,⟨⟨(R (R u80 (R (R Z827 u72 72) u78 78) 80) u96 96),(R Z5255 u60 60),(R (R u80 (R (R Z827 u72 72) u78 78) 80) u96 96),(R (R u80 (R (R Z827 u72 72) u78 78) 80) u96 96)⟩,⟨Z1936,Z5998,Z1936,Z1936⟩,⟨(R u86 Z2778 86),Z6912,(R u86 Z2778 86),(R u86 Z2778 86)⟩,⟨Z3794,Z7720,Z3794,Z3794⟩⟩,⟨⟨(R u93 Z1299 93),(R (R (R Z5391 u39 39) u84 84) u103 103),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R Z2183 u108 108),(R Z6252 u75 75),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3028,Z7143,Z3028,Z3028⟩,(R Z4242 u60 60)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R (R Z4638 u39 39) u60 60) u103 103),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u29 Z1507 29),(R Z5699 u60 60),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u80 Z2476 80),Z6584,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3331,(R Z7348 u75 75),Z3331,Z3331⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4846 u60 60) u72 72),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1817 u103 103),Z5816,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2604 113),Z6802,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3616,Z7578,Z3616,Z3616⟩⟩,⟨⟨Z929,(R (R Z5291 u39 39) u103 103),Z929,Z929⟩,⟨Z1972,Z6058,Z1972,Z1972⟩,⟨(R (R Z2864 u24 24) u64 64),Z6969,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩,⟨Z3845,Z7770,Z3845,Z3845⟩⟩,⟨⟨Z1348,Z5591,Z1348,Z1348⟩,⟨(R (R Z2237 u75 75) u108 108),Z6360,(R (R Z2237 u75 75) u108 108),(R (R Z2237 u75 75) u108 108)⟩,⟨Z3047,Z7204,Z3047,Z3047⟩,(R Z4426 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4494,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1388,Z5623,Z1388,Z1388⟩,⟨(R u109 Z2319 109),Z6408,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7243,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R Z163 u12 12),(R Z4682 u60 60),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R (R (R Z5729 u39 39) u60 60) u96 96) u103 103),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2512 113),Z6674,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3418,(R Z7390 u75 75),Z3418,Z3418⟩⟩,⟨⟨Z529,(R (R (R (R Z4880 u39 39) u60 60) u72 72) u103 103),Z529,Z529⟩,⟨Z1837,(R (R (R Z5836 u39 39) u60 60) u103 103),Z1837,Z1837⟩,⟨Z2668,Z6839,Z2668,Z2668⟩,⟨Z3675,Z7607,Z3675,Z3675⟩⟩,⟨⟨Z1009,(R (R (R Z5355 u39 39) u84 84) u103 103),Z1009,Z1009⟩,⟨(R (R Z2077 u103 103) u120 120),Z6146,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨Z2979,(R Z7058 u75 75),Z2979,Z2979⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4556,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1424,(R Z5649 u120 120),Z1424,Z1424⟩,⟨(R u45 (R u14 Z2338 14) 45),Z6498,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z3229,Z7278,Z3229,Z3229⟩⟩,⟨⟨(R Z244 u85 85),(R Z4775 u72 72),(R Z244 u85 85),(R Z244 u85 85)⟩,⟨Z1735,(R Z5757 u120 120),Z1735,Z1735⟩,⟨(R u49 Z2529 49),Z6734,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3488,Z7517,Z3488,Z3488⟩⟩,⟨⟨(R u14 Z689 14),(R Z5199 u84 84),(R u14 Z689 14),(R u14 Z689 14)⟩,⟨(R Z1869 u108 108),(R Z5966 u75 75),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2742,Z6869,Z2742,Z2742⟩,⟨Z3759,Z7697,Z3759,Z3759⟩⟩,⟨⟨(R u88 (R u87 Z1183 87) 88),(R Z5376 u84 84),(R u88 (R u87 Z1183 87) 88),(R u88 (R u87 Z1183 87) 88)⟩,⟨Z2146,Z6204,Z2146,Z2146⟩,⟨Z2999,Z7097,Z2999,Z2999⟩,(R Z4026 u72 72)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4620,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u93 Z1489 93),(R (R Z5680 u39 39) u103 103),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2409 109),Z6540,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R u128 (R (R Z3316 u96 96) u120 120) 128),(R Z7322 u75 75),(R u128 (R (R Z3316 u96 96) u120 120) 128),(R u128 (R (R Z3316 u96 96) u120 120) 128)⟩⟩,⟨⟨(R u87 Z340 87),(R (R (R Z4830 u39 39) u72 72) u103 103),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R Z1786 u39 39),(R (R (R Z5792 u39 39) u103 103) u120 120),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u49 Z2576 49),(R Z6769 u75 75),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3572,Z7540,Z3572,Z3572⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R (R Z5260 u39 39) u96 96) u103 103),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1943,Z6010,Z1943,Z1943⟩,⟨Z2787,(R Z6924 u75 75),Z2787,Z2787⟩,⟨Z3800,Z7730,Z3800,Z3800⟩⟩,⟨⟨Z1321,(R (R (R Z5396 u39 39) u84 84) u103 103),Z1321,Z1321⟩,⟨Z2187,(R Z6260 u75 75),Z2187,Z2187⟩,⟨Z3032,Z7165,Z3032,Z3032⟩,(R Z4266 u84 84)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4643 u39 39) u103 103),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u93 (R u86 Z1535 86) 93),(R Z5704 u120 120),(R u93 (R u86 Z1535 86) 93),(R u93 (R u86 Z1535 86) 93)⟩,⟨(R u49 Z2491 49),Z6594,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3351,(R Z7354 u75 75),Z3351,Z3351⟩⟩,⟨⟨Z459,(R (R (R (R Z4851 u39 39) u72 72) u96 96) u103 103),Z459,Z459⟩,⟨Z1821,(R (R (R Z5820 u39 39) u60 60) u103 103),Z1821,Z1821⟩,⟨(R u113 Z2614 113),Z6808,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3620,Z7583,Z3620,Z3620⟩⟩,⟨⟨(R Z957 u23 23),Z5302,(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1976,Z6072,Z1976,Z1976⟩,⟨(R u49 Z2895 49),Z6990,(R u49 Z2895 49),(R u49 Z2895 49)⟩,⟨Z3850,Z7774,Z3850,Z3850⟩⟩,⟨⟨Z1354,Z5597,Z1354,Z1354⟩,⟨(R u44 Z2243 44),Z6367,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3051,Z7209,Z3051,Z3051⟩,(R (R Z4439 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4510,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1401,(R (R Z5627 u39 39) u103 103),Z1401,Z1401⟩,⟨(R u109 Z2323 109),Z6416,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3176,Z7248,Z3176,Z3176⟩⟩,⟨⟨(R Z167 u12 12),Z4690,(R Z167 u12 12),(R Z167 u12 12)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5735 u60 60) u96 96),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2516 113),Z6684,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3428,Z7491,Z3428,Z3428⟩⟩,⟨⟨(R Z533 u12 12),(R (R Z4886 u60 60) u72 72),(R Z533 u12 12),(R Z533 u12 12)⟩,⟨Z1848,(R (R Z5847 u60 60) u120 120),Z1848,Z1848⟩,⟨(R Z2678 u84 84),Z6846,(R Z2678 u84 84),(R Z2678 u84 84)⟩,⟨Z3710,Z7621,Z3710,Z3710⟩⟩,⟨⟨(R u88 (R u86 Z1133 86) 88),(R (R Z5360 u60 60) u84 84),(R u88 (R u86 Z1133 86) 88),(R u88 (R u86 Z1133 86) 88)⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),Z6156,(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,⟨Z2986,(R Z7064 u75 75),Z2986,Z2986⟩,Z3923⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4583,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1439 u12 12) u60 60),(R Z5656 u96 96),(R (R Z1439 u12 12) u60 60),(R (R Z1439 u12 12) u60 60)⟩,⟨(R u109 Z2358 109),Z6510,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u128 Z3244 128),Z7290,(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩,⟨⟨(R u14 Z258 14),(R (R Z4786 u72 72) u84 84),(R u14 Z258 14),(R u14 Z258 14)⟩,⟨Z1750,(R (R Z5763 u39 39) u103 103),Z1750,Z1750⟩,⟨(R u113 Z2549 113),Z6742,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3496,Z7523,Z3496,Z3496⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z5238,(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u109 Z1906 109),Z5978,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R Z2756 u22 22),Z6875,(R Z2756 u22 22),(R Z2756 u22 22)⟩,⟨Z3764,Z7702,Z3764,Z3764⟩⟩,⟨⟨Z1254,(R Z5381 u84 84),Z1254,Z1254⟩,⟨(R u44 Z2152 44),Z6216,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z3018,Z7118,Z3018,Z3018⟩,(R Z4032 u72 72)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4625 u39 39) u103 103),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u93 Z1495 93),(R (R (R Z5684 u39 39) u60 60) u103 103),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2424 109),Z6552,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3320,(R Z7327 u75 75),Z3320,Z3320⟩⟩,⟨⟨Z357,(R Z4836 u72 72),Z357,Z357⟩,⟨(R Z1791 u39 39),(R Z5798 u120 120),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2586 49),(R Z6777 u75 75),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3585,Z7544,Z3585,Z3585⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5277 u39 39) u103 103),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1957,Z6020,Z1957,Z1957⟩,⟨(R (R Z2810 u23 23) u39 39),Z6949,(R (R Z2810 u23 23) u39 39),(R (R Z2810 u23 23) u39 39)⟩,⟨Z3816,Z7739,Z3816,Z3816⟩⟩,⟨⟨Z1330,(R Z5401 u84 84),Z1330,Z1330⟩,⟨(R u44 Z2196 44),(R Z6280 u75 75),(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨Z3037,(R Z7178 u75 75),Z3037,Z3037⟩,(R Z4286 u84 84)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4648 u39 39) u103 103),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u29 Z1557 29),(R Z5710 u96 96),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2495 49),Z6610,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3359,(R Z7360 u75 75),Z3359,Z3359⟩⟩,⟨⟨(R u14 Z478 14),(R (R Z4857 u72 72) u96 96),(R u14 Z478 14),(R u14 Z478 14)⟩,⟨Z1825,(R (R (R Z5824 u39 39) u103 103) u120 120),Z1825,Z1825⟩,⟨Z2626,Z6813,Z2626,Z2626⟩,⟨Z3637,Z7588,Z3637,Z3637⟩⟩,⟨⟨(R u87 Z979 87),Z5312,(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z2043,Z6084,Z2043,Z2043⟩,⟨(R u113 Z2934 113),Z7003,(R u113 Z2934 113),(R u113 Z2934 113)⟩,⟨Z3856,Z7789,Z3856,Z3856⟩⟩,⟨⟨Z1358,(R Z5601 u96 96),Z1358,Z1358⟩,⟨(R u44 (R Z2264 u12 12) 44),Z6372,(R u44 (R Z2264 u12 12) 44),(R u44 (R Z2264 u12 12) 44)⟩,⟨(R u128 Z3083 128),Z7216,(R u128 Z3083 128),(R u128 Z3083 128)⟩,Z4452⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4527 u96 96),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1409 u75 75),(R (R Z5631 u39 39) u103 103),(R Z1409 u75 75),(R Z1409 u75 75)⟩,⟨(R u109 Z2328 109),Z6430,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3183,Z7253,Z3183,Z3183⟩⟩,⟨⟨Z194,Z4702,Z194,Z194⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5748 u96 96) u120 120),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2521 113),Z6704,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3454,Z7496,Z3454,Z3454⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R (R Z4891 u60 60) u72 72),(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨Z1856,Z5868,Z1856,Z1856⟩,⟨(R u49 Z2688 49),Z6852,(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3730,Z7630,Z3730,Z3730⟩⟩,⟨⟨(R u88 (R u86 Z1137 86) 88),(R (R Z5364 u84 84) u96 96),(R u88 (R u86 Z1137 86) 88),(R u88 (R u86 Z1137 86) 88)⟩,⟨(R u109 Z2115 109),Z6178,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2990,Z7084,Z2990,Z2990⟩,(R Z3982 u72 72)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4599,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u76 Z1455 76),(R Z5661 u96 96),(R u76 Z1455 76),(R u76 Z1455 76)⟩,⟨(R Z2381 u78 78),Z6518,(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨(R u128 Z3291 128),(R Z7311 u75 75),(R u128 Z3291 128),(R u128 Z3291 128)⟩⟩,⟨⟨(R u86 Z292 86),(R (R Z4790 u72 72) u84 84),(R u86 Z292 86),(R u86 Z292 86)⟩,⟨Z1755,(R (R Z5767 u39 39) u103 103),Z1755,Z1755⟩,⟨(R u113 Z2553 113),Z6754,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3505,Z7528,Z3505,Z3505⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),(R Z5244 u60 60),(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨Z1925,Z5990,Z1925,Z1925⟩,⟨Z2768,Z6887,Z2768,Z2768⟩,⟨Z3771,Z7708,Z3771,Z3771⟩⟩,⟨⟨(R u93 Z1286 93),(R (R Z5387 u60 60) u84 84),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2171,(R Z6240 u75 75),Z2171,Z2171⟩,⟨(R Z3022 u60 60),Z7131,(R Z3022 u60 60),(R Z3022 u60 60)⟩,Z4206⟩⟩,⟨⟨⟨Z88,(R (R Z4631 u39 39) u103 103),Z88,Z88⟩,⟨(R u29 Z1501 29),(R Z5690 u60 60),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6572,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3325,(R Z7343 u75 75),Z3325,Z3325⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R Z4840 u72 72),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R Z1812 u103 103),Z5806,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2590 49),Z6797,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3595,Z7557,Z3595,Z3595⟩⟩,⟨⟨Z907,(R (R Z5286 u39 39) u103 103),Z907,Z907⟩,⟨Z1967,Z6036,Z1967,Z1967⟩,⟨Z2841,Z6957,Z2841,Z2841⟩,⟨Z3827,Z7746,Z3827,Z3827⟩⟩,⟨⟨Z1342,(R (R Z5415 u60 60) u84 84),Z1342,Z1342⟩,⟨Z2209,Z6350,Z2209,Z2209⟩,⟨Z3043,(R Z7183 u75 75),Z3043,Z3043⟩,(R (R Z4298 u84 84) u120 120)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4656,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u93 (R u87 Z1590 87) 93),(R Z5718 u96 96),(R u93 (R u87 Z1590 87) 93),(R u93 (R u87 Z1590 87) 93)⟩,⟨(R u49 Z2502 49),Z6624,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3378,(R Z7366 u75 75),Z3378,Z3378⟩⟩,⟨⟨(R u76 Z499 76),(R (R Z4864 u72 72) u120 120),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u44 Z1829 44),(R (R (R Z5828 u39 39) u103 103) u120 120),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨Z2647,Z6829,Z2647,Z2647⟩,⟨Z3644,Z7593,Z3644,Z3644⟩⟩,⟨⟨Z992,(R (R (R Z5344 u39 39) u84 84) u103 103),Z992,Z992⟩,⟨Z2047,Z6094,Z2047,Z2047⟩,⟨Z2953,Z7022,Z2953,Z2953⟩,⟨Z3868,Z7805,Z3868,Z3868⟩⟩,⟨⟨Z1368,(R Z5606 u96 96),Z1368,Z1368⟩,⟨(R u45 Z2297 45),Z6384,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u128 Z3091 128),Z7221,(R u128 Z3091 128),(R u128 Z3091 128)⟩,(R Z4470 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4490,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1381,(R (R Z5617 u39 39) u103 103),Z1381,Z1381⟩,⟨(R u109 Z2316 109),Z6394,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7239,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z157,Z4667,Z157,Z157⟩,⟨(R u93 Z1595 93),(R (R (R Z5726 u39 39) u96 96) u103 103),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2509 113),Z6664,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3395,(R Z7383 u75 75),Z3395,Z3395⟩⟩,⟨⟨Z524,(R (R (R Z4877 u39 39) u72 72) u103 103),Z524,Z524⟩,⟨Z1834,(R (R (R Z5833 u39 39) u103 103) u120 120),Z1834,Z1834⟩,⟨(R Z2653 u60 60),Z6835,(R Z2653 u60 60),(R Z2653 u60 60)⟩,⟨Z3661,Z7602,Z3661,Z3661⟩⟩,⟨⟨Z1003,(R (R Z5352 u84 84) u96 96),Z1003,Z1003⟩,⟨(R Z2052 u39 39),Z6132,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨Z2975,Z7048,Z2975,Z2975⟩,⟨Z3878,Z7844,Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4546 u96 96),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1414,Z5637,Z1414,Z1414⟩,⟨(R u45 Z2335 45),Z6444,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3209,Z7266,Z3209,Z3209⟩⟩,⟨⟨(R u65 Z221 65),Z4732,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1723,(R (R Z5753 u39 39) u103 103),Z1723,Z1723⟩,⟨(R u49 Z2526 49),Z6723,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3462,Z7513,Z3462,Z3462⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4903 u72 72),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R Z1866 u108 108),Z5958,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R Z2731 u85 85),Z6859,(R Z2731 u85 85),(R Z2731 u85 85)⟩,⟨Z3741,Z7693,Z3741,Z3741⟩⟩,⟨⟨(R u88 (R u87 Z1180 87) 88),(R Z5373 u84 84),(R u88 (R u87 Z1180 87) 88),(R u88 (R u87 Z1180 87) 88)⟩,⟨Z2133,Z6192,Z2133,Z2133⟩,⟨Z2996,Z7091,Z2996,Z2996⟩,(R (R (R Z4020 u39 39) u72 72) u103 103)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4608 u120 120),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u93 Z1485 93),(R Z5677 u60 60),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2394 45),Z6534,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R u128 (R Z3313 u96 96) 128),(R Z7317 u75 75),(R u128 (R Z3313 u96 96) 128),(R u128 (R Z3313 u96 96) 128)⟩⟩,⟨⟨(R Z321 u23 23),(R (R Z4798 u72 72) u84 84),(R Z321 u23 23),(R Z321 u23 23)⟩,⟨Z1762,(R (R Z5789 u39 39) u103 103),Z1762,Z1762⟩,⟨(R u113 Z2558 113),Z6762,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3524,Z7535,Z3524,Z3524⟩⟩,⟨⟨Z830,Z5256,Z830,Z830⟩,⟨Z1937,Z6000,Z1937,Z1937⟩,⟨(R u86 Z2779 86),(R Z6918 u75 75),(R u86 Z2779 86),(R u86 Z2779 86)⟩,⟨Z3795,Z7723,Z3795,Z3795⟩⟩,⟨⟨Z1304,(R (R (R (R Z5393 u39 39) u84 84) u103 103) u120 120),Z1304,Z1304⟩,⟨(R Z2184 u108 108),(R Z6254 u75 75),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3029,Z7146,Z3029,Z3029⟩,Z4246⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R (R Z4639 u39 39) u60 60) u103 103),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u29 (R u14 Z1510 14) 29),Z5701,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u128 (R u80 Z2477 80) 128),Z6586,(R u128 (R u80 Z2477 80) 128),(R u128 (R u80 Z2477 80) 128)⟩,⟨Z3335,(R Z7350 u75 75),Z3335,Z3335⟩⟩,⟨⟨(R u65 Z441 65),(R Z4847 u72 72),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1818,(R (R Z5817 u39 39) u103 103),Z1818,Z1818⟩,⟨(R u113 Z2605 113),Z6803,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3617,Z7579,Z3617,Z3617⟩⟩,⟨⟨(R Z933 u84 84),(R Z5295 u60 60),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1973,Z6064,Z1973,Z1973⟩,⟨(R (R Z2865 u24 24) u64 64),Z6982,(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩,⟨Z3847,Z7771,Z3847,Z3847⟩⟩,⟨⟨Z1349,Z5593,Z1349,Z1349⟩,⟨(R (R Z2238 u75 75) u108 108),Z6362,(R (R Z2238 u75 75) u108 108),(R (R Z2238 u75 75) u108 108)⟩,⟨Z3048,Z7205,Z3048,Z3048⟩,Z4430⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4496,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1390,Z5624,Z1390,Z1390⟩,⟨(R u109 Z2320 109),Z6410,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7244,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z164,(R Z4684 u60 60),Z164,Z164⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z5730 u39 39) u96 96) u103 103),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2513 113),Z6676,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3422,(R Z7393 u75 75),Z3422,Z3422⟩⟩,⟨⟨Z530,(R (R (R Z4881 u39 39) u72 72) u103 103),Z530,Z530⟩,⟨(R u44 Z1838 44),(R (R Z5837 u39 39) u103 103),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R Z2675 u120 120),Z6840,(R Z2675 u120 120),(R Z2675 u120 120)⟩,⟨Z3689,Z7618,Z3689,Z3689⟩⟩,⟨⟨(R Z1010 u24 24),(R Z5356 u84 84),(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨(R (R Z2078 u72 72) u103 103),Z6148,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z2983,(R Z7059 u75 75),Z2983,Z2983⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4560 u39 39) u103 103),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z1436 u12 12) u60 60),Z5652,(R (R Z1436 u12 12) u60 60),(R (R Z1436 u12 12) u60 60)⟩,⟨(R u45 (R u14 Z2339 14) 45),Z6500,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨(R Z3234 u64 64),Z7280,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z247,(R (R (R Z4776 u39 39) u72 72) u103 103),Z247,Z247⟩,⟨Z1736,Z5760,Z1736,Z1736⟩,⟨(R u49 Z2530 49),Z6735,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3489,Z7519,Z3489,Z3489⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R (R Z5200 u39 39) u84 84) u103 103),(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R Z1870 u108 108),(R Z5968 u75 75),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2745,Z6870,Z2745,Z2745⟩,⟨Z3761,Z7699,Z3761,Z3761⟩⟩,⟨⟨(R u88 (R u87 Z1184 87) 88),(R (R Z5378 u84 84) u120 120),(R u88 (R u87 Z1184 87) 88),(R u88 (R u87 Z1184 87) 88)⟩,⟨(R u44 Z2149 44),Z6210,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨Z3011,Z7099,Z3011,Z3011⟩,(R Z4027 u72 72)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4622 u39 39) u103 103),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u93 Z1491 93),(R (R Z5681 u39 39) u103 103),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2411 109),Z6546,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3317,(R Z7323 u75 75),Z3317,Z3317⟩⟩,⟨⟨(R u87 Z343 87),(R Z4831 u72 72),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R Z1787 u39 39),(R (R (R Z5793 u39 39) u60 60) u103 103),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2577 49),(R Z6771 u75 75),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3575,Z7541,Z3575,Z3575⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5265 u60 60) u96 96),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1946,Z6012,Z1946,Z1946⟩,⟨Z2789,(R Z6930 u75 75),Z2789,Z2789⟩,⟨Z3811,Z7733,Z3811,Z3811⟩⟩,⟨⟨Z1322,(R Z5397 u84 84),Z1322,Z1322⟩,⟨(R Z2188 u108 108),(R Z6270 u75 75),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3033,(R Z7174 u75 75),Z3033,Z3033⟩,(R (R Z4270 u84 84) u96 96)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4644 u39 39) u103 103),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1553,(R Z5706 u60 60),Z1553,Z1553⟩,⟨(R u49 Z2492 49),Z6596,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3352,(R Z7356 u75 75),Z3352,Z3352⟩⟩,⟨⟨(R u14 Z465 14),(R (R Z4852 u72 72) u96 96),(R u14 Z465 14),(R u14 Z465 14)⟩,⟨Z1822,(R (R Z5821 u39 39) u103 103),Z1822,Z1822⟩,⟨(R u113 Z2615 113),Z6809,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3632,Z7584,Z3632,Z3632⟩⟩,⟨⟨(R Z959 u23 23),(R Z5303 u120 120),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z2030,Z6078,Z2030,Z2030⟩,⟨(R u49 Z2913 49),Z6992,(R u49 Z2913 49),(R u49 Z2913 49)⟩,⟨Z3852,Z7783,Z3852,Z3852⟩⟩,⟨⟨Z1355,(R Z5598 u96 96),Z1355,Z1355⟩,⟨(R u44 Z2247 44),Z6368,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R u128 Z3079 128),Z7210,(R u128 Z3079 128),(R u128 Z3079 128)⟩,Z4444⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4522 u39 39) u96 96) u103 103),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1404,(R (R (R Z5628 u39 39) u103 103) u120 120),Z1404,Z1404⟩,⟨(R u109 Z2324 109),Z6420,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3180 u64 64),Z7249,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u76 Z176 76),Z4692,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5737 u96 96),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2517 113),Z6692,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3430,Z7492,Z3430,Z3430⟩⟩,⟨⟨(R Z534 u12 12),(R Z4887 u72 72),(R Z534 u12 12),(R Z534 u12 12)⟩,⟨Z1850,(R Z5849 u120 120),Z1850,Z1850⟩,⟨(R (R Z2679 u84 84) u120 120),Z6848,(R (R Z2679 u84 84) u120 120),(R (R Z2679 u84 84) u120 120)⟩,⟨Z3725,Z7625,Z3725,Z3725⟩⟩,⟨⟨(R u88 (R u86 Z1134 86) 88),(R Z5361 u84 84),(R u88 (R u86 Z1134 86) 88),(R u88 (R u86 Z1134 86) 88)⟩,⟨Z2083,Z6162,Z2083,Z2083⟩,⟨Z2987,(R Z7065 u75 75),Z2987,Z2987⟩,Z3927⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4590 u39 39) u103 103),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u76 Z1442 76),(R Z5658 u96 96),(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u109 Z2360 109),Z6512,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u128 Z3245 128),(R Z7307 u75 75),(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩,⟨⟨(R u14 Z262 14),(R (R Z4787 u72 72) u84 84),(R u14 Z262 14),(R u14 Z262 14)⟩,⟨Z1751,(R (R (R Z5764 u39 39) u103 103) u120 120),Z1751,Z1751⟩,⟨(R u113 Z2550 113),Z6746,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3498,Z7525,Z3498,Z3498⟩⟩,⟨⟨Z724,(R (R Z5239 u39 39) u103 103),Z724,Z724⟩,⟨(R u109 Z1917 109),Z5980,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R Z2757 u22 22),Z6876,(R Z2757 u22 22),(R Z2757 u22 22)⟩,⟨Z3765,Z7703,Z3765,Z3765⟩⟩,⟨⟨(R u29 Z1255 29),(R (R (R Z5382 u39 39) u84 84) u103 103),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2156,Z6224,Z2156,Z2156⟩,⟨Z3019,Z7120,Z3019,Z3019⟩,(R Z4042 u72 72)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4626 u39 39) u103 103),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u93 Z1498 93),(R (R Z5685 u39 39) u103 103),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨Z2435,Z6556,Z2435,Z2435⟩,⟨Z3321,(R Z7328 u75 75),Z3321,Z3321⟩⟩,⟨⟨Z360,(R Z4837 u72 72),Z360,Z360⟩,⟨Z1799,(R Z5799 u60 60),Z1799,Z1799⟩,⟨(R u49 Z2587 49),Z6793,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3586,Z7552,Z3586,Z3586⟩⟩,⟨⟨Z883,Z5280,Z883,Z883⟩,⟨Z1962,Z6022,Z1962,Z1962⟩,⟨(R u87 Z2828 87),Z6950,(R u87 Z2828 87),(R u87 Z2828 87)⟩,⟨Z3818,Z7742,Z3818,Z3818⟩⟩,⟨⟨Z1335,(R (R Z5405 u60 60) u84 84),Z1335,Z1335⟩,⟨(R u44 Z2197 44),(R Z6284 u75 75),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z3038,(R Z7179 u75 75),Z3038,Z3038⟩,(R Z4288 u84 84)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4650,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u29 Z1565 29),(R Z5711 u96 96),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2496 49),Z6612,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3372,(R Z7362 u75 75),Z3372,Z3372⟩⟩,⟨⟨(R Z483 u12 12),(R (R Z4858 u72 72) u96 96),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u44 Z1826 44),(R (R (R Z5825 u39 39) u60 60) u103 103),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2628,Z6814,Z2628,Z2628⟩,⟨Z3639,Z7589,Z3639,Z3639⟩⟩,⟨⟨(R u87 Z980 87),(R Z5340 u84 84),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z2044,Z6086,Z2044,Z2044⟩,⟨(R u113 Z2939 113),Z7007,(R u113 Z2939 113),(R u113 Z2939 113)⟩,⟨Z3857,Z7794,Z3857,Z3857⟩⟩,⟨⟨Z1359,(R Z5603 u96 96),Z1359,Z1359⟩,⟨(R (R u44 (R Z2266 u12 12) 44) u60 60),Z6378,(R (R u44 (R Z2266 u12 12) 44) u60 60),(R (R u44 (R Z2266 u12 12) 44) u60 60)⟩,⟨(R u128 Z3085 128),Z7217,(R u128 Z3085 128),(R u128 Z3085 128)⟩,(R Z4458 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4528 u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1410 u75 75),Z5632,(R Z1410 u75 75),(R Z1410 u75 75)⟩,⟨(R u45 Z2330 45),Z6432,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u128 Z3195 128),Z7255,(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4722 u60 60),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5749 u96 96) u120 120),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2522,Z6717,Z2522,Z2522⟩,⟨Z3455,Z7497,Z3455,Z3455⟩⟩,⟨⟨(R u80 (R u76 Z603 76) 80),(R (R (R Z4898 u60 60) u72 72) u120 120),(R u80 (R u76 Z603 76) 80),(R u80 (R u76 Z603 76) 80)⟩,⟨Z1857,(R (R Z5869 u60 60) u120 120),Z1857,Z1857⟩,⟨(R u49 Z2693 49),Z6853,(R u49 Z2693 49),(R u49 Z2693 49)⟩,⟨Z3732,Z7688,Z3732,Z3732⟩⟩,⟨⟨(R u86 Z1140 86),(R (R (R (R Z5365 u39 39) u84 84) u96 96) u103 103),(R u86 Z1140 86),(R u86 Z1140 86)⟩,⟨(R u109 Z2116 109),Z6180,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2991,Z7085,Z2991,Z2991⟩,(R Z3998 u72 72)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4600,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1461 u84 84) u96 96),(R (R Z5664 u39 39) u103 103),(R (R Z1461 u84 84) u96 96),(R (R Z1461 u84 84) u96 96)⟩,⟨Z2382,Z6520,Z2382,Z2382⟩,⟨(R u128 Z3293 128),(R Z7312 u75 75),(R u128 Z3293 128),(R u128 Z3293 128)⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),(R (R (R (R Z4791 u39 39) u72 72) u84 84) u103 103),(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨Z1756,Z5768,Z1756,Z1756⟩,⟨(R u113 Z2554 113),Z6755,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3506,Z7529,Z3506,Z3506⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),(R Z5247 u96 96),(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨Z1927,Z5992,Z1927,Z1927⟩,⟨(R u86 Z2769 86),Z6890,(R u86 Z2769 86),(R u86 Z2769 86)⟩,⟨Z3773,Z7709,Z3773,Z3773⟩⟩,⟨⟨(R u93 Z1287 93),(R Z5388 u84 84),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2179,(R Z6242 u75 75),Z2179,Z2179⟩,⟨(R Z3023 u60 60),Z7133,(R Z3023 u60 60),(R Z3023 u60 60)⟩,(R (R Z4222 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4632 u39 39) u103 103),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5691,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u128 Z2469 128),Z6578,(R u128 Z2469 128),(R u128 Z2469 128)⟩,⟨Z3326,(R Z7344 u75 75),Z3326,Z3326⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R (R (R Z4841 u39 39) u72 72) u103 103),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R Z1813 u103 103),(R Z5808 u60 60),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2591 49),Z6798,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3613,Z7558,Z3613,Z3613⟩⟩,⟨⟨(R Z908 u22 22),(R (R (R Z5288 u39 39) u103 103) u120 120),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1968,Z6046,Z1968,Z1968⟩,⟨Z2843,Z6960,Z2843,Z2843⟩,⟨Z3829,Z7754,Z3829,Z3829⟩⟩,⟨⟨Z1344,(R Z5417 u84 84),Z1344,Z1344⟩,⟨Z2229,Z6352,Z2229,Z2229⟩,⟨Z3044,(R Z7185 u75 75),Z3044,Z3044⟩,(R (R Z4300 u84 84) u120 120)⟩⟩,⟨⟨⟨Z141,(R Z4660 u120 120),Z141,Z141⟩,⟨(R u93 Z1591 93),(R (R Z5722 u60 60) u96 96),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2505 49),Z6654,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3382,(R Z7367 u75 75),Z3382,Z3382⟩⟩,⟨⟨(R u76 Z500 76),(R (R (R Z4868 u39 39) u72 72) u103 103),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1830,(R (R (R Z5829 u39 39) u60 60) u103 103),Z1830,Z1830⟩,⟨(R Z2649 u60 60),Z6830,(R Z2649 u60 60),(R Z2649 u60 60)⟩,⟨Z3645,Z7594,Z3645,Z3645⟩⟩,⟨⟨Z993,(R Z5345 u84 84),Z993,Z993⟩,⟨Z2048,Z6114,Z2048,Z2048⟩,⟨Z2964,Z7029,Z2964,Z2964⟩,⟨Z3873,Z7806,Z3873,Z3873⟩⟩,⟨⟨Z1369,(R Z5607 u96 96),Z1369,Z1369⟩,⟨(R u45 (R Z2312 u13 13) 45),Z6386,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨Z3093,Z7222,Z3093,Z3093⟩,(R (R Z4482 u39 39) u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4491,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1382,Z5618,Z1382,Z1382⟩,⟨(R u109 Z2317 109),Z6396,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7240,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z160,Z4672,Z160,Z160⟩,⟨(R (R Z1627 u16 16) u24 24),(R (R (R Z5727 u39 39) u96 96) u103 103),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u113 Z2510 113),Z6666,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3413,(R Z7385 u75 75),Z3413,Z3413⟩⟩,⟨⟨Z525,(R (R (R Z4878 u39 39) u72 72) u103 103),Z525,Z525⟩,⟨(R u44 Z1835 44),(R (R (R Z5834 u39 39) u103 103) u120 120),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R Z2654 u60 60),Z6836,(R Z2654 u60 60),(R Z2654 u60 60)⟩,⟨Z3665,Z7603,Z3665,Z3665⟩⟩,⟨⟨Z1004,(R Z5353 u84 84),Z1004,Z1004⟩,⟨(R Z2053 u39 39),Z6136,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨Z2976,(R Z7054 u75 75),Z2976,Z2976⟩,⟨Z3879,Z7846,Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4547 u96 96),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1415,Z5642,Z1415,Z1415⟩,⟨(R u45 (R u14 Z2336 14) 45),Z6494,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨Z3211,Z7267,Z3211,Z3211⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4768 u72 72) u84 84),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1733,Z5754,Z1733,Z1733⟩,⟨(R u49 Z2527 49),Z6725,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3465,Z7514,Z3465,Z3465⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z5195 u84 84),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1867,Z5960,Z1867,Z1867⟩,⟨Z2734,Z6860,Z2734,Z2734⟩,⟨Z3756,Z7694,Z3756,Z3756⟩⟩,⟨⟨(R u88 (R u87 Z1181 87) 88),(R (R (R Z5374 u39 39) u84 84) u103 103),(R u88 (R u87 Z1181 87) 88),(R u88 (R u87 Z1181 87) 88)⟩,⟨Z2136,Z6198,Z2136,Z2136⟩,⟨Z2997,Z7093,Z2997,Z2997⟩,(R Z4022 u72 72)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4612 u60 60),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u93 Z1487 93),Z5678,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2395 45),Z6536,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R u128 (R (R Z3314 u96 96) u120 120) 128),(R Z7318 u75 75),(R u128 (R (R Z3314 u96 96) u120 120) 128),(R u128 (R (R Z3314 u96 96) u120 120) 128)⟩⟩,⟨⟨(R (R Z323 u23 23) u39 39),(R Z4826 u72 72),(R (R Z323 u23 23) u39 39),(R (R Z323 u23 23) u39 39)⟩,⟨Z1763,(R (R Z5790 u39 39) u103 103),Z1763,Z1763⟩,⟨Z2574,(R Z6766 u75 75),Z2574,Z2574⟩,⟨Z3559,Z7536,Z3559,Z3559⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5257,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1940,Z6006,Z1940,Z1940⟩,⟨(R u86 Z2780 86),(R Z6922 u75 75),(R u86 Z2780 86),(R u86 Z2780 86)⟩,⟨Z3797,Z7725,Z3797,Z3797⟩⟩,⟨⟨Z1307,(R (R (R (R Z5394 u39 39) u60 60) u84 84) u103 103),Z1307,Z1307⟩,⟨(R Z2185 u108 108),(R Z6256 u75 75),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3030,Z7150,Z3030,Z3030⟩,Z4250⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R (R Z4640 u39 39) u60 60) u103 103),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u93 (R u86 Z1531 86) 93),(R (R Z5702 u60 60) u120 120),(R u93 (R u86 Z1531 86) 93),(R u93 (R u86 Z1531 86) 93)⟩,⟨(R u128 (R u80 Z2481 80) 128),Z6588,(R u128 (R u80 Z2481 80) 128),(R u128 (R u80 Z2481 80) 128)⟩,⟨Z3337,(R Z7351 u75 75),Z3337,Z3337⟩⟩,⟨⟨(R u65 Z452 65),(R Z4848 u72 72),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1819,(R (R Z5818 u39 39) u103 103),Z1819,Z1819⟩,⟨(R u113 Z2612 113),Z6804,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3618,Z7580,Z3618,Z3618⟩⟩,⟨⟨Z936,Z5297,Z936,Z936⟩,⟨Z1974,Z6068,Z1974,Z1974⟩,⟨(R (R Z2866 u24 24) u64 64),Z6984,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩,⟨Z3848,Z7772,Z3848,Z3848⟩⟩,⟨⟨Z1350,(R Z5594 u120 120),Z1350,Z1350⟩,⟨(R (R Z2239 u75 75) u108 108),Z6364,(R (R Z2239 u75 75) u108 108),(R (R Z2239 u75 75) u108 108)⟩,⟨Z3049,Z7206,Z3049,Z3049⟩,Z4434⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4502 u60 60),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1393,(R (R Z5625 u39 39) u103 103),Z1393,Z1393⟩,⟨(R u109 Z2321 109),Z6412,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7245,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z165 u12 12),Z4686,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z5731 u39 39) u96 96) u103 103),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2514 113),Z6680,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3424,(R Z7395 u75 75),Z3424,Z3424⟩⟩,⟨⟨Z531,(R (R (R Z4882 u39 39) u72 72) u103 103),Z531,Z531⟩,⟨Z1845,Z5842,Z1845,Z1845⟩,⟨(R (R Z2676 u84 84) u120 120),Z6842,(R (R Z2676 u84 84) u120 120),(R (R Z2676 u84 84) u120 120)⟩,⟨Z3691,Z7619,Z3691,Z3691⟩⟩,⟨⟨(R (R Z1065 u22 22) u23 23),(R Z5357 u84 84),(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),Z6150,(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,⟨Z2984,(R Z7060 u75 75),Z2984,Z2984⟩,Z3885⟩⟩,⟨⟨⟨Z35,Z4561,Z35,Z35⟩,⟨(R (R Z1437 u12 12) u60 60),(R Z5654 u96 96),(R (R Z1437 u12 12) u60 60),(R (R Z1437 u12 12) u60 60)⟩,⟨(R u109 Z2356 109),Z6502,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R Z3235 u64 64),Z7284,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u14 Z249 14),(R Z4782 u72 72),(R u14 Z249 14),(R u14 Z249 14)⟩,⟨Z1737,(R (R Z5761 u39 39) u103 103),Z1737,Z1737⟩,⟨(R u49 Z2531 49),Z6737,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3493,Z7520,Z3493,Z3493⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R Z5205 u60 60) u84 84),(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R Z1894 u39 39),Z5974,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2748,Z6871,Z2748,Z2748⟩,⟨Z3762,Z7700,Z3762,Z3762⟩⟩,⟨⟨(R u87 Z1193 87),(R (R Z5379 u60 60) u84 84),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R u44 Z2150 44),Z6212,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z3012,Z7101,Z3012,Z3012⟩,(R Z4028 u72 72)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4623 u39 39) u103 103),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u93 Z1492 93),(R (R Z5682 u39 39) u103 103),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2420 109),Z6548,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3318,(R Z7324 u75 75),Z3318,Z3318⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R (R Z4834 u72 72) u120 120),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R Z1788 u39 39),(R (R Z5794 u39 39) u103 103),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2578 49),(R Z6773 u75 75),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3581,Z7542,Z3581,Z3581⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5267 u96 96),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1951,Z6014,Z1951,Z1951⟩,⟨Z2792,Z6946,Z2792,Z2792⟩,⟨Z3813,Z7735,Z3813,Z3813⟩⟩,⟨⟨Z1323,(R (R Z5399 u84 84) u120 120),Z1323,Z1323⟩,⟨Z2189,(R Z6272 u75 75),Z2189,Z2189⟩,⟨Z3034,(R Z7175 u75 75),Z3034,Z3034⟩,(R Z4277 u84 84)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4646 u39 39) u103 103),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u29 Z1554 29),Z5707,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2493 49),Z6606,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3355,(R Z7357 u75 75),Z3355,Z3355⟩⟩,⟨⟨(R u14 Z466 14),(R (R (R Z4855 u72 72) u96 96) u120 120),(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R u44 Z1823 44),(R (R Z5822 u39 39) u103 103),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u113 Z2616 113),Z6810,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3633,Z7585,Z3633,Z3633⟩⟩,⟨⟨Z960,(R Z5309 u120 120),Z960,Z960⟩,⟨Z2041,Z6080,Z2041,Z2041⟩,⟨(R u113 Z2921 113),Z6995,(R u113 Z2921 113),(R u113 Z2921 113)⟩,⟨Z3854,Z7784,Z3854,Z3854⟩⟩,⟨⟨Z1356,(R Z5599 u96 96),Z1356,Z1356⟩,⟨(R u44 Z2253 44),Z6370,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3080,Z7212,Z3080,Z3080⟩,Z4446⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4523 u39 39) u96 96) u103 103),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1407 u75 75),(R (R (R Z5629 u39 39) u60 60) u103 103),(R Z1407 u75 75),(R Z1407 u75 75)⟩,⟨(R u109 Z2325 109),Z6426,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3181 u64 64),Z7251,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u76 Z182 76),(R Z4694 u120 120),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5739 u96 96) u120 120),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2518 113),Z6694,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3451,Z7493,Z3451,Z3451⟩⟩,⟨⟨(R Z536 u12 12),(R Z4888 u72 72),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1851,(R Z5859 u120 120),Z1851,Z1851⟩,⟨(R (R Z2680 u84 84) u120 120),Z6850,(R (R Z2680 u84 84) u120 120),(R (R Z2680 u84 84) u120 120)⟩,⟨Z3726,Z7627,Z3726,Z3726⟩⟩,⟨⟨(R u88 (R u86 Z1135 86) 88),(R Z5362 u84 84),(R u88 (R u86 Z1135 86) 88),(R u88 (R u86 Z1135 86) 88)⟩,⟨(R u45 Z2084 45),(R Z6170 u75 75),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2988,(R Z7066 u75 75),Z2988,Z2988⟩,Z3947⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4592 u39 39) u103 103),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1443,(R (R Z5659 u96 96) u120 120),Z1443,Z1443⟩,⟨(R u109 Z2361 109),Z6514,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u128 Z3246 128),(R Z7309 u75 75),(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩,⟨⟨(R Z270 u22 22),(R (R (R Z4788 u72 72) u84 84) u96 96),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1752,(R (R (R Z5765 u39 39) u60 60) u103 103),Z1752,Z1752⟩,⟨(R u113 Z2551 113),Z6751,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3500,Z7526,Z3500,Z3500⟩⟩,⟨⟨Z741,Z5240,Z741,Z741⟩,⟨(R Z1920 u103 103),Z5986,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R Z2758 u22 22),Z6879,(R Z2758 u22 22),(R Z2758 u22 22)⟩,⟨Z3767,Z7706,Z3767,Z3767⟩⟩,⟨⟨Z1278,(R Z5383 u84 84),Z1278,Z1278⟩,⟨Z2161,Z6228,Z2161,Z2161⟩,⟨(R Z3020 u60 60),Z7126,(R Z3020 u60 60),(R Z3020 u60 60)⟩,(R Z4043 u72 72)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4627 u39 39) u103 103),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u93 (R Z1499 u85 85) 93),(R (R Z5686 u39 39) u103 103),(R u93 (R Z1499 u85 85) 93),(R u93 (R Z1499 u85 85) 93)⟩,⟨(R u44 Z2440 44),Z6564,(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨Z3323,(R Z7329 u75 75),Z3323,Z3323⟩⟩,⟨⟨Z366,(R (R Z4838 u72 72) u96 96),Z366,Z366⟩,⟨Z1800,Z5800,Z1800,Z1800⟩,⟨(R u49 Z2588 49),Z6795,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3589,Z7554,Z3589,Z3589⟩⟩,⟨⟨(R Z904 u22 22),Z5284,(R Z904 u22 22),(R Z904 u22 22)⟩,⟨Z1963,Z6024,Z1963,Z1963⟩,⟨(R u87 Z2831 87),Z6951,(R u87 Z2831 87),(R u87 Z2831 87)⟩,⟨Z3821,Z7743,Z3821,Z3821⟩⟩,⟨⟨Z1337,(R (R Z5409 u60 60) u84 84),Z1337,Z1337⟩,⟨(R u44 Z2198 44),(R Z6286 u75 75),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3041,(R Z7180 u75 75),Z3041,Z3041⟩,(R Z4292 u84 84)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4652,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u29 Z1566 29),(R (R Z5713 u96 96) u120 120),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2497 49),Z6616,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3373,(R Z7364 u75 75),Z3373,Z3373⟩⟩,⟨⟨(R u76 Z488 76),(R Z4859 u72 72),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u44 Z1827 44),(R (R Z5826 u39 39) u103 103),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2640,Z6815,Z2640,Z2640⟩,⟨Z3641,Z7591,Z3641,Z3641⟩⟩,⟨⟨(R Z986 u84 84),(R (R Z5341 u84 84) u96 96),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z2045,Z6088,Z2045,Z2045⟩,⟨Z2942,Z7010,Z2942,Z2942⟩,⟨Z3861,Z7803,Z3861,Z3861⟩⟩,⟨⟨Z1360,(R (R Z5604 u96 96) u120 120),Z1360,Z1360⟩,⟨(R (R u44 (R Z2267 u12 12) 44) u60 60),Z6380,(R (R u44 (R Z2267 u12 12) 44) u60 60),(R (R u44 (R Z2267 u12 12) 44) u60 60)⟩,⟨Z3087,Z7218,Z3087,Z3087⟩,Z4462⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4531 u96 96),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1411 u75 75),(R Z5634 u120 120),(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨(R u45 Z2331 45),Z6436,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u128 Z3197 128),Z7257,(R u128 Z3197 128),(R u128 Z3197 128)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4726 u60 60),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5750 u60 60) u96 96),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2523 49),Z6718,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3456,Z7498,Z3456,Z3456⟩⟩,⟨⟨(R u76 Z605 76),(R (R Z4900 u72 72) u120 120),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨Z1860,(R (R Z5870 u60 60) u120 120),Z1860,Z1860⟩,⟨(R u113 Z2708 113),Z6854,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3733,Z7689,Z3733,Z3733⟩⟩,⟨⟨(R u86 Z1141 86),(R (R Z5366 u84 84) u96 96),(R u86 Z1141 86),(R u86 Z1141 86)⟩,⟨(R u109 Z2121 109),Z6182,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2993,Z7086,Z2993,Z2993⟩,(R Z4002 u72 72)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4602,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u29 Z1468 29),Z5665,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2383 45),Z6524,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u128 Z3296 128),(R Z7314 u75 75),(R u128 Z3296 128),(R u128 Z3296 128)⟩⟩,⟨⟨Z300,(R (R Z4792 u72 72) u84 84),Z300,Z300⟩,⟨Z1759,Z5773,Z1759,Z1759⟩,⟨(R u113 Z2555 113),Z6756,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3512,Z7531,Z3512,Z3512⟩⟩,⟨⟨(R Z776 u75 75),Z5249,(R Z776 u75 75),(R Z776 u75 75)⟩,⟨Z1930,Z5994,Z1930,Z1930⟩,⟨(R u86 Z2770 86),Z6899,(R u86 Z2770 86),(R u86 Z2770 86)⟩,⟨Z3774,Z7718,Z3774,Z3774⟩⟩,⟨⟨(R u93 Z1292 93),(R Z5389 u84 84),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2180,(R Z6244 u75 75),Z2180,Z2180⟩,⟨(R Z3024 u60 60),Z7137,(R Z3024 u60 60),(R Z3024 u60 60)⟩,(R (R Z4223 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R (R Z4633 u39 39) u103 103) u120 120),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u29 Z1504 29),Z5692,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u80 Z2470 80),Z6580,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3327,(R Z7345 u75 75),Z3327,Z3327⟩⟩,⟨⟨Z406,(R Z4842 u72 72),Z406,Z406⟩,⟨(R Z1814 u103 103),Z5810,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2602 113),Z6800,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3614,Z7559,Z3614,Z3614⟩⟩,⟨⟨(R u86 Z926 86),(R (R (R Z5289 u39 39) u60 60) u103 103),(R u86 Z926 86),(R u86 Z926 86)⟩,⟨Z1969,Z6048,Z1969,Z1969⟩,⟨Z2846,Z6961,Z2846,Z2846⟩,⟨Z3830,Z7760,Z3830,Z3830⟩⟩,⟨⟨Z1346,(R Z5587 u96 96),Z1346,Z1346⟩,⟨Z2232,Z6358,Z2232,Z2232⟩,⟨Z3045,(R Z7186 u75 75),Z3045,Z3045⟩,(R (R Z4302 u60 60) u84 84)⟩⟩,⟨⟨⟨Z147,(R Z4662 u60 60),Z147,Z147⟩,⟨(R u93 Z1592 93),(R Z5723 u96 96),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2506 113),Z6656,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3384,(R Z7368 u75 75),Z3384,Z3384⟩⟩,⟨⟨(R u76 Z501 76),(R (R Z4872 u72 72) u120 120),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨Z1831,(R (R Z5830 u39 39) u103 103),Z1831,Z1831⟩,⟨(R Z2650 u60 60),Z6831,(R Z2650 u60 60),(R Z2650 u60 60)⟩,⟨Z3647,Z7595,Z3647,Z3647⟩⟩,⟨⟨Z997,(R Z5347 u84 84),Z997,Z997⟩,⟨Z2049,Z6115,Z2049,Z2049⟩,⟨Z2965,(R Z7037 u75 75),Z2965,Z2965⟩,⟨Z3874,Z7810,Z3874,Z3874⟩⟩,⟨⟨Z1370,(R (R Z5609 u39 39) u103 103),Z1370,Z1370⟩,⟨(R u109 Z2313 109),Z6388,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u128 Z3096 128),Z7224,(R u128 Z3096 128),(R u128 Z3096 128)⟩,Z4486⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29246 ok29246)
