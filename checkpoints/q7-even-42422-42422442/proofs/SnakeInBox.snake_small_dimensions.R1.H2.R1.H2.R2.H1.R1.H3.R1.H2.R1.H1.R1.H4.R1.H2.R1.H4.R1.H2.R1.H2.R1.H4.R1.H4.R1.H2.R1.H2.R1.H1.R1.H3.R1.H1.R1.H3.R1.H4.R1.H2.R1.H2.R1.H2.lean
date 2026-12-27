import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1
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
private def s26116 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 7379481334988652527632) (lf 57349) (lf 57349)) (node (lf 972861642219094152) (lf 1130485979371716622) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1630279) (lf 936845490657034278) (lf 1630279) (lf 1630279)) (lf 130857454665904)) (node (node (lf 4899151881) (lf 7822338305145354944536) (lf 4899151881) (lf 4899151881)) (node (lf 819750800901554310) (lf 1130517868027969592) (lf 819750800901554310) (lf 819750800901554310)) (lf 5167996941) (lf 3326229)) (node (node (lf 9961376916589078724614) (lf 109961766567966) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 7010555477762724118670) (lf 8560181037701221892104) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 9076770979996205891734) (lf 3228023)) (node (node (lf 86321931657349) (lf 7527091336166825705524) (lf 86321931657349) (lf 86321931657349)) (node (lf 9076653868811560468630) (lf 135250937036836) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1990885) (lf 107214061436974))) (node (node (node (lf 1204363) (lf 7822338300747308433424) (lf 1204363) (lf 1204363)) (node (lf 1946370060) (lf 1130517865746268182) (lf 1946370060) (lf 1946370060)) (node (lf 48933166964805) (lf 936856486444400708) (lf 48933166964805) (lf 48933166964805)) (lf 7986667575)) (node (node (lf 1006739467) (lf 6715389547731715719196) (lf 1006739467) (lf 1006739467)) (node (lf 57178363052068) (lf 1130534362313244752) (lf 57178363052068) (lf 57178363052068)) (lf 53331750395977) (lf 3162439)) (node (node (lf 44531361898509) (lf 7895990184446622285868) (lf 44531361898509) (lf 44531361898509)) (node (lf 92487031301390908245950482) (lf 7231952416195958210572) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (lf 119311441764553) (lf 900803493189935128)) (node (node (lf 47830836387863) (lf 7822338321638029361206) (lf 47830836387863) (lf 47830836387863)) (node (lf 1564861) (lf 16510222454) (lf 1564861) (lf 1564861)) (lf 7449927751) (lf 963880284506996808))) (node (node (node (lf 11074117765) (lf 7379409281792660979736) (lf 11074117765) (lf 11074117765)) (node (lf 1335331) (lf 16846028880) (lf 1335331) (lf 1335331)) (node (lf 48933703852041) (lf 8560262136579375169606) (lf 48933703852041) (lf 48933703852041)) (lf 1908921)) (node (node (lf 24740957888517) (lf 7822239228152575868956) (lf 24740957888517) (lf 24740957888517)) (node (lf 3020251149) (lf 107761266884616) (lf 3020251149) (lf 3020251149)) (lf 14295916691) (lf 3293529)) (node (node (lf 792713258540826760) (lf 7822338316140471222316) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 99517816152213) (lf 90169885884436) (lf 99517816152213) (lf 99517816152213)) (lf 2056413) (lf 918820090991108124)) (node (node (lf 118208171532435) (lf 963880277863219272) (lf 118208171532435) (lf 118208171532435)) (node (lf 12684992669) (lf 135253218738246) (lf 12684992669) (lf 12684992669)) (lf 197919140266056) (lf 14362894422))) (node (node (node (lf 4765048839) (lf 7822203197156533583896) (lf 4765048839) (lf 4765048839)) (node (lf 1026919682631049378) (lf 1130517866820010022) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 128106595131529) (lf 3293443)) (node (node (lf 95118293049477) (lf 94568603549726) (lf 95118293049477) (lf 95118293049477)) (node (lf 61026049810471) (lf 8560036922513145774088) (lf 61026049810471) (lf 61026049810471)) (lf 972894631594852500) (lf 3309933)) (node (node (lf 29139004465171) (lf 819750796135940142) (lf 29139004465171) (lf 29139004465171)) (node (lf 65424633159703) (lf 135249997512726) (lf 65424633159703) (lf 65424633159703)) (lf 794719) (lf 963857187447529502)) (node (node (lf 48932092846103) (lf 1130494775062216712) (lf 48932092846103) (lf 48932092846103)) (node (lf 11953868503918762827842) (lf 1044931881579905060) (lf 11953868503918762827842) (lf 11953868503918762827842)) (lf 7449960495) (lf 7822104113566684741648)))) (node (node (node (node (lf 286739) (lf 7379508356586416799760) (lf 286739) (lf 286739)) (node (lf 972878684850651272) (lf 1130522263255973902) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 98531217821732469624815622) (lf 7231952430489609371686) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 7986896947)) (node (node (lf 110511187370119) (lf 117657945423896) (lf 110511187370119) (lf 110511187370119)) (node (lf 8486322024707295297670) (lf 1130538758749208632) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 5167947789) (lf 3227943)) (node (node (lf 87420906365063) (lf 112160789856286) (lf 87420906365063) (lf 87420906365063)) (node (lf 8781505959783715618958) (lf 9076770936559321677832) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 53332287348821) (lf 3187075)) (node (node (lf 117108257235077) (lf 109963242962996) (lf 117108257235077) (lf 117108257235077)) (node (lf 3825655833) (lf 114360350015526) (lf 3825655833) (lf 3825655833)) (lf 1990887) (lf 12080021539))) (node (node (node (lf 1409359877) (lf 5829873772398985314328) (lf 1409359877) (lf 1409359877)) (node (lf 990895282651873428) (lf 1130538756467507222) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 57729796874311) (lf 972891880533196880) (lf 57729796874311) (lf 57729796874311)) (lf 16577781975)) (node (node (lf 9597722763) (lf 6715398554930970476572) (lf 9597722763) (lf 9597722763)) (node (lf 3020251147) (lf 1130534363923857512) (lf 3020251147) (lf 3020251147)) (lf 1513262256791060552) (lf 3293511)) (node (node (lf 43981606076428) (lf 98967589650476) (lf 43981606076428) (lf 43981606076428)) (node (lf 12282388627) (lf 90169483231246) (lf 12282388627) (lf 12282388627)) (lf 119311441666201) (lf 918823944382414872)) (node (node (lf 47832447049751) (lf 117659958689846) (lf 47832447049751) (lf 47832447049751)) (node (lf 2056381) (lf 127555697705016) (lf 2056381) (lf 2056381)) (lf 16040927463) (lf 13691805772))) (node (node (node (lf 13221798021) (lf 7895918115857467949080) (lf 13221798021) (lf 13221798021)) (node (lf 417827) (lf 16846274670) (lf 417827) (lf 417827)) (lf 119310502125765) (lf 2056435)) (node (node (lf 86321394720907) (lf 7822320292945868685340) (lf 86321394720907) (lf 86321394720907)) (node (lf 97318390292621) (lf 127552476479496) (lf 97318390292621) (lf 97318390292621)) (lf 1744981) (lf 3228003)) (node (node (lf 936845489248256136) (lf 117659287601196) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 103915996881045) (lf 118757188632596) (lf 103915996881045) (lf 103915996881045)) (lf 2056415) (lf 13087506460)) (node (node (lf 118209782210711) (lf 7896161338824648720460) (lf 118209782210711) (lf 118209782210711)) (node (lf 12819226783) (lf 127557845188696) (lf 12819226783) (lf 12819226783)) (lf 1908965) (lf 1597536))) (node (node (node (lf 13355786375) (lf 810731502253277208) (lf 13355786375) (lf 13355786375)) (node (lf 1368103) (lf 1130538757541249062) (lf 1368103) (lf 1368103)) (lf 128107668906121) (lf 3178761)) (node (node (lf 6346382602072256233604) (lf 95668115193886) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 60476293988390) (lf 936845488643768328) (lf 60476293988390) (lf 60476293988390)) (lf 65426915254355) (lf 3244399)) (node (node (lf 46731190542357) (lf 7896107279136445759534) (lf 46731190542357) (lf 46731190542357)) (node (lf 135802102669491) (lf 9076536757075279380502) (lf 135802102669491) (lf 135802102669491)) (lf 778271) (lf 107212987695134)) (node (node (lf 252215324504653832) (lf 1130511267736879112) (lf 252215324504653832) (lf 252215324504653832)) (node (lf 11953868503918561476612) (lf 8560118002699601379364) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 16040911023) (lf 7379400270195359711248)))) (node (node (node (node (lf 1138821) (lf 7379517363785671557136) (lf 1138821) (lf 1138821)) (node (lf 221195) (lf 1130493676355878932) (lf 221195) (lf 221195)) (node (lf 127008023044231) (lf 8560262118987189125158) (lf 127008023044231) (lf 127008023044231)) (lf 942133)) (node (node (lf 110511187435657) (lf 963853889584152600) (lf 110511187435657) (lf 110511187435657)) (node (lf 3825524745) (lf 1130531062973005892) (lf 3825524745) (lf 3825524745)) (lf 121509793800333) (lf 3326251)) (node (node (lf 96217938911367) (lf 116558836432926) (lf 96217938911367) (lf 96217938911367)) (node (lf 11879702673) (lf 11812306956) (lf 11879702673) (lf 11879702673)) (lf 53332287348761) (lf 774698303698001936)) (node (node (lf 117110136348821) (lf 7896125296833490157620) (lf 117110136348821) (lf 117110136348821)) (node (lf 466969) (lf 135251071254566) (lf 466969) (lf 466969)) (lf 15638241445) (lf 107214464090164))) (node (node (node (lf 4630618117) (lf 7526974227183351070744) (lf 4630618117) (lf 4630618117)) (node (lf 51679127093270) (lf 1441819) (lf 51679127093270) (lf 51679127093270)) (node (lf 57729259986953) (lf 7674737355146901635140) (lf 57729259986953) (lf 57729259986953)) (lf 1112522164304265398)) (node (node (lf 7453250302387237781643) (lf 7895990175650529263644) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11745468587) (lf 81372987424776) (lf 11745468587) (lf 11745468587)) (lf 114912724066449) (lf 3293515)) (node (node (lf 97316511015053) (lf 100067101294636) (lf 97316511015053) (lf 97316511015053)) (node (lf 29140480991253) (lf 108861181181966) (lf 29140480991253) (lf 29140480991253)) (lf 14564368537) (lf 13087473688)) (node (node (lf 118207768879251) (lf 963870382258569270) (lf 118207768879251) (lf 118207768879251)) (node (lf 1466539) (lf 114362363281476) (lf 1466539) (lf 1466539)) (lf 16577847527) (lf 954875284275494988))) (node (node (node (lf 1543577607) (lf 7527046284777389129752) (lf 1543577607) (lf 1543577607)) (node (lf 1466531) (lf 1130504672546062372) (lf 1466531) (lf 1466531)) (lf 114912455614601) (lf 901214)) (node (node (lf 112710479093899) (lf 918820092333621276) (lf 112710479093899) (lf 112710479093899)) (node (lf 103915460010125) (lf 792723703497785352) (lf 103915460010125) (lf 103915460010125)) (lf 5973385237) (lf 3178857)) (node (node (lf 3422724115) (lf 963864884700430380) (lf 3422724115) (lf 3422724115)) (node (lf 828761849185206420) (lf 792724803814735892) (lf 828761849185206420) (lf 828761849185206420)) (lf 2056395) (lf 107212853477404)) (node (node (lf 7896026202252887867526) (lf 14362083414) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 614467) (lf 135255903092846) (lf 614467) (lf 614467)) (lf 876587) (lf 116561319559252))) (node (node (node (lf 11208417415) (lf 7822239225953552613400) (lf 11208417415) (lf 11208417415)) (node (lf 3691307015) (lf 138001998282822) (lf 3691307015) (lf 3691307015)) (lf 8560262138234951729288) (lf 3195149)) (node (node (lf 7527046286980775231620) (lf 7527082316872943042590) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 105015240155303) (lf 7969822176946659196936) (lf 105015240155303) (lf 105015240155303)) (lf 65426780905495) (lf 3178869)) (node (node (lf 83418980732527781374738436) (lf 7896125293534955274286) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 135802102669479) (lf 11812503588) (lf 135802102669479) (lf 135802102669479)) (lf 6510329936) (lf 13087637548)) (node (node (lf 119307280507029) (lf 1130531058946473992) (lf 119307280507029) (lf 119307280507029)) (node (lf 117111478853765) (lf 7969885242734605287460) (lf 117111478853765) (lf 117111478853765)) (lf 16040927409) (lf 6641539514444890226704)))) (node (node (node (node (lf 1138823) (lf 7527172381168909221904) (lf 1138823) (lf 1138823)) (node (lf 1269899) (lf 1130531059751780372) (lf 1269899) (lf 1269899)) (node (lf 8486466154191170060422) (lf 972878686393663544) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 7986896983)) (node (node (lf 900803497552822404) (lf 7526983236581629083676) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 7046897701) (lf 1130522267014070342) (lf 7046897701) (lf 7046897701)) (lf 990906280989769868) (lf 3195205)) (node (node (lf 783713206245908614) (lf 954849988864278558) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 3691421747) (lf 114358605185036) (lf 3691421747) (lf 3691421747)) (lf 53332287234073) (lf 9664225296)) (node (node (lf 7822230218758660702340) (lf 12080382004) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12416622745) (lf 13960085584) (lf 12416622745) (lf 12416622745)) (lf 7986815079) (lf 13422362659))) (node (node (node (lf 10000343173) (lf 702645111196188696) (lf 10000343173) (lf 10000343173)) (node (lf 999886538786652302) (lf 16845832248) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 57730333745221) (lf 8560226106682844512324) (lf 57730333745221) (lf 57730333745221)) (lf 16577798361)) (node (node (lf 42333143932939) (lf 7896017197248293535772) (lf 42333143932939) (lf 42333143932939)) (node (lf 15772016811) (lf 90169080578056) (lf 15772016811) (lf 15772016811)) (lf 1728595) (lf 3293523)) (node (node (lf 97316510998665) (lf 7822320301741961707564) (lf 97316510998665) (lf 97316510998665)) (node (lf 3557072917) (lf 6789140487533087719438) (lf 3557072917) (lf 3557072917)) (lf 51682550038554) (lf 83569326710808)) (node (node (lf 100615582834823) (lf 116561655005256) (lf 100615582834823) (lf 100615582834823)) (node (lf 2056347) (lf 114362497499206) (lf 2056347) (lf 2056347)) (lf 16577781927) (lf 14227767363))) (node (node (node (lf 2617368583) (lf 774702705234247704) (lf 2617368583) (lf 2617368583)) (node (lf 99517413499013) (lf 138000521805862) (lf 99517413499013) (lf 99517413499013)) (lf 128107132035269) (lf 3219847)) (node (node (lf 112709673787525) (lf 7896161312436369653788) (lf 112709673787525) (lf 112709673787525)) (node (lf 846773498580123788) (lf 792724803009429512) (lf 846773498580123788) (lf 846773498580123788)) (lf 121510330671253) (lf 3178861)) (node (node (lf 14161207443) (lf 7527091332868290822190) (lf 14161207443) (lf 14161207443)) (node (lf 31339772698647) (lf 101165136543766) (lf 31339772698647) (lf 31339772698647)) (lf 14832803997) (lf 900827138461597726)) (node (node (lf 31337759301653) (lf 1130484879457419272) (lf 31337759301653) (lf 31337759301653)) (node (lf 1663171) (lf 8560036937906308562980) (lf 1663171) (lf 1663171)) (lf 876589) (lf 6715299469142098378768))) (node (node (node (lf 1140924423) (lf 7822320290746845429784) (lf 1140924423) (lf 1140924423)) (node (lf 88859811120685952352403462) (lf 138004682637422) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 15772262603) (lf 3162383)) (node (node (lf 17043571204103) (lf 100066161770526) (lf 17043571204103) (lf 17043571204103)) (node (lf 96218744414351) (lf 7969876220142187741192) (lf 96218744414351) (lf 96218744414351)) (lf 135804116066455) (lf 3309941)) (node (node (lf 117108257235091) (lf 11677728814) (lf 117108257235091) (lf 117108257235091)) (node (lf 9076653869361651925158) (lf 114360215797796) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 942147) (lf 11678277678)) (node (node (lf 101715094446217) (lf 1130511268005314572) (lf 101715094446217) (lf 101715094446217)) (node (lf 7822338331541218279556) (lf 9076770951952484466724) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 1908945) (lf 7822131135164449013776))))) (node (node (node (node (node (lf 286725) (lf 95667175669776) (lf 286725) (lf 286725)) (node (lf 972878684850667668) (lf 138000521609230) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 12027736550504451858498) (lf 972874287676063782) (lf 12027736550504451858498) (lf 12027736550504451858498)) (lf 974963)) (node (node (lf 79791760533807327459983364) (lf 7896125281440327368728) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1035927981531652258) (lf 1130522266074546232) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 5436448837) (lf 3162391)) (node (node (lf 9961448974183116652550) (lf 7822320294045380313118) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 8781505959783715651750) (lf 7969930263337716285448) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 9076798002144061472918) (lf 3252619)) (node (node (lf 99516339658901) (lf 100067638165556) (lf 99516339658901) (lf 99516339658901)) (node (lf 1515577) (lf 11812519974) (lf 1515577) (lf 1515577)) (lf 1876163) (lf 900818886352986164))) (node (node (node (lf 1335435) (lf 116557896908816) (lf 1335435) (lf 1335435)) (node (lf 103914386137229) (lf 1130522263792844822) (lf 103914386137229) (lf 103914386137229)) (node (lf 57729259987013) (lf 972885283463430212) (lf 57729259987013) (lf 57729259987013)) (lf 13798700558169410289718)) (node (node (lf 2885787659) (lf 94568469331996) (lf 2885787659) (lf 2885787659)) (node (lf 57178363052040) (lf 1130531064315183192) (lf 57178363052040) (lf 57178363052040)) (lf 44535388905489) (lf 3211591)) (node (node (lf 44531361898505) (lf 783720899605282860) (lf 44531361898505) (lf 44531361898505)) (node (lf 12282405043) (lf 7969876222341210996748) (lf 12282405043) (lf 12282405043)) (lf 14564384981) (lf 900809545872900120)) (node (node (lf 47832447000599) (lf 7896125297933001785398) (lf 47832447000599) (lf 47832447000599)) (node (lf 1548467) (lf 108863999754296) (lf 1548467) (lf 1548467)) (lf 7449927719) (lf 109957605818435))) (node (node (node (lf 13221601413) (lf 7526983234382605828120) (lf 13221601413) (lf 13221601413)) (node (lf 303139) (lf 16846094424) (lf 303139) (lf 303139)) (node (lf 57729796874249) (lf 8560262142076933308496) (lf 57729796874249) (lf 57729796874249)) (lf 1777849)) (node (node (lf 42333143932933) (lf 819740900531290140) (lf 42333143932933) (lf 42333143932933)) (node (lf 3020201997) (lf 108860778528776) (lf 3020201997) (lf 3020201997)) (lf 16309215443) (lf 3318163)) (node (node (lf 936828446616682632) (lf 7896125292435443646508) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 103916265447589) (lf 11812372500) (lf 103916265447589) (lf 103916265447589)) (lf 1810587) (lf 918823944650850332)) (node (node (lf 118209782145171) (lf 116561923440716) (lf 118209782145171) (lf 118209782145171)) (node (lf 103915929829532) (lf 118761215164496) (lf 103915929829532) (lf 103915929829532)) (lf 1908967) (lf 786467))) (node (node (node (lf 9597689991) (lf 7895990173451506008088) (lf 9597689991) (lf 9597689991)) (node (lf 1026915284114751620) (lf 1130522264866586662) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 128107668971721) (lf 3318163)) (node (node (lf 112710479093893) (lf 7895981169550786134046) (lf 112710479093893) (lf 112710479093893)) (node (lf 61026049810447) (lf 828759097586679816) (lf 61026049810447) (lf 61026049810447)) (lf 990909030104334484) (lf 3342701)) (node (node (lf 46731190509587) (lf 7527172397661583638574) (lf 46731190509587) (lf 46731190509587)) (node (lf 252231819058266134) (lf 792723704437309462) (lf 252231819058266134) (lf 252231819058266134)) (lf 6510338079) (lf 86867861331998)) (node (node (lf 31337759285257) (lf 96766150270984) (lf 31337759285257) (lf 31337759285257)) (node (lf 97926090784102505085681668) (lf 1107982276363206692) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 7449927727) (lf 7895891089861657165840)))) (node (node (node (node (lf 548883) (lf 7527082309176361648144) (lf 548883) (lf 548883)) (node (lf 237595) (lf 1130531059349127182) (lf 237595) (lf 237595)) (node (lf 12027736550504384708614) (lf 7969822193439333613606) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 16577880275)) (node (node (lf 84122371432581) (lf 10201333784) (lf 84122371432581) (lf 84122371432581)) (node (lf 3825524773) (lf 1130512371275055172) (lf 3825524773) (lf 3825524773)) (lf 114912724082885) (lf 3326247)) (node (node (lf 96216999387271) (lf 7822338308443889827870) (lf 96216999387271) (lf 96216999387271)) (node (lf 8781505959233624260750) (lf 78074720927756) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 48934106603593) (lf 3219847)) (node (node (lf 117110136316053) (lf 7822320306140008218676) (lf 117110136316053) (lf 117110136316053)) (node (lf 466997) (lf 118758396592166) (lf 466997) (lf 466997)) (lf 1892547) (lf 954862082686738484))) (node (node (node (lf 2483101701) (lf 6346382606463792283672) (lf 2483101701) (lf 2483101701)) (node (lf 990895282651873420) (lf 11006148635) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 44535120453641) (lf 1044953872617767000) (lf 44535120453641) (lf 44535120453641)) (lf 16577781943)) (node (node (lf 13624254603) (lf 7379481341585722294300) (lf 13624254603) (lf 13624254603)) (node (lf 7181017131) (lf 1130538761970434152) (lf 7181017131) (lf 7181017131)) (lf 1513254010118275088) (lf 3342663)) (node (node (lf 43981606076424) (lf 810742497369554988) (lf 43981606076424) (lf 43981606076424)) (node (lf 16308953267) (lf 91268994875406) (lf 16308953267) (lf 16308953267)) (lf 14564384921) (lf 918841536568459288)) (node (node (lf 84023517546404981246148614) (lf 12214599734) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1564851) (lf 130854232637496) (lf 1564851) (lf 1564851)) (lf 16577798375) (lf 954875276826345507))) (node (node (node (lf 7231862348606289805445) (lf 711652310450946072) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1351843) (lf 16510050422) (lf 1351843) (lf 1351843)) (lf 128106595147973) (lf 2056427)) (node (node (lf 95117487743115) (lf 7896107269240841109532) (lf 95117487743115) (lf 95117487743115)) (node (lf 103915728511141) (lf 130851011411976) (lf 103915728511141) (lf 103915728511141)) (lf 5973385299) (lf 3260771)) (node (node (lf 936845489248239752) (lf 11543511084) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 6936804533563976614036) (lf 127553281785876) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 1826971) (lf 954848888546943004)) (node (node (lf 118209782145159) (lf 954875277631717452) (lf 118209782145159) (lf 118209782145159)) (node (lf 105015575691422) (lf 135254426697816) (lf 105015575691422) (lf 105015575691422)) (lf 15638241481) (lf 963886874261880867))) (node (node (node (lf 10134610055) (lf 7379517368183718068248) (lf 10134610055) (lf 10134610055)) (node (lf 3691372583) (lf 101166881374235) (lf 3691372583) (lf 3691372583)) (lf 8560262142083443769540) (lf 3211529)) (node (node (lf 7526974222789667537028) (lf 7822203200455068467230) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 60476293988366) (lf 972874285662797832) (lf 60476293988366) (lf 60476293988366)) (lf 65426915254343) (lf 3260783)) (node (node (lf 46732801155093) (lf 900815589428756526) (lf 46732801155093) (lf 46732801155093)) (node (lf 105015777091751) (lf 792724803948953622) (lf 105015777091751) (lf 105015777091751)) (lf 14967038111) (lf 918841537910636588)) (node (node (lf 396347555212083208) (lf 1130512367248523272) (lf 396347555212083208) (lf 396347555212083208)) (node (lf 117111747322053) (lf 7305793448880598712356) (lf 117111747322053) (lf 117111747322053)) (lf 131407344877742) (lf 85771570872336)))) (node (node (node (node (lf 1204357) (lf 100065222246416) (lf 1204357) (lf 1204357)) (node (lf 1286299) (lf 1130504671472320532) (lf 1286299) (lf 1286299)) (node (lf 1035945575462789314) (lf 882806693846089784) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 696373)) (node (node (lf 684626317392527492) (lf 6346391615862070296604) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 7046897703) (lf 1130534361507938372) (lf 7046897703) (lf 7046897703)) (lf 990906280989769924) (lf 3277107)) (node (node (lf 711647915559436422) (lf 117658348077086) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 11879686289) (lf 101164465455116) (lf 11879686289) (lf 11879686289)) (lf 53332287332425) (lf 774698305241579536)) (node (node (lf 117110136283269) (lf 918833286473154612) (lf 117110136283269) (lf 117110136283269)) (node (lf 101717107974297) (lf 12349472824) (lf 101717107974297) (lf 101717107974297)) (lf 15369543845) (lf 12215148598))) (node (node (node (lf 4630683653) (lf 85772107743256) (lf 4630683653) (lf 4630683653)) (node (lf 51679127093262) (lf 1441947) (lf 51679127093262) (lf 51679127093262)) (node (lf 48933703852101) (lf 7969885260326791331908) (lf 48933703852101) (lf 48933703852101)) (lf 2023657)) (node (node (lf 1155085) (lf 783712103512260636) (lf 1155085) (lf 1155085)) (node (lf 11611234443) (lf 82472499068936) (lf 11611234443) (lf 11611234443)) (lf 14027432081) (lf 3178833)) (node (node (lf 114908697059469) (lf 7822239236948668891180) (lf 114908697059469) (lf 114908697059469)) (node (lf 3557187605) (lf 114358739402766) (lf 3557187605) (lf 3557187605)) (lf 14564270233) (lf 954846689523949592)) (node (node (lf 87421443301511) (lf 112163608428616) (lf 87421443301511) (lf 87421443301511)) (node (lf 2056371) (lf 118760409858116) (lf 2056371) (lf 2056371)) (lf 16040911047) (lf 963882476215304227))) (node (node (node (lf 2617319431) (lf 94568200896536) (lf 2617319431) (lf 2617319431)) (node (lf 1351717) (lf 891802896575283236) (lf 1351717) (lf 1351717)) (lf 119310502125705) (lf 3162371)) (node (node (lf 112711552835723) (lf 116558702215196) (lf 112711552835723) (lf 112711552835723)) (node (lf 6936768500368374268044) (lf 6789140484234552836104) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 5704818709) (lf 3211625)) (node (node (lf 10134659219) (lf 98967723868206) (lf 10134659219) (lf 10134659219)) (node (lf 846776247694688404) (lf 6789149498030877360148) (lf 846776247694688404) (lf 846776247694688404)) (lf 1663131) (lf 774706001822973982)) (node (node (lf 7896026205551422750854) (lf 963886874932985940) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 680003) (lf 792724804888477732) (lf 680003) (lf 680003)) (lf 16040943819) (lf 5756068777307456864272))) (node (node (node (lf 13355901063) (lf 7896026202248525037592) (lf 13355901063) (lf 13355901063)) (node (lf 6912663591) (lf 138002669371472) (lf 6912663591) (lf 6912663591)) (lf 8560262142083443769480) (lf 3244301)) (node (node (lf 7527046286980976582788) (lf 98966650126366) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 97318524477583) (lf 8560117987306438590472) (lf 97318524477583) (lf 97318524477583)) (lf 135804250415303) (lf 3195253)) (node (node (lf 83418980840614172431630340) (lf 918829987938271278) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 100617327796375) (lf 101166076067876) (lf 100617327796375) (lf 100617327796375)) (lf 6510280784) (lf 954857684640227372)) (node (node (lf 101715094462601) (lf 1130534357481406472) (lf 101715094462601) (lf 101715094462601)) (node (lf 125908377247941) (lf 8560181053094384680996) (lf 125908377247941) (lf 125908377247941)) (lf 1958097) (lf 6715326490739862650896)))) (node (node (node (node (lf 1204359) (lf 109960827043856) (lf 1204359) (lf 1204359)) (node (lf 1286173) (lf 16845553686) (lf 1286173) (lf 1286173)) (node (lf 1035945575395639430) (lf 1044936280431722552) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 7986896951)) (node (node (lf 900803498022609030) (lf 86871887822876) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 7046733833) (lf 1130531063107223622) (lf 7046733833) (lf 7046733833)) (lf 990904631520952460) (lf 3227973)) (node (node (lf 783713206178758790) (lf 963857188119035934) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 3557187603) (lf 127552744914956) (lf 3557187603) (lf 3557187603)) (lf 12691792317210438565912) (lf 954870333050617872)) (node (node (lf 1237015) (lf 7896161325630509187124) (lf 1237015) (lf 1237015)) (node (lf 101717040857240) (lf 14496956504) (lf 101717040857240) (lf 101717040857240)) (lf 7047274567) (lf 13423108168))) (node (node (node (lf 11074084997) (lf 6346391613663047041048) (lf 11074084997) (lf 11074084997)) (node (lf 999903581552459926) (lf 13153894427) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 48933166948361) (lf 8560262135479863541828) (lf 48933166948361) (lf 48933166948361)) (lf 16577798329)) (node (node (lf 24740957921293) (lf 810733701276532764) (lf 24740957921293) (lf 24740957921293)) (node (lf 8633859947400709554314) (lf 91268592222216) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 102158438002440724053245970) (lf 3178841)) (node (node (lf 114908697043081) (lf 7896107278036934131756) (lf 114908697043081) (lf 114908697043081)) (node (lf 252230719546621972) (lf 7231862345302922264590) (lf 252230719546621972) (lf 252230719546621972)) (lf 1827037) (lf 107212585041944)) (node (node (lf 118207768879239) (lf 117661166649416) (lf 118207768879239) (lf 118207768879239)) (node (lf 9224227824150015983770) (lf 118760544075846) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 15503777959) (lf 14228676692))) (node (node (node (lf 4764852231) (lf 7379481339386699038744) (lf 4764852231) (lf 4764852231)) (node (lf 125906229502117) (lf 1130504672680280102) (lf 125906229502117) (lf 125906229502117)) (lf 114912455598217) (lf 3227907)) (node (node (lf 95118293082253) (lf 954848889352650780) (lf 95118293082253) (lf 95118293082253)) (node (lf 846771849111306380) (lf 6789149491433807593480) (lf 846771849111306380) (lf 846771849111306380)) (lf 990910679573217476) (lf 3195245)) (node (node (lf 7748434236364146507923) (lf 100067235512366) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 65424767508503) (lf 108861718052886) (lf 65424767508503) (lf 65424767508503)) (lf 14832738461) (lf 918841536971112478)) (node (node (lf 48929945346069) (lf 1130485978969063432) (lf 48929945346069) (lf 48929945346069)) (node (lf 1728707) (lf 828759099465728036) (lf 1728707) (lf 1728707)) (lf 630829) (lf 7379382255796850196496))) (node (node (node (lf 1677860873) (lf 7896107267041817853976) (lf 1677860873) (lf 1677860873)) (node (lf 100617059360903) (lf 138005219508342) (lf 100617059360903) (lf 100617059360903)) (lf 13758980235) (lf 3244303)) (node (node (lf 25840603766799) (lf 7822239229252087496734) (lf 25840603766799) (lf 25840603766799)) (node (lf 131403384971431) (lf 8560172030501967134728) (lf 131403384971431) (lf 131403384971431)) (lf 9076798002144061571270) (lf 3342709)) (node (node (lf 99516339626131) (lf 7896161322331974303790) (lf 99516339626131) (lf 99516339626131)) (node (lf 9076653869361651925142) (lf 118758262374436) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 13060808272824844697634) (lf 95663954444323)) (node (node (lf 119307280490633) (lf 972862741059141644) (lf 119307280490633) (lf 119307280490633)) (node (lf 8412634141899923931268) (lf 828759099599945766) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 1908913) (lf 94567664025616))))) (node (node (node (node (node (lf 548871) (lf 7822203192758487072784) (lf 548871) (lf 548871)) (node (lf 7969822186296669536392) (lf 1130511268139532302) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12027664485213765386246) (lf 1044931881714122790) (lf 12027664485213765386246) (lf 12027664485213765386246)) (lf 942131)) (node (node (lf 84122371432583) (lf 918817893310365720) (lf 84122371432583) (lf 84122371432583)) (node (lf 1035923583015338118) (lf 1130531062167699512) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 44535388872717) (lf 3277079)) (node (node (lf 87420906365067) (lf 7896107270340352737310) (lf 87420906365067) (lf 87420906365067)) (node (lf 8781442908838841073806) (lf 8560226073697495678984) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 9076798001593970114710) (lf 3277175)) (node (node (lf 117108525703317) (lf 819754094670823476) (lf 117108525703317) (lf 117108525703317)) (node (lf 466999) (lf 101166210285606) (lf 466999) (lf 466999)) (lf 1876131) (lf 918833290969448500))) (node (node (node (lf 7158066364012550996100) (lf 117657408552976) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 846763051944411276) (lf 1130531059885998102) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 40136939708425) (lf 972886382975057990) (lf 40136939708425) (lf 40136939708425)) (lf 16577880279)) (node (node (lf 2885804043) (lf 7895981168451274506268) (lf 2885804043) (lf 2885804043)) (node (lf 1400875) (lf 1130534362850115672) (lf 1400875) (lf 1400875)) (lf 53331750395921) (lf 3227975)) (node (node (lf 44531361882121) (lf 7379508371979579588652) (lf 44531361882121) (lf 44531361882121)) (node (lf 12148170899) (lf 7969930265536739541004) (lf 12148170899) (lf 12148170899)) (lf 119311441764505) (lf 900803493190197272)) (node (node (lf 30238650327059) (lf 918834385984782390) (lf 30238650327059) (lf 30238650327059)) (node (lf 1548459) (lf 114361557975096) (lf 1548459) (lf 1548459)) (lf 7986798663) (lf 109964249792584))) (node (node (node (lf 11074183301) (lf 86871619387416) (lf 11074183301) (lf 11074183301)) (node (lf 319523) (lf 15570108443) (lf 319523) (lf 319523)) (node (lf 57730333745161) (lf 9076843038133824847960) (lf 57730333745161) (lf 57730333745161)) (lf 15638143161)) (node (node (lf 42334217805837) (lf 7527172387765978988572) (lf 42334217805837) (lf 42334217805837)) (node (lf 24741830492172) (lf 114358336749576) (lf 24741830492172) (lf 24741830492172)) (lf 14430134419) (lf 3162467)) (node (node (lf 7674638247921714299016) (lf 918828888426643500) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 103916265447573) (lf 107762072190996) (lf 103916265447573) (lf 103916265447573)) (lf 1827027) (lf 10469269532)) (node (node (lf 100615985488007) (lf 117661435084876) (lf 100615985488007) (lf 100615985488007)) (node (lf 12819292335) (lf 127557308317776) (lf 12819292335) (lf 12819292335)) (lf 15638257865) (lf 1335392))) (node (node (node (lf 10134560903) (lf 783709904489005080) (lf 10134560903) (lf 10134560903)) (node (lf 1026919682161262724) (lf 1130531060959739942) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 119311039013001) (lf 3326211)) (node (node (lf 112711552835717) (lf 774706003769131038) (lf 112711552835717) (lf 112711552835717)) (node (lf 61026049777679) (lf 882802293115224072) (lf 61026049777679) (lf 61026049777679)) (lf 990910679573102740) (lf 3162479)) (node (node (lf 15944596496389) (lf 109962840309806) (lf 15944596496389) (lf 15944596496389)) (node (lf 531455546046693414) (lf 7305649325995941199894) (lf 531455546046693414) (lf 531455546046693414)) (lf 778327) (lf 89620801650718)) (node (node (lf 48929945329673) (lf 138000521560072) (lf 48929945329673) (lf 48929945329673)) (node (lf 11953832472922519257092) (lf 7305739405685070168100) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 1648378493627318318) (lf 6346382602065745772560)))) (node (node (node (node (lf 77978150488493595035746308) (lf 98965710602256) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 253979) (lf 1130485979774369812) (lf 253979) (lf 253979)) (node (lf 127008023060679) (lf 8560118003799113007142) (lf 127008023060679) (lf 127008023060679)) (lf 1126035163082014898)) (node (node (lf 110510650499205) (lf 7896161310237346398232) (lf 110510650499205) (lf 110510650499205)) (node (lf 2617548809) (lf 1130517868833275972) (lf 2617548809) (lf 2617548809)) (lf 112713566560397) (lf 3162411)) (node (node (lf 96217938927759) (lf 7896125284738862252062) (lf 96217938927759) (lf 96217938927759)) (node (lf 97318524526737) (lf 90169349013516) (lf 97318524526737) (lf 97318524526737)) (lf 48934106603545) (lf 1335363)) (node (node (lf 99516339626117) (lf 7896107282434980642868) (lf 99516339626117) (lf 99516339626117)) (node (lf 3825639449) (lf 127554489745446) (lf 3825639449) (lf 3825639449)) (lf 8929278100447367282850) (lf 963877534721294388))) (node (node (node (lf 4630585349) (lf 6715317487938654404632) (lf 4630585349) (lf 4630585349)) (node (lf 8117414155484147122316) (lf 16845668388) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 57730333745223) (lf 7305793459875714990136) (lf 57730333745223) (lf 57730333745223)) (lf 16577650871)) (node (node (lf 11476787339) (lf 95667980976156) (lf 11476787339) (lf 11476787339)) (node (lf 7181033515) (lf 76974940848136) (lf 7181033515) (lf 7181033515)) (lf 1513262256791060496) (lf 3162443)) (node (node (lf 43981606060040) (lf 7379517379178834346028) (lf 43981606060040) (lf 43981606060040)) (node (lf 16308920467) (lf 11812323342) (lf 16308920467) (lf 16308920467)) (lf 14564368585) (lf 10200834072)) (node (node (lf 87421443301523) (lf 7896161326730020814902) (lf 87421443301523) (lf 87421443301523)) (node (lf 1564843) (lf 135252279214136) (lf 1564843) (lf 1564843)) (lf 15638257863) (lf 954875282128011340))) (node (node (node (lf 1105927) (lf 6715389545532692463640) (lf 1105927) (lf 1105927)) (node (lf 1368227) (lf 16846340214) (lf 1368227) (lf 1368227)) (lf 110514274869385) (lf 966766)) (node (node (lf 112709673787531) (lf 112160655638556) (lf 112709673787531) (lf 112709673787531)) (node (lf 97318390243469) (lf 135249057988616) (lf 97318390243469) (lf 97318390243469)) (lf 5973385285) (lf 3309923)) (node (node (lf 1204243) (lf 7896161321232462676012) (lf 1204243) (lf 1204243)) (node (lf 846777897163571364) (lf 135249863294996) (lf 846777897163571364) (lf 846777897163571364)) (lf 1728715) (lf 954870333855924252)) (node (node (lf 6715326495144419672198) (lf 117661971955796) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 565315) (lf 130857453863016) (lf 565315) (lf 565315)) (lf 1908937) (lf 963886881576763476))) (node (node (node (lf 11208351879) (lf 7527091320773662916632) (lf 11208351879) (lf 11208351879)) (node (lf 3154436103) (lf 138001058758712) (lf 3154436103) (lf 3154436103)) (lf 7969930299079227113608) (lf 3326217)) (node (node (lf 7527046280383705464964) (lf 7895990176750040891422) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 97318524510375) (lf 1044931879700856840) (lf 97318524510375) (lf 97318524510375)) (lf 48934106488855) (lf 3285391)) (node (node (lf 29139004465157) (lf 112161863598126) (lf 29139004465157) (lf 29139004465157)) (node (lf 135802505339063) (lf 8560262110191096102934) (lf 135802505339063) (lf 135802505339063)) (lf 53332622901328) (lf 11543085091)) (node (node (lf 396347555212066824) (lf 1130517864806744072) (lf 396347555212066824) (lf 396347555212066824)) (node (lf 125907840344261) (lf 7969876235535350530084) (lf 125907840344261) (lf 125907840344261)) (lf 1958121) (lf 6346391609265000529936)))) (node (node (node (node (lf 1335429) (lf 7822239221555506102288) (lf 1335429) (lf 1335429)) (node (lf 1302683) (lf 1130511268542185492) (lf 1302683) (lf 1302683)) (node (lf 963880284776317062) (lf 891813893100847160) (lf 963880284776317062) (lf 963880284776317062)) (lf 204516813865012)) (node (node (lf 7379382255801213173892) (lf 6420178592157042720796) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 7046750217) (lf 1130538759554515012) (lf 7046750217) (lf 7046750217)) (lf 8117504253868195217548) (lf 3350935)) (node (node (lf 783705509597364358) (lf 10603986974) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 97318457409680) (lf 107761535320076) (lf 97318457409680) (lf 97318457409680)) (lf 53332287332377) (lf 9663963152)) (node (node (lf 6641530511650192507012) (lf 116560312827956) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12416639157) (lf 13154779204) (lf 12416639157) (lf 12416639157)) (lf 1892455) (lf 100062001020963))) (node (node (node (lf 4630814725) (lf 7822122132363240767512) (lf 4630814725) (lf 4630814725)) (node (lf 105014031999119) (lf 2056368) (lf 105014031999119) (lf 105014031999119)) (node (lf 57729796874309) (lf 8560181070686570725444) (lf 57729796874309) (lf 57729796874309)) (lf 2023641)) (node (node (lf 15944059559947) (lf 7527082315773431414812) (lf 15944059559947) (lf 15944059559947)) (node (lf 15772000427) (lf 792716006916276232) (lf 15772000427) (lf 15772000427)) (lf 14027399313) (lf 3211601)) (node (node (lf 97316511015049) (lf 819749696624312364) (lf 97316511015049) (lf 97316511015049)) (node (lf 3825639461) (lf 127552879132686) (lf 3825639461) (lf 3825639461)) (lf 977398781112287384) (lf 83569326448664)) (node (node (lf 100615985504407) (lf 7822338331533634011208) (lf 100615985504407) (lf 100615985504407)) (node (lf 1400987) (lf 127556503011396) (lf 1400987) (lf 1400987)) (lf 16040911015) (lf 112163273048140))) (node (node (node (lf 4764803079) (lf 7822194189957278826520) (lf 4764803079) (lf 4764803079)) (node (lf 3557138469) (lf 1130512369127571492) (lf 3557138469) (lf 3557138469)) (lf 128106595147913) (lf 3187075)) (node (node (lf 86321394720901) (lf 117658213859356) (lf 86321394720901) (lf 86321394720901)) (node (lf 846773498580123812) (lf 7969732104954111623176) (lf 846773498580123812) (lf 846773498580123812)) (lf 117112149942421) (lf 3228009)) (node (node (lf 12013707411) (lf 810743596881182766) (lf 12013707411) (lf 12013707411)) (node (lf 846777897163456660) (lf 90170020102166) (lf 846777897163456660) (lf 846777897163456660)) (lf 9224371956932425629850) (lf 783713199668355102)) (node (node (lf 1253401) (lf 1130480481410842632) (lf 1253401) (lf 1253401)) (node (lf 1614019) (lf 6789149506826970382372) (lf 1614019) (lf 1614019)) (lf 1126030764498567338) (lf 5829855753602429288464))) (node (node (node (lf 13356032135) (lf 819738701508034584) (lf 13356032135) (lf 13356032135)) (node (lf 30239724199943) (lf 138003206242392) (lf 30239724199943) (lf 30239724199943)) (lf 8560262142083443753096) (lf 3260685)) (node (node (lf 1171471) (lf 810734800788160542) (lf 1171471) (lf 1171471)) (node (lf 131403519221927) (lf 7305793433487435923464) (lf 131403519221927) (lf 131403519221927)) (lf 119311441649815) (lf 3228021)) (node (node (lf 86321931657363) (lf 116559910174766) (lf 86321931657363) (lf 86321931657363)) (node (lf 135801968320663) (lf 107763145932836) (lf 135801968320663) (lf 135801968320663)) (lf 843811) (lf 94564442800163)) (node (node (lf 119307280507017) (lf 1130538755527983112) (lf 119307280507017) (lf 119307280507017)) (node (lf 117111747289221) (lf 9076689887159191650340) (lf 117111747289221) (lf 117111747289221)) (lf 1958065) (lf 7526983229984559317008)))) (node (node (node (node (lf 1335431) (lf 7822320286348798918672) (lf 1335431) (lf 1335431)) (node (lf 15944663597068) (lf 138000521674774) (lf 15944663597068) (lf 15944663597068)) (node (lf 1646665) (lf 1071957878195994680) (lf 1646665) (lf 1646665)) (lf 7986798679)) (node (node (lf 900803498022609028) (lf 7895918118056491204636) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 7046897673) (lf 1130522267685158992) (lf 7046897673) (lf 7046897673)) (lf 990906280989720716) (lf 3260741)) (node (node (lf 1187857) (lf 95669054717996) (lf 1187857) (lf 1187857)) (node (lf 7717953587) (lf 135249326424076) (lf 7717953587) (lf 7717953587)) (lf 12691760790363645214744) (lf 963877532305375248)) (node (node (lf 17044108140563) (lf 109963377180726) (lf 17044108140563) (lf 17044108140563)) (node (lf 417835) (lf 15570698344) (lf 417835) (lf 417835)) (lf 7047274535) (lf 13423370312))) (node (node (node (lf 13221568645) (lf 6641539518842936737816) (lf 13221568645) (lf 13221568645)) (node (lf 999903581552459918) (lf 16845930564) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 57729259970569) (lf 7969930297422576746566) (lf 57729259970569) (lf 57729259970569)) (lf 16577667257)) (node (node (lf 42333143965709) (lf 7527091322972686172188) (lf 42333143965709) (lf 42333143965709)) (node (lf 1417261) (lf 11812274184) (lf 1417261) (lf 1417261)) (lf 14430150867) (lf 3211609)) (node (node (lf 114910844559501) (lf 900814489917128748) (lf 114910844559501) (lf 114910844559501)) (node (lf 101716973740197) (lf 972874286065451022) (lf 101716973740197) (lf 101716973740197)) (lf 1810643) (lf 810737553593761820)) (node (node (lf 118209782161559) (lf 13422559304) (lf 118209782161559) (lf 118209782161559)) (node (lf 12685058221) (lf 127556637229126) (lf 12685058221) (lf 12685058221)) (lf 9076870068535266164902) (lf 14362001443))) (node (node (node (lf 2617434119) (lf 7527055291976643887128) (lf 2617434119) (lf 2617434119)) (node (lf 125906229436549) (lf 1130511269750145062) (lf 125906229436549) (lf 125906229436549)) (lf 128107668906181) (lf 3260675)) (node (node (lf 112710479126669) (lf 963856088607408156) (lf 112710479126669) (lf 112710479126669)) (node (lf 846773498580074636) (lf 7674593206973476683784) (lf 846773498580074636) (lf 846773498580074636)) (lf 8117540287063797563540) (lf 3244397)) (node (node (lf 1220629) (lf 7822239238048180518958) (lf 1220629) (lf 1220629)) (node (lf 65424633258023) (lf 118757322850326) (lf 65424633258023) (lf 65424633258023)) (lf 1826911) (lf 10603749406)) (node (node (lf 31337759301641) (lf 10402988040) (lf 31337759301641) (lf 31337759301641)) (node (lf 1613893) (lf 891809494249029668) (lf 1613893) (lf 1613893)) (lf 200118230417452) (lf 7526956208386795044880))) (node (node (node (lf 40133852274697) (lf 900803494800850968) (lf 40133852274697) (lf 40133852274697)) (node (lf 127005875364007) (lf 1130511270958104632) (lf 127005875364007) (lf 127005875364007)) (lf 1679437) (lf 3326223)) (node (node (lf 25840603750411) (lf 819742000042917918) (lf 25840603750411) (lf 25840603750411)) (node (lf 131403384971407) (lf 7674737322161552801800) (lf 131403384971407) (lf 131403384971407)) (lf 8191327264458147414166) (lf 3162487)) (node (node (lf 117108525670547) (lf 954858784957300782) (lf 117108525670547) (lf 117108525670547)) (node (lf 9076626847213796245654) (lf 127554355527716) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 1892581) (lf 95668451147822)) (node (node (lf 119309428007049) (lf 1130522263121756172) (lf 119309428007049) (lf 119309428007049)) (node (lf 8412670170696942895236) (lf 882802295128490022) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 15638077617) (lf 7822194185559232315408))))) (node (node (node (node (node (lf 548875) (lf 6715425569931664982032) (lf 548875) (lf 548875)) (node (lf 972878684850667656) (lf 1130517865209397262) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 12027736542807803314182) (lf 1107982276497424422) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 7986896979)) (node (node (lf 110510650499207) (lf 116558433779736) (lf 110510650499207) (lf 110510650499207)) (node (lf 1035927981061849222) (lf 1130534360702631992) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 5436448781) (lf 3326231)) (node (node (lf 96216999387275) (lf 900806793335734302) (lf 96216999387275) (lf 96216999387275)) (node (lf 8781505959783715651726) (lf 8560262102494514708488) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 1777753) (lf 3342711)) (node (node (lf 99516071190661) (lf 7527172400960118521908) (lf 99516071190661) (lf 99516071190661)) (node (lf 3825655833) (lf 108862791794726) (lf 3825655833) (lf 3825655833)) (lf 1925351) (lf 918833285130903604))) (node (node (node (lf 872488965) (lf 9664462864) (lf 872488965) (lf 872488965)) (node (lf 990878240020267148) (lf 1130534358420930582) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 48933703852103) (lf 1044943977013116998) (lf 48933703852103) (lf 48933703852103)) (lf 16577880247)) (node (node (lf 5033287691) (lf 774704904257503260) (lf 5033287691) (lf 5033287691)) (node (lf 3154485291) (lf 1130538760896692312) (lf 3154485291) (lf 3154485291)) (lf 53331750363153) (lf 3260743)) (node (node (lf 9346788458504) (lf 7527082324569524437036) (lf 9346788458504) (lf 9346788458504)) (node (lf 16308936883) (lf 6051198666989325418510) (lf 16308936883) (lf 16308936883)) (lf 14564384969) (lf 918817891967852568)) (node (node (lf 47830836371475) (lf 116560447045686) (lf 47830836371475) (lf 47830836371475)) (node (lf 1548443) (lf 118759604551736) (lf 1548443) (lf 1548443)) (lf 6912794663) (lf 13690830883))) (node (node (node (lf 13221666949) (lf 7822131139562495524888) (lf 13221666949) (lf 13221666949)) (node (lf 352291) (lf 16846225512) (lf 352291) (lf 352291)) (lf 3246987285079943315464) (lf 135255501242552)) (node (node (lf 81000834017446539126980612) (lf 109961632350236) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 97318390292645) (lf 118756383326216) (lf 97318390292645) (lf 97318390292645)) (lf 16309182611) (lf 3195235)) (node (node (lf 936845489248256140) (lf 116559775957036) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 101716973625493) (lf 108861583835156) (lf 101716973625493) (lf 101716973625493)) (lf 1827019) (lf 10469531676)) (node (node (lf 118208171532423) (lf 13690994764) (lf 118208171532423) (lf 118208171532423)) (node (lf 12819292319) (lf 135253889826896) (lf 12819292319) (lf 12819292319)) (lf 15638257865) (lf 786499))) (node (node (node (lf 11208302727) (lf 98966247473176) (lf 11208302727) (lf 11208302727)) (node (lf 8412526040113556504708) (lf 1130534359494672422) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 128107132035209) (lf 3350935)) (node (node (lf 112711552966797) (lf 6715398556030482104350) (lf 112711552966797) (lf 112711552966797)) (node (lf 25841342136334) (lf 891809492369981448) (lf 25841342136334) (lf 25841342136334)) (lf 1761367) (lf 3211631)) (node (node (lf 29139004497941) (lf 7822320302841473335342) (lf 29139004497941) (lf 29139004497941)) (node (lf 101717107957927) (lf 7969732112650693017622) (lf 101717107957927) (lf 101717107957927)) (lf 6376054815) (lf 86867861594142)) (node (node (lf 48932092846089) (lf 1130504670667014152) (lf 48932092846089) (lf 48932092846089)) (node (lf 11953868501719538221060) (lf 7969822192339821985828) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 16040943791) (lf 6715317483540607893520)))) (node (node (node (node (lf 1106053) (lf 7822230214356251344912) (lf 1106053) (lf 1106053)) (node (lf 221203) (lf 9932333076) (lf 221203) (lf 221203)) (node (lf 118210990497927) (lf 8781478932684030279718) (lf 118210990497927) (lf 118210990497927)) (lf 942165)) (node (node (lf 110511187370117) (lf 954846690329395224) (lf 110511187370117) (lf 110511187370117)) (node (lf 7046750245) (lf 1130522266879852612) (lf 7046750245) (lf 7046750245)) (lf 114912724033677) (lf 3244331)) (node (node (lf 96217938911371) (lf 918821191845249054) (lf 96217938911371) (lf 96217938911371)) (node (lf 11879702701) (lf 91268860657676) (lf 11879702701) (lf 11879702701)) (lf 53332287348809) (lf 878288798419763216)) (node (node (lf 117108525670533) (lf 112162266251316) (lf 117108525670533) (lf 117108525670533)) (node (lf 3825639449) (lf 130853024677926) (lf 3825639449) (lf 3825639449)) (lf 15638241477) (lf 98962489376803))) (node (node (node (lf 1409392645) (lf 7379400274593406222360) (lf 1409392645) (lf 1409392645)) (node (lf 1302559) (lf 16845684774) (lf 1302559) (lf 1302559)) (node (lf 48933166964745) (lf 8560181064089500958776) (lf 48933166964745) (lf 48933166964745)) (lf 135805995245751)) (node (node (lf 13624270987) (lf 7822203199355556839452) (lf 13624270987) (lf 13624270987)) (node (lf 90068884478223274941366282) (lf 78074452492296) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 14027432137) (lf 3195211)) (node (node (lf 79724190736521) (lf 7527091331768779194412) (lf 79724190736521) (lf 79724190736521)) (node (lf 1482805) (lf 101164599672846) (lf 1482805) (lf 1482805)) (lf 119311307448473) (lf 10201096216)) (node (node (lf 100615582834835) (lf 954863183003811894) (lf 100615582834835) (lf 100615582834835)) (node (lf 2056383) (lf 108864805060676) (lf 2056383) (lf 2056383)) (lf 15638257831) (lf 954875276826345539))) (node (node (node (lf 1006706695) (lf 7379472332187444281368) (lf 1006706695) (lf 1006706695)) (node (lf 1400995) (lf 138000521789476) (lf 1400995) (lf 1400995)) (lf 128107132035271) (lf 966750)) (node (node (lf 95118293049483) (lf 7896125283639350624284) (lf 95118293049483) (lf 95118293049483)) (node (lf 103915728511117) (lf 6125057697579801018376) (lf 103915728511117) (lf 103915728511117)) (lf 48933972254741) (lf 3342691)) (node (node (lf 1543675923) (lf 954857685445673004) (lf 1543675923) (lf 1543675923)) (node (lf 846777897163571348) (lf 792723704303091732) (lf 846777897163571348) (lf 846777897163571348)) (lf 2056403) (lf 963877533110681628)) (node (node (lf 7895918115861830975622) (lf 14227865684) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 581699) (lf 135255500439656) (lf 581699) (lf 581699)) (lf 909419) (lf 116554675683363))) (node (node (node (lf 13355835527) (lf 100065759117336) (lf 13355835527) (lf 13355835527)) (node (lf 6912598055) (lf 138001864065092) (lf 6912598055) (lf 6912598055)) (lf 8560226109437932765320) (lf 3178765)) (node (node (lf 7527046286980976582794) (lf 783713203023888414) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 97318524510351) (lf 1107982274484158472) (lf 97318524510351) (lf 97318524510351)) (lf 65426915254295) (lf 3342703)) (node (node (lf 46732801187861) (lf 7822338317239982850094) (lf 46732801187861) (lf 46732801187861)) (node (lf 101717107859607) (lf 91270471270436) (lf 101717107859607) (lf 101717107859607)) (lf 6510329944) (lf 11544059948)) (node (node (lf 84122774184073) (lf 1130522262853320712) (lf 84122774184073) (lf 84122774184073)) (node (lf 112713432342661) (lf 8560172045895129923620) (lf 112713432342661) (lf 112713432342661)) (lf 16040927441) (lf 6420178585559972954128)))) (node (node (node (node (lf 1597573) (lf 819734303461523472) (lf 1597573) (lf 1597573)) (node (lf 1269907) (lf 1130522263658627092) (lf 1269907) (lf 1269907)) (node (lf 1035937878814244998) (lf 936849889374634040) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 2023543)) (node (node (lf 900799099506311300) (lf 7379409283991684235292) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 3825508361) (lf 1130517868967493702) (lf 3825508361) (lf 3825508361)) (lf 936861435992506508) (lf 3178821)) (node (node (lf 783713206245908618) (lf 7896161313535881281566) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 1466419) (lf 108861046964236) (lf 1466419) (lf 1466419)) (lf 48933972287513) (lf 10939924496)) (node (node (lf 7822122132367603810436) (lf 117659824472116) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12416639129) (lf 13288996934) (lf 12416639129) (lf 12416639129)) (lf 7449944167) (lf 107214598307894))) (node (node (node (lf 9463472261) (lf 7895909108658213191704) (lf 9463472261) (lf 9463472261)) (node (lf 855771350710796430) (lf 12348489755) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 44535120437257) (lf 7969930296323065118788) (lf 44535120437257) (lf 44535120437257)) (lf 2023609)) (node (node (lf 24740957888523) (lf 98966515908636) (lf 24740957888523) (lf 24740957888523)) (node (lf 11745452171) (lf 7969669054559328321544) (lf 11745452171) (lf 11745452171)) (lf 114912656949392) (lf 3244369)) (node (node (lf 114908697059465) (lf 109962706092076) (lf 114908697059465) (lf 114908697059465)) (node (lf 3825639445) (lf 135249460641806) (lf 3825639445) (lf 3825639445)) (lf 778267) (lf 89620398997528)) (node (node (lf 118208171548823) (lf 7896125307828606435400) (lf 118208171548823) (lf 118208171548823)) (node (lf 2056363) (lf 135253084520516) (lf 2056363) (lf 2056363)) (lf 16577781959) (lf 14227767331))) (node (node (node (lf 1543626759) (lf 7895981166252251250712) (lf 1543626759) (lf 1543626759)) (node (lf 29140078338053) (lf 96768163627035) (lf 29140078338053) (lf 29140078338053)) (lf 119311039013061) (lf 3195139)) (node (node (lf 95117487743109) (lf 10469769244) (lf 95117487743109) (lf 95117487743109)) (node (lf 792728653582860428) (lf 8560027915313891016712) (lf 792728653582860428) (lf 792728653582860428)) (lf 119311307415701) (lf 3309929)) (node (node (lf 12013723795) (lf 7379517380278345973806) (lf 12013723795) (lf 12013723795)) (node (lf 1499191) (lf 11812388886) (lf 1499191) (lf 1499191)) (lf 14832804045) (lf 900806791724818462)) (node (node (lf 13745439023113) (lf 1130481580922486792) (lf 13745439023113) (lf 13745439023113)) (node (lf 1630403) (lf 7969741127546529169444) (lf 1630403) (lf 1630403)) (lf 876621) (lf 6346364587667236257808))) (node (node (node (lf 1122313) (lf 109961363914776) (lf 1122313) (lf 1122313)) (node (lf 56628540203047) (lf 138004279984232) (lf 56628540203047) (lf 56628540203047)) (lf 12175328511995280900106) (lf 3293453)) (node (node (lf 17043571204107) (lf 7527091324072197799966) (lf 17043571204107) (lf 17043571204107)) (node (lf 131403519221903) (lf 7674728314962298044424) (lf 131403519221903) (lf 131403519221903)) (lf 122609976533143) (lf 3277173)) (node (node (lf 99516071190675) (lf 117659421818926) (lf 99516071190675) (lf 99516071190675)) (node (lf 7010591510958326464662) (lf 108862657576996) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 942187) (lf 900815587817930787)) (node (node (lf 119309428007063) (lf 138000521592844) (lf 119309428007063) (lf 119309428007063)) (node (lf 8412670172896167502018) (lf 8560262117887677497380) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 16040730801) (lf 86871082516496)))) (node (node (node (node (lf 1597575) (lf 112159850332176) (lf 1597575) (lf 1597575)) (node (lf 1946370068) (lf 1130511268676403222) (lf 1946370068) (lf 1946370068)) (node (lf 44535120453701) (lf 891820490170613828) (lf 44535120453701) (lf 44535120453701)) (lf 7986798647)) (node (node (lf 1138699) (lf 711654509474201628) (lf 1138699) (lf 1138699)) (node (lf 30788876009480) (lf 1130531063778312272) (lf 30788876009480) (lf 30788876009480)) (lf 1712209) (lf 3293509)) (node (node (lf 9346855575561) (lf 7822203208151649861676) (lf 9346855575561) (lf 9346855575561)) (node (lf 7717969971) (lf 972874285931233292) (lf 7717969971) (lf 7717969971)) (lf 12691792317210438467608) (lf 107212048171024)) (node (node (lf 30238650343447) (lf 112162400469046) (lf 30238650343447) (lf 30238650343447)) (node (lf 3355787290) (lf 15973351534) (lf 3355787290) (lf 3355787290)) (lf 7986864231) (lf 954873085252239432))) (node (node (node (lf 10000375941) (lf 6715326495137909162008) (lf 10000375941) (lf 10000375941)) (node (lf 8191210140077751713934) (lf 16845946950) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 57730333810761) (lf 8560226107782356140102) (lf 57730333810761) (lf 57730333810761)) (lf 1908953)) (node (node (lf 42334217707533) (lf 100066027552796) (lf 42334217707533) (lf 42334217707533)) (node (lf 3020251173) (lf 101164197019656) (lf 3020251173) (lf 3020251173)) (lf 16309199059) (lf 3277145)) (node (node (lf 114910844559497) (lf 112161729380396) (lf 114910844559497) (lf 114910844559497)) (node (lf 101716973740181) (lf 82473304375316) (lf 101716973740181) (lf 101716973740181)) (lf 1810635) (lf 900827138327379996)) (node (node (lf 100615985488019) (lf 7896161336625625464904) (lf 100615985488019) (lf 100615985488019)) (node (lf 12685058205) (lf 130855172161606) (lf 12685058205) (lf 12685058205)) (lf 1908841) (lf 14362001475))) (node (node (node (lf 4764917767) (lf 95667712540696) (lf 4764917767) (lf 4764917767)) (node (lf 810742502000967812) (lf 1130512369261789222) (lf 810742502000967812) (lf 810742502000967812)) (lf 119310502109321) (lf 3285391)) (node (node (lf 112711552868493) (lf 7527046288075924013086) (lf 112711552868493) (lf 112711552868493)) (node (lf 1433647) (lf 7969741112153366380552) (lf 1433647) (lf 1433647)) (lf 990910679573217428) (lf 3260781)) (node (node (lf 15944596496403) (lf 7896026214343152943150) (lf 15944596496403) (lf 15944596496403)) (node (lf 65424633258007) (lf 127553416003606) (lf 65424633258007) (lf 65424633258007)) (lf 6510338135) (lf 954849988058570782)) (node (node (lf 48929945346057) (lf 16845438984) (lf 48929945346057) (lf 48929945346057)) (node (lf 46734412161093) (lf 972874287541846052) (lf 46734412161093) (lf 46734412161093)) (lf 1957999) (lf 83572547584016))) (node (node (node (lf 4899086345) (lf 112160387203096) (lf 4899086345) (lf 4899086345)) (node (lf 127005338427527) (lf 1130512370469748792) (lf 127005338427527) (lf 127005338427527)) (lf 5436448843) (lf 3277077)) (node (node (lf 25840603750407) (lf 7527172388865490616350) (lf 25840603750407) (lf 25840603750407)) (node (lf 131403384938639) (lf 7969885227341442498568) (lf 131403384938639) (lf 131403384938639)) (lf 9076798002144061571222) (lf 3211639)) (node (node (lf 117110136283283) (lf 963865984212058158) (lf 117110136283283) (lf 117110136283283)) (node (lf 9076653869361651826838) (lf 130852890460196) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1925349) (lf 95663954616366)) (node (node (lf 828746454143238280) (lf 1130531059214909452) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 8412670172895966150788) (lf 891809494383247398) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 1712305) (lf 6715398548333900709904))))))
set_option maxRecDepth 524288 in
private def p26116 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x18466440f3842a03ca32cc3d50cb10fde1ea83f6995b01c4656415b842e056a306c6490c190aee12782ba85070934141422584260892113c213044d08b6109822c84cb092c132426184960982131c24b04c50fe61ea83f887ff0f541ff45d58c96175220cc3d70831097e125825e8473085411c423f842a08fa11bc215046d0fee1ea83fa992701c46494d1580e23452693c06d1a4d321e03a8c8699430f54650448f891e0fea6b8c3b1075a0de26b7c1ad004935b609a80969ad704e40494d69820a009264ec1f319390b762ac8198850b019c12682f305090b5e16b83a505b9359e31686469acb114c64c4d63826a024a6b0c0690835357e09a8d0a99f700cc67d4d5d8b6632626adc45307ae13cc1bf4c69878a31a26acc03d01311a2e34a868a9aaf07ec01c8d5486cf0d9c1dd4d21807a117c67b46878c4634843434d5580ce0262649c24d06ea324a640c24d072e3202143c24d050e0a141b382ec99bf156c66f4371849a0dc2675c5b719d533ee1e68cfa9aa30f3c6a844d980ea322226ac4d909a90f9e1e683e69aa7166c2034d4f849a353a6a8c4ed0811353e1b78c80815702ac2aa4d4d80de106a1b8c5b906e1352e0a781db035534c60fc8d309a93173c6a3c5e50d8f15ec373870b0d8d35162ab84de8e0f16b420bc3d700d2105a37fc5610ae100262cf85cf0c461bfc383870b0d2a1b1c343857b001206aa36dc70b0db5350e01e858f198214c404c4d4189a6185233cc7090cf11ba638186e89a7f07ec6984d118b1e135c6884d3d9a5e3492336c0830cda1a543558405879e101269dc1fb0072025269cc3d70b5a115420b4d37849a3202344c689020534d6316837c9a6707bc04c44e58072024a270c4e10a7a1392698c03901310ff61ea83fc9a5f040c33d86a49a5b15641134d2b8a9a151c27d4d2987620c02683c033099e053c1f381ab0d2e1a0e3848682868b0d1419f83ba86db173c2ee436986d20db46834d2785e632aa248c491091a1552692c5a1080d348e02a8d0e9a431a54383469f8e161b1c2bd46638cc61a7a37ec7090df9347e054813102290dc61b882869a3b0f3401683e69a230f546884d1b85720eea68cc02d0a05345e2cf85e49a23011c6884d158b5e32b2689c24d050d344622e83fc9a1f0f3c2d284eb0811343617a8caa9a1707f404d4d098c06188a683c2cf05920eea682c6990d4534063548d010b81340e2a384929a031b0c36b4503879a13341f345018a0215142814c9580ea325267fc52519fb12f427f4cfb899e0f9a67cc5a509e2102267bc1f500ca02621bfc5b700d210621bec37d07560dfa344c6890cf71c0c33d4cf58026003c0e6441387ae104a342c6ed0d0933ce234809a86ab01bc20b435186aa0e8c1a84cf18ac2193a640c075190133be0db856b09fd33b60c2855909bd33ae279841299d300dc049801901d9339e6738ce916fa0a5c5d44ce985360a745b94ce795922afc14c8ab899cb092c020825e99c7158c2b74ce182a6065266fc02101a23182133c59304cd135626a855499bb02a40744cdb8bd61802144c3c707920a2266cc3c506ed335e0a981ce91a302fc4684cd582a60662669c0a901d933460be8559189908ae109822a999f02a407544bf897e1832379c70b0de5333612782b30049332e00e858c9993169c203c3cf080d331e1e7806108111bde37686f6998b16d403382848d431a8438486689987110c21489ea99830f5422f803d07f9182e2c686490c1615521f2c3cd07c9100e1e78402997f1c243504cbd96e22e741478b829977019404a4cb9879a10d41f24cb782a6065a079c1b70ad608fa077c0ef002203ca08cc3c7023132d62ab83eb092932ce106819f046108ee2af8570843f085411d409d841615bc268821e81370274007809a993b019404d4659808e0fe232bc00d0cb2195a002c005000232721fbc58f07ed32c61268284995b09346564caf849a16ec1424cad86de0a1a655c24d0b5e0a12654c5570931329e19183788d7f011c0cc465f8cbe1afc28e4281849a0a02652c3d5049601240124ca3897a155237cc44b0d011b9638486e48cc7198c37c4ca18b2601241fd46818b5a32620aac1550775199e3338680993f0094058c21901610bb617882ed0775327628e8c7d07cd326e37686be882b0f5c20a4c9987ae105a64ac3d71929325e2ef8306992b16ec20b4c938b720a1a648c3c10451323e0c7817d004906260bc8189004932361588306845315641144c8b8aae137220dc3d7083532261eb85bb0835321e12685bb0511321625e84e28ce71c0c3394c8382e61a7433fc6ed0cfd1b7638186dc8d331c2c34c4c818b760a1a63fc6dd0e061a6a63ec6990e161af2628c55b18a131ee34c870b0da5314e2bd8c530db131e6158830298ef02cc6374c7583260fd42724c7381c608aa638c24f04a20eea637c2b105b11a361478b808cab195434682ae847b044411e4c6d87b20f6c2aa4c6b82ba137a634c32318cf0ac41de83ba98cb0efc631c183189931861158227077e066262fc18b0411046610a81b50475045e08b801902311b1632a86c50af531760a9802498b7039416c4c59842a08f262bc4bd09bd315605982d898a71c243624c518426039c1e0822a989f082c05d82208453084c0c28228989b084c1144c4b8416087a624c20d0ac608c2623c4790925) (q (ReplayFast.packedGroup 6 0x1940f980989b3700ec0338d8e9b3316441314d9780ca024a6cac1ef0125364e032809685a30b4412f4d9180760b5a6c7c5af0b2236366898cb104ca31a41314d8b8b2609926c4c3ad05b1361e2c982629b0b0b341314d7d83b635d65b284ed0cbf197c3534d6d80ca07cc0494d6b8076097a332c6650d56102a344c5a30d1135a622980989aa3019c0494d0580d2115404b4cb980d234e2644c03d08c2025a63dc06301252fb60c1849d877e156c6264497892e14fc24e4b6982a635a466b42ff85fe33e25b3cb6709da2da25bbc3c706f52dd60b88b2696cb017c6a8405980b22ca25aac031090a12ac35a8b418d320f92385c2b90b1919fe35984aa8347341469240598cfe016402d81a3083a2dec2348b7d0b360f8a33fc0590802068c283867f07ba1734235467f8cfe068c5ba846116f919fe02c81a3083a166c32bc05b07c7340420341cf97da2d9202cc05916ed069e34a817198f6170202cc05900ce322202cc05916e105362418cb880b317ec02c8171034605342358b6f0c8635aa0a6c45f16f501665948b6f02e21c2c6b58b79034610741f180590a0e068c20e8b771afa2d5466486a70d6e18dc0d38b8080b301943668d7316ee0f3c66486a30d4a19ec02c8245161a0284080822f039e335c0a686571681133e1d2822a87c7068c0f981f900b2141c20e8b77168235f45aa8cc90d4e1a146a583610c6e2e020b8cb6f1652068c2298d6b16f6068c034841d16f235b40b886cd1ae62df45868b27090a1a6c35884aa82e3068c0f981f916fa016412281d507c602cc5aa8b4100661a54267814f0d3a19fc0b843e3883a2de45aa8b0d07c62d026b6c1a3089a2dd26b5cd6b16f90f8e01980a1090a0f8a0b8c22102e135ae1498b7287c70f340a784cf0ca61a5c1f14d098b66106a5f1c63717c5341e34b8cbf199131f663e83e097d705fc0ad4b27806235d20d3c3611a11068e0d38beb164e2d5443b89bb034606844ce8d071201350e26b83fc98c32f7c2778be297e7361c0814b2798c22c9c3228bf297f300f42c783fa97e72dcc6308d7b164e069c5f58b5516f236246888351168207646a1470b8b3a169c5f941a78e1607f40fd81a71b092da62788bf896cf2d9c2758b689a0f0f1c11b4c9f864a056a0d3cb79034e362a59dc9770352256a376c067012d069e0d380370dd92ce6194815a964f35ec6b5479b9a0e2f6a0d3cb791ada1c2c0fd81fd1b16069c59d8b2716720d4419b84d30a62262a3ccc55b044d069e5868b7917d635b438581fb1b1635cc5ba8b55014200c424283cd00ae26ec3cc879b10361e740458085193e24040d386530d2e0f926c5cd7b1b132ddc20f8b749b0f19ec32d4d818aae2fd626e854d09292fbe0338cfa8e1735ec5bc8d6d0e1636025f6c4ed09de2fd2385cc7500d21c2c5f78bed086a2fda6c1c39706f935b66b68d8303f607f46c2c351131236145b94c9f8472151464f4d85866e2d026c1cd7b1ada36065f58d7d137535fe36885c09afb2ddc5bd84ed16a935ee03484149aef01a43854d6d807a1bb6630858f07fa14c437680691ad5327e11b823907560eb42a3815b193d1bb663086ed18c21c2c6b5cd6b16f131865bc8c6100d235b2630cb79082a35b252ac47b0161294e5298a550aa92fae6bb806518c2004c0e881cf078e2fac01b803d1af535de5f58c61006e35dc5bc4beb80ca2fac3858c61007200f40098b7918ea07d40e781d1078e31642a2853b1af3138c29a4beb9af20194630801303a2073c1e38b79007a00dc5f58d7b96f2316429d8547092a26cc5ba8485161935e65bc8c61007a00dc5f58d778116206c6b9cb2902422c325f5c065082a35cc5f9843517d52fbe21f843317dd31860328c61013207cc5b94c6199ee2de46308065082a2dec5948d6b16ee016c4dd84eb1702025c649811d16de33243528b710cf604e458680a102060b942f88b7e98c3019420a8cf718c22dec5bb8b7d137613ac1498b8119262dba6bac485197135ce214841f17dd195e01786569adb2df42148b769ad72dec2138b769ac703240124d43866e219a630cc6117e210a45fb4d0797c20a4c5e94cfb85ea33e62da8cb098eb31d45f8841f17d931d6219842717d51a26172868904f131ce37485e498c310fc2138bf2883316ec20c470b8b5a1062384c1db1a0d1c161098c608e0716842f246ed88ba350a247c3d5091d1b3e0368d6c8d9b00dc6b546cb80c6358a364c3cf19f11b0e2ab8c748467083411946c18ab631ca110c20b04410876105821c87c30f341f043e3879a0f8a1f4c3cd07d108c6106823084f3091413c4409879e102211ec3c90479102e1e7840a8d2b10e467d465d8d2a1972332c6950cc919f634a867c89771b0c25d468f8d861a3a330c6c30cc11ae636186c08d531b0c35446778d8619da190c6ed06411ade3768704855f1c0c15746b18e061ada23bc70b08ed19c638586708d231c2434846538e12194a2bdc6cf0af51abe366857a8d5b1b2c2bd46938d9215ea25dc6b9097511de35784768d231ab423b468f8d6211da190c69306410abe34782ae8cbb1a44157400d8cba003232dc65b0019194e329800c8cc3198400646658cca0032696c2131a59349602d8d2499e707f4679437f87ae0dfa691c42f1a450d561eb83548513093414442678496099a662c24d198912fe32484be9993) (ReplayFast.packedGroup 6 0x375a787c34d069e3c3602282629e170e145c94f098a66191a2c5c2b1077a31e41838da105aa0934054806d043209646c68c670b163b9619280248f2f0e143cb4ec58aae0fac76284da9beb0efc6fa8cdf1dc93c1e2ad822c9e0b02cc1164f038ab60efc6fa86c1189a08f466f8f0182f6009277fcd61001e00f420d84729dfb0c0c77b83069cf7150c2a98e7b09313bee5e28b79051e2e22594cb2b16520a3c59a470b98e21c2c1dd4ef98082366277bc06d1a253bd61158c4d007e334a779c26b17053bc619383ba9ddf0f541eb846a9ddb03ec1194eb99d720d4a775c3bb18e20ad42c6400b801605ca773cee712f13ba612d82d69dcf03ec48a4ee5843e316403581149dc71b4465f8d249b6b0ef419e8db49dc300840e84edf957a3b745c14d6188ea35842354edd80ce0a0276dc3eb09253b6612c82d69daf0fac29784e09dab0cf41dd4ed38de21852768c19104593b3e1de855b01ce08b41a382d69d4f15647534ecd856a370271dc52f1c753b2e1e080e705b13b261e383ba9b0b01046c24ec7877e37d2762c54d09253b0e0c584e09d8308f40124ebf853e094c1a8834d02ba0c5c0f683650a0e3af630b86469d771634315827d06f13ae61d882da9d6f183c34f462b8c4e18ac2c64b7786462dda75ac3bf18993ace1de830f04b60ac416a4eb1817e3952757c5e70bd216325aac41f16a93a462228e909d1b119c74640af842602ba143c5bb050d34f602d8d3c99bf004466f4ea18ab23a82144c07505113ab62cb85c09d0301547404e0b877e382a6fdc3131bf536c62158db089770f4c25d432184920c8232ec2470cb919561238654855f091c157447787a211da347c3d10d1d1a461e886909d5715a43274d1f80da347a01ac03507c9346621d8d189baf00cc6eb44f78b6613da66bc06519ad37a61e08de89beb15646fa4d43808e350a168c04105a133ae1eb8cea8d93017c36446c184261b0211ec215047939f61eb8e7c9b0f01246c34bf988c22fe220cc0750831099e02482669d5315a432782310c2e066c27f4ea7989a08ac0548c8e9d4b063c116471d8646064438e4e299c52312a0b4c169189537c62b28df09d4715842b74ea18322137a74fc0db1c553a7606e8e3c93fb157c2b749fb93fa27ec2aa4e9b86ba0e7a74cc567034208c274bc1b5078e0dda700c303060e02a47004e958ab608aa749c0bd04410a262dd841b0ad60a2410f4e9182e234626acc45b1ab13a3e23087069d1b12cc3764e8b80ca054c0f781d09d0b0b947424e89801e3262743c3eb08e93a161b0895a9997007c6654d418dee1852331c6631a813a0e276836113512cee1728b3b11d10e9e322834e84330ed41d38213043203ac077804105a93a0621284069cff04ec01b80969cfb085c10c824d00ea009273dc5530426150c10c80ef01d2010c2494e798a5a11ca73bc2651ceb0d1c26f4e738ad208ca738c06d023532be03a8cae9cdf0dc427f4e6d8b9a1a0238ec395069d1c6e38e85090e35102602a84089cd709641694e6985ca25b2733c56304653996279837a8cbf13ac32f8d0e9bab16ec03a8dd49cc703141104e618ad618b40e484fe8ba7192c2e98554815f156405780a90aaa0ea41154e5f8326138272ec4af07de11d272dc1c1038e009272cc561041614e272bc2b7060d395603d812c9ca70f1c2b581c9043d394623a846d0b5a106a727c3c7036a08da726c56b036e08e2725c56b036e087a724c3c7038a08da723c0e3045939162a6854709fd390e61c8b05084a30fa720c0b301ea051a71fc18306a10c262df8646860b0c241d683049c7b06146964e2b877e38aa71dc18509b938e66b883029c6f06ec1034e3581ba089a719c5b9050538c6262815a9c5f01b41404e2d8ad21942715c183044938a60ae834e992f03d464b4e278c6e1402712c27b19b1388e33086ae9c43022c0a54e0d8782036c1128175030237a429f8085004a333470681350161387e06b80cb00493876191834e9c37151c24c4e198c2e066c1be4e1789be38562a684989c27062c26f4e118982056a707c28d1809383606d82d89c17060c1a74e09897a13f2703c26b06c9381606d82249c07062c1a74e0180da00926ffc063023537f61a3804504c937ee06f82d89bf3059c6254df7875a0b526fac191189937ce65084da9be318843274def821a0c1a6f6c5af050537ae2db84169bd3036c1154de7808a097a6f2c19b0c2e0dea6f1c59104c13786130825f0afa003c6584ddf80e6105266bc1ef19ad37762c88ddb8076098a6bbc4551aed31760358c5c9bb301bc6ae4dd789a60f9a17fc06d05fd37362c98dcc9b8f01146e34dd58b2601246c64dd380860fe26a1c4491a8513de27b841a9ba3164c02483fe9b9f054c1a381989b9b01241fe4d1f85e6347a6e5c58f08b2123a6e4c0491b1d123e021848e9b6f163c6db4dc78b220d1c1324dc580ea1be26e1c0730d01370623c85d49b7f0c8c1bd428780ea0a1a6dec0711b1d36ee6dc82870afa0994131833d058e0bb41dd836b050136e6165834304bd36de22583fa9b6b0b1c1dd4db3804e047c6d74db18b42015401381251b5a101a6d7c04f1a4a36b6350808285a30d0c1684d6983fa35a265dc1f5197536ae234803b19ed36a619183c506f5369e29d84fe9b4b15f464c4da38afa098a6d0c3bd18dd367e0d8815a9b3b))) (q (q (ReplayFast.packedGroup 6 0x29ae3628d7e855b0ab42f082e88cbb190c46e865d0bfe2b62461c4bd1d4121f60518f57023a21f403d8f5312f2173403d83bd135609ac75f487d823a219443a8df104d62244461809b10fa01fc55f48c3883a173429388dd1186303246ece33190e0a04038850091872fec60585f50a3e303c35c86d71d59197656e843f15bd0e76191870b18d2192479c4127824e0474051830f1c360ac41de832f14d620e47a48b930c82190c31b8b9d17362e8403d85990c062af404d841d0b821b4c379861509a22d0c1a382d4824f3c4c1ca812686c7071c11c41279e26028c32086430c6e0e0c08e812717360d8c03d8edf157a09a465e834704b22d0c1b2cd6d03b62d5a1b1c86510ea0c247798df11096321c1408891038e1402093c5ff06ca049c32e83bd18960e740ae83b1058e0d4a093c07b077a0d8c1d583ad073a22cc461826b1be20a7c46e82530ad60d4c16d815d016607a4093819b01ea08e21cec07b0442312c0b480b302ba0b6c79b82531be20a7c1358f051e6a0e744bf43639eb622cc461826b1be20d8c2b588dc9eb7088462581690166057479b8df11eb625fc79a839d12f93cde79b89af1c2f155c70b4f5b9be209ac1b185450a7615ac26f89d2873b155c62b4365877a219443a8839061237c41108c4b04d6212c448815d0ad60d8c1d5835304a60a7c03b811f024a0d947178b3286c7316410f80f503360b9c1ce83629e273d6c19180a3077a38a441c88b3069a0c2478982c7113e0e4410a83c714720eea7adc0a3077a0af47ab8b930bf617d45d48bab0b2e173c7ac86d30db6177423e8e931e6a3cdc41c826b00f63afa7acc11d0b82107403f8f529eaf0e441c288749eab01ec03f887c9ea7026c55f4f51864a054c1a54f4990720e1c4614f4391ca0c244914f4184d60a7a79cc32318d20f143258eba9e4f361c1a84f2583160d4278fc5b10c613c2e2e684729e13094c1a64f0592fa09ac4d740a38732028a760c04309b9382e4b9897d09461564782812c86cb2e0c55d85ff059a2e240928b0e81ef018c035820081473b043cb80f701463b0408e8365135637c470583ab076224542b48e731d5638b411880f513a2185c2ef819b061614ac783cd370a013b9e0dd840f0a0137967558de504613b060518f489a2f14f42a6849a992f094c1a84c6384a23b922c5ce2d192e39ca051c0f705be04740518d170b161e5e1918e0a8b17345c0c1830f1e9e1e5c79383ab0766084c1de8c6718e20c9c2c585df1d5e38b43b4458b877a039c2c5479784260ef41e48e2b18c62e4c51a80cf01c214ec3cb8f3f18e23b0268bc30f1a2e386e51a81289a2f0c3c7854a6b844202cc6d046e38a76386a094ca3318d103de07b86e302520c8c70583091e9a270619183c70f033a5c0da837b0c2e16e4327855d047e01b465846e381ee0c8c70586e301ed1df632582b507751c2e1de825b06991b8e1de83230e1519767a889c08253248c2ed8c4f12e62fb445940f781ee047409483651dce39cc48a4365877e2fb47158c630a76382c71f83ab1e810c262b48eec85c3177c30041299e9203de170812911de1b8c2b48183046603dc1de80e712e6083415e85d71c160c5c1cf865d1c5a3aac3778d1682530b843be812901f623f46f8838504d6246c7058e3f062e094c70382a10a56185c18441298efa060c1de80e705c2382c71f831707621e041298f390c2e364c1b28ca10a56191c2fd85ed0b860b6414180b314d63c9409481270522120c5fe4d938b9a3c223bec2e1077a0af43be80fb1ea21d8c3b388fd1e863a4c15682e30c9a177430d861f18a51df63be815d18962706739889e8efb3cf41a882530efa1e0673988fc8efb04743be83650a56364a3bec5cd0a66191c30b8f3885c30ef44e080f505c21df43c086e31c56318c06780e10a7608e46b7c1b31add0b864e080f5077a0b840c18c630a7631641d5834e85c3270407a82e102ba312c4618df11c9a23724e0c9c11c56038406780b30306049c03b8e0b1c7e07fc1288325059a06cc5c98797004927064e086e39166028e1de82bd1e86088474980a30dc52706170815d1896230c6f888dd036e14ac79c838504d6185c32385010bf6321c5fd42e1877a04741708f3d069e0d441d58253138226ac1b2cdf104d60d924e0c0f3036e14ac102853780c6025a1b2c9c1070a01fc14f42e1877a1734299834f0c8e0c5c30b864d0c9e14dc1cf82e113563c7c1b240e781ce3c1a7a8c89f01f622ca7a7c25b06a13d364728c4f113d3cee79d89349e9706b47084f499296313c46b4f3984d60e1479c4d938412364c1014f478a4a12f46764f45816632a2371c5d10cba1b8c2ee4f43841638a418b839e9e8331640208cd29e7f085c1928c669e33044478c4f3d84b2061c1a84e47831a391a79dcc4f11853ce6703839d05cd3cde4618e9313493cd64598e9312e53cce2578600983b09646674a6b983a29ac5fd82e1073d198e30186629e630fb424b4f2f877a096c16d4f2d854e0b9a63fcc7f0bb93cae0bd818d0049162e1878eb30b153ca61f584969e4f382c785cf0b11853c964d28f1d12e53c8e1bc85b51e4301c46584f1f870a26aa78ec26b070a2fea6b0c3ed1ac11c2e71488d6876b0ec41d283b50e153c6e1d883a506993c6608780249e2f05dc0124f15864e1832789c8391e230e445c946638cc6) (ReplayFast.packedGroup 6 0xfc1a547b58a8e31623b4c12315791d9e13f8cca832f003c0cb473b996e0d3a39bc34f008a0d32151c019001e03b213bc569046103be01b86ec814703bc1ca80a2833f0fd40c98c8a81471cdc13b80a31356067c6f882a30ad62742151cae10bb601ec0cf82a30792316408e83bf0d82085455e89df0f6a271a39bc27701462b840cf821505461cec39b88750bb62214781856b1be22242360c3c90d810e1e2ab849b0a9a138a077c2a3070e0c8c0cf8e250792085408e80a315c203bc1df8d7f1eda176c3b48391024f01ec55f40ef95c2028c15183870646067c7128127023a1d9c468839100f603ba468cae101463c443b340ef957e03bc6078093007a17fc24b47698e7628dc442438781460a8c16f8127070e3d5c20e8b93129617d42fd8bab1752165c2ec8a6b1d591d9655a80930ec700f424b47398a6611d2360cd7f0222019411b4517980e334a0cfc19f072a028c151819f078a0c8c093851704260efc36088e510960e442ed8a3907760a947844735878a3792360c2a30c1f0f141918de48a2f37947a6419f9356067c1c188d11e761d8c76383bf0426183c3b487651096246403d85db121e1b042ad8cdf1be2313448d815d02f607a40f680250336141c28b8907081e389a307cec705460b7c63487350e72223c7558e2d0bb2183c30f8d468ec7049c3b14f3b8732067a468c1271e76028c09387631e9a31a43b3cc4f10711d8e7b888e4870f04747ab809b1eaa2afa077c11d01de2344589419f824e028c0cf88fd0ece1d8c472884b070e2e4c2fa85fb1e9a2eac5d48ec70bb2165c48c8f591d6e1b4a7b8cc6910b1067e09380a31eae2e4c0cf82a305be3d5c2fa85fb17562ea42ec85971eb229ae36886e50bc9067e49a811d10b229ac0cf4f6f8a8a08fa7b6c11d002a1cdc6388093072201ec4f347b587920efc17787b507753dae15b80d114a93da630b8d929ecf361c24b4f658bbe03d41824f638a4212f47aec3eb191538960e28e248f6b0c941d9825108fa24f43da8f189ea7063412ec25d06a13d0e03883048607093c12683029e170efc0c8834e9e0314cc7854d1b8c96346a778c4bd0a42155c1f584da9c8f127c3004e07838a06fc0124df591de01c41804ca38aae315a1afc5691d560d7c1184c6d8c923bc2603c03f00820d42477c307060216d468942a391de0e541514aef8aae328a4a2cac915760a3c55c48d191a2229c05e8944854723bc636863705452ad66078037003203a2535c07b10b1278e6fa8c0691a302ec468493d8ab60efc72342a392f226ac47781270546222c03d82a7023a0c541c18a6b0136278c7038aef073e0a041af807115690a8e1c1811d10b224d403d826b1be229ac4a8893d01360a8a6fac35f073d31b61cc88ee946f3b1c1df82130ab62fb43608cdf1e023ad2477c8ef12f22b8415385db04ee0efc109811d146e0c8c1e389c70146156c6fa822b0a9202cc7ae83ba863f0f1c18f4a3792f22b8413b82a70bb60efc4e389ab0146156c445822b070e02cc51b8f528f6b084c636855b0f69388e2ac8e2291df09dc09380a31e8623bc4bc82a70646176c1848f09877e243c2ad822b01663c22477c8ef06122452477c8ef10ca31a44b04de58ad23792251c4a313793d862b289d09ebf01cc0e84f5d858a094c78d4ec986463b227a9cf53073d388e0c88c5684ef235c6278ae084eb09dc13a8e22992f325c1624f5b854e0b127a9c3171e133c241624c578a46315a64bc15d192d3d262b5823e9e73120c01a4e0f8aae124a705c56b039208fa5f0c19b04d2382a570c12712952b6e14c8c04959f2b6c567829915c1230e4618abf170a0a545d44ad195a22f847078aec95a32b4414a829b17a53cde2e286009e6b0a3c5c24f1380c6019c1804f0583723892568cad1051e2b6232ec3bd04b21972779c547019e02c276fc4c30c4a3c5232dc2af0cb53b4629585009d7f108c57e4e0b86460dda703c26b15b1365e1de818d01c208926bfc093181e00e41124cf58a8a087a5cfcb83165a0b945cf4c0f806e024a5acc9e514da0a7453b438994da296414889e4833f0e240cf8b59157e33d46cb496b92d60a5c1488b6e92d72aec1458ab89187230c14982911591230e5c6829d157521f61a083ba8f4714ac46e477f8bf6339a3bdc29916dd1b1e03281d08cbb00dc169464d81ea39ca223c307060216d41efc0671a250d9601c835084e7141c323412784e60c3c158812704260ef4051836507063d5c1ef839d04960b521efc3910e750d9608e80a304e60c3c15883bd111601ec5c98abd05aa0d1c321825916860d945cd431f8c5a07241bd4273824e0ef405182730e3a0c7c1ca832310ca25f403d8391069a0d3c129815d053e07a40f682690336143469a897e863f0e541de832306120d341a7825302ba222c03d8391053e07a4134819b06fa34d41bb8617078e193c2b2891a855b15647684273824e0ef4051811d1eae21f4445807b181e026c156877b0efe25844b58df112fe0a8c139831f03da07ac0ae836101ce382c326897307be128c22385cf0c1e1b1c381431f8a0e145c461897c855b01ec15689aa8547197415142ad9be209ac151829f055a090c4e8865d0f460c7a607c07b181e25e2634c5691965303e4d58a6b883a09ac151829f04860ab43e3831f95ba193470385e3063e29aa56ec61b0c3e)) (q (ReplayFast.packedGroup 6 0xedc2a88649077215241d785410766092c822843d07ba3ecc305858d0b662a04039806f00d2276c1c0830b13ae27844fa8e8513e52a06822843d07ba107421c8435150227b42ff89e49503092c1eb83b70aa20ecc2a7803b1616098c5408cf71a7e056c0128e1f016204d409b8a7295032a7409f8a748d1734fc2f5c1fd069d0f768228435087210f41ee841d075e0ecc2f589ed206600ec034809919ee07f47328a81052629822f5c57d079a0ebc1d983551b4a0134039807500d2276c4f089ef13ae16742f589f30b9e0b9434589f50c7a0ddc81b468b848a180c1b0857b04f31a2c13c5045948e3d6612585911eb117ae2fb85eaa06f19242db90369ccb34dc7328418a08711d464c5041805a05327d9c64b0c920f5c7d9503f8bae000c34f503d9b9a135c1a74dcf808a373a81dc4231bad3766325902c8bd7192c1db83af0b66376418085ea9eb3192c32483d71eb1334e02082cd0262334a81cc48907c940de2798630a06740cc5478435153940d6541842d14fd40ce21c843f1519350e2c98d4289eb13d46ef5031a06210a421a8a8aa0632a5c2118a8ca05f40bc211842d151d40be54c8439151540b62d985eaa05707bc66a50298c96192412583d50b261632813c4cd09060f826a9c05b1aa52bce0338af2a04b13ac2d28622880f107c241840700020f92811c5cf05861772810c94505360a545b74d3380ca00e4699501f81ba125a80ec2cd1b0d406e0ef84ed0a393be61668ef8998f169c663501992d62e165b98b85051a2afa80bc50913f940562b2864ea02701a404c5011827e025a807cae508422b9a806c15d09c131f663e851ca017155c26d500980ce32c20cbc01b032d401e19183931c0540162d684129ec301b465544a3894a128a71dc5591c75337e1098cde9e9715847b040ef827203ba38ec1791e95131e1df871c865b0cb426344f780e613da700c3031c012da60358b688e130f343845001877e3cac63183529dab0fc476a84de95f32be421a8b068f430e841bd479fa0021e84284879e9e4b0e6479250038032003c07850018a1e144c3e64d9f82ee367a7ffc4d71c1d3ff607d8e6698ab38a411083b118a93ece2dd858c8fc31f847d94ee39dc63ab27fdcc2b15d60a7460c4fc59f8a0fe27edcc3315f23f6c5834ff98a9a14fc26f4ff787560e841a64ff583060822080c04f02013fce010801301d93fc62448b18983b0ef416a8c1d05b13fbe29784729fdb14cc2394feb95a20d0c53b89e5052a29627f4cc07199d3f9e1d883231df93f96192817f069d0ab61df82ac9fc72af45ce829b16e12fae2608bea9fc32af45ce829517053f7e19384be986f10f461b4ec9842a3b227d9cfb30fb53f767958c4c986730cc61d842518813f6e2118afe986710c421e8c329fb3373424b47e18a32144c3f049b58a2a26d26cfc4c51b3d1fb62ed87ec8cb3328432c83509faf2ba41488c009fab16441a64fd19fa20fe27e9c58f07f93f160248fc49fa30efc0c6804304493f3e5ef8c03051a2baa7e6c3bf18c60d3c1a6824b1e553f2e0cd8c48912702f44494885910a03c27e4c0d900492fae1928bea9b3f0c946cf4fc787620e941a74fbf9b0e138a78bc3471f7d241e4838b729dd7361c26d4ed582fe009261ec3bd1dd5304601d8cbc981b00fc78b4be9987a310c2188b0297b300e478b809897ab00e41a94b33961632f2597cb2f174a04845894aaf955e2ccc58c811f15892cce090812315592c2e0348af38076025a557cb33161604945574769965a1da45cc4ad7817e02ec44c4ad3807614da1a1c3431da92b3e56b8af315a60a3c14d8ace95e72b5c14e8293159d2b4e569829517a92b5e56b8af305160a5c5674af3981a0a345794ad797d22f641488ad697ef2fdc608828f05362b7a608cad5052a2f5a5fbcbf7160e0a346084fc5877a010c0238eb89f870ec41d28352980b3f0c5fd8c05053a2b627e1cfc315da0a4c5714fc3852a0a4460d4fc185162dc27dfcca109c13b961df821318e331c477283ba9f7b01a40a44fbb80d6018c1024e9581ba3a527dccb1f05862f7a7dbc5630ae1258e25384a512c53ed629e815a9f67145440e4ee180323b827d8c2b1061a3ebe1e2858a9f5b15646f44fab854e0ba27d4cd8719ca125a7d3c3191f053e960dc827b06f93e8e0c2822c9f4315641154f9f84ce124a7cec0e1030208927cdc91b0d8d3e6601d80929f2f0a0476e807103fd3e262ad81811f113e560dd8063040d3e4e01b81fe81cf0f040734f918c26273a752c559078203847524f8f8ad633f2784c3c51e113e3667282671bce0e1a7c5c25516e13e2607182269f0f06d41014f8595d62bb42168ae68c1716dc3054f83854e0e7a7c0c61312313dfe008802103313df619c8c4a9ef7008400d81149ef30fd40254f77878a0e5c1878f08898f131c3064e878a5a3a1a7bacc4b1ee7057462b4f7186520dea7b6c2c1073d3d662d6858c9c170f1c705433186620b127aac2a705ce0e7c13483171d2d3d3616a80411e7716441324f35865612fa794c03b04c93c266f283b10b153c0e11884ef0c9d389e31681bd1a6a32bc7684d8b895e3ca26a3cf5d0a9a32d2665c3371895322e0b78c4a98ef31dc1104bab8c2e193a570c0491b1529ae0598496946f0e141c589849237004c00d8092920f3cd45d448d187b60f5426d48858082) (ReplayFast.packedGroup 6 0x34045b2400583ee166c283854f0a82136c0058067050a00145b286a70d6e1bec26684d1152a2854301902506ae0d6c1ef8a7d0afa37f237dc4ed0a921004283854f09f600ec0058d750cbe26fa002c549080207dc283854f0a82136c14284fb00ce00ec00583b7075e1bec5008a29143e13ac26689bf000a197e0ea84b50125001627580050cbd28060338d6d06de04dc09f88ef1db91bee0fb8507050a17e432342858b3607dc00585b919261bec5b28a1d17de0a145138d2514011bee2cd800b1a011b260f08d7483ef002c0fb86c9140e1bec5418aa7053a0a4c4f78a6314ea16e45f78285154a3b8c50446fb940e1b240fb863515120a7414989f514d21194579813f14691b260fb8a4d0c7a07dc31b8aa68b4b00ec1a381f90813246c0cc41f78bf2100452f81f708122a8c50b84708813190c52f41f794be1bec51e85f900161b2451081f70812286c2648dcf0b4a134c2e086d1197e3a044ec4a1b881216941e7800b1433180c2e086d30d320f9c81f83e0881317e436481f7144216941e7800b0a82153c4f8860314321a5c65f840909ce14d42718dfd0afa32b453282450d8a173c2f98aa89433002c6eb8d1d143213246e746c9948e002c2d285c10da232fc3648a1a8df716942fc800b15461bec5118d010d911bee54785f91546297c50b89ef005a002c37d8a7507ca17dc34c8aa514c31b4c75646fb8aa215242a0854f052a298c53a8cad0afa361437d4a5f9486281c2fc85a5001617043688cbf0d92297c2ff8b5894bf288450d468b8d16297250bc03b151e169400585410a9e136c2e086d30da21a6465f903b0d92285c51183472055288601d846519ed281e2fc8a4693f704fc04d46fb891227ea1eec5c70b19002e37d8a0715c210746e683dd00160e9c6888a3f13be10bc5214a0787ba002c51f89df084a28f24f6c5510a82124a1d3c3a90a820ecc2a783a709bd1bee523800b07ba28fc21889de8bd7330c4f68431152d0f76005841d076e0ea401d83dd0bd63cec12f8ae10df62a6c818902f140e026c09d8a9c940f019c52f81fd052629fa37dc5eb15c200ec79d86fb147a108c53b46fb801617ac570803b1e761bec1ee8067027e281c2118a46940f10745488a5d205e342c345c29314f917ae1d783dd00c61524032823f00ce002c20e83b70766153c34585eb18e634fc54086fb0c7217c41c085050616350420f8a0714c2288459d8aa09a830edc1d7830b0a9208fc52e8a05143e2cec5494d3f8ce6328237dd0310df531ce345800b18e616442c99031153531ce00585eb0d1600ec20e85510a82098c166849919422a04818863f153517ae0058a7107ba002c34585eb2062007c325864904961bec2c88a798b8616322f5c68b083a0ea41d98d871942373453c809b031631cc53984270bd629d2639c00b14e129e61db83a91bf51a2e005841d076e0ea4345809b027604fc51f8a79084628f416c8d8694f3002c1ee806300ce0194345841d013604fc00f8a1d145e280c1d783b706020ebc2a4823f0c9619241d9854f0496291c2c8858d0b5616a41c0850516762922345c00b0d1629e454d85fd14e129e61ee800b00ce297c1498a7f03fa29e2345c3dd00ce1a2c2168d3f07060a4c1d483b318e6298a69fc3a9076629e40fe8c7383f60d3a53cc00b083a15042a7902f206a39d46e6468b8d1617f4523468b87ba0ebc031854900ca08fc033800b076e0ecc2a783010d16291c2d585a90702141453c8a0314b22cec50e468b87ba007c3258649049616342c88a7687bb00ec005841d076e0ea404c809707ba0f542c1826304ca1a2c73f8a9d827e0b62345c41d07520ecc3458a8095332a6c37dca91083e2a7a1eec41d0076025c04c83b70aa20ea41d983dd0df62a6454e868b15c12a662a883b7083a00ec04b83dd0df6008404c800b07520ecc1258a811a7e07f454c8e1f069e097a54cc03b083a002c2a883b7012e0f7437d80b1026a29cc51e841f147d1bee73f813701610f7601d841d0132025c1d483b30a9e092c01283dd15322a7473f86fb17b2056c0f9834e953b107401d8099001615042a78a8115c2384c6e64a99801610742a88541027e04e424c8ca115032a046398a99083e2a72639c43308422a5a540ca8b151a109c54746fb876e0ea416c825e87bb33dc69f815a80170f7451e841d00162a0458583b70752361c6fd8ca080170f747ac841d18e62a4465086fb001619ca37dcf5914ed19ce2a88541203a1262005cc731eb20f74548824b0b263ecc532841d1b9a3284570800b0a9e35141a382911509002e6398f5907ba2a442c9841d091e27fc01390290b662aa42e78d8704963ecc53282450a920f5c2a0864b0aa20ee43058aab1b9a1324650847d0b2a2b8419782bd1a86286430186150de21bec00386c50cce01f400540078de21bd43628673000e031a639c3dd083a0a546a08c9514b91c0631185cf18e61c026a0c3d70c9615441dc85490a82092c6c3859315c240a46508dcd057a3ecc305832f0b6611f42648a6914ce0db436fc6df0c063502540ce650af20f744f4841d1b9a1324570832f15023a166a086de9ccb092c1ee89e90b263ecc4f08245205216cc4f9854907ae150432585510772182c4fa8595083a2a0436e85cf0c061a4a6d2c29313cd2a0681485b313e6328423e8d87057a0db21eec3d70c96)))) (q (q (ReplayFast.packedGroup 6 0xea41d9864306b6115c81e435b86b6190c0008ae107520ecc688834e86b7190c0008ae10b260ea41d9834f09ae3744660867316b101561ca8646801729c453d84eb14e9000e02a800313ca00046c383b70752015416c83dd14e2000481483e30b6216d46c383b70752015416c83dd074e2b8402483d5001615042a7824b06b6037c0658ca11ba2117c0438ed486b711246b6835a88930ebc2a483b30a9e14141c0837108be0ebc1d9838114ea296453d8e8314390f8e02a83a71c8d0f760008d87089a2c2c06f8ca0874f00046c383b70752015416c800315c227942308bf91b9a037c04d818b074d0dc64dd8df113390156001849f0002164c005864b0c92092c69f901d0ce6015423089d5090e0f7202ac001093e19cc6e8901d1a7e2b841ea83b70aa215042a7824b00aa0dc42968473026a021c0588ed486e301540008ae1093e19cc6e88d3f00920ea41d9852d06e211cc7018d5106b50156000849f0ce6374469f859307aa192c2a883b90a921504125860b08920f8a001c49f000240a42c983d50c9615441dc85490a82092c03b800300aa34fc33985c51ba211cc1b8860b0c8d015600090290b86000424f902915c218042da805488bb37f46a243e38c8e0dc60008593009215042a78e7680ab01dc1db83b9075e3fac5ac4003800240a402a85b500061174321835b947228bc1498a4680ab0004001844908ba01dc24f80550ce639e46e840558002000c24f845d0c01000e000849f1a7e28d2000c3e3093e000403b835b1eb2000c2dd8075192a106c2938474800700041ad8f59000629dc14a8a2e80070d6c7ac800100ee0f8c24f89ed0016000c5488a65005a120c12283e50d2e0a4454285f515520dc42d1805486e3282c53283b7075e197c554405595220f3424f806f00aa2aa42e786c50c062aac2db863d2085015617b8dd880070004001829514b9000e1f180010016410434c86d3052a17042cb85f514cd00061f1849f13da0004005864b0c92092c00185911eb22a2c24183dc80070d6c02a8003148e28f401d83af07660dc469b84f300d2114c6ad809919ee07f41bd44f386e201a469b85bb0836359c2a4854f1a9e39ba1b8c3e30076002c1b88a5900d216741498a6d06ee35a453a43e183fa02621bbc171204d0dc62fa8a48800701541f1800b13e227cc4f483cd09060ddc4ea83710b821b4c36886990dfa05348138dd707c2000c4f789d91d6e15dc27989e113ca0b3467283471b4913ce2d98d3700ea0d5c20d84e709e6188c4fa437193e216742cc89e113ea01d467d837116b10dde59386990da617042ce89e100ea33ec4f2405587c6002c02a89f113d2165c4f2837716ea27521bbc3e313d2120c2ef849f13da002c1db83af1b0a334c2be89d706ee26cc4f78527083601d44f0865f861639a202aca3d0cbe01521bbc377204d197e1f184830b2e002c32f817107c1197e1e685970b9e002c75686d30d323adc001814c8bef177c723405580760f8c2e7800b1522120c53b85f704c6361415e805513fd17de034857d1aca0f8c54884830076002c55184cd204e1a6c34e86dd0dee0db415e825f065e18542668603155618dc5428391202a31f2281c0651b290f8e52085ff14690dde34c8a6086b7000451f428588a204fc585405598fe09ca000c2850016192c324824b07c600042c885a906ed00061f185f514ee0f8c2fa80550016166c00086571405000617f89f714b201040008401052a0a4c4f28a6d00c604bc1ad8f9880ab0f8c02a800b0bea140c53b45a582422d52281c59b16e90f8e1f18a48880f04bc60744038db60db21f1c5a100aa00044f683cf0016120c2e787a707c61a8c34c8eb707c10f8e2e785a1079e101c20186970aca1b1430c864e80ab0154548859100022a344f6800b0c96192412583dd090e0f8a1bbc3770b190f764d987a907b90f8e5378d8513f10dde2e6879c80ab002c2cd80550cae281202aca6f0a92015453e829d052627a452e8063026a0bcc7cc8edd0232045a02ac59b0b7e0004200800b06ee27a402a83e286ef00ec03181350d960d6e04b81fd08d50a160008a4084e700c481c41f78da61b4434c8cbf080d069e2e68eee800317e40d38a91000227c40fb800b099a346434b869d197e326c691901b155628946498a65052218dc54241a78b3600040fb800b034e27a414a8a5d14de17dc5498ead0da232fc6918b65152a324c50f41a783ee00042cd81a704e60f3c00584cd1d2218dc50c89f484e73a444f341a78b3617e40fb800100160a7414989e113d20e0c28384cd0d92276c002cc930c8d00062fc8a47000a00040d3863703ee002c2cd8b650d521b5c2a784010a92141c0cd84fd0c920ebc1d983770c6216c413982931d5a2a1a139ca5b14ba133436441a7800a07dc283854f0a82136c0d38a2f052628e20d3c59b007607dc0058273050a287409f85a5034e2832142c03b00ca07cc6b684b5013109ce50f8d6d027e29ba000c00503ee141c2a7854109b60a1400084cd09a2287c50a868b03e6373a000c2850a9210040fb85070a9e13ec2a084db007617e400582730df613ac4df8001143e12d46b6400189d6002c1ad86bd0d761a6465f85030002343a1adc5490802141c2a784fb06b6197a37dca291ada04fc53d465f8076002c4df865f0a390d6e03285ff14390a160fb859b0016) (q (ReplayFast.packedGroup 6 0x117622e88c287f301a422e8ba287670e546534389808a363a19bc03d07f1002e00585510f3a0a6451c4095861a025a005ca470bf6291c005863f0aa202542a0854f066e163c26d8a750cae279453784cd0876262a19bc337049a0e2219bc0170c92192c53c409580020ea41d9834c8017154400083a907660d342a88a47001618fc03283a90a82153c19b858f007a2fe41fe84df03de025474a8ce0866f019419b854f0a82136c51e8a43099a262c2108681147d002e31f863300150cde31f832f066e00e41d485410a9e18cc005806503de054c670809503323a545fc84da8caf00045368335149d002e2a7854909fe35dc2fc800b14e10cde000865714a20cdc5084657866a0ce45094551946a17fc32b8551000228bc1478a2c8f7704d464e46578c82291a2f5c1391a1515463208a470c8228d464a85eb0f8215442cd87bb1a3e1f3432b89d68f9b000414d8a2c8aa300042a885490a82153c4f5829b14a51f0607787bb80020edc2a883a90a820b6c24c89370bb626ca2f5c5eb192a40c454c45eb8f7632543e085eb01de00f437683110f9917ae2f58a9f13e210ac54d47cd8aa2150424c814307f61f26033857d19611f062a88549075e150468f82f300da126465882810afa0dbc1fd821f0022046a3ddcc9514ee29cc2148a708f3b0004516400b8a9e152427d8a75001629cc21389ba86970ec41d2834a8ea3028469e43d5802e03347e441a7802e03546b1401f872636a200bc3d5002e1e741ea801f0a6214ac3e48561034d1cfe1e381b5072636fa398c2b10f510f860868e4e87ab1f241f08ea30a0e007c39883d50e7d1cc675185070ea21cc23d8c2b1061a0c1a1ebcc4907ae193a3d4c3c91bdd1e962b585a28e631eec28a8730834f15bc28381a68f3f1734300479b97222f441728b368f23158437747718f361dc41458ada8eb30edc3ac478d8852110c57a477197f60a3c60d45a3821a168a3b5c0b3028d1d6e7f88bb08eb3000416a47518ab223423a7c43115ed06860d08c488e9b12d4048874986220522395c53b09c51c6e1468b78839b0734280465f80023632305c3c7036a36fa2e2c5311d8516c612a8bda8b07037415640178a66005a238c55b1c6910962128ac887b7024410443d78336185c28043d587ae0f542e6846b07b3127c37f4017802e007c1ea83db0cbe0f643d287911c76184c3e843d98cbe005c1ec83db19da069c2af87cd0c261e320d3c56f034e15c200bc3d907c20f5400b87510e9e157c2b785091d861d320d3c1a70f3d005e1ec839907b63a8423880171c7e160c1318e9f0306039c2e283d50ade15c41f1871b094a1ec2238c32f003e1e94238860a87b30f641f0801f07aa0f6c3d287511c761f4430987910c160e64238c0911fe90f662b0801f07ae0f641ea83db0c9e15c430b849f09f633bc280853b0336124c62485b108e21d62377c4a50ae11a7630b8cf0803f007c3ad84270e921dac34e872a8cfb1bbc33e81028ed7007c3ad842d0e920f542fc8bb48eb70f543a483d7175d1d2600f8421087210cc1eb869d17791cae1eb83d50e5630d421f8c308e5710b42138c388d7b0f2472544898a76313200fc0170b061224131801f0d7a107404b8313173512261eb8bbb002e007c20e86bd012e0f5439584890eb60c4c3b84489883a005c00f86bd012e0f5473f813f09660b5c58f848918451cae20e8017003e1af404b872b1cfe04fc7dc472b8d7a0f54395875b02720b0c3a4475b9852107c6114749964a107c591472b87ae0f5463a8b78891312243b5471f98461094612470f986610bc222843b18691c0e210842d15f51bce7fb8ca68d7b1af4379842f08420f5456046fb88722c02379c6bd0de60f5c1ea843b175d1bce1eb8ac28d7b0f5c1ea8bb317761094563447187ae0f542e68533012211c234dc52b19dd05c60b882728cbf0f843a445a3879231621f0c65f083a0f5c00f801707aa1a6c34e83e1175e2ec45da84311582025c09f8b9487c30f841f4c0b304410f8632f86bd08461a6c34e841d08422f242128ac907c22ea400f8017163600c424486f31a7632ec04a8b4b16be07540a785a31996320c1f446f38cbe1a6c34e86bd084610945648bc5027e2e721f4c5a307d10f8600f801707c11af632f841d07ae1a6c5dc869d177a10f456183d7003e005c04b813f172d1a761eb869d0bf22ee234ec69d084218fc2fc8bc28d3b0f542fc8bb08d37197c1eb83d50d3618fc34e8baf084e2eca34ec433083e2eea34dc3d707aa1a6c5d7842917691a6e20f843517791a2e21e8ebe8493091c124839e8ce70c3c6d0465f8f921bfc3ce85bb093e0f5411080b3092e069c32f81690a661caa32fc52d0f61182e38f80a30f2117162af87c08b77121c11041a7893e069a2d8c70f094a1d6a2d1c4d3189516662a68e0e8aef134c1f4436b964e10d40b8436786d60d9a282c6d30db61bcc2ee85770c2913ce1888caa891f019c698445989a6375c19b8c8287bb0f745e48bc308522eea224c44916b613bc5e0444989da13ac5b043e389a213345a243dd87ba2f142168bb887bb10fc2138bbc874f107c6838f3886b7173c38140038092000473e8dd48003000c520800106b60e9c2c98dfd0a82153c26f8dcd095e37421d3c5ff00020e9c22c845b16b10e9e0008d87076e0ea42c9848f0bfe0b621adc00115c2) (ReplayFast.packedGroup 6 0x27da516c4691aad28a62148d52876b0eb41da4a278002366a3acc5911e510ea61d4875884eb091413a45a9878a16a24ebc3bf13ad28961d58fe6944700046da439d872a0e72510c0011b75287e2988e12943b3b1c7e8434380020d0a1dbc3991c050ed61db83b486570cac30640e7830a039a50dc2b11d9528667928a179b0e171250ac329035e3362509c0df05ad0076125824d003a190465e4a118d1a2e42506c5631f6e0484119496b849a092c5868b0f051e2c6a4a2c24d04962e3c5bf828f17991eb61cb8e268f0b044c32090188cb7143c4fe427184d609c432d47798626051a3a1c63d06a11cf64f783508e531b9c2f242bf857e3a6a391c24f16211c6e7398f651c59161624f814487c7158432843a78a2a15ba128c4af1db5073e0868300822740844a28b8d051a2df2076cccb1efa2dca05dc44917762f2c2788b5c80bb2d9c0e78bf080b306f469a402385ca1de200ac05d017604741d38015003b28545c94015802a008c076824d003a0944125831519b20f8c5b9896b0d9a025c74b81bd095e044c02c43e3802a093400e824b07c625ac1458299012e17345c643e3849a092c2fd8906874f09341258b0d161e0a2c589405d817604741268015003a092c1ab83e3161a2c3c02e828f051a2c6c5568d05191217f458b8b15074e2c621f1c11d003a092c1ab805d07c61c6c2c28ab88e37092c1268b6f052a17ec5be43e3823a0d5c02e824d0e360f8c14685fb17191c6e126801d049616fc8108585872e1b321f1c11d002a00741cb80931419093e1618b708177284c08e8357017601745c940bb8ede047405d824f072e1c8a127c24d002a0074128824b142d02ee3b78a11017602fc059811d049a092c3918393062a0f141278a19024a0f8c2fe902105862df21f1c24d04961c6c5c4424f823a0054127801d04a2092c04b81f903fa0f8c25787990e521cf412a8e7b145a0eea1f1c585002a092c3a187851c7a09543d683ff07c62dea394c79907851c8e08e8015003a024c05f824d04962864092807f00f61c8c39484af0b9a3bea50cc24b05862ae250bcb851d2e024a02ec24d1706092c5b8824d197a005400e828d157a35b46798097012634146448b57173610740fc8b97172a017427687091685284e08e824d002a0074128824b070625ac0498e97023a005400e824b049a25ac04b80b30046284c08e8015003a092c126896b012e008c1458299171a119c5c4812102262caa50ac24d04963f045c14a1396de0a4c5be846716f2044c6b94a11816604741268015003a092c0118907170a025c2338113165d2836126824b157a17ec4a245ad8b5a3532505c70315e90c0e18383030c95282600c800f01d5281e2e28ca11e4928161918393069d280e2878a01894e15ca4ffc3c9021a08da4fcc5df1c5913fe26281c109fd27de010801b13a927d628889fc93e70c3463749f18732080a33ec67d0bc927be0ae8c4a93db31ac625408f811e022401249eb8c5a06f476843e78b36108c2e0403180620f9a4f4c0a9007e005a4f3cc590b130e8411545878b0e0e5419185890afa16a24f2c06f082927865e38b3702462b324edc49704ce2de24ecc1af03720f5217ac5b505ea0d9c1414017802e31724ebc0171fb9275600b8fcc9317005c80048d1802e30f23e8c01718c51f3600b8c708f83005c772479d802e303238cc01717b11a2600b8f2a8ceb005c7034657802e35ba325c0171e310ed600b83b4873b005c1ce4649802e3a9a315c0171c0116a600b8eba8b1b005c7574579802e18aa2a9c0171cb5062600b81888aa3005c647454f802e387a27ac0171c19123600b8b688917005c666445d802e1632012c01700490fe61888304804f009c2a68ca11b9a2b841fc818b1a890fe62c984f50c922eec1fc8ac30a9e32842468b1709162ee409284410fb611740a581431a4e2e1a2a7c1e503ce2d1c6fe8ba289eb0fe4650848b091a154c024859309ea37f42a885530002375446144f59b9a32842a68d4487f3005c650847b0a9a37345708593049613d41fc8bd91a890fe603383f900d22e1c1498bbc89eb154c0008e8f1b3611745c34027994211ec245848d08fa37342648d87057a2b8419784d7004e34845f58ca5009a019c0348063170e2ee458b8b4716b62cc4122802f029e028409080c70cde19d432986f70af21852013c0171b9a135c650847908f6122c24685530a9a11f42648d87057a2b8419780490b26000412580270aa233ac6ea84f51e2a2fac2c68ca50b2a16cc026806f02862abc2d48aad15622b3455d8acb005e180c2a745a98b52091414a8bcd166a2d2c58d8b5f06da0284017814f0db21c6432945a9971a2e24221881a8aa300045dc8b1715862ef414e8125052a110c5cb8ba3170e36ec03681431035009e00b8dcd194211e4245848d0a9a11f42648d87057a2b8419785930496192431c8bb9162e2b0c5e08f15004e0494301858d0b2a16a42d78bbf170e153e2e78245000f001c30a445d84d23284245848d0a9a01246e68ae10b26153c2a8845d0c922b0c1488ba31b8e3512324c017194211e45708593049616b42c68edf082515462ab8551009a01941fc806900c62ee458b8b5b177a2cc45cb812106b202842f88689177d154670980988a9f005c134847b0a9a092c2df829308ba0fe404c802517d6367c0f98ddf1745))) (q (q (ReplayFast.packedGroup 6 0x32ac16f85af07be0f145258a27170228b45e58039175a09345b08da906f607841948025013e00a420e846708aa2f1c5e0805f0056297c59b402b804e2edc20286a30d4a1a9c34c867b193600d408184a50a3d00a601c824d00ce16bc1ef8cab1496289c5c08a2d1796009c5db86ed13e613cc20084210a02263412a893a804f292c0148047004e2b340158bc100a62f3c688846117f22f2c0308b910b5e289c746848f00ce32c41ef8b81178e2eb404c8d33003e27ac19a842708922632030c02900a62f3c6888bcb004e2b34230802b178209a403085a71a662d842248ba10da217c41ad879b13f607e42058bad0d560d6413c405380a600ac5e080950d521b5c20e859b0b8102560138acd00a6116c5e3845f179610740158bc10b3600a45b28a2916c22cdc2818135174100ae0138acd1d1e11340298bce804f00a404a8bcf00562e046e38bad1496011c0138b61146a047a013c029012a2f3c6888bcb00562e046e38bad03ce01dc525819b040e0a445c8838900da009c5d0411f85222e42015c095179e00ac5e08dc5089500ae0158029012a2f3c6888bcb00ee10bc146829717422e445d68d271a2a2cdc2fe8b6113c2077c11a8668812b025401483cf00a6141422b8bcb052a2e4408f8bc10b3610742c982cb1bfa37440388bad09921b245b04505879e0a545c8811f00a616fc03b802908e60a6c26b8dd117010f3e029802907da0a6c5c08dfd0ce10b2e5d08029008e292c14e829b175a28845c0411f949628f404ac29b1701014e0148053175a02545c0829b051e2b342478b90812b164c6fe40538052011c14e829905262b345c08b911492164c6e6818b04c900a60298bcf174200a45d6811f053a0a641498acd17022e4401e8a490b263734131826500ce0b2c04a90071db9047e0148bad0a0a014c5e7845f080501262cd86f9178100a62828ba100a62f3c5a68a4b149a16845c8868d159a1d440148b810092164c6dc8a3d144236141318bc100da01c458e82c708622cdc5b082f5023e075c1e747518b422e44282868d159a014c14d8bce8d1b00f422f81fd1aa916860298bcf0d1a01245d0859304c614140298bcf052a2b3422f83131a1514160298bcf1496141456685a117821d445c08a3d052a2e423a8c053179e141414d8acc8df316742cb8b9117a201d467d45a18a0a2b340298bcf0b4219c614e8bac8b43014c5e7859b169a2f2c2828acd088a2e84525829b170201242688d7d052a2d845c88071144114165e58505170219c45e08053179e166c2d08299175a34040298bcf0b3600f45d08b6516c236746b6845b026a1a865e38a29166d19c62828b8100a62f3c226828f0ccb32545c845a1807a2e840298bcf083a10b421f8bc1178e01a4808450597962e840298bcf0a0a10b421f8bc1050a2f1a282cbcb174214145e08285089a1992282cba10b26361458e85a1007a09941978263057a014c5e78b4d0b36134428285c08ccb2e842c98d851b9a385c65045a188fa121c650845b178d13ce64a8bc080a72e8431f8052879f36bc5e8405380a62cdc5a68bcb0ce22b34747803d08c22fe42f88bc117a20f3c02d85a106b6372c746813f163a2e4404b802f014209140328b610892053c332435b966e3a3c5e084610be22f445e384271a4a1a94374835b163a04843a8881b0f36019c279435b97a203bc3cd835a8ce32f2c0298b4d0052079433885fd166e01dc5e389e108822964334c04f010619a465f8cc91b5e2e446868bd08ce32d345e581e50052014c59b804f00ee19c45b0807300e22f045c8842f0d4227846d68cc88d43372c2f78b1d1b662f42338cb4d17960794014805300ee066c1008bcb004e2e0411a844b851a2e4211acb37009e01dc03a85fd178211244f0842f0cd9009e007807717962cdc77c8b1d023e009c28084490fc617f40a140279df210042258db70bfa37340138ca880a72d3411a806b00c601bc0368b61159a2f045c881d70052296c5c08ba10c7e2f2c529842f00a61a846634235846a0bde31f8bca846b29345258a6117021be45e08a39172201245a68a63159a00a40f2842f17423be46cc8f3b163a0af416582c700a619ac3348671197e331c22485fd178e04946d8848717a2031c17b809f023608d43e640539df22c740298083024a2972531c6d11741298652d8b9114bf349c5d04a5d8bfa2f1a52dcba10da20a345664a598df22f02368c063026a3222201c29d159907de5f78bd10b2e2eb4201845f08a611945db8bc1178e07dc1f3440385322e0420e8bef17a2114422d901d1b0e3ab45e38b1d057a1b4c243840288a32f2c2df841d176e11445e0846b0b3604fc3728b9117de2f4475686d30da21a6465f869516ca2d342818b608dcb166c147829317022eb401d8d6d16c213345b28d750d46076c34c8b4d04e60d1c58e82cd1ad5114620e8451178e1b945c8859d06ed1b965f78caf17a20b7c2cb85c10da21b942e785e494a701ac037844894a30c3c6374589847208dc29d8588949f004c00781d0949300ec6aa4a4785ae290e570849693e70e8c194854f13e5290662481db189528fe259901e84a3155c1284a3d800237521c4c001071115de01985768e0710bc381468b886a1a2a51cc0011b9128d60008dbc945f00046c74a138626284a02cc39700b1140e01c850289ff15ac27f49f78026) (ReplayFast.packedGroup 6 0x6640678fa084a30f04115424d821a0c12019c60d097e14f42a684991ba1005600a8032849700544f4408f802a023a120c01513b108d600a8586834f00540d341f7802a0f5200bc015002d079e00a89d683c700544c541e1802a1e720eec0150e31076600a86888347005433a4189802a195a0b8c0150c95054e00a839c829b0054324413f802a16a209ec0150b1904be00a8578823f00542a94103802a0622077c0150aa1028600a854e813f005427a4025802a117200ec025002b005400e405b84a215347ae4053844a089c1d0853b043d008e258814a802b027c00a85fb0bea0934125805b12d6251459482c300462dba00ac0150272014a04fc01506261dba011c0150622008a04ac3bf1d29020e2418b1480c30b74112405f890e1d6a02dc015026a014e126824b00a317ec089404f8bea0c2a00ac7c50bfe17ec126824b1df61c5c2fd824d0482092c25284a700a200540278cf10bb21e4c3868add148a2e3415f8b7c80a31c5c25384a50bf6090415e804f8ac21944678859f0b9e0db430186d90db61b1436983d107a617045228538809309dc70c8eaa806b19047f040338ab2154462b402b829e015c329402980ae02845f94027804e2edc0148bcf005610742118435087a2f045e38acd174232541428a10805b122410f402b974200ac0138bb700522f3c0168b91052a0a3c1498acd17022eb4228803b03fa114c23286cb17822f1c59b8483145216943518b1d0d320b346728577068e2d32016c02b004e2edc0148bcf006600b401a8b8105362b34228806703fa1b342328b1d06d62f1a016c02b0066009c5db8029179e292c0168cfb17a2165c510804102e22c72019c029179e2eb40fb8402805b00a45e78027176e292c5268019001e01b40338075166e2b345e0829d175a36e401682cd058e2c7417a803304e500b66dc825f04c60cf42be857f05da0a0c15d83668057009c5db8029179e292c0158acd005a0a7414a829b17422eb45c88b81006a01245e385c10da61a641f2827308fa2c7402082cd027a0a8c510404980922f040148bcf004e2edc01683e70da61a640a6404980522f3c14e8bad174200d414d8b81052a2e440138bb71496293414382d106d62c7201ac02900922f3a015c035178200ac5c88029179e009c5db805117020a645d08bad01de2c740298bcb03fa357c4fd804e80a700ac5c88029179e01445c08299175a123c5a68ba117de2f4401a8bc10b36009c5db86950d2e32fc5b28d2516c21eec59b4051806a2f040158b9117422bcc01d8027176e03bc367813f163a013e59b85a5178d00d6015866480630ca4718402b80522f3c0138bb70b3a00ac5c0803b05262eb45d08031178201a41428099178e07f41bb8bca8063009c5db802b170200a45e78ba100622c741398697197e00ec1498bad1b3a2d842ce8b651796342c6af813f0d4100c60158b8100522f3c1498bad1742009c5db80310bd604e45e086e5179500c65858139174100ae014828f179d00a60148b9100562e04320828b175900ae0188bcb0c8a00aa019c1a317a100ae0158acd00622f2c6d58b61009e2d340a78027176e00cc01a8bad03b21162027c02b159a00c45e58dab16c211a401a80291722371c0fd8bad06fa0d641c8886a806300ac5668cb917823774125803500522e440138bb70a0e01445a68dc7009e139c28084cd198e01940a985030d46153c34c803080a300ac5668cb9178200d40148b91004e01445db403180622c72028cd071bad013e5d68029172200ac5668cb91782169c6ee8759077a00d40138bb7149a13343648b611d16335c6b88ec8806b00ac5668027176e107431f8bcb08421c1c5e0402b80a6047c014c05b174200a45a68027176e00ac5668bc7086e017c0288bad052e2e0401a80331a4e3be459b8b1d009e12140418b410cd5017e52f89e080a300ac5668d1516c201440138bb7086e00d40148b4d0066020c33586991bad00d60158acd00522d340f181d7175a34545b0402b804e2edc0148b4d0066292c5138b8100562c7452f8b370142016c5e3848502422e845f78bd1006a0b0c0634035890a19dc37090228057009c5db8067195616bc1ef83c506ae00a45a6803700c200ac69382ff05f204bc3158d050dda024c5e0841d08d206bc5e58b6100be00d2030c4671cfd00ae59b8067178e00ac69c8bc0806b1124384402b80522d340138bb7083e375c34b8cbf174234945f78bd0805316bc12680271496293401484e700562b34516806707be00e46bb8bcb19560f14224815303de140c66b8373004a123462c82b70a8a14ec2a383bb0162088c26d8cb6805700d45e38027176e292c03b802d086e00ac5b0805100c22e046e38389175a01b40ee89e1010619ac34c848307c9018614b80538c822eb2015cd15175a16bc0158f20806b00a42d78053159a0184231844f006a2f2a030c2f700a62b3401484e7083216bc01ac4491a2a00d479040538052139c51684671aee2f2c6998448805319042d78bad00522b340298b3700b62f1c4f0802b004e2edc21b804f005a32bc7908bc116c20774336405b8bfa2e82029c029159a2eb40158f60806b2eb4015ca4b149a0a5c5c08ba1008a366479d82f10682319a014c24d00ce00e465582df005234cc0a98503083a1154012811d020e2f0404f8b3700b634bc202402980ce)) (q (ReplayFast.packedGroup 6 0x169e252887e8447169c1118c510c4b1e4448445fd8ac20e9a111cc51044617f4306c791138517f662885610f220e9c43f45f180c608e22f5c56b0792316410f81c102e116be2838ea28b4f02a42ce8c510ac2169c37788f08b4f0f041148c510b4d16a625289088b4f15842b884a50c26242a054c69d0151169625e8557143d14a600e852b1dce18dc29445a180d214020d8c1b1003911b6207846c8b3b365c2ce45298a5200740478e368b3b060c6cf8e2b019e00740dd84ff8a5627c2111c3c10ab2148c1288223189902a6295858d1c9a06dc76884ff19de01bc29e801d0152094229bc207040600e429b41998036003c0cc4409807210220abc1570601083e107831b1f050cc615383311f050386070801c8b2706ac2c3c68500190f4e26083d28a3f0e546d4445d87920ac41e0858d005a0ddc0b881891de63162016c1ad02ea00b2092c4d1189503de4e8812505be03dc2b08cf10ca2180c2cf85cf0bca1b9c37584cf0d6e091c3b0835f0c4503de412812508be11741e480f688ab0ddc2a28175167103de37f845501ee2fb44e68613132d117646a8c4b1d26057437f8317138a129c4e68ed7137504964e8845f104a049428f845d0dfe265c25284a70c2627144dd82a3139911765f685610f221bfc32784a70c2e0e646c989b6824b0af42c988d5024a161c22e4125824a23522c9c2bd18a211722c6c3c11f39147e28f88d48b0f08840598c4b02ba07542c385310aae3fe437f8589893e12622c3c3170dfe25ec3e5899b094e158475186510c2214742f185e10d72137218bc5610139049615e8e93189605741de8a05044202d410583991c521cf418b8253073e17442ee86d90caa1bfc4d48125070a3d0222ec45d0dfd15ee30185e30bc202be057836c81ef14c411481851c7a0e8c38e80f68af31a3c26e4577891213722a9c52f1d890abe15784f28aa315a42eb864f1c5a167c301854f8bca1ba4279451f989e2522282c6150dee123a27ec6230d6e123a057c6dd09e500ae057802a805302bc0144271815e09c213ac0af04e90036057800c89eb02bc3294009815e0022279c0af0d25137605786ae899f02bc34f44cd815e15ea247c0af0d59123605786c4891302bc33044858566068a02fc05f0eb50ea61e48215077a0ac41878eb30ce631b41d480e5027a3cfc181446987d614b414e44678a5a3b1222fc9d108be2222232c87b0a26223222fc8250dfe127c25284a7138a26ec2b0845e88c70c3c50d445f8ade0e9c2838ec51399117605784a512e21ecc2b086510c9e178c2f0836d0c06314a22dc93d077e0c8c1ca8e1d1c4a27dc0ec845982e23daa22bcdf90ac23a8c74985150ca20db436f8cf088ab12944e244539d0a0db2228ca0d0441113e1918e2886f717344db4041879206d41cb804106f5112e1cc8f4e82af055c03881d086bf08341af839e881702bc2b486510c9e167c3088d4887a705f47ae43d18aae07dc1fa8bf4858314bc16040af8f8e02bc1e983d11cb1100e3148625004903de7c480d105ba062407b42bf8aca1942111c223031e02ac125814d00de0afa1eac56b023e08fa057c0af0f8d0f367b48cf0867b2b3c60283131b0d0bb61f5829c815f02bc3a342dd81a2038c00e40af88060f3405787bf0a120cf420582ed0f5e3b1c648818505ba1e1c51d8a0f04ce0ce451542ed8ac21efc176840b0896176c3c883d488971efc28487b887ab32441148e3d0e260f543a94419845238f41eac3a30742035406483d488171444397433d8f7e1444284850f067a31441e682dd147610641f5840b0e4910661e68a3b04ce28ac3b982550f15102e62883cd1476099c515818507d6283c19c878286b311c406e855b1f1205d41ac42dd8ac20b72057c0af0ac2100c283840b036e392c726805307420f2420c806f022a02a4115853d175633ba20cc56117561402205c56107a60f4429c820d0eb910160c18d9f1c56069c0dd80850401014e0298e4d030205d41ce40af8806141c39785150f72158417684bd0ab21584327861709be063c3ae84bd0ad63e3c05580af023d0ebe2ac8c570ad612f40be818f015602bc08f801d081e0afa055c56b097a1564109823918b2279c08f83af0155100e75187c688030f047024053836e392c726805307560e840848c4d1f6a069a1f3c1b70a56060c4f843e5898a07040bd8c9e87bf06bc0dc81a687ab1c741ce8189046d0f3e1ce858886b308ac1d0839d046e279c0d9835903110e76084839c8777393c1b5839d820a00721c4c18504523e241c4438f872e364a1c4ce3d0746034438e8189003a0e8429880f781ee08da1bbc3c902e208da1b9c36b078e156411b8c59037e151c0d3808306b50dae0848e4886b703bc69643598a8e020a19ac10906690cf65f68ec70e650cd608280ef08e10c7e081801d07ea137217fc4ef1d550bd672681b719fe12f417a42f799de0bd627e862906a90bc6191831e85db083416ec3d307a214e2168c4ef20290b2e04882008583024410242bf8ad638220f6c07b071e07b215dc171047d010615883a306520b54528804100390a8e297818500b50a762e684af08e90a3e1e080db14a1020e0d384cf0161017e02f8082851b0a2c60042878346087a142c2c1044109e609c82b7016109ce1398af1051a2f9a139c28b05222b52134cbd7052e302a0cac01d032a) (ReplayFast.packedGroup 6 0xe646cf8edf077a06dc7258e4d01e613fc1d58f950c52061c385801d004a034c76685f50089000e02f8493077a025c08b8291097a155c6a2866909b63bc4361817f0016026c3248295064618b41ca81cb069a14040018d34852b12f41e588dd052a40641a0829d0c66230a14ecedf0af6152c32385c311a10a56320854285230f340528ea3104614542688c4b0fa5025e24983cd00be13547298edf077a0a442e684af058e0a7423983ed081e103401282b51d9a17d416c85b70d31017e34e82950926017c1cc8d9280bf124c14a8399079a02945038659096e016416d86331e7a38cc4618deb012e0f74504805f10310b6e249829507323b7c33588dd05b63b4469581bb082217242e185ed0d120ad40124411918632f412c809685b70b6c6e1868100d2081a16dcb3311850a5614a80a509260ef4208862d0c6618dc1e586971c66230c04d86a11412103c03286771c12100c29d854b056a0b6c62b4411852a124c34b84bd082217343238395079623742a186a1081e0194280454382263f841a38a230a86137a208c4bd1dbe0ef404d841111ba32bc191839509f60d3429d8df2882310442e485c30c8217b40129019056a37cc29f8688852b0a5472984930c6618dc46e88c3058f15ac35081c70be10a5614a8e530ad6124c76f8697097a15ec27d840d190e173432386a1006a044c2fa82c704b60d1c0128ff90ba91a5e05283cd0d2d1a861de8093181e3e6401c8eb88d2f15843f586ff0442121c04e8820852b124c1e68e530ad60a5425e8cfd09f6321c04d8dc30823191c78b8112852b394c148c7e1013623745638b8b05220a545d38641179103ce0db85011c8a1a346778d9f01ca03cc2578ee7093216dc32440f38986367c079857d08220ff4324811501a6345a079c39906aa1a5c07983ab0e1503961de825901ca061c75c4697804a3264766800f0be61a5a2dbc0d3022916ae2db85ab08e51a262e186888cd717ec323457b897a13ec0398cfc88af170c30043cd879a148c25e80a508ae3bc46a2815d18961584350857088af029422b857b0d49115e1e68493014a135422b45d3983a316226ac56b042a148c25e8ef11a8a155c80586c3001613542e9866a88af148c25e82bd0d4a3a4c678861708ae33bc43f46a58f2223321f8c3f11cbd15ee2288624879b0f342bd84510d470c5c488457b892602942bd83c905620ef410a8c6d1d6604f418783a9183a0c1a2bdc3cd0d4a11f415e8c4b0af61aac0b482210166312c352849f1d4633c428386a30c2e06dc356ce450d1a1262355c4d10ae515ee3db89750ac219442bd8cf08d4b3a4c18b89c28d4713444434555894a23321e6c555092602944698561074e20cc1cc83cc8aab02942aa86a1894e231a2aac6a10ae5124e05284930fd6155435186ff1de216ec40f46a3814a124c40687eb1916208a249c555014a149c37f849f094a124c351845111e624246458ef112211a8e45b88cd1d8a1aa2249c4a5093e1aac35684a5093e149c24984bd0d4637e4352887e8927322c29389c307c637e42ef888719e23b340db86171da21a346778e45081a130c24983ed00491ab6252849f131e1a8c18b89948d5722dc46686a30d53184c46946a38a4e3b122aac5550dfe029435146a7897a148c73046a38fd6088440687eb1916208c7ba84870aae207a350c8d30a26231a2aac555014a1bfc253890108a2231a2aac00b042a15ac35084bd0dfe127c33085570ba61a8c2aa866b88f6047c291866b1f1d1a9634e8cee8cd7148c33546a387ea039424b46a1814a1bfc25388c71312322c4dc469f8a26221a34cc56b047231640e081c707420eb462d864885ef06dc2b582f68d2f0ff46234695894215c2349c5191d451a3e25385708ccb0394523443d9206145442044258cca10f42118424887b2ef421e8ac28ccb2ebc5da84311581192633280d3003916761e0801d01c20604116404585b20b5c022848a855f0e6c32342238396070c00e41958ac62422052c195014a088c62882af1e8e3a8c40d85190fbd01664f58c9500b10abe75182af0ac215c4250881d0c2620220cac223014a388c0ca42f19036144c41142af9042144c40c41958b3a1f8475140a9872a0bc2052c3c1032a08a40ca8223057a02a4324869d071e33c434785611026186c30f86510b9e0d7c739824705c60294157468f8ff2184c3f84649832a149c111869d1dce192434a868c815302a40cac68f1c463a942ac852704460f043498cd1189a0654207869d0a021a560cd82770fed1a4e3478527075d1a3e1118ea30fbe145441146498782060c6cf86488d1b14f46d346898baa0092342c80d0cf7184c411467784b63c6c79746658cca007233ac47b01dd0b6e16d8671800221f2336ce430d161d3c61842bb87920aea2e9c5d31d9919ae25e84030cd30fcc805466589162952330c4a7094a26ca32bc53f0161192e2b087910cae21fa00fc1bd003d06c60dd81b08c9308b4070c0cf01c1088e324822318a20f0432585591d8e33447528523189a06542b1830907ae01bc2078069096e1da418789631f6d195e3c883a713851956283856e8ca7167c30187008c97088c324865318a2084c32587910ac60c2463483a71342054c4b7465398a21bfc252898f0c26270a325c79110fd19261118c51078216743c882290612263c20586130f55))))) (q (q (q (ReplayFast.packedGroup 6 0x1bfc2dd88b88aef37e432888cb0bbe1e7a227c395089d136e11c8e8b02810d061e38c59046e14ec1a044078bb625221f8c10d1bea27fa1dccdf1117d0d061b58373037e069c38281410072089a157c087028909fe03885f102910656636813c831f170c7904075850a0d7a018c075006221fa094c3b9025100c603a8031080e09fc0ca83f119e2185c0c7427f80ea065413f85fd055d09fe03a83f10682388c291827f073633c430b866a832b065403a8031080f15842b785150c9620820cac075068218b41ab82df09ce12f42918e61004e06543298650806300c403a834106221e9413fc5610ca215bc2ef850719e2185c13f840681cb18b41e28213077e0e5411a83231dbe147c0728d1b004a070c1a78f53003a0d3415b8348806301d41a083f106221e942b086510bbe0e9c20380311385101e2b785710a32127c30085cd11fd0abe4d08c691215063e2b584bd0ab2388c2918c5709f6136c0c78db7055d0fc603a88cd080e0d0403a8543121217ac6fc85611d460e9c2838519136616bc627880b07e2208a2a1c563148215ba203c34100ea150c1888561080e19442b785df0a3215c4462849f0f3d101e2b083c9021a0c446fc8ea30ae2141c28c849f0aee194411085df0166395c0a283d5007a023472f84068aef15842c589868a87150c1a0831100ea15dc2b08ea30a32290447f84b50b1717341704543868201d431682df0a8622643a08ea30a0e146446285cd00aa102c45a45438c5a37e42a14577913231a445e45439d46141c28c8a4111fe23c42e6805484fb21443ee8c4f106101d603a86ff0bb612942bb407580ea15ac2d1834080eb09f403a884484fb01d413e85b71f6d09f603a84d5068201d413e83110ac63aac30b856f0a0e09fa13ec28f0a863ec4429407580ea162c13e86fe8b1701d400185630ae212941e6427f84ee1c6c0cd8f0684fb12943fb419d84fe0c1203ac0750bae0d0414785db11c101d61a080750ac615bc28c8571074e139c2b18cb3033a267203ac5630ade0e9c2b885070622139c1a5871b00ea09f464c819d8b9a0672018c3c50ab2162c38d83a5056e09ec07780310459175e2eb862f0ac615bc52086578bb6228a324c5db1141175e1a085d70c5f158444d86298b7615c22ebc5630bae15c42dd8cb3117d175e2b1830d05620f142b885bb0bad181e44d8e6311c117c62f983f88baf162c44d45d3828e052401b80f08b8f09ac7d545bd8942129440d45b7894a1f7a2d7c003127d15de00187fa8a9702fc44945439cc620ca25dc8f30c26244212ec19304b910f621e8519108903ce07985190a2a259a249c8ad08ff398c48e44078a3226d2069c48b01a50d261a4867087bb0ec478543d7800603da1d7c063080d08d61e2823484e3091c138434b8ac20f5a181c3c906050d061a5887f06821a4c4d9434b8dfe12841a088770cc2206c25085db126e3a8c28a89b91f5a16ec463434186960d0420e86ff12da21fc3d389091ffa149c25585cd0d6a31a44cf862d00aa263c30883e30bc61784267434b8dfe12941a5800307b90d2e1d783410dfe127c273834b0b9a124c264819d8ac6083424f86510462177c23f85d70bb6067429c860119e2181c189859f09761db426e44938ac6152a1a5c49f0bb61734470831306950ebe1a086ff094a127c42287df0bb6214c18985cd13f218021a0c341075e1bfc293811d083a25b443f87a70ac212ac75186b50a2a270c25e8e61133e19442f185e1099e186c67843af8dfe12941d7800307990ebe37f849f0a4e150c1d784930b9a15842a5cea30a2a19442ef86010bb60c4c4a34543893e17342dd85db0ac2228c18982e08a53180c11080c30172175c2bb40318062069a26ac5db10a5130e1de8c54892715ac24980ab021204140a6835b0742035408fc11f043d124e1e588670873184c44343d981421de2055c5590ad602ac06a89e6879715ac1f283cb01aa03241ce811f04710f2e2b583e5031a0f3c08f839d079506361df818d04490d061ec83408823398c3fd434180060d041eec81f079b176c3fd43cb98b20eb432b89e686830d0437f86610b9a0d2e2b082e185c219421a0c00306290b6e31b86430a010b562908cfc85270a4c7f042c7807600e41a5865c853b1eb43d14295881a171c31485bc82472cf40918aea85273e6465e42918a76340a139cc05195e11ca134c3b102b6122a12dc4c304b500c60e1803084b718bc19542199e9a0b6210bcfd7182d03ae075827304d1073648381cd05261dea0e6cb7d05162e320aac21702a903ce430851310b503ae1398ade81cb09ec0e58d3481a7007407080b0814b111421c8af6804311ac01e84728007000c18784931d663b7c09e80211d9a158401285c30c02025e24f85708043000c249830f1c3616bc01084930732000c7598edf027a0c3c15880a5077a19cc16a8c1d1e7a282410c83050cbe28bc31486468043025c0018493014a3acc76f813d061e0ac41de867305aa3074504821904b20c14075865f1a6e008431481cc812f02942498003061e0ac42b583c90ba5017e191862d078a0e5400f8dbf00330d3c39b8cb6800716bc052849300be000c1e680970732367c76f80e5022e192400c81bb0a5213fc103800b00b20574034806707963b44314863301a628cc3b8825b06822342069c5ff18960f743f440978b4a) (q (ReplayFast.packedGroup 6 0x63e751860b0dfd001e003818f12a6179640184d18732121e2b086ff094e194467885cf0c2e167c30185e51b261b9c3bb84ce800f001c1eb84d1090e203233cc6271e69182e252850908a513462688007031e0e641eb855f0ade405428786170c420d246c9881088a7157c22944d1800e0f5c243c55f057a08ec2b784a50a12114e80a86510c32114a003c60b101a182c0c7800703060f9c1df8eb501ee08a429d81190abe15bc2848df11029001e33c87110fca312c1108ea30ac2194467886ff005e13442f185e10c06121c00346798bb215843288cf10e2a1fac2f18603013a1412305c60b0ac2194437f85df093e129c4c485cd0489182e0c783990cf203dc361860b077e08a4632853b02321b12364d01712651b162b086ff0ade12942848df11341182e2b08571094a37c467886170c1622f4627892e8d8715841cc8bed1be233c480b86170c161b1445089330e7a14c43618d990c8d1b166278bed073215c4253861e8cf30e642b581b707ce33c430b8cff0ac215c4253856f19e2185c30f8c4f189613444a3461f9b26231a1b6c51512e9063e1b6861f10ce0f1c1ca80a90692117c2af823b093e194467885df0c2e09146df818f194d187e1b689f51ca6117a1b6c36d10de0dec23e836d13ea117c2b081211d460e9c28c895d1de2255a30ac5610ca2173c67886030c3e153a1b6c6790ac219446f885710bbe117c1eb849f00623b7c12285c90b8600946e083b1074a19047874245862a1802121c519140104862b0865119e23a8c2b883a70bc6178430185190c2a1bc437a848d0dba1ac4123824504860db42558f2d02420b1233cc9831be20f5c4a98867125217642b0865119e20e9c2f186030c2a1bc43c4848c8b2f12cc06f8a43142500fe670803f00720502080cf8908e23a540ba83a31e0a0402078c149028212cc0784577896603740a344f3896a1ce2256cf6d04410cee25a8fec863f155c18f42418482197c0fb42e989663ea2173c57717b616fc6b58de118090a8667284dc84df06bc7b84101803a041c7b5404793320c4c4a5804704dd02ae19a80aa808f0c4c11786c5096611f408e838b04aa0ba47ad80b313b612b43598679020226ac1508047111637e446b4101854e09541358fa705ce0a7c1088100850f0f1c14342e986220e2c30982550d8a12cc4be855705d22584150814d10ca37e445942e9863237c419d4047878e03740a6901f08e21b8c66f8047043e005c62c42a18232393c09886e284df0c4c4a5838b06261b14259847d023a095436482a71eb602cc2ec89db04de245410682491f060c7425686b109e509be13782e90b2e0a82364c31112f10cee19d8f7312fd1b1618986b99296176c4e346af814a1aba35bc3a302b5029635b80a5091d1ade219843f08822bea0efcb49167e077c558442d960a2fa42168afc8d5f2be458146ab84aa2392350c08d010e007234cce2f1dba050a34bc0d71db119fe16b82d904b20eb41598189043e08dc2a281090bae09a211cce4d1b3e0e720f0c1890a7a14ec10f8239075604241ce81e102b5058e153835f018339cc13b82211896015c06080b702c519de25a81488ce30e5c3c0466ba00603c40818ec08cc3041c72b465f865205e4708464b8966192a32ec1f70931192e1e3836b046e192c0a3465999ca35ac0a04653893e050a061c3970185192e0df81f68b27098c67345779836378c5ed44dd84ce126a24cc49709320fd423d801c82c7058c2c940fd81fa25e2244cd2907010f3e1c989c085ef0bdc726433184160cc410e42e3861a0ac42bb40d381b60e741e781b301a506f60c08226818706f42958206817315a41108c4b0172030c13b82331c5a3aac0a780570bc617841718489073e182426e43df8a6238f40c283df040515de1f0857687b714c41ed462f810a00722f8ca070a620e640488c5e8baf05dc0c3801c823f15ac08f45b390de188444440bf817e104a0bdc3bf1d6a05ec26dc1a704550d361e5834c891f30e4621843b16090d5664c83551f7902fe4f280be818b3f6c3878a0a817f16cc64a8304817b031405f80bd105503163e980c50fad06360c6839c86f70dec1c68031091e27d476385fd1391123e018838d13ea158407b87b3132204742b786510b9e146467885710c22167c246867e86f700c41c6837b13ea233a1bdc9f50f6615846fc83a706f6268c32885cf19e2120e30d861f0a090dee6fc899119e2185c75185070a320dec02a4373856e00720a6c36b06e604140a6835b01de0e8c06a81a7034638421a6c3c101b60c4c247818d044a37a40bd853b073a136a1a4c3bd042a0f1c1ca83231c3a1cdc1a6877d0e160d2409784828b6f176c47145af8a3226ea2c5c6430c822fda2bbc3c907e1150608685a306d627fc29d8547037e020c0f34341821a0c441a0448f81b60f046cb8251044a0dac2a0817b09163b221c6c791071904a60a9830f02510e364fa838c890b057c203c321091d0e361c68031080d120e2428b76871b0e342b08031090614442b74483904a0c4c2b086511d4615c41d385df0a32127c24180db055a1e7c4df44838a32127c2dd879f11950e361c68031023a27d407b438d806227d441289970dfe15dc2b086510bbe101c06d8313071a127c24384830c020b5c3208ae1164115de37f84a1093e15842c58df90aee0c4c2ed88a48b17) (ReplayFast.packedGroup 6 0x29e0198259000e048401883990362158c05380c100060c4c3d6829d0c523c7445f40c1814e00c4068816301823a8a053cffd0062069405383cc836300c413981b10582000a0d8c03104e606c4160c1630a0909ce0d2800303631e443f64125896a09ca090c909006204840b181250ac6270c04e88cc82c70e64503818b0b9a024425a82c11b2613e47f741218ac60482092c56300620694090ceed103d03467fe84110fd5029e74f83d68067096426180a701ee03442c1836d1e4a17140198d8681a3034467187bd06da0bac4e681d50066058c4a440d197da0cea053c0d10986096409080a71b3e169420280c183aa1eb40608947024a228a060c20d054e0d7c12489a7018222fa053c0d104b2130c23e8007090e029c651815d1896182a090cce309850346245893d0ab6388c1df84c308fa09647518507014e367c1cc81a5030608b406881b1040a023c7fe82f0814f029c4a38121110d029e268811d1d46158c10685150a26214c37f84ab099614e42ec86b30466029c34844d19d46134428a8ffd104513467fe87de8917388c26883d6880b0ef41eb8dfb01be0c4c34b8ee9091612cc15a81bb08061012261c0070986244a011c4b301be0c4c01183168987001c2618ca302ba388c625889a8987001c26185059222158404e889a89a303741df84b31bf60c4c7748317056a3b3c29385cd0806191a261c93d0ab60efc2618d9f073214ac0c1822d01a20b740d8820500d21a7476844c39d46244428a8844890f0ef41eb8dfb01be0c4c25982b3028e37fc0a5444b86f621221b6c8d50a86222219dc9cd11121454671425984b2254a011c091004509661b6839906760ef4243850509a23a7c12c831308960c8c1db8c55115d112e1de839918aa22a212cc36d0676121c2688e9f0a0a0e641ab8313098614fc4588e9f073222bc36e818b1e4a17142d2841d089609641fd44d18a0a0ef42ca85cb09a20c8c1db88af08a22012268c4d10ffd172e6f883d68b2b0ef40c18a0507ae37c44ad45058ac6179474f809d1159121e003836d06760ef43aa8561090e23ac0c58531076e3fe4225900707620c9c47386510b9e177c2ea802519e2165430d8504890f15842438e9f0b95121e1cc84868bcb1b7c1eb44058a561ab219dc36d14321b341b683990bca101419d897b1be225741918797115e1b866f283a1089d0cee19d86df12410cee1b683990dbe338c283851312d202442e6833b1fea22c403a895f09b2012236fc50919c510161cc852b080a1eb436f891f115e01d44ae46df8ac6338c289809d0dbb22ac04885cd09e60cec643833c8bcb17941b646cd800e0db41cc84870d9a286447546cd8ac2001c1b686cd11da1b6e284856e8d9b158429584050b97027444a4487890e1fba2c6c5cd067514fe6f888a8834b14ac20240298ac63124119822118960694014436d86da254a014c02f00510db642f800706f60db44748543034222c467185190a2a14fa1b6cec706da338c474453f91563bc44574493829a0cd40be82370d8e050a010c527004101b60368e48880f2034253898886bb1f441a741738b9635820a8cef1118d001e0b9895302a2124c0b9800706ba22dc4c780d30bb624a2069c4011bd216340ba853f01a50d760b98151131e15843144151800e124c1ac8173116e05cc00384930b2e0d741058789132e24a4153901518960e7c31086190c3a17640a8840686bb001c0b98e4b1ca639341d083ad01ea37ec1ae43d18212041438e810307a20e721aec20b130624a41538f2d073e0d74678449382e6124c1bd8866892705cc00388670242165c494431781be3f64509417382e6001c36686db0dba078445685f1062e0e6430483cf03c2124c6f88958862f0c5c4bd46dd86f6217a36dc45300611b360b980070d9a114c1e785b314323a8c4bb85091be22572366c00702e61b3436bc09511591b4676288aa8d9b05cc00386cd09661b5c75186d10a2214544bd46d79d46141c36b88631d8a143c42d46d78a0e144428c8ec512d105665f5817f02b23512369cf31025d1b46430850910c51b3e1f98e0e8d9b05cc7518c4b02ba217c651836c8caf195c46646c5929219fe2ed89c48ccf12c4762461f8abe22222f1c1bf17d50bae46a850911a505ce0b9800705d60c4c1de83991d46141c2f1867e87730ee446a46098626130a2f1c0cb01ae06241018207010a175a2d9c0df077a0c4c33f44cd898a0e72019c0df077a0c4c6fd8ee907620ad401983498bbe0f8a019c0df0966125c50983130c02170c319803300490bae0b982eb06f600c467883490b650bae003817301be0ef418984b31bf6125c34b814702960a9407a81090132118430085df05d5114e295823882e7001c229817303c3319471580d5019207820b9c00708a605cc4518ea30a0e08e44a483990a121cf450b8946847308e40c386c482e70a9c1f18cf10bc2178c30b81730e8a3a8c1cc86030c3e12342898ed282e733c42b081d50416312c1108249073e00bc0a88609013a05cc33384cc8d8b08e40db808b0401114e003845307960efc7638e9506f63a8c44385091111114e00384530c17228c090883288a7114c1bd88531cc621fa229c4b30c16214c259860b0ac211f41d389470aae251c22986c39eea2522305c121044202cc625815d0ac23a8c283809d1c2e221a090c5db0241))) (q (q (ReplayFast.packedGroup 6 0xa7400c80170792043406c82f9038237d41d285951fca0dcc36380711809005e1e480170646178c06c817118b215141bb83c903460adc23d8e570602179c1ba832b027e17cc36740178aae0f2400b8191127a0f742d283511bea361c17e40178aae0f241b6801717d6087c19d8376802f155c1e48a4f1dc20a4c07483b1074a3c6c1a78d87002e0e1e3da849a86db148c0cf85ea86cb361c26b8350818b3f6c062870f0e061bea1a3c3eb096211aa182c557068e361c2cc84e28607155c1fa8193149e0bf67b784e285f3043419185e31c4a0f9400e41c18a46067c0e042938b6e05c4260817f06d9048e1e482150ad6148c7788159001605c42438aee81b30fd40c98c07070d0066197829d00320c4406c4019865e0a7409180d90032065414981b106f6405c44088351cc6215213fc8ef088e15c4801858482470cbc14e80d9021a0f2409182370b4614ec0bd806504fd048e00c837b065e0a7401880d9032a187c0d882f9072a048c2b742f981b20cbc14e83a50762160c39d89fe85770dec018861f065e0a741e485a70537195432341b186f600c40d8883685270f242a083f0832f0ac42db417386f602a626880a881b300641bd84d1003202a6018823b01ed01763218e5080430f2452782368033008404a832f053a0c4408683c900ba00640548395088e0ec41d283d51b3a27fa054c311015202640cb8fc71e2502a6259831101b2051a00cc05d004212cc197829d062204341e485cd011a021c0e08019072a111c1b98601065e0a7432185e902e60ed431b832c80330cbc14e802100ba02542598311021a0ea41e480190c96111a049c42b18810176197829d00420434259874880330ec41d28f1b0032361c27c4021865e0a741d48021077e0f3407b845b012617fc2fd80a902461b04321832f053a116c49e83cd07920a4c005829b00ba043c08882ef0f810a6e2098d370afa098c5fb405d865e0a747b586370c860f3407b893d07920d946c3858b03c601c402e82bb0536311462084f116d90aee5848ab709e22bfa149c64308ea11cc6c38d370b15048e2848511049502a6197829d00420efc360832f053a008449e83a9012617d42fd85ff08b60f340548647071a164a054c93d0b4a3dac22d83cd077e14d44fb89d5015211bc1488f5f057502a61e482151b0e0fb478d830b18da37043b3409380420efc197829d0752024c2e485c30c8217b45128f0e81270cbc14e802108b60f3407b893d0152190c31b80930526048c2848511110d048e197829d08b60f3407b83a90606002c17e812305f22bac04087de85fb24f41df82fd0c010c0e23984751a6e361c7e74293865e0a741e680f7095e0a4c24f857285f327d43ed40938792026c7cd809318f612bc11f819d00ce0c142a281731e2a04f2091c123185102a6197829d0042116c1e680f7127a0ea42d280a9180a34dc17c84af0a6a0a4c26140a9877e1b02010c32f053a0ea40108323072a02a42e486330bda17e42fd851f0b2a06fc6e08303027e301c195823d8a7a3852054c32f053a00840548323072a389411a841b07520f2411e85ff0eca230c67382f31b0e0d961488c58847b03dc11e836505f3339c6c3846f0a6a0a4c7fd423d81ee12bc11e82938a221412010c32f053a0ea41e480210b8619042f685fb0b2a3bf2010c32f053a0ea4010829301ee0f2422485ff05f2101477080e9092e1b8c6c38c5905e6044a224c32f053a112424586430c6e009c5cd85090a221884438448b9fc2122c6738da31ded11267f08d37001e293c689857d0b72009c224853f0c862e6a202c237043e337437142f9949e087c371804305210a4e1e4809b12362ad47cd84af043e0ddc29d8547080908f6257853509290086197829d079208542b585eb18b200842ff85fb05e60bbc11e88c30686044a11ec3af0ec50086197829d0ad608f41e485eb1dbe17541498d371a2615f417c809b095e008217cc32f053a0f242b5821f047a0a4c649802718b20be41d482150a7e0d0c7f1453f865e339c6c38f0d084a14fa2eac5c90b8617b41da8efc8a4f149c72e42fd87920854087811105fa1f322dbc3c91bea08da245c3c918b208dc2b58df5074a122a1eac03b17a9070608683c91e92071c0e083d507cb07dc1f245a7871a3c3c1d883271e3e0c1a2d2c3bf021e04440ec835c8b2b0ec41d285808b070ec41d287368b033f54787436586ca024a29fcb950cc62d0a14acedf052a00921b2cf9906c91416284850f10f113e6148823e832b0f2410a82b11d660ef40ca873086e70dcc47744d18b4e1f7a0cec5e90339132e1d8834e898717e42f98ffb1aa20c1224ac4af0bf2026c7fd448b949e1cec0abc3b102ad121e23d83d4880b00f424a43e5856e29520cfc4bd033d0f361e483e5127a05c47b583d4871b16042be863086db3efc1a8433b8a8a064c1fa84e2853b00cc14e82f19d460b062af8f02853b0a74019855f000e405c4238ea30a0e143c42086ff093e3b1c4148ec50c52210a14ec9f5006509ce6f8886c849737c443841b181820dec731885682c705240a3808503ed04866e0802481a3022c31740a78496081a019c0070066029c07b80d10242058c2b1862911a9058e0b18e9f0d89058e1c68888824304841cc8163113a176c30488e282c73a7c2db4121871a2122068c033014e2712060c37b1105) (ReplayFast.packedGroup 6 0x646894065869e0eac192806480d701ac7a1406583a60d3c7dd80711a510016000800501520e644ff81b3035a0f841e4810d00ca08240c3831106e501960008005073227fc1f083c9021a07c41888df5074a0192054c9ff036606b42d1854707c204341e4808b031209e41b94065899637d2002c001000a0c8c0da873f07263c1408c8e4f0a8a043c2eb820303fe056c1bb803b0e8500160008005017a02a41e48e4b0732019205ec177030e07bc1bb40a9800a00041e481f5046e00040fd853307322b4c1a8400580020f241cc85610caa08241038177030e06cc0b8801d06e60adc2fa85fb000a0c2a032c3510076017e1318d99071a191a00bc6491179000600b832f053a017c1868e1b00be005c197829d051e017c00b832f053a0ac41de8dfb00620c3402880a900a2017c00b832f053a0ac41de8dfb00620004032856110e602c6781856e81530ef46f88c77106d0196018844b1be220fa02fc017065e0a74094801707ae014402f8ec7202e092a02fc017065e0f5c02882bd0002017c032882d08a21f62032c5cb002d017e0c787d480a3005c197829d05620dec1de8dfb13ea0f5a00bc01700be0144263800106f601941ca8323065e1cd414e4065908620ec731882880a3005c1bd8051002e0dec6f8886e80a300c4028888280bf0cbc14e8017006200041bd8ea300be036401880bd016201462ed8856802f0144751801700020cbc14e8ec70152141c091813f01b203342878064827f21242878840824712bc76240e59be220b2054c05100020cbc14e80171d8e3a8c2838edf097a19a407280a91089039609e8323072a08d409f80c1876a3702054c83310de01d442940179d460cbc14e8051002e030407280a90a0a1192072cea3002e0004028805f065e0a7407b850901b2092a060c32f053a3a8c00b800100a2017c06080d9878a0c8c1ca8de48183017c03280b18a12092a032c83710ae01d4439405f908e14244244017865e0a74751850700be005c07280510d3e0b7c390861510d5005e49e8edf0b9a12bc00b840f08d611cc1f6806500ce04f42808263052a18dc78d8dc081530c44054405f81620cbc14e8ea30a0e017c02880c101b1017e76f8395046a18b402f8647074a17242f6812081b3033428980d910a90336427886b00ea20ba060cea30a0e173406080510ac60334415809d10a9033606680d9906a01d443840cd8ac6027441940b180a202c2054c055093a03740ec810b01510146197829d1d46141c28885150a32014476380cd0ac632cc06c83bf042626b407b89bf078a0c8c1ca80dd0966173468d86d30c8d036607289a6819b14542888001065e1d7c091817e80a33a8c28c85150a22141c197829d01b2158c2a18cb3019a05640a880f700a2232a066c8c91182033446c40d98002144428a851901b2141c197829d024605fc0ac819101ee2414028c055062201420c8cca31de20574625889682ff141c21e88fb019a245a091c56101d319442e784830c9d03663b0875f1de21d5a066c5cd01830e546b340bd86f600c413980c08163000442240a989620aba02ac2b7020e11ec06680b080a312c435081490296042c0fb4035896232d200cc5b90a01005e2ad8cdf03cd0006197829d0032005c01a830f032a00c410a8153077a0ac41e48051021e0444000834305a6015475281e280ab333c0c98a4f0086087c2a2872a8003044408780011d4a2752000c3bd05623fa4735800080a308540a98196806b0cbc14e83a9002d00061de82b1079208540cb810f022205c43e68beb00023d4200bc32f053a005c018837b006a0c4422f84d1047500d601a83950032005c197829d079205cc0868ec70362157c13f8571093e0adc763810d0ba500d600b837b065e0a7401a8311015100d600c801706f60cbc14e8035021a145c156827d017a2c4201ac32f053a00d44ff805106460cbc14e8e250032178c00b80351d8e06c42af83c900aa007415b866106020dd42f6829a80ab09742c18301060e0dd406c4051802e006401a8ec70362157c197829d079209fc1d28595057500d600b8172804313442b8401780320cbc14e83c9042a005c02a8395006a008436582f305de0d0c0284021865e0a741e48021046d03667ef813c80430cbc14e80190792005c1888055072a00d40918d6d1dc203640ac81d100e200846c380508043155c27081910041036600c832f053a005c3218055879205fc07483231c4a036400e8171046e316415b85ff052217ec02a8c93009d03a60bf83c9006a048c0b880e882ff155c260817f02b20d9427140e9879208dc1e480351dc203a46c383651e36056400e8071009d03a677083c9062200d42ab8ec7004303a41c34017865e0a7400c85570792085400b8395004204340e0830305262fac11f83730a8a15240ce864309be19a419f8345076a18dc25f429387920e5408681c1060612cc1828ec71bea3b847e18e8b01e1008600b839500320cbc14e83c9004200d40b8864302b100d62ab83f5032632142718a4f19e90086197829d079208dc197829d0032005c1ca8021079235b4149815906e601c401a42938c86005a010c55707ea064c6428020802f0cbc14e80190aae0f2400b810d052608fc2a282f91dd63c6c1a4830685f30cbc14e8019002e04341e48293047e12cc148c54705223ffc7934293865e)) (q (ReplayFast.packedGroup 6 0x322c4a3409d800a24a202bc0d900ae02720c0c31113420e5c784405799c6015c0b8c1630ac608346258221049205b40b080b7189208cc32784ef01fe161c6a5405782c6322c671805712ba158c624864f09de1eb44bd4163841a3e9c014405785be158c08e81d50c9e312411984ef00ad04861c585b0813b0364002809d1329015e02b820d0ca2193c2cf8163073e04841af831d0d0d058e15482ab0cf90366469861301b10486106835f073e0c6c0d541058022014c44d8c8b1221040e008889a80bf024433b40538022012e00288f2803b1dac1104017872e3e941e2826f003900460298017002203dc2b581b70d3a33fa00bc0170096017c02981850a62058c37f8083894a37c44cf405f802e014c00881850a62058c6f888128097014c1c48017802e1bfc02f804b094a24fa02fc05f189e020a06ac3a30ce1020e02f80171cc6004440f405f802e1bfc2aa80110fd5005e029801700be08ec24f84a70aa624da02fc0170dfe313c0298531094e127c76288c6809700443fd40178476014c298849f002237c47628813036a393c1cb85368023012c02f8011002e014c298804f000e020c73189308107082c4ac892f054e0e7c1998c4a802f017c0258053083214c402780168023014c025801080bf014c06a804b1be2017c20c88d50ac2020c31489428107020c00340d59c9a04240828103036e149416580d4802314c4008804f87c2013a041c20b0ac204847d382211cc602cc4b88571021a02a4329404f872e013a02fc3570096014c008c3c90b4627fc08680830152151429d81b3035a14c418881410cd600441b9404b800a014c02f8531030205c44d4818706b20014029804b000e017c0c0853102e225241dc820b1f4d061e029853102e20604002804b12ed05c606a84b102e10606002805300be37c40c081838a62024417641818cb626720bfc50f0add017e2ab81191c9e0dac0da8547020a090432f82a1003a040c0458f788097155c2d189ff0152015402f8547036606b40c481f103ee0fd426e804a82e3392c72683ab07a1035625e82f680bf168c4ff80550a8a06cc0d6831e80a705c40c0856100a6017c06a80f71c9a06dc725852b07423bd45d5868c81ab03540b8817f047505c602f855b02e2001c06a8053030603dc7268e4b1ca603d41d089a7128e25d4115831901663e0c1078f2d0bb218447ad821104ae09d20c1c56101aa15bc6f890150a1e269c30b838f1371060606a8053104505c606a805f005a18340b8417f894a270a0b8c05301aa017c01687fd0bb6208206ac05301aa405c07b805f1c9a392c1d08ef50a7a15845d5869a819304640da8397019214ec0c08f93044d058e1cb8f8680cb184c03240d580be0354016cf89005a06b422c8188805b0f241bb821f02ea00b42a286b6819304640da845480a7017c0b8894706b2014c06485db13910326064816282ef37c4498417180be020c06a41518bb6267a064c08302320dac1e383970a761e041d1832909b5020e2d189ff021a14ec2a381b3035a069c04181bd0039017e0a8805f0192313c4a340c980be0324411415180be234a094c065189e24a202fc0d50d7a032402f8ea2809f0f1c02740c982e2054409480c9041625d472780f5128e0e5c7aa417182a204a406481710243158472583ab036e3934625856f02ba141c7188121040105c6003820b02c626b44a68fa712f5058e6f889a682a30324469412981921af4054810d07c204a42b08571093e0fa40a14129918237c446c412181160e72064c0c901ab184c00340c981921af42b086db19160352064c6bd021a02a406440d9800a22da06ac005132d032646a85610a120c440a4849f0ad90196002880c80bf142407b404f836a081c3c0808b06520eea019c4a11211007e02a8163021607dc710801c800b007c197800107320014019800713fa2864284850f0a0e240c80a85cd1d79007e197800505e200ca002c00114320014000801f077e060c1cc80cd009e069418885610ade141c0328202809f001402f8001003e033402780f7202e37c447d404f800a017c000801f009e18943f687f480bf000400f8183077e017c71580c901aa0e6406c808506b903667e581fe80bf000400f80cd0732036407b8df1024224f4671850700be38fa090c56319c614244d086ef1029013e29580cd0732367c0c183bf0ab60d3c11683ab07620b740dd8fbb040a013c22340d9803e00040c18c49033613fa027c067009d03361c9879680531144014824706bd007e00f80cd000a2382066c01f1146158c00f800119c6141c04e8cf10c2e0e646c989390a1e253476f85710942250406c8646803f3a8c002801f1136007c00286a2803f04a44698129019a144c3f5801f118d03662e485c30b2a04f4090401f8002141c00f85cd096a0244239831109b21c6a00fc5cd096a024423a847306220e646cf801f081e03646e88d370ee104a606680010732141c04e8129062231240a880751e123aac38d84ef135a32541a541519892066c0008399012227bc102412980ea183c40a409d8ac6027206cc0551cba0072066c0cd0ac615bc06680d908a2228a06cc0cd189e00041cc811d05be036407b85090e96185430788c081b30b7c000801f117e1d1430a40cd800a23840028c4f1135007e316801e817b152c56b88de80e306a411840199a6e) (ReplayFast.packedGroup 6 0x8c74a83a5074211c406e84e7002e184c0838a55046e050c74580390345041e19a8886819705bc443406f8e5a102a011c0170062058c44482f1002e058c42280cb0046168c29d8de9030e01ba011c01702c6032c01880231106405c440814d04e5008e011801702c61352011c0cb1f5a008a06bc00110cd032e00b803102c6187c419862910fd02f600b88448047005c0b18023002e058c21c406f802e058c018806f04e6220a037c01702c600c42ed805f90ae37c4426402382e2001c41e4017804600247db849f0626005c2b182331c820882011c0090626002401181b700461bfc00b800905c616ec48440238012008c1de805f1bf60ec415a83b7032602442e6858d205a3cca02fc009065e02f41cc80170d46281c0c583da804700242cb805f004602442e6858d190e3f82011c06f0ac2008a037c06f011615842b8856f0a0e032c17b84cd1c99032e1b8865b09422712037c561002e15c424f83e90295017e1cb805f012214cc2e6812480bf15840118655009d008e2b889090942240200bc009002e324406d8313013e052c24f8e9f01a63edc25d401d940e3f1200bc0090626005c0118091003a017c29984b50b9a16340a5806f01be035c06580a1023606b4100817907fe030e2be857f19b5008e00480230322002405e861311a6030c298804e8187234c06183b88047284c0c4802301be12cc654818b0a623fe200bc00906260b8c0dc809100be12d42e6858d020e052c06b889b1d563f8430b80171a6d06e64638561001206dc34a88cc836f284c0c480df0ce506c624f84668353173429341a58aae12620cec5570cb9065e1e28e3881b3172406c40c38ad6030a0cac3130329064e2598316814b141c05241898b2e0ba20c3c3e1068106061f083ce82eb09644aa405183aa01420b8c32f0539058e0ea837a80830c3c02040d98bda1a22061c52505e902f61718006814f093c110404b814e0822014c091003b17342794009803a03642b18009005224fc2b884a50ff50076025801d0122030c0488005096a17347808739081e10341338d13022500760b180bd0096007406c80091e8e061c309893882c700140048928817b012c00280290012249c00e8f470c262502025c01d01b2158c004816302e202f4299804b02ea184c4a6404b81220614025820082eb03642b1800900e202f404885330d920e5c0258206817b002406c81630ac602f434a893a817b007400480d902c6158c0388175017a15bc287892c82eb158c34a9017127105c60028187124a024425a85cd1e021ce41338ce71902044a0b1c0d90ac60024014801d128601c480b892f017a250206cc0d90013176c00440578b7a15c2004c01d00ae3d1c01481630022015c48484e703aa05c4004882082e300140ea802900ae004448481630c26139c004880a82c7015c00e8f470052015c00889090326184c3d5816303021eb44d04163841a058a081d0170ff1015e02b80110052158408e80f7016237c467887911406185c47b838f11fd03e680b89c280af015c07b82f1005200442ed87f480af015c00e8029000a02f407c81030bb608344c887b31346058e7d3840a82070bc407cc01d0052004407c40578ac200a400280570162176c4c886131391015e0088561005215c44898103202e128402b4103a02e242a07cc0bd0bb624346f888f6817b0e5c1ef40539252184c4a3402980a600a40ea80bd001308341248563046603e46248eed19e20f8c30a8603001100a6014801d017a03dc7a380050d0902f6178805280af240c6f8901511f6185c1c7405380520074008805300ae1bfc25389110546240202bc0050c2623ca029c0110fed00ce1f6812f002d00a600e8e95074a11c40ba8f8901ba00cc2b18053012e00a2019c011003a3a7400284ba805329543178142803b0074014803280a703d4119403380ae004447080531896082c01940b9835e197a02bc01d020600a607a8e66803b0074014801100ae02e42288411103d02e63fb80bd0441015e35287ea8053004400e802900ae238422887fa80af00a400e800500ae114440685630dfe127c22881631026322c41185311d8a206c02c817f1049015e0148c4f002200743fb4033866612b2014c561000a040c0148eed031100a63f5801d8052007402b80050066024429784b50b9a3c042798267195e065c10681710cae11fc2ed876d017105c6466819317ee25b40b8893e832f00443038908832700144c74033805200740088191002200cc2b181930bb606720c9c193127e338c0b88196832700146718193124d064644d88cd118e061e2508fb680531d3400e81870ac60644014893f033b15c425089368053338c73189b305be143c014899f00b227120c9c98700ea143c4c080591321064600e8191030f0044081803391c21bfc0198e6311fd012e0cd8230803b015c00e804b030e060c2ab8005032e338c160819302e21b0a0cbc02905e225dc02c895a830f012c00e80570306231c002820d030e235402c88ad114622dc7d388be830f143c671404b8022007402580570206082c0c181871226016447088e91f4e23e20c3c65b120100760c384b30039064e4cb892900ea01644c14187830e064616f8005031322dc3a2840a830f12cc081801d86220072082c3970372081206cc01111c1027617f827680af041406c8057013a)))) (q (q (ReplayFast.packedGroup 6 0x59c7528049100e0c3c1cc8a07076e27dc6c983ab064e3c7c315405b807237c40038213001200c402d81530dbe205202dc6df101d00c6003800908ba00e46f8803100921fcc00ac015000d012600483c102ce033c29881850ab2001c15883c501721674082830f1e2500c601c810305e200e200ac2df041a092420540119e260412003c03102c600440248007002a15846fc83a7115e15bc2b885070a32127c36840158062058c0ea8049017a005425980ab017a0054018816300923a541d0856100b607540088ea3011e337c079811f011a06a205ec0310ac20e9c0b18011048602f40b78964817b00444ba4015806215840b18011002a15bc28c816f1001016e4fa8031802200c442f80398012005c1eb40318022217c018805f0abe004401c805b0ae2280c24f855312c9016e2af80110ae2196c24f8553100100e600880390f2225b201cc011100500c601880490022001c0de8c8b12e900c600880310326217a018c011202e25d200ac0110092001c3098804802300c400881630ac20124003801500b6090c2b785071bf2048c46340158062047400881630ac2012410a80391d46141c28880f70ad6193c30b857b02de002c577847b002900e6018811d0022058c2b08ea30a22145428c83d71372173425786510bbe0912018c01102c615840248007006200e4259805b1bf206842b740658d02180202dc561074e37e446940398062004402480071bf21faa018c01102c60754024803100ca00c400881630ac215bc28c816f103500c6008816303aa158402480070cf6017c74a847119be0e841d38ea30a3227344dc811f007206a2008c0110ac201240038031017a20cc3c8856f0ae2312c43f8507094e0574065805b10ed02f608e800907ae1e44501901702f21bfc46988cd0362231a018c0110092001c05e80311d46141c07c87df00be05c4419820b1112214c25e8e611f4e21ba0b8c049000e0cbc2cb40f9802201240038439017b1584004801707ae02f480b88230a62196c2b8849f1d8a206a05ec0170ac21fac314881e816306d46c140318ac2008c3ee86290fa500460088049000e00c40c88613110e1bfc24f84a708ce21da018c011023a1584010811d006203dc0c9879101f1004602480070022005c01184b3087202ae05580b08023012400890171046064c3ef401187ae00443ef4065815612cc058404980ca012400b817111e6062c05e8065038337e444d418b8092008c06e818b017a1584032856f0a32362c480418b80ca012400b8171097502f602480650179023e1d3897a80cb01240328543002e05c401188671916221c2ab805f1eea2222032c049002e05c401180650966023c0c58ce30343119c0cdc519118d062e024802301ba005c0b88065011e12cc0c584bd19c6141c3718ea88317068401180e50b5e338a047c08f0d5222da047c1a1004603742ad808f02fb17f44ca408f8ac6184c4e68cb3033618b44d34065802e05c4011883310ce03742ad8ce30c26141c259805f110e222462b8a3f19521b8c0be83f308f20674201857a806b0374258803480930124474806502e2012404781d103820f5c0c541d18faa37e43f8408f811e012444d418b989e2382032c08f009200241eb8065031611f40bc889a831700241eb818b03833a4c0bc418b8f2222620bcc20b0abe40542b786190c3a13a41f18e590bc20702047c049011e05e40c581d1108a05bc349890083a305c402484ba8317058c42185db031505e60bc8844811f0194024808f01ce06e60dc86fe811f00241eb8c51202e1e4448540658fee0126024808f00ca07440e983d7115a313c48e41d38342217a0e8cffd00cb0124047806503a203dc01885571eea1faa0e8c1a10fbd0706110824903a505fe7818ba6811f002417883d6809301940e080491006023c07b803102de25942538fb6811f158c047816f034205fc42d408f82c61e4442e40498ab2158c00480e7030a0f5c1e0822d019e14c40248df10f2215c44ac80b901c204140478962809300241e085310ab2061411683d71be21ffc1cb80b901c2041403380488383019417883d701ee3ff4018800902de1f7c40d851919c501960e0806503b2074422888ae83b33ff403241d3816a15e2032c82300ca405c1eb41c1838225d40e8c61304b107067fe81c1032205c434241c180620bc407b41bda02e22ba073c0e7001106ee00b8866837316a43fb419b8ac608c42b7819b0a0e39142c4857083273244004419198a200220bccc5102c500d601a847b02f1062e004883a806300c4001800882f33d8c29083eb07a61a8423680ee82df1734257846907d614b41e9846b00d20b7465a86751a8d059e2ac8fa282870cbc570900d189504fe1878c78824b33946f382268197059c065411b87461e82083c511106503962e684b301ba11a41f5852d196a0d1c03486751b01037e00b888680bf27d402f40b19d2a0e8423880dd0925017e00b800110ce017c2af80b1202e157c2738023002e211c2b785070cce04fa02fc0230966041c02f40a7862204342bb405f802e000401184b309ce046c188810d0b46051c325853b0a8e037c02f80e51f3e029a08dc11b024a157c011847d002e047441986ff028615bc2878331095633c432880b70d6a13a42f084771cb1050e00b885e824b005c429411b802e00042cb8022820f) (q (ReplayFast.packedGroup 6 0x10ac61a41778c9e167c10585cf091a27b436c8221097217742408538823305dc08c41d983b2403c57541d98e3e10ec2178c1e83a73e140e98c25088a309a0e9c42f086230aa0e8c5a30a7637a20e4c39506461b820e3cdf9114506f612a80168377014400241b98c2605d20dac35101663d9a07ec13b098a022c0428e3104d20e8c16c40d9876a036201ec461007a0ff2057c5cf015d000600080fc808f000402341b1800228da0d4c0011ead068600089b0833700043ca41938002212a0c8c0010ee9063e0008858831700044914185800221920bfc001138d05f6000851a82f300043e741738002274a0b8c00112c1059e000898482c700044d241538002272a094c0011231048e000888e824300044d7411f800225f208cc00112a1041e00089d0820b000444f41038002243a07dc00111f903e600088f481e700043c740ef800224aa073c00113250396000886881c3000444840df800221d206ec0011071035e000893481ab000447240cb8002253a064c001117502f600088da8173000425440b180021f0a055c00112e5029e00088b2814b00044bf40618002222a00dc00f0036018412840a3992e087204ec13d076a0c1a04bc3a11b11023e7478ba28107177c3d840238046005c0448c8b0071013e0008121114d008e041800113a214c402780010045020e041808d800226ac6f889d0810700841cb8531000226644e8838b0105022600088d6810715940bf401f84de007a038c00301ee3d1c016406f8d5e0294037848f086e30ea037c443186d017e00089bc80af0f04114802d80023e444cc40038002000c05180010006033402f40118c4e0caa001c00113320004008800300de00b402b8df111f9015e000801100ad01be000806f00e237c44d240718002176c6f8893480df000422e806f19223e02037c00100ad017e6f88816802300041cb80030192139c008846300be1aac2b2838b0c262464298816f1f1a2f9c32784eb0c2e2f947d2841480bf118c1cb805f00820e2c12a85311f1a02745f3405f8002118c4a540118006004402dc0010d710046187804105620f041e2801080af159c03889aa80070004001801701460012028c0010145005e000899880070004011801700060e24020c0011f21000e00b8003023214ec72783c701aa3bd201cc001139d000e08c853b1c9e3dec1cb81b504a203840368063000500d6000894a804f00044d540239be226aa00bc0170043000448a4017800225e42b38eed0009001e0008006802b000407d8978801300044bc400784aa24d2002c001104d000e0588635040d000600180050002001c00a8017061e002401c82bd077a0cbc6f88c77031e1f9a004c003000a386c00340038006001c01387a50ac200841d38003000e008c01384b300be0c44004899b07c6177c3d4864f07620ae430b84bf08ae009601285c90c01009e004802111e6150c0134021801206ec001c009004204a400183d713ea00244334027802a22dc004cea30012009c0208df90046141c2ab8035097a27b201ac05f006901060208df9004d01060138c8b01be0022018c6410241009e7518009004e146428a8507002a014446386670045009e01880099d46000c0048021004e03dc02085571ee901066458df9110d009e64585610a0e1444287888710ee025c76240218012000c75180150082008407b80270336158400a868f105d009e01385151de2014600a88d280430054083400982e6000e00180390abe001c00482b1061e0f8c32785df0ae2185c766849f0cca18042e185c904323cec01283a105ae0cb43154003800601443c880390abe001c00482b1061e37c422883e30c9e177c2b886170b520f2409f8307133e09ec01040519d4600e4287855f00a2015c40c40518012001c18785cd07c617dc37f40039d4600e4287850700a201bc0048003002a001c02d88c680df0024001801505d5016e1f5830f08d2173425780890c0234242354051808200543524041802a1faa01ac017111100c600b8027802a20ca010c10f00810056010816300a2005401880271d46144428c803501ca263201ac035131100c600a802100a2058c013816f080e1bfa013c021002a01440be40158042058c0038031002a029c01385610c9e185c2b789f50a0e03dc7c784bd038e03bc6a24015806200540108163000e016c06e831100be12cc2b086510bbe193c30b856f0a0e14647628ca90dc618044828d2b0af61a0202dc031002a00840b1805b048605bc480405b802a1fda018c00700420b7c2b086510c9e0e9c2cf85cf0c221edc2a74027821e3daa010c06f00b6008400382df10de1cb430a402180b600c408e83570dfe129c01080f70c5a009c422856b039221dc16a8438804f129c2b0800705be184c2b780270c22147435d86fd0c4615d420540218062016c01086ff094e129480b8083110e05bc43b40838ac2001c16f872710a2405430885d90c3a133c39486508043001c2b0805b00620474231802080df035c02dc03100b60644003800908ba1892008c18502ce02e4298801101c1016e0c880310dfe016c041803880b700240038049861e0ac47d74031800e00c400b804900b621143d2888880b7001c018801700020b7c03788668093017c018c7df000e002422e803118a206e2018c007001200e401882b10782000c6f8805b01ce) (ReplayFast.packedGroup 6 0x3ac401a40cd896a00140668209022e17fc59640cd8bfe12d40dd84af0196001408580610722127c0bf8017001201ec758812b025a00d407a80b30782033470580f702d600e42ac822d02ba07b416881e8819b0e6c01381ff15c6019c78e40cb896a12bc04480051d2605fa05ec07b13be2af44ee82cd059e0b241b38112814f005401040a38b5618ec6a6804e812b0ac4102408d80a2042a02fc05f032a03c4572405f95d2017c61040779af627940a44047817a011c2ed817e808f01dc023831109660254051808d014e125c05981de814f0c4c03b83110992011c6c380a7026a04e401e80cb072a1cf404440cb81ba1a6459482e516de2c3c1618034814f1e14657877f072a37b4321804e814706140b486d6812b0c4c2598311008e2fb404a80a70316312c0ae8399050a028a04ac047012a05745f68c4b0111025604a8313008e12cc1cc835104a6361c5358f5a814706d40514095808e2fb418988a30196025406b40cb8302072406a4095808e01dc1cc84b306220d5c1c2826b1f2e2d4c26985fb012a0cf460440bd862600d204ac047062604e47b38350811b0254023407780ee011c18980391d8e023404480bd006a398c0bf40bd8ad6085425e85231de205640cf900b0966002c1ce849106c60692046c0471d8e12f42918313011a03540828e630206155c4f6408d808e3b1c25e85231d5214ec7ba808880ef011c1978313062202341ab8077019a060407e80cb02f2047c0b980bd0246082c80a8c4b1f06176430e8603090903f604483c703020e54625815d06a2094c6c384e10a0e14b4030808107220a7c5f081ea819b02240e4802080ef011c76380cd00ee03f40914129870a009a07ec1291d3205ca077c1071d32008203bc3c706d605ec29d821f18b206fc098818c80330c3c04b81e2800f0e5c00c8077000a07cc003809f0732008c16d800700ee001404280a107320c4c0458091082e15f413282d6803307f403b8005010a07cc003809f0732008c00c8313011602440fc80fd01de32e41aa857d04ca32f2077c077000a001c04f8399004607cc16d40c998062ffc0a38bfc800f0e640038077000a07e40b8817502ce03bc0fd847100ea03220bac077000a0e640238d6b1f1600d20b8c03f0041001e03b8005012207cc0fe81f903aa0e6476e8d6b008e05d4003817102ce2f7c5a78b6317a6053c13681c109ce06ac34186bb0c2605f20e0cbdf034213b4630837f17b905d60ba80ef031609ac5a8833917a505d60e0825502ea09ac1538b6b14ae18dc4f141c196c62f4c1b08be280ef04740e08077004d0706002805100e101de00280510112082c00b8383000a01dc18c8c4f189608847be839f0ba205b40b080b504e20a7a0d9c41d0b8102e620e80b880bf10ec02f407f80fe017a0d6c43700bd069e21a805e832b110402f41918a16017a0c7c42b00bd061e214805e82af109c02f41518846017a0a3c42100bd046620f805e821b110c02f401b8782006a001c1e10005042e08e8070807b163c01e40f380be07641fb81d281e310cc02f40e581f207040c940df8396042c13d81ee81bb009c00485c70069031604a81ba815335c41d9837907460862025c04b029501be037847500bd01966ae8064812710546848f3708350206040805e8107088406e407387220392027c473012500fe086803f1c9e076c027406b884a017a01fc31100c200fc788404f80d60c44086864b030e0f2462c855d009e194404181f4809f01cc188810d00d601844ff81bf038a061c01f83c91bf2013c3d885f307b1013e32c804e80d701ac039c7a513fe0c4408680a9035a06cc0f2802280d70f240868c590aba1e94035810d0f4a074408c83110aee05446f8867e80d70ee403580df1be20382035cdf901e601040b3403f8792043462c853b0a8a1e944ff8311034e01ac0c383950c960dbc01f8061049a073c27b82b1056e19642e981c7034612d42f7807302761c8a039c05f0282010c6bc80c480d7069c1e4810d18b214ec3d289ff06220e6c07880951d6a3b1c0bd8e8b00e601ac0a485ef096a017c50e8535018903c608683c9034e065462c855d01e20644451818f0082035a078c311021a069c5278ee1032a03c46ce84b5028e02cc74583c91bea0e941528157058a094c1a941a7862204341e48e4f1c9602a44ff8141035a06cc0d3802303b70e6410340e988de076c02f407d8aae27b4110854d1e8901066fc80e8802b00540f382df041a37e4124807d01121544020816f02fd005600a8e7280fb017c03e81d5023a014404d8abd061e083c55c82611b0e164412f857d1d121092049c09300bd03a60b480e8841f005c12a8034800f001c0b34209802a0082103c31103c20b8c054810d0b6e05240a083b1074a0adc2598884840b025c18041ff85be0a0478e41098ad604241b141c7838e03ba0f2c1a70281078e1878c8c83bf0884044409383be078c04981e515fd07ee07785db01cd00ee12f8ce50076052a0fac0ef0192398c07341f19c5a03e20f7c3c5091105ae0b5850d03d9079e02880168007000c1f380f6837306e408f40e5871603920f2c1e308522c1a0f1c1df012610fc2138b008127110c220809283bf10b45f48445085e30fa0edc1e30cda1a2c3c641d783be076c0eb81e516b9076e56381db1565078e33681e3086e107c58041e395f6))) (q (q (ReplayFast.packedGroup 6 0x260228015000a00fc021801900a2010c0138015000a08bc0238f1d001101466438edd009d011600a8005007e00ec02180471bda173402281a90472014402981911735014e00a8005007600fc0218ded0352170c02386330bda014c08f8f1d0241014e00c80470be228647ef8ecd004901160298045174d014e00a800500322e92022c5cd02ae06540788abf007617342e18045011e171472f9013185901162df8417008901460218015000a00fc02381a11e3a029201dc017002600540028043007e011c01d80231c9a06c47258b931c5e0e841d6800704323f8201dc015000a005c2cb801301120064021804700c206c41cd8c171bf216ec0734017802a001400c80470076033200ac11d002e01440f38053041a005412480610a62042c0448e9318960884627816d02c202d47be8333073e050c2e880ed0bba001c36c8ab900f213d2029c05d023a014c07b8df1202a0afc30e8619033603ec00980891d26313c057405380a2047400b806b011201c4009805280d73a4c7ba855702fd0176028805d0216003202ec04300a7029c0304045985e00f4616400982e2002200cc0190966016a00ec02718d2008200cc019003a032c0228c950966011c2f985f900d6328416b80fd02661ec200cc01d026e04ec2f98018803b011400e80671956032c64a804700ba3564029405d819612cc022801d201215f40338cab192a011c04583fb00a7014c5cb401d819612cc022805d008e00747b0814101b6003200ec0cb008e0074030806981022af200ec073019612cc022806900ba01b400e87ad004501ce0658045192a01aa036c04701b60f040a08e71015a0b6202ecc9500b901a60658045192a12cc021803f00bb37b414082831dba003c2be83fb00d5015e15a812f1ae1011602e813700ae011c2f9804480bb011c2fc8fe080af015c02381370276025202bc057008e3f8202bc0470bde04fc1fc8133012d014e5ce8151172901165cf80088087004c006402d807205a4030401b97da006c2d980208037022400d80271be2041c2298020803700d403a8026802f06ec016401380260314009801700e6006c0238c5101a500de56c8b7115a20a2c3208ae28037006c065801b0026001400b809b00fe17fc55e401b80ae004c2ad8c51024a005c00d809b000a01fc1078ab88037004c00b801b07360f1c01b855b0c823a1c66f80430f32313407183a303460a1c0eb85450c7a056c1c0806d05b9010e009801700360e6c1e380370c823a1c0028043046e2abc0718cd48087004c00b801b07360f1c01b86411d0e337c729804307de1afc0d183290c86013c05182890701010e009801700360e6c1e380370c82190c0374037800a004c087879900a6018c272401b8026156c6288125002e11f402b8391006e17340b78ce7123610243cc82dd00d2006a01bc005013601fc55f401b974a2e8c5d4859b030e06cc36a86b10171005e1ac80708027004c0228013011a0014023803f03c228c401a80470bb6039c055838b1f4e040c1cb81628027005c0dd83bf002603fa00bc01b023a005c030839100860e6c5c9807b157e026c67480371aa20b342e681cc808701841c8801b023a005c0218127075e39246074043878e006c08e801700c2043c082811d0086017403d89df023a394c07b83c70426033c1b480bd0346191411b85ad017501766728ff3062a0ddc1b78784808701ec08e8e53001e010c06e8ac500ba035a082c017003604741e3810f020a0182087c3af006e35b411b410580f62af200dc01700c2001402380db0209005e00b83c1044a09442ac8f7f0226006c6bf800501ba045c557830f0229005e0898005022e0c541e480dd002e014e62c82370a76089c2818aae802f043c088835b002e184c02985db02a5045e0308391022600145c9839b1ca603745cc80d70b9a3d2c170411380c2011c00981058722034e5c9839b008e053472980d316e20624130803b1ad615f406584130a6a03ca07fce9500b5034e0de805280af00140468060808b000c02b401387823eb42008de901b6034c29d834d03323dfc07f8047050e004c02240ff869a00fc06984011f5a011c0cc839b037207fc0b38613024103f61d08df6816f304c60a8147183102c60ee83c302a9017e6e983370295013602f8c23185206b4575404981fa01245da8119177901260d38187175d0036024808906ae082c0588035189e001407f832f020a00fc0c0800900c20a9c731817f073e12cc30281691896088401c816502be02dc2f1819d06420134006410581fe02240588357004215a4328864f0b3e04140308e990c06176427e410586460e4c37040ff8112313c00280171bf201840118c8b1cc600e40bf818300b101260448049078e03fc00b8df900c204140028e4b00450416024808901fe005c6fc806101620af46458e93007205fc30886a70a62155c7a581770ca103fe1de844e8093022401081c90112008402480171bf2322c03080390aae03fc00483091eea008c00240ff9bf23ddc030404981fe0084024800881ff008404480b102fe15a46258eab0ca208c4119859f029e03fc294410384aa0b9a07ecbb9176205445e240dd819612da06bc4a302fd03361078b70819712d406580050376042c03080cd0bfe035c1e0849f18de02cc72a40d7896a12bc06580050376042c030849f02fe) (ReplayFast.packedGroup 5 0x54002800900360184013805b008e386c1478022802300540028047003200241e286010cc218cc31f86410b92170c017826f01a20044025809c8023005400280470032002430086330c82065c13d83c5005e09bc008866101a2009c2e690050c7e19e407940118032011c01281f7047a0042017c01b00c1009e00a8005008e0064004862d01be009c004801b005e173402c8060805f177c004801b000600ac31683970a56191a015ce2d0325009e3008e6d004d006e01085cd002a0014023801b001218b406f8681004f170c2e480090c5a18fc12d8d2b01b1008600a8005008e006400186010bbe38b4010401b8012009c1ca801a804f075400a80050006009c1478fb101c9009e00a8005008e006401380031e96007432880f50bbe39cc30080d5006203e2013c019008e099c12f8d6b1bc6003c04980e8800f080c0038200803b000c0108e2d001a002400a8005008e177c00e8601002a001402380270312165c06640278b9a131c49e8fd3147d00762ef8213002a0014023817f0bb600d406d809705ae18040a28a270c660ecc3ac400d801a00260948009002a001400c801d008e004c003864d0291004e00a8005008e2e4a004c0030041000600180210ad2083400a8005003200740238009057a00e40448c4b0462009c1248e73044203d400080b3005e00ac0a2866f000e031c1c285bb182d002600a8005003200740238009000e3b740098771005b030c6ed4013802a001400e80191bba32e431f8015000a011c5b88091000e00b4009803d1d3a01f40444009802a001400c80470076002401f85cd009a19046c3821701d6065401b403f80de361c568403b802a001400c801d008e14ac299863f0c8600ec0948c1680770054002804700762bb40c3807715cd00ee00a8005008e063c0868077184d00e602380db013e052a012c5c90b8604f40608024803b0184001801c805b2dc43b88bf9005a00e40788c190516300a01cc28d182d00b6609828b17f9006e00a8005008e3c42009c0b705160322004cded00a1000e00980030a620022009c0090c8600540028043008e06a45c94003801200ec00a8005002600b400d80890796000c29a402d8c7e002200dc02d002a001401d845300260064021822f008e01dc024801b00bd00b610d802d0166020c0b48038805b00540028019008e052c00a80050012004c29a8109008e010c01f828118220262009c01301120024299802c8013010400483990075010602180270026022410582491be201140708f4b0081011600a80050086004c04480091896057402380190c6e00fc2b588dd005a12f4270857b09f601942e6844d1fc1)) (q (ReplayFast.packedGroup 4 0xacc1c081c3044602846c8401b8002003c0308003078202246fc81f08017011c1be8d710396070c05082d9012e002a00bc007002a00140238019002e006c0338cab0c01006e004862d000200540028019008e0df40e581c30142180404b80a8802f005400280470032190430040138072008a007c00900020ef419183950e16003c02b801180020054002804705b2036c006400f802a001400780870b9a001c00c804719f21802007c001002a00140238395058e003c3cb800c801f005400280190132018c00e4001802e001c0008395002a001400c80470022003c009802d1809004e6c38395064617346ee804d0b0218e41d083b2801f361c657801301d236640078caa80271f246ed4011800e00540028019008e2dc40088299052e006c0098aed201216d43004013800e006c00a8005008e00640098f610291006e0038015000a011c5b8801105160a5c00b8001072a1dc456c8013800e005c00085c320120e5431986f28023005c0038001072a004a005c3a31e46046a003c01b000600442ef802b004a00540028047003200241e28397000e18d400f4007802217b40138015000a011c00c80090022179c2f48025005202fc1cb810100aa06dc1e2804f010a034400581af142a0bec05880068053015400c85cd0a6600a477f8032804b) (ReplayFast.packedGroup 2 0x2a001402380030002018401085cd00d100060008015000a006401c800c8007003c00380030002005400280190025000e003800301de0182003c0090002001c00a80050f5a18b400b85df198a002c321801b0022072c2d04011801218b40008015000a011c00883b1075a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26116 : (runProg 6 (evenMask 217) (s26116,get4 s26116 0) p26116).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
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
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4089 := (m.poolC true [11, 38] [16] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4157 := (m.poolC true [13, 38] [16] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4161 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4225 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4337 := (m.poolC true [21, 38] [16] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4437 := (m.poolC true [25, 38] [16] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4629 := (m.poolC true [38, 47] [16] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4653 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [12] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [12] 0 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 27] [12] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 51] [12] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 23] [12] 0 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  intro h16 h20 h24 h32 h39 h46 h56 h62 h63 h80 h84 h103 h120 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u30 := (R u62 (R u32 (R u29 Z1504 29) 32) 62)
  have u31 := (R u63 (R u32 (R u29 Z1557 29) 32) 63)
  have u96 := (R u32 Z1606 32)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u126 := (R u62 Z3158 62)
  have u127 := (R u63 Z3211 63)
  have u64 := (R u128 Z3264 128)
  have u112 := (R u128 (R u124 (R u120 Z3307 120) 124) 128)
  have u160 := (R (R u32 (R (R (R (R Z1630 u16 16) u24 24) u30 30) u31 31) 32) u64 64)
  have u206 := (R u160 Z3614 160)
  have u208 := (R u160 Z3615 160)
  have u210 := (R u160 Z3616 160)
  have u212 := (R u160 Z3617 160)
  have u215 := (R u160 Z3619 160)
  have u216 := (R u215 Z3620 215)
  have u164 := (R Z3660 u216 216)
  have u173 := (R Z3741 u216 216)
  have u176 := (R Z3764 u216 216)
  have u211 := (R u212 Z3830 212)
  have u209 := (R u210 Z3861 210)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3879 u216 216)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3886 u216 216)
  have u58 := (R (R (R u62 (R (R (R Z3181 u30 30) u46 46) u61 61) 62) u64 64) u190 190)
  have u54 := (R (R (R u62 (R (R (R Z3182 u30 30) u46 46) u61 61) 62) u64 64) u190 190)
  have u136 := (R Z3395 u211 211)
  have u140 := (R Z3434 u209 209)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3510 u209 209)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u50 := (R u58 (R u54 (R u49 Z2527 49) 54) 58)
  have u118 := (R u54 Z2734 54)
  have u122 := (R u58 Z2946 58)
  have good : Claims4 f s26116 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4816,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z613 u80 80),Z6108,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1765,(R Z7570 u24 24),Z1765,Z1765⟩,(R u120 (R Z2889 u118 118) 120)⟩,⟨⟨(R u20 Z161 20),Z5022,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R Z983 u84 84),Z6504,(R Z983 u84 84),(R Z983 u84 84)⟩,(R u54 Z1934 54),Z3420⟩,⟨⟨(R Z322 u39 39),(R (R Z5269 u39 39) u103 103),(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1195,Z6850,Z1195,Z1195⟩,Z2239,Z3853⟩,⟨⟨Z496,Z5589,Z496,Z496⟩,⟨Z1412,(R (R Z7409 u16 16) u80 80),Z1412,Z1412⟩,(R u113 Z2508 113),(R Z4404 u112 112)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4869,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R (R (R Z695 u16 16) u30 30) u46 46) u142 142),Z6264,(R (R (R (R Z695 u16 16) u30 30) u46 46) u142 142),(R (R (R (R Z695 u16 16) u30 30) u46 46) u142 142)⟩,⟨Z1820,(R Z7644 u24 24),Z1820,Z1820⟩,(R u63 Z3018 63)⟩,⟨⟨(R u1 Z195 1),Z5090,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R (R u20 Z1011 20) u24 24) u148 148),Z6616,(R (R (R u20 Z1011 20) u24 24) u148 148),(R (R (R u20 Z1011 20) u24 24) u148 148)⟩,Z2041,Z3642⟩,⟨⟨Z357,Z5425,Z357,Z357⟩,⟨Z1278,Z6982,Z1278,Z1278⟩,Z2270,Z4081⟩,⟨⟨Z519,Z5673,Z519,Z519⟩,⟨(R u93 Z1484 93),(R (R (R Z7432 u16 16) u24 24) u80 80),(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u49 Z2587 49),Z4568⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4927,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z830,(R (R Z6320 u16 16) u80 80),Z830,Z830⟩,⟨Z1836,Z7776,Z1836,Z1836⟩,(R u128 (R u124 Z3096 124) 128)⟩,⟨⟨Z264,Z5131,Z264,Z264⟩,⟨(R u54 Z1105 54),(R (R Z6783 u16 16) u80 80),(R u54 Z1105 54),(R u54 Z1105 54)⟩,(R u109 Z2116 109),Z3730⟩,⟨⟨(R Z400 u80 80),Z5474,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1341,(R (R Z7188 u16 16) u80 80),Z1341,Z1341⟩,(R u109 Z2316 109),Z4153⟩,⟨⟨Z551,(R Z5774 u112 112),Z551,Z551⟩,⟨(R u93 Z1534 93),(R (R Z7459 u16 16) u80 80),(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R (R (R Z2649 u50 50) u56 56) u60 60),(R (R Z4628 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4972,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z931 u84 84),Z6420,(R Z931 u84 84),(R Z931 u84 84)⟩,Z1860,Z3325⟩,⟨⟨Z290,(R (R Z5214 u39 39) u103 103),Z290,Z290⟩,⟨Z1161,Z6812,Z1161,Z1161⟩,(R Z2186 u122 122),Z3816⟩,⟨⟨Z465,(R Z5527 u112 112),Z465,Z465⟩,⟨Z1380,(R (R Z7305 u16 16) u80 80),Z1380,Z1380⟩,(R u63 (R u45 Z2385 45) 63),Z4229⟩,⟨⟨Z575,Z5980,Z575,Z575⟩,⟨(R Z1733 u50 50),(R Z7506 u24 24),(R Z1733 u50 50),(R Z1733 u50 50)⟩,(R u63 Z2802 63),Z4744⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4828,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z617 u80 80),Z6144,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1789,Z7578,Z1789,Z1789⟩,(R u49 Z2908 49)⟩,⟨⟨Z176,(R (R Z5030 u39 39) u103 103),Z176,Z176⟩,⟨Z988,Z6528,Z988,Z988⟩,(R u54 Z1943 54),Z3501⟩,⟨⟨Z331,(R (R Z5277 u39 39) u103 103),Z331,Z331⟩,⟨Z1199,Z6867,Z1199,Z1199⟩,Z2243,Z3866⟩,⟨⟨Z500,(R (R Z5609 u39 39) u103 103),Z500,Z500⟩,⟨(R u20 Z1421 20),(R (R Z7415 u16 16) u80 80),(R u20 Z1421 20),(R u20 Z1421 20)⟩,(R u113 Z2512 113),(R (R Z4437 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4904,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z720 u80 80),Z6288,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1824,(R Z7660 u24 24),Z1824,Z1824⟩,(R u124 Z3033 124)⟩,⟨⟨(R u65 Z221 65),Z5103,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u29 Z1050 29),Z6660,(R u29 Z1050 29),(R u29 Z1050 29)⟩,(R (R Z2051 u39 39) u56 56),Z3649⟩,⟨⟨(R (R (R Z377 u16 16) u24 24) u136 136),(R (R Z5435 u39 39) u103 103),(R (R (R Z377 u16 16) u24 24) u136 136),(R (R (R Z377 u16 16) u24 24) u136 136)⟩,⟨(R u93 Z1292 93),(R (R Z7068 u16 16) u80 80),(R u93 Z1292 93),(R u93 Z1292 93)⟩,Z2277,Z4086⟩,⟨⟨Z531,(R (R Z5681 u39 39) u103 103),Z531,Z531⟩,⟨(R u93 Z1488 93),(R (R Z7438 u16 16) u80 80),(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R u113 Z2602 113),(R (R Z4592 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4931,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z6336 u16 16) u80 80),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,Z1846,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z275,Z5150,Z275,Z275⟩,⟨Z1124,(R (R Z6787 u16 16) u80 80),Z1124,Z1124⟩,Z2136,Z3769⟩,⟨⟨(R Z404 u80 80),(R (R Z5482 u39 39) u103 103),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1350,(R (R Z7195 u16 16) u80 80),Z1350,Z1350⟩,(R u109 Z2320 109),(R (R Z4160 u39 39) u103 103)⟩,⟨⟨Z557,Z5796,Z557,Z557⟩,⟨(R u93 Z1593 93),(R (R Z7468 u16 16) u80 80),(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u124 (R u120 Z2665 120) 124),(R (R (R Z4632 u39 39) u103 103) u112 112)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4986 u112 112),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z936,Z6444,Z936,Z936⟩,Z1864,Z3351⟩,⟨⟨Z294,(R (R Z5227 u39 39) u103 103),Z294,Z294⟩,⟨(R (R (R Z1170 u24 24) u31 31) u151 151),(R Z6821 u24 24),(R (R (R Z1170 u24 24) u31 31) u151 151),(R (R (R Z1170 u24 24) u31 31) u151 151)⟩,Z2192,Z3821⟩,⟨⟨Z472,Z5545,Z472,Z472⟩,⟨Z1390,Z7318,Z1390,Z1390⟩,(R u63 (R u45 Z2398 45) 63),(R Z4236 u112 112)⟩,⟨⟨(R (R Z586 u16 16) u140 140),Z5992,(R (R Z586 u16 16) u140 140),(R (R Z586 u16 16) u140 140)⟩,⟨(R Z1737 u50 50),Z7516,(R Z1737 u50 50),(R Z1737 u50 50)⟩,(R u120 Z2820 120),Z4758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4839,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u45 (R u29 Z638 29) 45),Z6180,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨Z1811,Z7612,Z1811,Z1811⟩,(R u62 (R u58 Z2953 58) 62)⟩,⟨⟨Z185,(R Z5042 u112 112),Z185,Z185⟩,⟨(R u20 Z997 20),Z6548,(R u20 Z997 20),(R u20 Z997 20)⟩,Z1968,Z3525⟩,⟨⟨Z343,(R (R Z5285 u39 39) u103 103),Z343,Z343⟩,⟨(R u120 Z1237 120),(R (R (R Z6934 u16 16) u24 24) u80 80),(R u120 Z1237 120),(R u120 Z1237 120)⟩,Z2249,Z3989⟩,⟨⟨Z504,Z5619,Z504,Z504⟩,⟨(R u32 (R u20 Z1430 20) 32),(R (R Z7421 u16 16) u80 80),(R u32 (R u20 Z1430 20) 32),(R u32 (R u20 Z1430 20) 32)⟩,(R u113 Z2552 113),(R Z4452 u112 112)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4912,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R (R Z747 u16 16) u31 31) u143 143),(R (R (R Z6301 u16 16) u24 24) u80 80),(R (R (R Z747 u16 16) u31 31) u143 143),(R (R (R Z747 u16 16) u31 31) u143 143)⟩,⟨Z1828,Z7733,Z1828,Z1828⟩,(R Z3051 u127 127)⟩,⟨⟨Z244,Z5109,Z244,Z244⟩,⟨(R u93 Z1070 93),(R (R Z6749 u16 16) u80 80),(R u93 Z1070 93),(R u93 Z1070 93)⟩,Z2069,Z3668⟩,⟨⟨Z382,(R (R Z5446 u39 39) u103 103),Z382,Z382⟩,⟨Z1315,(R (R Z7073 u16 16) u80 80),Z1315,Z1315⟩,(R u124 Z2284 124),(R (R Z4092 u39 39) u103 103)⟩,⟨⟨Z542,(R Z5693 u112 112),Z542,Z542⟩,⟨(R u93 Z1493 93),(R (R Z7445 u16 16) u80 80),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u113 Z2612 113),Z4596⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4957,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z6360,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,Z1851,(R (R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64) u191 191)⟩,⟨⟨Z282,(R Z5160 u112 112),Z282,Z282⟩,⟨Z1138,(R Z6794 u24 24),Z1138,Z1138⟩,(R u58 Z2152 58),Z3793⟩,⟨⟨(R u1 Z414 1),(R Z5494 u112 112),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1357 u122 122),(R Z7215 u24 24),(R Z1357 u122 122),(R Z1357 u122 122)⟩,(R u109 Z2325 109),(R Z4172 u112 112)⟩,⟨⟨Z562,(R (R (R Z5823 u39 39) u103 103) u112 112),Z562,Z562⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z7484 u16 16) u80 80),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u54 (R u49 Z2688 49) 54),(R Z4656 u112 112)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4995,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u20 Z944 20),(R Z6460 u24 24),(R u20 Z944 20),(R u20 Z944 20)⟩,Z1868,Z3373⟩,⟨⟨Z298,Z5238,Z298,Z298⟩,⟨Z1179,Z6832,Z1179,Z1179⟩,Z2209,Z3842⟩,⟨⟨Z481,Z5553,Z481,Z481⟩,⟨Z1395,(R (R (R Z7399 u16 16) u24 24) u80 80),Z1395,Z1395⟩,(R (R (R (R Z2459 u16 16) u46 46) u64 64) u176 176),(R (R Z4340 u39 39) u103 103)⟩,⟨⟨Z595,Z6008,Z595,Z595⟩,⟨Z1753,Z7532,Z1753,Z1753⟩,(R u120 Z2873 120),Z4771⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4859,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u109 (R u93 Z664 93) 109),Z6212,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1815,(R Z7636 u24 24),Z1815,Z1815⟩,(R u63 Z3011 63)⟩,⟨⟨(R Z191 u84 84),Z5064,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u20 Z1004 20),Z6576,(R u20 Z1004 20),(R u20 Z1004 20)⟩,(R Z1974 u118 118),Z3633⟩,⟨⟨(R Z351 u103 103),(R Z5293 u112 112),(R Z351 u103 103),(R Z351 u103 103)⟩,⟨(R u29 Z1255 29),(R (R Z6938 u16 16) u80 80),(R u29 Z1255 29),(R u29 Z1255 29)⟩,Z2260,(R (R Z4019 u39 39) u103 103)⟩,⟨⟨Z509,(R (R (R Z5627 u39 39) u103 103) u112 112),Z509,Z509⟩,⟨(R u124 Z1455 124),(R (R (R Z7426 u16 16) u24 24) u80 80),(R u124 Z1455 124),(R u124 Z1455 124)⟩,(R u49 Z2577 49),(R (R Z4557 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4916 u112 112),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z772 u80 80),(R (R Z6308 u16 16) u80 80),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1832,Z7742,Z1832,Z1832⟩,(R u124 Z3086 124)⟩,⟨⟨Z256,Z5121,Z256,Z256⟩,⟨(R u93 Z1083 93),(R (R Z6779 u16 16) u80 80),(R u93 Z1083 93),(R u93 Z1083 93)⟩,Z2083,Z3704⟩,⟨⟨Z391,Z5466,Z391,Z391⟩,⟨(R u58 Z1327 58),Z7084,(R u58 Z1327 58),(R u58 Z1327 58)⟩,(R (R (R (R u45 Z2312 45) u46 46) u61 61) u173 173),(R Z4103 u112 112)⟩,⟨⟨Z546,(R (R Z5761 u39 39) u103 103),Z546,Z546⟩,⟨(R u93 Z1498 93),(R (R Z7453 u16 16) u80 80),(R u93 Z1498 93),(R u93 Z1498 93)⟩,(R u113 Z2616 113),(R (R Z4623 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4961 u112 112),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z926,(R Z6404 u24 24),Z926,Z926⟩,Z1856,Z3320⟩,⟨⟨Z286,Z5172,Z286,Z286⟩,⟨(R Z1145 u118 118),(R Z6806 u24 24),(R Z1145 u118 118),(R Z1145 u118 118)⟩,Z2180,Z3810⟩,⟨⟨(R u65 Z447 65),Z5523,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1368,(R (R Z7296 u16 16) u80 80),Z1368,Z1368⟩,(R u109 Z2362 109),Z4216⟩,⟨⟨Z568,Z5964,Z568,Z568⟩,⟨(R u113 (R u65 Z1704 65) 113),Z7495,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u62 (R u54 Z2743 54) 62),Z4739⟩⟩,⟨⟨⟨(R u20 Z147 20),Z5014,(R u20 Z147 20),(R u20 Z147 20)⟩,⟨Z962,(R Z6480 u24 24),Z962,Z962⟩,(R u109 Z1905 109),Z3382⟩,⟨⟨Z305,(R (R Z5250 u39 39) u103 103),Z305,Z305⟩,⟨Z1186,Z6841,Z1186,Z1186⟩,Z2235,Z3848⟩,⟨⟨Z489,(R (R (R Z5561 u39 39) u103 103) u112 112),Z489,Z489⟩,⟨Z1408,(R (R Z7403 u16 16) u80 80),Z1408,Z1408⟩,(R u49 Z2502 49),(R (R Z4390 u39 39) u103 103)⟩,⟨⟨Z605,Z6064,Z605,Z605⟩,⟨Z1760,Z7550,Z1760,Z1760⟩,(R u128 (R u120 Z2883 120) 128),Z4777⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4818 u39 39) u103 103),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z614 u80 80),(R Z6124 u24 24),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R Z1786 u39 39),(R Z7571 u24 24),(R Z1786 u39 39),(R Z1786 u39 39)⟩,(R u58 (R u49 Z2895 49) 58)⟩,⟨⟨Z163,Z5023,Z163,Z163⟩,⟨(R Z984 u84 84),Z6508,(R Z984 u84 84),(R Z984 u84 84)⟩,(R u54 Z1936 54),Z3422⟩,⟨⟨(R Z323 u39 39),Z5270,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1196,Z6856,Z1196,Z1196⟩,Z2240,Z3854⟩,⟨⟨Z497,(R (R Z5590 u39 39) u103 103),Z497,Z497⟩,⟨Z1413,(R (R (R Z7411 u16 16) u24 24) u80 80),Z1413,Z1413⟩,(R u113 Z2509 113),Z4431⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4876 u39 39) u103 103),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z714,Z6268,Z714,Z714⟩,⟨Z1821,(R Z7645 u24 24),Z1821,Z1821⟩,(R Z3023 u60 60)⟩,⟨⟨(R u1 Z200 1),(R (R Z5094 u39 39) u103 103),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R (R u20 Z1014 20) u24 24) u148 148),Z6632,(R (R (R u20 Z1014 20) u24 24) u148 148),(R (R (R u20 Z1014 20) u24 24) u148 148)⟩,Z2043,Z3644⟩,⟨⟨Z360,(R Z5426 u112 112),Z360,Z360⟩,⟨(R u93 Z1281 93),Z6994,(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R u124 Z2271 124),Z4082⟩,⟨⟨Z522,Z5674,Z522,Z522⟩,⟨(R u93 Z1485 93),(R (R Z7435 u16 16) u80 80),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u49 Z2588 49),(R Z4571 u112 112)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4928,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z6324 u16 16) u80 80),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1837,Z7797,Z1837,Z1837⟩,(R u128 (R u124 Z3097 124) 128)⟩,⟨⟨Z265,(R Z5133 u112 112),Z265,Z265⟩,⟨(R u54 Z1114 54),(R (R Z6784 u16 16) u80 80),(R u54 Z1114 54),(R u54 Z1114 54)⟩,(R u109 Z2121 109),Z3756⟩,⟨⟨(R Z401 u80 80),Z5475,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1344,(R (R (R Z7190 u16 16) u24 24) u80 80),Z1344,Z1344⟩,(R u109 Z2317 109),Z4154⟩,⟨⟨Z554,(R (R Z5789 u39 39) u103 103),Z554,Z554⟩,⟨(R (R Z1552 u96 96) u126 126),(R (R Z7461 u16 16) u80 80),(R (R Z1552 u96 96) u126 126),(R (R Z1552 u96 96) u126 126)⟩,(R u124 (R u120 Z2659 120) 124),(R (R (R Z4629 u39 39) u103 103) u112 112)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4973,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z932 u84 84),Z6424,(R Z932 u84 84),(R Z932 u84 84)⟩,Z1861,Z3326⟩,⟨⟨Z291,Z5216,Z291,Z291⟩,⟨Z1164,(R Z6818 u24 24),Z1164,Z1164⟩,(R Z2187 u122 122),Z3817⟩,⟨⟨Z466,Z5542,Z466,Z466⟩,⟨(R (R Z1381 u31 31) u155 155),(R Z7308 u24 24),(R (R Z1381 u31 31) u155 155),(R (R Z1381 u31 31) u155 155)⟩,(R u45 Z2386 45),(R Z4233 u112 112)⟩,⟨⟨Z579,(R Z5981 u24 24),Z579,Z579⟩,⟨Z1734,(R Z7510 u24 24),Z1734,Z1734⟩,(R u63 Z2805 63),Z4745⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4829,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u45 (R u29 Z628 29) 45),Z6148,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R Z1791 u39 39),Z7581,(R Z1791 u39 39),(R Z1791 u39 39)⟩,(R u113 Z2933 113)⟩,⟨⟨Z178,(R (R (R Z5031 u39 39) u103 103) u112 112),Z178,Z178⟩,⟨(R u20 Z991 20),Z6536,(R u20 Z991 20),(R u20 Z991 20)⟩,Z1951,Z3506⟩,⟨⟨Z332,Z5278,Z332,Z332⟩,⟨Z1200,(R (R Z6886 u16 16) u80 80),Z1200,Z1200⟩,Z2244,Z3868⟩,⟨⟨Z501,Z5610,Z501,Z501⟩,⟨(R u32 (R u20 Z1424 20) 32),(R (R Z7416 u16 16) u80 80),(R u32 (R u20 Z1424 20) 32),(R u32 (R u20 Z1424 20) 32)⟩,(R u113 Z2513 113),Z4443⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4906,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z721 u80 80),(R (R Z6293 u16 16) u80 80),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1825,(R Z7667 u24 24),Z1825,Z1825⟩,(R u124 Z3034 124)⟩,⟨⟨(R u65 Z227 65),Z5105,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u29 Z1051 29),Z6668,(R u29 Z1051 29),(R u29 Z1051 29)⟩,(R (R Z2053 u39 39) u56 56),Z3651⟩,⟨⟨(R (R (R Z378 u16 16) u24 24) u136 136),(R Z5438 u112 112),(R (R (R Z378 u16 16) u24 24) u136 136),(R (R (R Z378 u16 16) u24 24) u136 136)⟩,⟨(R u93 Z1293 93),(R (R Z7069 u16 16) u80 80),(R u93 Z1293 93),(R u93 Z1293 93)⟩,(R u124 Z2278 124),Z4088⟩,⟨⟨Z536,(R (R (R Z5682 u39 39) u103 103) u112 112),Z536,Z536⟩,⟨(R u93 Z1489 93),(R (R Z7440 u16 16) u80 80),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u113 Z2603 113),Z4593⟩⟩,⟨⟨⟨Z87,(R Z4932 u112 112),Z87,Z87⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z6342 u16 16) u80 80),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,Z1847,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z276,Z5151,Z276,Z276⟩,⟨Z1132,(R (R Z6789 u16 16) u80 80),Z1132,Z1132⟩,(R u58 Z2139 58),Z3771⟩,⟨⟨(R Z405 u80 80),(R (R (R Z5483 u39 39) u103 103) u112 112),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1354,(R (R Z7196 u16 16) u80 80),Z1354,Z1354⟩,(R u109 Z2321 109),Z4161⟩,⟨⟨Z558,(R Z5797 u112 112),Z558,Z558⟩,⟨(R (R Z1604 u96 96) u127 127),(R (R Z7472 u16 16) u80 80),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,(R u120 Z2666 120),Z4649⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4992,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u20 Z941 20),(R Z6449 u24 24),(R u20 Z941 20),(R u20 Z941 20)⟩,Z1865,Z3352⟩,⟨⟨Z295,Z5228,Z295,Z295⟩,⟨(R (R (R Z1172 u24 24) u31 31) u151 151),(R Z6822 u24 24),(R (R (R Z1172 u24 24) u31 31) u151 151),(R (R (R Z1172 u24 24) u31 31) u151 151)⟩,Z2197,Z3822⟩,⟨⟨Z475,(R Z5546 u112 112),Z475,Z475⟩,⟨Z1391,(R Z7320 u24 24),Z1391,Z1391⟩,(R u109 Z2421 109),Z4336⟩,⟨⟨(R (R Z590 u16 16) u140 140),Z5996,(R (R Z590 u16 16) u140 140),(R (R Z590 u16 16) u140 140)⟩,⟨Z1749,Z7522,Z1749,Z1749⟩,(R (R Z2839 u103 103) u127 127),(R (R Z4760 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4841 u39 39) u103 103),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u109 (R u93 Z654 93) 109),Z6192,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R Z1812 u103 103),(R Z7633 u24 24),(R Z1812 u103 103),(R Z1812 u103 103)⟩,(R u62 (R u58 Z2965 58) 62)⟩,⟨⟨(R Z188 u84 84),Z5058,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u20 Z998 20),Z6556,(R u20 Z998 20),(R u20 Z998 20)⟩,(R Z1971 u118 118),Z3559⟩,⟨⟨(R Z348 u103 103),(R (R Z5286 u39 39) u103 103),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨(R u120 Z1243 120),(R (R Z6935 u16 16) u80 80),(R u120 Z1243 120),(R u120 Z1243 120)⟩,Z2253,Z3991⟩,⟨⟨Z505,(R Z5620 u112 112),Z505,Z505⟩,⟨Z1442,(R (R (R Z7423 u16 16) u24 24) u80 80),Z1442,Z1442⟩,(R u113 Z2558 113),(R (R Z4482 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4913 u39 39) u103 103),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R (R Z748 u16 16) u31 31) u143 143),(R (R (R Z6302 u16 16) u24 24) u80 80),(R (R (R Z748 u16 16) u31 31) u143 143),(R (R (R Z748 u16 16) u31 31) u143 143)⟩,⟨Z1829,Z7734,Z1829,Z1829⟩,(R u128 (R u124 Z3083 124) 128)⟩,⟨⟨Z247,(R Z5110 u112 112),Z247,Z247⟩,⟨(R u93 Z1076 93),(R (R Z6764 u16 16) u80 80),(R u93 Z1076 93),(R u93 Z1076 93)⟩,(R u120 Z2072 120),Z3689⟩,⟨⟨Z383,Z5447,Z383,Z383⟩,⟨(R u58 Z1317 58),(R (R Z7074 u16 16) u80 80),(R u58 Z1317 58),(R u58 Z1317 58)⟩,(R u124 Z2288 124),Z4095⟩,⟨⟨Z543,(R (R Z5753 u39 39) u103 103),Z543,Z543⟩,⟨(R u93 Z1495 93),(R (R Z7446 u16 16) u80 80),(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u113 Z2613 113),Z4597⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4958 u39 39) u103 103),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z883,Z6366,Z883,Z883⟩,Z1853,Z3317⟩,⟨⟨Z283,(R (R Z5165 u39 39) u103 103),Z283,Z283⟩,⟨Z1142,Z6795,Z1142,Z1142⟩,(R u58 Z2156 58),Z3794⟩,⟨⟨(R u65 Z434 65),(R (R Z5513 u39 39) u103 103),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1358 u122 122),Z7216,(R Z1358 u122 122),(R Z1358 u122 122)⟩,(R u109 Z2326 109),Z4195⟩,⟨⟨Z564,(R Z5838 u112 112),Z564,Z564⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z7489 u24 24),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u113 Z2719 113),Z4733⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4996,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u20 Z945 20),(R Z6464 u24 24),(R u20 Z945 20),(R u20 Z945 20)⟩,Z1869,Z3375⟩,⟨⟨Z299,(R (R Z5239 u39 39) u103 103),Z299,Z299⟩,⟨Z1180,Z6833,Z1180,Z1180⟩,Z2223,Z3843⟩,⟨⟨Z483,(R Z5554 u112 112),Z483,Z483⟩,⟨Z1400,(R (R Z7400 u16 16) u80 80),Z1400,Z1400⟩,(R (R (R (R Z2461 u16 16) u46 46) u64 64) u176 176),Z4343⟩,⟨⟨Z599,Z6016,Z599,Z599⟩,⟨Z1755,Z7533,Z1755,Z1755⟩,(R u128 (R u120 Z2874 120) 128),Z4772⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4860 u39 39) u103 103),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z671,(R (R Z6236 u16 16) u80 80),Z671,Z671⟩,⟨(R Z1817 u103 103),(R Z7637 u24 24),(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R u63 Z3012 63)⟩,⟨⟨(R Z192 u84 84),(R (R Z5065 u39 39) u103 103),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R u20 Z1005 20),Z6580,(R u20 Z1005 20),(R u20 Z1005 20)⟩,(R Z1975 u118 118),Z3635⟩,⟨⟨(R Z352 u103 103),(R Z5298 u112 112),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u29 Z1260 29),(R (R Z6940 u16 16) u80 80),(R u29 Z1260 29),(R u29 Z1260 29)⟩,(R Z2265 u60 60),Z4024⟩,⟨⟨Z512,Z5632,Z512,Z512⟩,⟨(R (R Z1460 u84 84) u96 96),(R (R (R Z7427 u16 16) u24 24) u80 80),(R (R Z1460 u84 84) u96 96),(R (R Z1460 u84 84) u96 96)⟩,(R u49 Z2578 49),(R (R Z4558 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4922,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z773 u80 80),(R (R Z6309 u16 16) u80 80),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1833,Z7748,Z1833,Z1833⟩,(R u124 Z3087 124)⟩,⟨⟨Z261,(R Z5122 u112 112),Z261,Z261⟩,⟨Z1091,(R (R Z6780 u16 16) u80 80),Z1091,Z1091⟩,Z2107,Z3725⟩,⟨⟨Z392,Z5467,Z392,Z392⟩,⟨(R (R Z1328 u30 30) u154 154),Z7085,(R (R Z1328 u30 30) u154 154),(R (R Z1328 u30 30) u154 154)⟩,(R u109 Z2313 109),(R Z4104 u112 112)⟩,⟨⟨Z547,(R (R Z5762 u39 39) u103 103),Z547,Z547⟩,⟨(R u93 Z1499 93),(R (R Z7454 u16 16) u80 80),(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R u113 Z2617 113),(R (R Z4624 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4969,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z927,Z6408,Z927,Z927⟩,Z1857,Z3321⟩,⟨⟨Z287,(R Z5173 u112 112),Z287,Z287⟩,⟨(R Z1146 u118 118),Z6807,(R Z1146 u118 118),(R Z1146 u118 118)⟩,(R Z2183 u122 122),Z3811⟩,⟨⟨Z455,(R (R Z5524 u39 39) u103 103),Z455,Z455⟩,⟨Z1370,(R (R Z7298 u16 16) u80 80),Z1370,Z1370⟩,(R u109 Z2364 109),Z4220⟩,⟨⟨Z569,Z5968,Z569,Z569⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z7501 u24 24),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u62 (R u54 Z2754 54) 62),Z4741⟩⟩,⟨⟨⟨(R u20 Z158 20),Z5015,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨Z979,(R Z6488 u24 24),Z979,Z979⟩,(R u109 Z1906 109),Z3385⟩,⟨⟨Z308,Z5251,Z308,Z308⟩,⟨Z1187,Z6842,Z1187,Z1187⟩,Z2236,Z3849⟩,⟨⟨Z491,Z5566,Z491,Z491⟩,⟨Z1409,(R (R Z7404 u16 16) u80 80),Z1409,Z1409⟩,(R (R u49 Z2505 49) u50 50),(R Z4401 u112 112)⟩,⟨⟨Z606,Z6074,Z606,Z606⟩,⟨Z1761,(R Z7567 u24 24),Z1761,Z1761⟩,(R u128 (R u120 Z2884 120) 128),(R (R Z4805 u39 39) u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4819,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z615,Z6132,Z615,Z615⟩,⟨(R Z1787 u39 39),(R Z7572 u24 24),(R Z1787 u39 39),(R Z1787 u39 39)⟩,(R u58 (R u49 Z2902 49) 58)⟩,⟨⟨Z172,(R Z5024 u112 112),Z172,Z172⟩,⟨(R Z985 u84 84),Z6512,(R Z985 u84 84),(R Z985 u84 84)⟩,Z1937,Z3427⟩,⟨⟨Z328,Z5271,Z328,Z328⟩,⟨Z1197,Z6857,Z1197,Z1197⟩,Z2241,Z3855⟩,⟨⟨Z498,(R Z5593 u112 112),Z498,Z498⟩,⟨(R u32 (R u20 Z1418 20) 32),(R (R Z7412 u16 16) u80 80),(R u32 (R u20 Z1418 20) 32),(R u32 (R u20 Z1418 20) 32)⟩,(R u113 Z2510 113),Z4434⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4877 u39 39) u103 103),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z718 u80 80),Z6272,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1822,(R Z7653 u24 24),Z1822,Z1822⟩,(R u124 Z3028 124)⟩,⟨⟨(R u1 Z206 1),Z5096,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1042,Z6640,Z1042,Z1042⟩,Z2045,Z3645⟩,⟨⟨Z366,Z5433,Z366,Z366⟩,⟨(R u93 Z1286 93),Z7009,(R u93 Z1286 93),(R u93 Z1286 93)⟩,Z2272,Z4083⟩,⟨⟨Z524,(R Z5675 u112 112),Z524,Z524⟩,⟨(R u93 Z1486 93),(R (R Z7436 u16 16) u80 80),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u49 Z2589 49),(R Z4572 u112 112)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4929 u39 39) u103 103),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z6325 u16 16) u80 80),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1838,Z7821,Z1838,Z1838⟩,(R u124 Z3098 124)⟩,⟨⟨Z267,Z5148,Z267,Z267⟩,⟨(R (R (R Z1116 u24 24) u30 30) u150 150),(R (R Z6785 u16 16) u80 80),(R (R (R Z1116 u24 24) u30 30) u150 150),(R (R (R Z1116 u24 24) u30 30) u150 150)⟩,(R u109 Z2122 109),Z3765⟩,⟨⟨Z402,(R Z5476 u112 112),Z402,Z402⟩,⟨Z1345,(R (R Z7192 u16 16) u80 80),Z1345,Z1345⟩,(R u109 Z2318 109),(R (R Z4157 u39 39) u103 103)⟩,⟨⟨Z555,(R (R Z5790 u39 39) u103 103),Z555,Z555⟩,⟨(R u93 Z1590 93),(R (R Z7462 u16 16) u80 80),(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u120 Z2660 120),(R (R (R Z4630 u39 39) u103 103) u112 112)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4974 u112 112),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z933 u84 84),Z6428,(R Z933 u84 84),(R Z933 u84 84)⟩,Z1862,Z3327⟩,⟨⟨Z292,(R Z5217 u112 112),Z292,Z292⟩,⟨Z1167,(R Z6819 u24 24),Z1167,Z1167⟩,(R Z2188 u122 122),Z3818⟩,⟨⟨Z470,(R (R Z5543 u39 39) u103 103),Z470,Z470⟩,⟨(R (R Z1382 u31 31) u155 155),Z7311,(R (R Z1382 u31 31) u155 155),(R (R Z1382 u31 31) u155 155)⟩,(R u63 (R u45 Z2394 45) 63),(R Z4234 u112 112)⟩,⟨⟨Z580,(R Z5984 u24 24),Z580,Z580⟩,⟨(R Z1735 u50 50),Z7513,(R Z1735 u50 50),(R Z1735 u50 50)⟩,(R (R Z2810 u39 39) u56 56),Z4753⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4830 u39 39) u103 103),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u45 (R u29 Z634 29) 45),Z6172,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1799,Z7582,Z1799,Z1799⟩,(R Z2942 u122 122)⟩,⟨⟨Z180,Z5036,Z180,Z180⟩,⟨(R u20 Z992 20),Z6540,(R u20 Z992 20),(R u20 Z992 20)⟩,Z1957,Z3517⟩,⟨⟨Z334,Z5279,Z334,Z334⟩,⟨Z1230,(R (R Z6932 u16 16) u80 80),Z1230,Z1230⟩,Z2246,(R (R Z3943 u39 39) u103 103)⟩,⟨⟨Z502,Z5611,Z502,Z502⟩,⟨(R u32 Z1425 32),(R (R Z7417 u16 16) u80 80),(R u32 Z1425 32),(R u32 Z1425 32)⟩,(R u113 Z2521 113),Z4448⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4909,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z722,(R (R Z6296 u16 16) u80 80),Z722,Z722⟩,⟨Z1826,Z7688,Z1826,Z1826⟩,(R u124 Z3035 124)⟩,⟨⟨(R u65 Z232 65),(R (R Z5107 u39 39) u103 103),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u29 Z1057 29),(R (R Z6716 u16 16) u80 80),(R u29 Z1057 29),(R u29 Z1057 29)⟩,(R (R Z2054 u39 39) u56 56),Z3661⟩,⟨⟨(R (R (R Z379 u16 16) u24 24) u136 136),Z5444,(R (R (R Z379 u16 16) u24 24) u136 136),(R (R (R Z379 u16 16) u24 24) u136 136)⟩,⟨(R u93 Z1299 93),(R (R (R Z7070 u16 16) u24 24) u80 80),(R u93 Z1299 93),(R u93 Z1299 93)⟩,(R u124 Z2282 124),(R (R Z4089 u39 39) u103 103)⟩,⟨⟨Z539,Z5687,Z539,Z539⟩,⟨(R u93 Z1490 93),(R (R Z7442 u16 16) u80 80),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u113 Z2604 113),Z4594⟩⟩,⟨⟨⟨Z88,Z4954,Z88,Z88⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z6344 u16 16) u80 80),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,Z1848,(R (R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64) u191 191)⟩,⟨⟨Z277,(R (R Z5157 u39 39) u103 103),Z277,Z277⟩,⟨Z1133,(R (R Z6791 u16 16) u80 80),Z1133,Z1133⟩,(R u58 Z2150 58),Z3773⟩,⟨⟨Z406,Z5488,Z406,Z406⟩,⟨(R Z1355 u122 122),(R (R Z7200 u16 16) u80 80),(R Z1355 u122 122),(R Z1355 u122 122)⟩,(R u109 Z2322 109),Z4164⟩,⟨⟨Z559,(R (R Z5817 u39 39) u103 103),Z559,Z559⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z7475 u16 16) u80 80),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u124 (R u120 Z2671 120) 124),Z4652⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4993,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u20 Z942 20),(R Z6452 u24 24),(R u20 Z942 20),(R u20 Z942 20)⟩,Z1866,Z3359⟩,⟨⟨Z296,Z5229,Z296,Z296⟩,⟨Z1175,(R Z6823 u24 24),Z1175,Z1175⟩,Z2198,Z3823⟩,⟨⟨Z476,(R (R Z5551 u39 39) u103 103),Z476,Z476⟩,⟨Z1393,Z7377,Z1393,Z1393⟩,(R (R (R Z2456 u46 46) u64 64) u176 176),(R (R Z4337 u39 39) u103 103)⟩,⟨⟨(R (R Z591 u16 16) u140 140),Z6000,(R (R Z591 u16 16) u140 140),(R (R Z591 u16 16) u140 140)⟩,⟨Z1750,Z7524,Z1750,Z1750⟩,(R u128 (R u120 Z2871 120) 128),Z4769⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4842,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u109 (R u93 Z660 93) 109),Z6196,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R Z1813 u103 103),(R Z7634 u24 24),(R Z1813 u103 103),(R Z1813 u103 103)⟩,(R (R u58 (R Z2970 u50 50) 58) u60 60)⟩,⟨⟨Z189,Z5059,Z189,Z189⟩,⟨(R u20 Z999 20),Z6564,(R u20 Z999 20),(R u20 Z999 20)⟩,Z1972,Z3613⟩,⟨⟨(R Z349 u103 103),(R (R (R Z5287 u39 39) u103 103) u112 112),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R (R Z1248 u84 84) u96 96),(R (R Z6936 u16 16) u80 80),(R (R Z1248 u84 84) u96 96),(R (R Z1248 u84 84) u96 96)⟩,Z2255,(R (R Z4017 u39 39) u103 103)⟩,⟨⟨Z506,(R (R Z5625 u39 39) u103 103),Z506,Z506⟩,⟨(R u124 Z1443 124),(R (R (R Z7424 u16 16) u24 24) u80 80),(R u124 Z1443 124),(R u124 Z1443 124)⟩,Z2575,(R Z4493 u112 112)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4914,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z767,(R (R (R Z6304 u16 16) u24 24) u80 80),Z767,Z767⟩,⟨Z1830,Z7735,Z1830,Z1830⟩,(R u128 (R u124 Z3084 124) 128)⟩,⟨⟨Z249,Z5118,Z249,Z249⟩,⟨(R u93 Z1077 93),(R Z6767 u24 24),(R u93 Z1077 93),(R u93 Z1077 93)⟩,(R u120 Z2075 120),Z3690⟩,⟨⟨Z385,(R Z5449 u112 112),Z385,Z385⟩,⟨(R u58 Z1322 58),(R (R Z7076 u16 16) u80 80),(R u58 Z1322 58),(R u58 Z1322 58)⟩,(R Z2290 u112 112),(R Z4101 u112 112)⟩,⟨⟨Z544,Z5754,Z544,Z544⟩,⟨(R u93 Z1496 93),(R (R Z7447 u16 16) u80 80),(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u113 Z2614 113),(R Z4604 u112 112)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4959,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u20 Z894 20),Z6368,(R u20 Z894 20),(R u20 Z894 20)⟩,Z1854,Z3318⟩,⟨⟨Z284,(R (R Z5166 u39 39) u103 103),Z284,Z284⟩,⟨(R Z1143 u118 118),Z6799,(R Z1143 u118 118),(R Z1143 u118 118)⟩,Z2171,Z3795⟩,⟨⟨(R u65 Z440 65),(R Z5516 u112 112),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1359 u122 122),(R (R Z7293 u16 16) u80 80),(R Z1359 u122 122),(R Z1359 u122 122)⟩,(R u109 Z2328 109),Z4197⟩,⟨⟨Z565,Z5956,Z565,Z565⟩,⟨(R u113 (R u65 Z1695 65) 113),Z7490,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R Z2731 u118 118),Z4734⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4997 u112 112),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z953,(R Z6468 u24 24),Z953,Z953⟩,Z1870,Z3376⟩,⟨⟨Z300,(R Z5242 u112 112),Z300,Z300⟩,⟨Z1181,Z6839,Z1181,Z1181⟩,Z2224,Z3845⟩,⟨⟨Z486,(R (R Z5559 u39 39) u103 103),Z486,Z486⟩,⟨Z1406,(R (R Z7401 u16 16) u80 80),Z1406,Z1406⟩,(R u49 Z2498 49),(R Z4349 u112 112)⟩,⟨⟨Z600,Z6024,Z600,Z600⟩,⟨Z1756,Z7537,Z1756,Z1756⟩,(R u128 (R u120 Z2875 120) 128),Z4775⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4861,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R (R Z692 u16 16) u30 30) u142 142),(R Z6248 u24 24),(R (R (R Z692 u16 16) u30 30) u142 142),(R (R (R Z692 u16 16) u30 30) u142 142)⟩,⟨Z1818,(R Z7639 u24 24),Z1818,Z1818⟩,(R u63 Z3016 63)⟩,⟨⟨(R Z193 u84 84),Z5067,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨(R u20 Z1009 20),Z6604,(R u20 Z1009 20),(R u20 Z1009 20)⟩,(R Z1976 u118 118),Z3637⟩,⟨⟨Z353,(R (R Z5423 u39 39) u103 103),Z353,Z353⟩,⟨(R u29 Z1261 29),(R (R Z6944 u16 16) u80 80),(R u29 Z1261 29),(R u29 Z1261 29)⟩,(R Z2266 u60 60),Z4028⟩,⟨⟨Z513,(R (R Z5664 u39 39) u103 103),Z513,Z513⟩,⟨(R u29 Z1477 29),(R (R (R Z7428 u16 16) u24 24) u80 80),(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u49 Z2579 49),(R (R Z4560 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4924,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z774 u80 80),(R (R Z6312 u16 16) u80 80),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1834,Z7769,Z1834,Z1834⟩,(R u124 Z3088 124)⟩,⟨⟨Z262,Z5129,Z262,Z262⟩,⟨Z1095,(R (R (R Z6781 u16 16) u24 24) u80 80),Z1095,Z1095⟩,(R u109 Z2110 109),Z3726⟩,⟨⟨Z395,(R Z5468 u112 112),Z395,Z395⟩,⟨Z1335,(R Z7111 u24 24),Z1335,Z1335⟩,(R u109 Z2314 109),Z4138⟩,⟨⟨Z548,(R (R (R Z5763 u39 39) u103 103) u112 112),Z548,Z548⟩,⟨(R u93 Z1531 93),(R (R Z7455 u16 16) u80 80),(R u93 Z1531 93),(R u93 Z1531 93)⟩,Z2626,(R (R Z4625 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4970,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z929,Z6412,Z929,Z929⟩,Z1858,Z3323⟩,⟨⟨Z288,(R Z5178 u112 112),Z288,Z288⟩,⟨(R Z1147 u118 118),Z6810,(R Z1147 u118 118),(R Z1147 u118 118)⟩,Z2184,Z3813⟩,⟨⟨Z459,Z5525,Z459,Z459⟩,⟨Z1375,(R (R Z7300 u16 16) u80 80),Z1375,Z1375⟩,Z2382,(R (R Z4223 u39 39) u103 103)⟩,⟨⟨Z573,(R (R Z5970 u16 16) u80 80),Z573,Z573⟩,⟨Z1712,(R Z7503 u24 24),Z1712,Z1712⟩,(R (R u54 (R Z2757 u50 50) 54) u56 56),Z4742⟩⟩,⟨⟨⟨Z159,(R Z5016 u112 112),Z159,Z159⟩,⟨Z980,Z6496,Z980,Z980⟩,Z1924,Z3390⟩,⟨⟨Z314,(R Z5253 u112 112),Z314,Z314⟩,⟨Z1190,Z6848,Z1190,Z1190⟩,Z2237,Z3850⟩,⟨⟨Z492,(R Z5567 u112 112),Z492,Z492⟩,⟨Z1410,(R (R Z7405 u16 16) u80 80),Z1410,Z1410⟩,(R u113 Z2506 113),(R Z4402 u112 112)⟩,⟨⟨Z611,Z6076,Z611,Z611⟩,⟨Z1762,(R Z7568 u24 24),Z1762,Z1762⟩,(R u120 Z2885 120),Z4806⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z4826,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z616 u80 80),Z6140,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R Z1788 u39 39),(R Z7576 u24 24),(R Z1788 u39 39),(R Z1788 u39 39)⟩,(R u49 Z2907 49)⟩,⟨⟨Z174,(R (R Z5029 u39 39) u103 103),Z174,Z174⟩,⟨(R Z986 u84 84),Z6520,(R Z986 u84 84),(R Z986 u84 84)⟩,(R u54 Z1940 54),Z3430⟩,⟨⟨Z329,(R Z5272 u112 112),Z329,Z329⟩,⟨Z1198,Z6863,Z1198,Z1198⟩,Z2242,Z3857⟩,⟨⟨Z499,Z5608,Z499,Z499⟩,⟨(R u32 Z1419 32),(R (R Z7414 u16 16) u80 80),(R u32 Z1419 32),(R u32 Z1419 32)⟩,(R u113 Z2511 113),Z4435⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4878 u39 39) u103 103) u112 112),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z719 u80 80),Z6280,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1823,(R Z7654 u24 24),Z1823,Z1823⟩,(R u124 Z3029 124)⟩,⟨⟨(R u1 Z207 1),(R Z5097 u112 112),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u29 Z1044 29),Z6648,(R u29 Z1044 29),(R u29 Z1044 29)⟩,Z2048,Z3647⟩,⟨⟨(R (R (R Z374 u16 16) u24 24) u136 136),Z5434,(R (R (R Z374 u16 16) u24 24) u136 136),(R (R (R Z374 u16 16) u24 24) u136 136)⟩,⟨(R u93 Z1287 93),Z7039,(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R u124 Z2276 124),Z4085⟩,⟨⟨Z525,(R (R Z5680 u39 39) u103 103),Z525,Z525⟩,⟨(R u93 Z1487 93),(R (R Z7437 u16 16) u80 80),(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u49 Z2591 49),(R (R Z4589 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4930,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z6328 u16 16) u80 80),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,(R Z1840 u164 164),(R u124 (R Z3102 u122 122) 124)⟩,⟨⟨Z270,(R (R Z5149 u39 39) u103 103),Z270,Z270⟩,⟨Z1122,(R (R Z6786 u16 16) u80 80),Z1122,Z1122⟩,(R u109 Z2128 109),Z3767⟩,⟨⟨(R Z403 u80 80),(R (R Z5481 u39 39) u103 103),(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1347,(R (R Z7193 u16 16) u80 80),Z1347,Z1347⟩,(R u109 Z2319 109),(R (R Z4159 u39 39) u103 103)⟩,⟨⟨Z556,(R (R (R Z5791 u39 39) u103 103) u112 112),Z556,Z556⟩,⟨(R u93 Z1591 93),(R (R Z7466 u16 16) u80 80),(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u124 Z2662 124),(R (R (R Z4631 u39 39) u103 103) u112 112)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4983 u39 39) u103 103),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z934,Z6436,Z934,Z934⟩,Z1863,Z3328⟩,⟨⟨Z293,Z5223,Z293,Z293⟩,⟨(R (R (R Z1169 u24 24) u31 31) u151 151),(R Z6820 u24 24),(R (R (R Z1169 u24 24) u31 31) u151 151),(R (R (R Z1169 u24 24) u31 31) u151 151)⟩,Z2189,Z3820⟩,⟨⟨Z471,Z5544,Z471,Z471⟩,⟨Z1388,Z7313,Z1388,Z1388⟩,(R u45 Z2395 45),(R Z4235 u112 112)⟩,⟨⟨Z585,Z5988,Z585,Z585⟩,⟨(R Z1736 u50 50),Z7515,(R Z1736 u50 50),(R Z1736 u50 50)⟩,(R u120 Z2817 120),Z4756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4831,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u45 (R u29 Z637 29) 45),(R (R Z6173 u16 16) u80 80),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1800,Z7584,Z1800,Z1800⟩,(R u62 (R u58 Z2952 58) 62)⟩,⟨⟨Z182,(R Z5037 u112 112),Z182,Z182⟩,⟨(R u20 Z993 20),Z6544,(R u20 Z993 20),(R u20 Z993 20)⟩,Z1963,Z3521⟩,⟨⟨Z340,(R Z5280 u112 112),Z340,Z340⟩,⟨(R u120 Z1231 120),(R (R Z6933 u16 16) u80 80),(R u120 Z1231 120),(R u120 Z1231 120)⟩,Z2247,Z3984⟩,⟨⟨Z503,(R (R Z5617 u39 39) u103 103),Z503,Z503⟩,⟨(R u20 Z1427 20),(R (R Z7419 u16 16) u80 80),(R u20 Z1427 20),(R u20 Z1427 20)⟩,(R u113 Z2551 113),(R Z4449 u112 112)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4911,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z724,(R (R Z6300 u16 16) u80 80),Z724,Z724⟩,⟨Z1827,Z7699,Z1827,Z1827⟩,Z3041⟩,⟨⟨(R u65 Z233 65),Z5108,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1065,(R (R Z6733 u16 16) u80 80),Z1065,Z1065⟩,(R u120 Z2068 120),Z3663⟩,⟨⟨Z380,Z5445,Z380,Z380⟩,⟨Z1307,(R (R Z7071 u16 16) u80 80),Z1307,Z1307⟩,Z2283,(R (R Z4091 u39 39) u103 103)⟩,⟨⟨Z541,(R Z5688 u112 112),Z541,Z541⟩,⟨(R u93 Z1492 93),(R (R Z7444 u16 16) u80 80),(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R u113 Z2605 113),Z4595⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4956,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z6356 u24 24),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,Z1850,(R (R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64) u191 191)⟩,⟨⟨Z281,Z5159,Z281,Z281⟩,⟨Z1135,Z6793,Z1135,Z1135⟩,Z2151,Z3774⟩,⟨⟨(R u1 Z408 1),(R Z5489 u112 112),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1356 u122 122),(R Z7203 u24 24),(R Z1356 u122 122),(R Z1356 u122 122)⟩,(R u109 Z2323 109),Z4168⟩,⟨⟨Z560,(R (R (R Z5818 u39 39) u103 103) u112 112),Z560,Z560⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z7477 u16 16) u80 80),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u54 (R u49 Z2682 49) 54),(R Z4653 u112 112)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4994 u39 39) u103 103),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u20 Z943 20),(R Z6456 u24 24),(R u20 Z943 20),(R u20 Z943 20)⟩,Z1867,Z3372⟩,⟨⟨Z297,(R Z5230 u112 112),Z297,Z297⟩,⟨Z1177,(R Z6827 u24 24),Z1177,Z1177⟩,Z2199,Z3825⟩,⟨⟨Z478,Z5552,Z478,Z478⟩,⟨Z1394,(R (R Z7398 u16 16) u80 80),Z1394,Z1394⟩,(R (R (R (R Z2458 u16 16) u46 46) u64 64) u176 176),(R (R Z4338 u39 39) u103 103)⟩,⟨⟨Z593,Z6004,Z593,Z593⟩,⟨Z1751,Z7525,Z1751,Z1751⟩,(R u120 Z2872 120),Z4770⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4844 u112 112),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u109 (R u93 Z663 93) 109),Z6208,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R Z1814 u103 103),(R Z7635 u24 24),(R Z1814 u103 103),(R Z1814 u103 103)⟩,Z2999⟩,⟨⟨(R Z190 u84 84),Z5063,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u20 Z1003 20),Z6572,(R u20 Z1003 20),(R u20 Z1003 20)⟩,(R Z1973 u118 118),Z3632⟩,⟨⟨(R Z350 u103 103),Z5292,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1254,(R (R Z6937 u16 16) u80 80),Z1254,Z1254⟩,Z2257,(R (R Z4018 u39 39) u103 103)⟩,⟨⟨Z507,(R (R Z5626 u39 39) u103 103),Z507,Z507⟩,⟨(R u124 Z1449 124),(R (R (R Z7425 u16 16) u24 24) u80 80),(R u124 Z1449 124),(R u124 Z1449 124)⟩,(R u49 Z2576 49),(R Z4496 u112 112)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4915,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z771 u80 80),(R (R Z6305 u16 16) u80 80),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1831,Z7741,Z1831,Z1831⟩,(R u128 (R u124 Z3085 124) 128)⟩,⟨⟨Z255,(R (R Z5119 u39 39) u103 103),Z255,Z255⟩,⟨(R u93 Z1082 93),Z6772,(R u93 Z1082 93),(R u93 Z1082 93)⟩,(R (R Z2078 u103 103) u112 112),Z3691⟩,⟨⟨Z386,(R (R Z5465 u39 39) u103 103),Z386,Z386⟩,⟨(R u58 Z1323 58),(R (R Z7080 u16 16) u80 80),(R u58 Z1323 58),(R u58 Z1323 58)⟩,(R u45 Z2305 45),(R Z4102 u112 112)⟩,⟨⟨Z545,Z5755,Z545,Z545⟩,⟨(R u93 Z1497 93),(R (R Z7451 u16 16) u80 80),(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u113 Z2615 113),(R (R Z4621 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4960,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z900,(R Z6401 u24 24),Z900,Z900⟩,Z1855,Z3319⟩,⟨⟨Z285,(R (R (R Z5167 u39 39) u103 103) u112 112),Z285,Z285⟩,⟨(R Z1144 u118 118),Z6800,(R Z1144 u118 118),(R Z1144 u118 118)⟩,Z2177,Z3799⟩,⟨⟨(R u65 Z446 65),Z5522,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1360,(R (R (R Z7295 u16 16) u24 24) u80 80),Z1360,Z1360⟩,(R u109 Z2360 109),Z4213⟩,⟨⟨Z567,Z5960,Z567,Z567⟩,⟨(R u113 (R u65 Z1701 65) 113),Z7494,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u62 (R u54 Z2742 54) 62),Z4736⟩⟩,⟨⟨⟨Z141,(R (R Z5013 u39 39) u103 103),Z141,Z141⟩,⟨Z954,(R Z6472 u24 24),Z954,Z954⟩,(R Z1894 u39 39),Z3378⟩,⟨⟨Z302,Z5249,Z302,Z302⟩,⟨Z1184,Z6840,Z1184,Z1184⟩,Z2233,Z3847⟩,⟨⟨Z488,(R (R Z5560 u39 39) u103 103),Z488,Z488⟩,⟨Z1407,(R (R Z7402 u16 16) u80 80),Z1407,Z1407⟩,(R u49 Z2499 49),Z4381⟩,⟨⟨Z601,(R Z6056 u24 24),Z601,Z601⟩,⟨Z1759,Z7546,Z1759,Z1759⟩,(R u120 Z2876 120),(R (R Z4776 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4868 u39 39) u103 103),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R (R (R Z694 u16 16) u30 30) u46 46) u142 142),Z6256,(R (R (R (R Z694 u16 16) u30 30) u46 46) u142 142),(R (R (R (R Z694 u16 16) u30 30) u46 46) u142 142)⟩,⟨Z1819,(R Z7643 u24 24),Z1819,Z1819⟩,(R u63 Z3017 63)⟩,⟨⟨Z194,(R Z5068 u112 112),Z194,Z194⟩,⟨(R (R (R u20 Z1010 20) u24 24) u148 148),Z6608,(R (R (R u20 Z1010 20) u24 24) u148 148),(R (R (R u20 Z1010 20) u24 24) u148 148)⟩,Z2030,Z3639⟩,⟨⟨Z354,Z5424,Z354,Z354⟩,⟨(R u29 Z1267 29),(R Z6975 u24 24),(R u29 Z1267 29),(R u29 Z1267 29)⟩,(R Z2267 u60 60),(R Z4032 u112 112)⟩,⟨⟨Z518,(R (R Z5672 u39 39) u103 103),Z518,Z518⟩,⟨(R (R (R (R (R u29 Z1483 29) u30 30) u31 31) u61 61) u157 157),(R (R (R Z7430 u16 16) u24 24) u80 80),(R (R (R (R (R u29 Z1483 29) u30 30) u31 31) u61 61) u157 157),(R (R (R (R (R u29 Z1483 29) u30 30) u31 31) u61 61) u157 157)⟩,(R u49 Z2586 49),Z4564⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4925,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z776,(R (R Z6316 u16 16) u80 80),Z776,Z776⟩,⟨Z1835,Z7770,Z1835,Z1835⟩,(R u128 (R u124 Z3095 124) 128)⟩,⟨⟨Z263,(R (R Z5130 u39 39) u103 103),Z263,Z263⟩,⟨(R u54 Z1102 54),(R (R Z6782 u16 16) u80 80),(R u54 Z1102 54),(R u54 Z1102 54)⟩,(R u109 Z2115 109),Z3729⟩,⟨⟨Z398,(R (R Z5473 u39 39) u103 103),Z398,Z398⟩,⟨Z1336,(R (R Z7173 u16 16) u80 80),Z1336,Z1336⟩,(R u109 Z2315 109),Z4152⟩,⟨⟨Z550,Z5768,Z550,Z550⟩,⟨(R u93 Z1532 93),(R (R Z7457 u16 16) u80 80),(R u93 Z1532 93),(R u93 Z1532 93)⟩,Z2628,(R (R Z4627 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4971 u39 39) u103 103),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z930 u84 84),Z6416,(R Z930 u84 84),(R Z930 u84 84)⟩,Z1859,Z3324⟩,⟨⟨Z289,Z5213,Z289,Z289⟩,⟨Z1148,Z6811,Z1148,Z1148⟩,(R Z2185 u122 122),Z3814⟩,⟨⟨Z460,Z5526,Z460,Z460⟩,⟨Z1376,(R (R Z7301 u16 16) u80 80),Z1376,Z1376⟩,(R u45 Z2383 45),Z4225⟩,⟨⟨Z574,(R (R Z5972 u16 16) u80 80),Z574,Z574⟩,⟨Z1723,(R Z7505 u24 24),Z1723,Z1723⟩,Z2787,(R (R Z4743 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u20 Z160 20),(R (R Z5021 u39 39) u103 103),(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z981,Z6500,Z981,Z981⟩,(R u54 Z1927 54),Z3417⟩,⟨⟨Z317,Z5268,Z317,Z317⟩,⟨Z1193,Z6849,Z1193,Z1193⟩,Z2238,Z3852⟩,⟨⟨Z495,(R Z5572 u112 112),Z495,Z495⟩,⟨Z1411,(R (R Z7407 u16 16) u80 80),Z1411,Z1411⟩,(R u113 Z2507 113),(R Z4403 u112 112)⟩,⟨⟨(R Z612 u80 80),Z6080,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1763,(R Z7569 u24 24),Z1763,Z1763⟩,(R u128 (R u120 Z2886 120) 128),Z4814⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26116 ok26116)
