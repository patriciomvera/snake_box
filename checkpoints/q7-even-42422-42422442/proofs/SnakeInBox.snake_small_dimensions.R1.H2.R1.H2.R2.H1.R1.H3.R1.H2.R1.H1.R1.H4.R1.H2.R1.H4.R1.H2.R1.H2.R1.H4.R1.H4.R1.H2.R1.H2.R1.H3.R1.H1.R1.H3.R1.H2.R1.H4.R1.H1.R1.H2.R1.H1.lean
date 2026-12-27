import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1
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
private def s34955 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3326247) (lf 134149546344456) (lf 155653)) (node (lf 26941055082509) (lf 136347495497763) (lf 26941055082509) (lf 26941055082509)) (node (lf 8117504253868195217548) (lf 819750794927980590) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 108807751488355205487591464) (lf 9372062994310682837068) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 4899282953) (lf 3490145) (lf 127552744914956) (lf 4899282953)) (node (lf 131954281685160) (lf 1135030264486920288) (lf 131954281685160) (lf 131954281685160)) (node (lf 65426781003847) (lf 8265006135112823734324) (lf 65426781003847) (lf 65426781003847)) (node (lf 1144046262788374758) (lf 1130522262853320712) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 116558232961156) (lf 1134999476013858856) (lf 936857584211116054) (lf 116558232961156)) (node (lf 8120705065) (lf 1134999473396187176) (lf 8120705065) (lf 8120705065)) (node (lf 12765696389844770111562) (lf 1116992771199664182) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 136905641074869) (lf 1130511270421233712) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 1026919682161262724) (lf 1144013269854871604) (lf 8707836077074692112432) (lf 1026919682161262724)) (node (lf 1728707) (lf 1135007169977434156) (lf 1728707) (lf 1728707)) (node (lf 1876163) (lf 9371909865326282195008) (lf 1876163) (lf 1876163)) (node (lf 1040507) (lf 7305550239107557474312) (lf 1040507) (lf 1040507)))) (node (node (node (lf 7158066364012550996100) (lf 3408193) (lf 7305577262904345001996) (lf 7158066364012550996100)) (node (lf 34637770711055) (lf 1117004870861127756) (lf 34637770711055) (lf 34637770711055)) (node (lf 131956429430988) (lf 963865983540854830) (lf 131956429430988) (lf 131956429430988)) (node (lf 16040960235) (lf 1135039055815114830) (lf 16040960235) (lf 16040960235))) (node (node (lf 13624500363) (lf 3375473) (lf 108861181181966) (lf 13624500363)) (node (lf 7852171301) (lf 783718697226567720) (lf 7852171301) (lf 7852171301)) (node (lf 118211661586583) (lf 7896125296833490157620) (lf 118211661586583) (lf 118211661586583)) (node (lf 132507192107217) (lf 1130537656284774412) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 963870385950048390) (lf 112161125400620) (lf 8707655926492527198244) (lf 963870385950048390)) (node (lf 1466539) (lf 8265096200508301541416) (lf 1466539) (lf 1466539)) (node (lf 794717) (lf 8265096208204882935862) (lf 794717) (lf 794717)) (node (lf 69826975162455) (lf 1130537660042870852) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 127005875364007) (lf 1008906378532118582) (lf 1044949475913433156) (lf 127005875364007)) (node (lf 98531217785703672605851654) (lf 131948912115756) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7047258149) (lf 116553870327880) (lf 7047258149) (lf 7047258149)) (node (lf 9335178535360133824700) (lf 6124994647185017716744) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 13221601413) (lf 3457353) (lf 6494001588452941152268) (lf 13221601413)) (node (lf 7010555477762724118670) (lf 138551552344142) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1744981) (lf 7896161322331974303790) (lf 1744981) (lf 1744981)) (node (lf 68726792233005) (lf 9372026969911710318676) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 3154239495) (lf 3219847) (lf 7969786154746709934100) (lf 3154239495)) (node (lf 1499191) (lf 6715425583125804515368) (lf 1499191) (lf 1499191)) (node (lf 53332287348809) (lf 9150539922645040398388) (lf 53332287348809) (lf 53332287348809)) (node (lf 7852679219) (lf 1130512368053829652) (lf 7852679219) (lf 7852679219))) (node (node (lf 1279072875734794252) (lf 138551552344108) (lf 936845490656772134) (lf 1279072875734794252)) (node (lf 16980123837) (lf 864786790262095916) (lf 16980123837) (lf 16980123837)) (node (lf 8523620447) (lf 918839882200711232) (lf 8523620447) (lf 8523620447)) (node (lf 140204310323383) (lf 138005085552756) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 3288670245) (lf 105564055650368) (lf 13960265798) (lf 3288670245)) (node (lf 48933166948361) (lf 136347495546924) (lf 48933166948361) (lf 48933166948361)) (node (lf 15369543845) (lf 1117015860944044104) (lf 15369543845) (lf 15369543845)) (node (lf 3293443) (lf 91268592222216) (lf 3293443) (lf 3293443)))) (node (node (node (lf 9597689991) (lf 3539285) (lf 8560172032700990390284) (lf 9597689991)) (node (lf 3288703017) (lf 1144030866671910996) (lf 3288703017) (lf 3288703017)) (node (lf 134704738771141) (lf 9372080992216517935150) (lf 134704738771141) (lf 134704738771141)) (node (lf 1957999) (lf 9298276029010826690656) (lf 1957999) (lf 1957999))) (node (node (lf 5570224147) (lf 107213658357800) (lf 1098992668220751892) (lf 5570224147)) (node (lf 9076653868811560468630) (lf 8855256902879259574312) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 136903762043093) (lf 9372062981116543303732) (lf 136903762043093) (lf 136903762043093)) (node (lf 66528305913909) (lf 1130534358420930582) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1466531) (lf 864790088998453300) (lf 7305793455477668479024) (lf 1466531)) (node (lf 17114325175) (lf 954862082686615596) (lf 17114325175) (lf 17114325175)) (node (lf 193520556802136) (lf 9371864829330008408128) (lf 193520556802136) (lf 193520556802136)) (node (lf 66528306077785) (lf 16846258284) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 97318121808009) (lf 1135012667535679552) (lf 1071986467645800556) (lf 97318121808009)) (node (lf 12249124504285601153036) (lf 1144037459110920236) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 15638257831) (lf 7896161338824648720460) (lf 15638257831) (lf 15638257831)) (node (lf 3424537) (lf 8560181037701221892104) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1204357) (lf 3506477) (lf 6124958620587021942796) (lf 1204357)) (node (lf 90671650296583557193433100) (lf 138551552344136) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 8707854109071898083468) (lf 8855256906177794457646) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 136904835915945) (lf 1117009263874179150) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 92368171745412) (lf 3195235) (lf 82472901722126) (lf 92368171745412)) (node (lf 12148170899) (lf 1117024657037197379) (lf 12148170899) (lf 12148170899)) (node (lf 103367511432038939215151126) (lf 9371810779537410097204) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1144046262788341934) (lf 1130537656016338952) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 116560313360516) (lf 95668450738220) (lf 1062963871335940118) (lf 116560313360516)) (node (lf 499755) (lf 7896125290236420390952) (lf 499755) (lf 499755)) (node (lf 2056413) (lf 7822338321638029361206) (lf 2056413) (lf 2056413)) (node (lf 134705544077493) (lf 1130531061630828592) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 88858040197222780681601030) (lf 878307492667850806) (lf 118759067680816) (lf 88858040197222780681601030)) (node (lf 97926681115943860034904130) (lf 105558351282220) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1892547) (lf 9371954901322555981888) (lf 1892547) (lf 1892547)) (node (lf 2089211) (lf 78074452492296) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1409392645) (lf 3547567) (lf 8707529812508821061644) (lf 1409392645)) (node (lf 91277957880799342247591950) (lf 1144026463994478659) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 5839167571) (lf 1144009971320029230) (lf 5839167571) (lf 5839167571)) (node (lf 16040943787) (lf 1144052852273938510) (lf 16040943787) (lf 16040943787))) (node (node (lf 368653) (lf 3506545) (lf 13959806990) (lf 368653)) (node (lf 99517816152213) (lf 918826688060948520) (lf 99517816152213) (lf 99517816152213)) (node (lf 135804116066455) (lf 9298077846437966217268) (lf 135804116066455) (lf 135804116066455)) (node (lf 132507191877809) (lf 1130494775464869902) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 188425) (lf 116559171977260) (lf 107763145932836) (lf 188425)) (node (lf 1548349) (lf 8265105207707556298792) (lf 1548349) (lf 1548349)) (node (lf 8389369933) (lf 9298122883533751631926) (lf 8389369933) (lf 8389369933)) (node (lf 136905775538391) (lf 138002669551686) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 8486322021408760414342) (lf 1116992771199623222) (lf 8707836088069808390212) (lf 8486322021408760414342)) (node (lf 126458200121538) (lf 112155421147180) (lf 126458200121538) (lf 126458200121538)) (node (lf 7852564549) (lf 138546787237960) (lf 7852564549) (lf 7852564549)) (node (lf 14093884496544902398014) (lf 7969669054559328321544) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 7231862348606289805445) (lf 3457357) (lf 7969741114352389636108) (lf 7231862348606289805445)) (node (lf 8781505959783715618958) (lf 963886874261880899) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 48933972254741) (lf 8265105211006091182126) (lf 48933972254741) (lf 48933972254741)) (node (lf 132507057873101) (lf 9150593984532266614870) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 11745222791) (lf 3473789) (lf 7305793440084505690132) (lf 11745222791)) (node (lf 7986405399) (lf 810740297138339880) (lf 7986405399) (lf 7986405399)) (node (lf 5973401673) (lf 8855401024664405458996) (lf 5973401673) (lf 5973401673)) (node (lf 16443662547) (lf 1130534358286712852) (lf 16443662547) (lf 16443662547))) (node (node (lf 1564815) (lf 107214061240366) (lf 96768163708966) (lf 1564815)) (node (lf 4362592311) (lf 954858784151683116) (lf 4362592311) (lf 4362592311)) (node (lf 15101321431) (lf 1008911876090298432) (lf 15101321431) (lf 15101321431)) (node (lf 9372063017957968363702) (lf 1130533263338471512) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 7046766629) (lf 954868679756505152) (lf 118760544075846) (lf 7046766629)) (node (lf 12101532535098123517960) (lf 1008922871206674476) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 7986815079) (lf 1135039055815114824) (lf 7986815079) (lf 7986815079)) (node (lf 3449251) (lf 7969786148149640167432) (lf 3449251) (lf 3449251)))) (node (node (node (lf 10134610055) (lf 3473751) (lf 7969885229540465754124) (lf 10134610055)) (node (lf 7583703085) (lf 1135024764781297750) (lf 7583703085) (lf 7583703085)) (node (lf 121510330671253) (lf 819754093462863924) (lf 121510330671253) (lf 121510330671253)) (node (lf 69826438324303) (lf 9372063014101892137072) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 12013723795) (lf 864783498371137576) (lf 8781623037976501747732) (lf 12013723795)) (node (lf 8120623157) (lf 7527136365566029725736) (lf 8120623157) (lf 8120623157)) (node (lf 1117015867454570708) (lf 864791189248278582) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 112434528969722038816768052) (lf 16845668388) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 88255274414894044227608610) (lf 98966985883700) (lf 8707746005082144538672) (lf 88255274414894044227608610)) (node (lf 1581121) (lf 1116991671687872556) (lf 1581121) (lf 1581121)) (node (lf 123709890961617) (lf 1080969471202017344) (lf 123709890961617) (lf 123709890961617)) (node (lf 136905775554793) (lf 16846323828) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 792726454291169416) (lf 1144021520621748288) (lf 16510484598) (lf 792726454291169416)) (node (lf 130306155323595) (lf 1135043453861691436) (lf 130306155323595) (lf 130306155323595)) (node (lf 16577781959) (lf 8855401037858544992332) (lf 16577781959) (lf 16577781959)) (node (lf 3473693) (lf 972891877848842248) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1204359) (lf 3522863) (lf 936826797213990924) (lf 1204359)) (node (lf 1433647) (lf 954875284275494988) (lf 1433647) (lf 1433647)) (node (lf 12322848423038629232654) (lf 864786791201767470) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 136905372803241) (lf 1117010363385823310) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 1006739467) (lf 3342691) (lf 7231916388498450808846) (lf 1006739467)) (node (lf 16308920467) (lf 1144046255204073539) (lf 16308920467) (lf 16308920467)) (node (lf 119311441748167) (lf 963869282075738164) (lf 119311441748167) (lf 119311441748167)) (node (lf 62129856946225) (lf 1130484879725854732) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 5838921751) (lf 105557411594275) (lf 118757322850326) (lf 5838921751)) (node (lf 11585104751533025017898) (lf 9371864816135868874792) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 1728715) (lf 9150503894947532996662) (lf 1728715) (lf 1728715)) (node (lf 9150688575524852891828) (lf 1130538758212337712) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 88859811120685952352403462) (lf 918834384642531382) (lf 130853695766576) (lf 88859811120685952352403462)) (node (lf 125908377247941) (lf 1080969471201902636) (lf 125908377247941) (lf 125908377247941)) (node (lf 1925283) (lf 9372062987713613070400) (lf 1925283) (lf 1925283)) (node (lf 14020088513050675216444) (lf 6493920521460625080328) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 4630683653) (lf 3293509) (lf 6493929530858903093260) (lf 4630683653)) (node (lf 97318524510351) (lf 123156241842254) (lf 97318524510351) (lf 97318524510351)) (node (lf 102158438002440724053245970) (lf 8265060175009817395246) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 68727060930667) (lf 9298122900026426048596) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 9463480452) (lf 3309941) (lf 134149948997646) (lf 9463480452)) (node (lf 134702859460773) (lf 1008898681950535720) (lf 134702859460773) (lf 134702859460773)) (node (lf 9076770979996205891734) (lf 1008905279020580916) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 132506789224625) (lf 1130531059349127182) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 5972860937) (lf 123151745310764) (lf 13959987236) (lf 5972860937)) (node (lf 8389140541) (lf 8855446054063609479208) (lf 8389140541) (lf 8389140541)) (node (lf 15101305037) (lf 9298167919530025418806) (lf 15101305037) (lf 15101305037)) (node (lf 140204444672183) (lf 1130534361642156102) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 2751782949) (lf 1144014371850010678) (lf 9003074065242245660740) (lf 2751782949)) (node (lf 1035945575395639430) (lf 1080976068271767596) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16443580645) (lf 1117009263874179144) (lf 16443580645) (lf 16443580645)) (node (lf 1148555360443678910) (lf 7969732104954111623176) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 2617319431) (lf 3408207) (lf 7305703363693911605260) (lf 2617319431)) (node (lf 35737416622125) (lf 1080980466318344259) (lf 35737416622125) (lf 35737416622125)) (node (lf 102762974726248130400632852) (lf 9371909855430677545006) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 139104396091597) (lf 9298239994716249522262) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 3288457225) (lf 3383707) (lf 107762072190996) (lf 3288457225)) (node (lf 135801968418983) (lf 9150395800859894513704) (lf 135801968418983) (lf 135801968418983)) (node (lf 6510288981) (lf 8855446060660679245876) (lf 6510288981) (lf 6510288981)) (node (lf 9224480056519836713138) (lf 1130494776001740822) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1835200) (lf 1008901984982138926) (lf 1062963872409681958) (lf 1835200)) (node (lf 8523341879) (lf 1116988373152940076) (lf 8523341879) (lf 8523341879)) (node (lf 1827031) (lf 1144019866924679232) (lf 1827031) (lf 1827031)) (node (lf 9372058511608756486326) (lf 14496522328) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 57727649128457) (lf 963877535526600768) (lf 130855172161606) (lf 57727649128457)) (node (lf 13758980235) (lf 1008923970718318636) (lf 13758980235) (lf 13758980235)) (node (lf 7449927751) (lf 1144052852273938504) (lf 7449927751) (lf 7449927751)) (node (lf 3383707) (lf 96766150443016) (lf 3383707) (lf 3383707)))) (node (node (node (lf 13355901063) (lf 3440987) (lf 108861046964236) (lf 13355901063)) (node (lf 7583834161) (lf 1144031966183538774) (lf 7583834161) (lf 7583834161)) (node (lf 9003002018649834406036) (lf 8855256909476329340980) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 69826438094895) (lf 1130481580922486792) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 172051) (lf 918841537642201128) (lf 134150351650836) (lf 172051)) (node (lf 450601) (lf 8855301938875533361192) (lf 450601) (lf 450601)) (node (lf 778333) (lf 9150449851752004452406) (lf 778333) (lf 778333)) (node (lf 136905641320629) (lf 138002669289510) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 99517145063557) (lf 1008905283517022260) (lf 8560181059691454447664) (lf 99517145063557)) (node (lf 106115624304816) (lf 100060390408236) (lf 106115624304816) (lf 106115624304816)) (node (lf 1013431976714764496) (lf 7896161332227578953792) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 1121531563521933528) (lf 7231754255613330292744) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 1044931881915957384) (lf 13086867528) (lf 134154915053656) (lf 1044931881915957384)) (node (lf 121510062301381) (lf 810743595270570030) (lf 121510062301381) (lf 121510062301381)) (node (lf 1908841) (lf 8855446073854818779212) (lf 1908841) (lf 1908841)) (node (lf 3195173) (lf 8560262102494514708488) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1335435) (lf 3473723) (lf 6051198665889813790732) (lf 1335435)) (node (lf 61027123601455) (lf 1008918473160097859) (lf 61027123601455) (lf 61027123601455)) (node (lf 132506252353741) (lf 8855301942174068244526) (lf 132506252353741) (lf 132506252353741)) (node (lf 1117020816129425576) (lf 1117015860944044110) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 11476770955) (lf 3178861) (lf 96766553096206) (lf 11476770955)) (node (lf 7852171315) (lf 1144050653250650179) (lf 7852171315) (lf 7852171315)) (node (lf 135804250415303) (lf 1135006070465953844) (lf 135804250415303) (lf 135804250415303)) (node (lf 1657386792662171696) (lf 1130522263121756172) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 12282159239) (lf 4832198691) (lf 8560036937906308562980) (lf 12282159239)) (node (lf 2056381) (lf 1080956277062484008) (lf 2056381) (lf 2056381)) (node (lf 1810525) (lf 1008906378532208694) (lf 1810525) (lf 1810525)) (node (lf 69827109511255) (lf 1130522266879852612) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 100616656707719) (lf 954870335600754742) (lf 8560181070686570725444) (lf 100616656707719)) (node (lf 1026932878448541828) (lf 112155286896684) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1876069) (lf 963882476215304264) (lf 1876069) (lf 1876069)) (node (lf 1139548161054703836) (lf 8559955857719852957704) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 11074084997) (lf 3342663) (lf 6493992581253686394892) (lf 11074084997)) (node (lf 131403519221927) (lf 136350381572174) (lf 131403519221927) (lf 131403519221927)) (node (lf 16309215443) (lf 1008901980485697582) (lf 16309215443) (lf 16309215443)) (node (lf 68727060930637) (lf 9298167936022699835476) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 112159649513604) (lf 3277175) (lf 9076473705580984451092) (lf 112159649513604)) (node (lf 1098981675319574676) (lf 7084333443002902364200) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 53332287348821) (lf 1144013269854961716) (lf 53332287348821) (lf 53332287348821)) (node (lf 1085498367650955440) (lf 1130494775867523092) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 156134677839884) (lf 136350381572140) (lf 129753378816036) (lf 156134677839884)) (node (lf 499757) (lf 9150666016837537234984) (lf 499757) (lf 499757)) (node (lf 16980353229) (lf 9372026953419035902006) (lf 16980353229) (lf 16980353229)) (node (lf 140204310421719) (lf 138003206504536) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 57727649128487) (lf 105557948653632) (lf 135253084520516) (lf 57727649128487)) (node (lf 57730333745223) (lf 116553870327852) (lf 57730333745223) (lf 57730333745223)) (node (lf 15906676933) (lf 1080981565829988424) (lf 15906676933) (lf 15906676933)) (node (lf 3162371) (lf 7305658325498614562824) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4764852231) (lf 3293523) (lf 96766418878476) (lf 4764852231)) (node (lf 4362477615) (lf 1135023665269669972) (lf 4362477615) (lf 4362477615)) (node (lf 134704470319301) (lf 9371954891426951331886) (lf 134704470319301) (lf 134704470319301)) (node (lf 1080994218402152652) (lf 9372081014206750490710) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 149536802717708) (lf 3506559) (lf 108861583835156) (lf 149536802717708)) (node (lf 1107989974220161190) (lf 819747495990444072) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 6510288969) (lf 9150666023434607001652) (lf 6510288969) (lf 6510288969)) (node (lf 68727329415221) (lf 138002669158422) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 417827) (lf 1116988376039227438) (lf 127554489745446) (lf 417827)) (node (lf 1581247) (lf 864790088797028396) (lf 1581247) (lf 1581247)) (node (lf 1585320401457348696) (lf 8265060184905422045248) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 8121147509) (lf 1130538761970434152) (lf 8121147509) (lf 8121147509))) (node (node (lf 128104447402149) (lf 1080969471201927232) (lf 1098997070293794904) (lf 128104447402149)) (node (lf 59928551661581) (lf 1144031961552699436) (lf 59928551661581) (lf 59928551661581)) (node (lf 6912794663) (lf 1080976068271784012) (lf 6912794663) (lf 6912794663)) (node (lf 3408145) (lf 8560172030501967134728) (lf 3408145) (lf 3408145)))) (node (node (node (lf 73733) (lf 3318163) (lf 13959790604) (lf 73733)) (node (lf 132504104607913) (lf 1117015860944044099) (lf 132504104607913) (lf 132504104607913)) (node (lf 1761367) (lf 7527136372163099492404) (lf 1761367) (lf 1761367)) (node (lf 132507192058031) (lf 1130500272620437512) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 5704687637) (lf 1008913530189774888) (lf 7969786155846221561878) (lf 5704687637)) (node (lf 8120705077) (lf 954855485617012776) (lf 8120705077) (lf 8120705077)) (node (lf 778323) (lf 954863182198407222) (lf 778323) (lf 778323)) (node (lf 139104933028053) (lf 1130534359494672422) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 810740302977712260) (lf 1116991671687995444) (lf 1044949474571255856) (lf 810740302977712260)) (node (lf 680003) (lf 963870381587218476) (lf 680003) (lf 680003)) (node (lf 106994141370981130044981282) (lf 9371900858127027437632) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 136905708339416) (lf 8559919828922833928200) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 11745452171) (lf 117660831105096) (lf 134156257230956) (lf 11745452171)) (node (lf 130306960629957) (lf 8264952088618760306734) (lf 130306960629957) (lf 130306960629957)) (node (lf 108807751488355205487820872) (lf 9150666036628746534988) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3162407) (lf 118756383326216) (lf 3162407) (lf 3162407)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3375405) (lf 5460875833932270125068) (lf 77978150488493595035746308)) (node (lf 59926672416805) (lf 136347495497795) (lf 59926672416805) (lf 59926672416805)) (node (lf 8707800064226900869260) (lf 7822239238048180518958) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 108807751488355205353373736) (lf 9372081008709192351820) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 4899282953) (lf 3514795) (lf 129751768203276) (lf 4899282953)) (node (lf 1466419) (lf 1144037461594194016) (lf 1466419) (lf 1466419)) (node (lf 65426780905495) (lf 8855301945472603127860) (lf 65426780905495) (lf 65426780905495)) (node (lf 9372026984762366017710) (lf 1130531058946473992) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 116560313360530) (lf 1135014319756378152) (lf 108861718052886) (lf 116560313360530)) (node (lf 991297) (lf 1144006672785145896) (lf 991297) (lf 991297)) (node (lf 1827037) (lf 1135007169977581622) (lf 1827037) (lf 1827037)) (node (lf 139104664461525) (lf 1130512369932877872) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1368103) (lf 1144021519816441908) (lf 8781623053369664536624) (lf 1368103)) (node (lf 1613893) (lf 1144014369366392876) (lf 1613893) (lf 1613893)) (node (lf 1876131) (lf 8855446067257749012544) (lf 1876131) (lf 1876131)) (node (lf 1007731) (lf 936826796945555464) (lf 1007731) (lf 1007731)))) (node (node (node (lf 1089541) (lf 3473729) (lf 936830095748923404) (lf 1089541)) (node (lf 61027123585063) (lf 1135019267223158860) (lf 61027123585063) (lf 61027123585063)) (node (lf 16107962577) (lf 1080959575597318190) (lf 16107962577) (lf 16107962577)) (node (lf 15906726091) (lf 1144046255204073550) (lf 15906726091) (lf 15906726091))) (node (node (lf 909820592747806859) (lf 3408241) (lf 972891878251495438) (lf 909820592747806859)) (node (lf 7852171285) (lf 810740295393443880) (lf 7852171285) (lf 7852171285)) (node (lf 135804116164759) (lf 8265060178308352278580) (lf 135804116164759) (lf 135804116164759)) (node (lf 132507192107185) (lf 16845471756) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1543675913) (lf 112163272884268) (lf 96768029491236) (lf 1543675913)) (node (lf 2056371) (lf 8855392010868080934952) (lf 2056371) (lf 2056371)) (node (lf 6241820749) (lf 8265105215404137693238) (lf 6241820749) (lf 6241820749)) (node (lf 69826975031351) (lf 1130538759554515012) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 6715398561535624495238) (lf 1080963977066709046) (lf 1062963874422947908) (lf 6715398561535624495238)) (node (lf 98531217821732469624815622) (lf 136347495497772) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7852630117) (lf 117653516173384) (lf 7852630117) (lf 7852630117)) (node (lf 2089087) (lf 6493929528659879837704) (lf 2089087) (lf 2089087)))) (node (node (node (lf 11074183301) (lf 3375437) (lf 7231871351402665394188) (lf 11074183301)) (node (lf 8781505959783715651750) (lf 139648916504654) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 64327135158341) (lf 8265096203806836424750) (lf 64327135158341) (lf 64327135158341)) (node (lf 110016824881924623630630988) (lf 9298276022413756923988) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 5301985295) (lf 3375485) (lf 8707655917696434176020) (lf 5301985295)) (node (lf 7986405427) (lf 7084360464600666636328) (lf 7986405427) (lf 7986405427)) (node (lf 66526963769431) (lf 9298113875234985246772) (lf 66526963769431) (lf 66526963769431)) (node (lf 7986896979) (lf 1130522263658627092) (lf 7986896979) (lf 7986896979))) (node (node (lf 1237135) (lf 139648916504620) (lf 7969786164642314584102) (lf 1237135)) (node (lf 16980091061) (lf 95662343831596) (lf 16980091061) (lf 16980091061)) (node (lf 6376054863) (lf 105558351347776) (lf 6376054863) (lf 6376054863)) (node (lf 140204310192311) (lf 138005219770486) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 26940786647049) (lf 105558351306816) (lf 8560262136579375169606) (lf 26940786647049)) (node (lf 57729259970569) (lf 138546787237932) (lf 57729259970569) (lf 57729259970569)) (node (lf 9003074085041038983332) (lf 1135030259721961544) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3318163) (lf 7231916385199915925512) (lf 3318163) (lf 3318163)))) (node (node (node (lf 10134560903) (lf 3359063) (lf 8707745985290935238668) (lf 10134560903)) (node (lf 62125695672361) (lf 1008923970718318659) (lf 62125695672361) (lf 62125695672361)) (node (lf 119311307415701) (lf 7084369478396991160372) (lf 119311307415701) (lf 119311307415701)) (node (lf 69826572574799) (lf 9372063005305799114848) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 10109185075051545919507) (lf 878297596123529256) (lf 1107999867475509268) (lf 10109185075051545919507)) (node (lf 4362526773) (lf 9150404808059149271080) (lf 4362526773) (lf 4362526773)) (node (lf 136904298930391) (lf 9372080995515052818484) (lf 136904298930391) (lf 136904298930391)) (node (lf 68727329300565) (lf 1130537656955863062) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 1351717) (lf 98966985834548) (lf 936856486444302384) (lf 1351717)) (node (lf 1564847) (lf 963869282075574316) (lf 1564847) (lf 1564847)) (node (lf 123710025179345) (lf 954868679756595264) (lf 123710025179345) (lf 123710025179345)) (node (lf 8121131113) (lf 1130538762373087342) (lf 8121131113) (lf 8121131113))) (node (node (lf 128104984289445) (lf 1135014321366990912) (lf 15839395948) (lf 128104984289445)) (node (lf 100344827939107644646129676) (lf 1117024657037197356) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16577847527) (lf 8265096220299510841420) (lf 16577847527) (lf 16577847527)) (node (lf 3375389) (lf 8707754990291166740488) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1335429) (lf 3359023) (lf 6493893502061884063756) (lf 1335429)) (node (lf 90673421184014633310388236) (lf 139646433034307) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 43435743043599) (lf 9150404811357684154414) (lf 43435743043599) (lf 43435743043599)) (node (lf 136905372803301) (lf 1144030862041055310) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 92368171745412) (lf 3228003) (lf 90169483231246) (lf 92368171745412)) (node (lf 16308936883) (lf 1135039058432458864) (lf 16308936883) (lf 16308936883)) (node (lf 103367511405016791359471638) (lf 918833285130944564) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1144045712696983726) (lf 1130538755527983112) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1237015) (lf 107214061027372) (lf 1098992668354969622) (lf 1237015)) (node (lf 1007677) (lf 8265060171711282511912) (lf 1007677) (lf 1007677)) (node (lf 1827027) (lf 7896125297933001785398) (lf 1827027) (lf 1827027)) (node (lf 9298276040563618513108) (lf 1130533260654116912) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 88859811120685952419553314) (lf 100066497462326) (lf 9076843016143592292400) (lf 88859811120685952419553314)) (node (lf 97926681079912863791333380) (lf 954868679756480556) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892515) (lf 9150666030031676768320) (lf 1892515) (lf 1892515)) (node (lf 2056435) (lf 5534689829625983565832) (lf 2056435) (lf 2056435)))) (node (node (node (lf 2483134469) (lf 3178821) (lf 8781316788803793485836) (lf 2483134469)) (node (lf 91277957943850287122169870) (lf 1144026468625399884) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 5704933395) (lf 918829986730311726) (lf 5704933395) (lf 5704933395)) (node (lf 15772246187) (lf 8265105231896812109908) (lf 15772246187) (lf 15772246187))) (node (node (lf 630797) (lf 3539313) (lf 8781623034677966864398) (lf 630797)) (node (lf 134702322573477) (lf 92364211585064) (lf 134702322573477) (lf 134702322573477)) (node (lf 9076798002144061571270) (lf 9371864822732938641460) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 132507057856721) (lf 1130500273023090702) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 5972877321) (lf 116561319460908) (lf 8707755005684329529380) (lf 5972877321)) (node (lf 4362575925) (lf 8855401018067335692328) (lf 4362575925) (lf 4362575925)) (node (lf 761933) (lf 9371909859828724056118) (lf 761933) (lf 761933)) (node (lf 136905775538359) (lf 1130522267014070342) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 8486322024707295297670) (lf 1116999922186387510) (lf 9002983993249698086980) (lf 8486322024707295297670)) (node (lf 117661100425350) (lf 954875276826345516) (lf 117661100425350) (lf 117661100425350)) (node (lf 7852564517) (lf 139646433083464) (lf 7852564517) (lf 7852564517)) (node (lf 14093884496544365527102) (lf 82472499068936) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 1105927) (lf 3490125) (lf 8707610877302113878028) (lf 1105927)) (node (lf 8781505959233624260750) (lf 963886881576763476) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 51132995510293) (lf 8855401021365870575662) (lf 51132995510293) (lf 51132995510293)) (node (lf 139104127639757) (lf 9298167937122211463254) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 95667109314694) (lf 3506557) (lf 936856484565254164) (lf 95667109314694)) (node (lf 65424633258023) (lf 7822230227550390878248) (lf 65424633258023) (lf 65424633258023)) (node (lf 8120901719) (lf 9150548929844295155764) (lf 8120901719) (lf 8120901719)) (node (lf 16443662515) (lf 1130537656821645332) (lf 16443662515) (lf 16443662515))) (node (node (lf 1826959) (lf 95668451000366) (lf 107763280150566) (lf 1826959)) (node (lf 4362592303) (lf 963865983540641836) (lf 4362592303) (lf 4362592303)) (node (lf 17114603743) (lf 1080969471201968192) (lf 17114603743) (lf 17114603743)) (node (lf 9372063017957968232630) (lf 1130534362850115672) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 57727112224777) (lf 963875879145439267) (lf 127556637229126) (lf 57727112224777)) (node (lf 1663051) (lf 1080980466318344236) (lf 1663051) (lf 1663051)) (node (lf 7047274567) (lf 1144046255204073544) (lf 7047274567) (lf 7047274567)) (node (lf 3482023) (lf 8560081958509419560968) (lf 3482023) (lf 3482023)))) (node (node (node (lf 11208351879) (lf 3490135) (lf 8560181039900245147660) (lf 11208351879)) (node (lf 4362477609) (lf 1135024762163740739) (lf 4362477609) (lf 4362477609)) (node (lf 134704470204565) (lf 7822239241346715402292) (lf 134704470204565) (lf 134704470204565)) (node (lf 69826438324271) (lf 9372081028500401651824) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 14161207443) (lf 92369916067880) (lf 9002983966861419020308) (lf 14161207443)) (node (lf 4362526761) (lf 7822284270745919422504) (lf 4362526761) (lf 4362526761)) (node (lf 136354006221012) (lf 7896071254737473241142) (lf 136354006221012) (lf 136354006221012)) (node (lf 112434676557187076642734132) (lf 1130500274633703462) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 88255274378863047984037892) (lf 954862087988478004) (lf 107763951239216) (lf 88255274378863047984037892)) (node (lf 1441187619047702576) (lf 1135006070465789996) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 15101305049) (lf 1116998268757852224) (lf 15101305049) (lf 15101305049)) (node (lf 136905775554777) (lf 16846340214) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 1044931881915957412) (lf 112155286896707) (lf 127557845188696) (lf 1044931881915957412)) (node (lf 130305886871749) (lf 1144050653250650156) (lf 130305886871749) (lf 130305886871749)) (node (lf 16577781927) (lf 9150548943038434689100) (lf 16577781927) (lf 16577781927)) (node (lf 3490077) (lf 1044949471886901256) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1335431) (lf 3424565) (lf 7969633027961332547596) (lf 1335431)) (node (lf 61026184060971) (lf 963882476215304259) (lf 61026184060971) (lf 61026184060971)) (node (lf 12322920488879339945998) (lf 7822284274044454305838) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1117024664621465828) (lf 1135024762163740750) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 5033287691) (lf 3178857) (lf 7305703364793423233038) (lf 5033287691)) (node (lf 1482805) (lf 1135043456478969976) (lf 1482805) (lf 1482805)) (node (lf 119311441748119) (lf 1008905279020531764) (lf 119311441748119) (lf 119311441748119)) (node (lf 62129856913457) (lf 1130485979237498892) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 12282159251) (lf 105564055535660) (lf 127553416003606) (lf 12282159251)) (node (lf 1564861) (lf 954855485617061928) (lf 1564861) (lf 1564861)) (node (lf 2056403) (lf 9298077847537477845046) (lf 2056403) (lf 2056403)) (node (lf 9298262528114529304756) (lf 16845766704) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 100617059377319) (lf 918841538581725238) (lf 134152230699056) (lf 100617059377319)) (node (lf 117111747289221) (lf 1116998268757737516) (lf 117111747289221) (lf 117111747289221)) (node (lf 1990851) (lf 9372081002112122585152) (lf 1990851) (lf 1990851)) (node (lf 14020088513050138345532) (lf 7231790284410349322248) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 4630814725) (lf 3162439) (lf 936831195260567564) (lf 4630814725)) (node (lf 131403519221931) (lf 123151745400899) (lf 131403519221931) (lf 131403519221931)) (node (lf 14430150867) (lf 9298077843139431333934) (lf 14430150867) (lf 14430150867)) (node (lf 68726792478797) (lf 9371909876321398472788) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 112159649513604) (lf 3342709) (lf 6493929535256949604372) (lf 112159649513604)) (node (lf 134702322458773) (lf 1080956277062205480) (lf 134702322458773) (lf 134702322458773)) (node (lf 9076798002144061472918) (lf 1080962874132250676) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1085498367919587536) (lf 1130538755930636302) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 729109) (lf 123158389325868) (lf 8707836070477622345764) (lf 729109)) (node (lf 4094074925) (lf 9150593959243499175976) (lf 4094074925) (lf 4094074925)) (node (lf 16980386013) (lf 9371954895824997842998) (lf 16980386013) (lf 16980386013)) (node (lf 136905775440087) (lf 1130537660177088582) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 22542605918217) (lf 1144014369366499382) (lf 129755526299716) (lf 22542605918217)) (node (lf 48933166964805) (lf 1117004865827602476) (lf 48933166964805) (lf 48933166964805)) (node (lf 15638241477) (lf 1135023662652096584) (lf 15638241477) (lf 15638241477)) (node (lf 1148555360443547838) (lf 9002749773083725561864) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 4764803079) (lf 3457359) (lf 936845488911941644) (lf 4764803079)) (node (lf 3288719405) (lf 1117009266760155220) (lf 3288719405) (lf 3288719405)) (node (lf 119311307530437) (lf 8855446057362144362542) (lf 119311307530437) (lf 119311307530437)) (node (lf 139104127590605) (lf 9372026971011221946454) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 3288440841) (lf 3408255) (lf 936857584076898324) (lf 3288440841)) (node (lf 135802505322663) (lf 9297969753449839362088) (lf 135802505322663) (lf 135802505322663)) (node (lf 5973385289) (lf 9150593965840568942644) (lf 5973385289) (lf 5973385289)) (node (lf 2007157) (lf 1130500273559961622) (lf 2007157) (lf 2007157))) (node (node (lf 303139) (lf 1008901980485607470) (lf 13960003622) (lf 303139)) (node (lf 8523341871) (lf 1135002771930857516) (lf 8523341871) (lf 8523341871)) (node (lf 2089183) (lf 918839882334961728) (lf 2089183) (lf 2089183)) (node (lf 2039929) (lf 16846094424) (lf 2039929) (lf 2039929))) (node (node (lf 7046766601) (lf 1008911876090257472) (lf 134153707094086) (lf 7046766601)) (node (lf 15772246155) (lf 1080981565829988396) (lf 15772246155) (lf 15772246155)) (node (lf 7449927719) (lf 954875276826361932) (lf 7449927719) (lf 7449927719)) (node (lf 3358987) (lf 7305793433487435923464) (lf 3358987) (lf 3358987)))) (node (node (node (lf 13356032135) (lf 3473755) (lf 972891878117277708) (lf 13356032135)) (node (lf 106114751783081) (lf 1080987066810892384) (lf 106114751783081) (lf 106114751783081)) (node (lf 9002984002601856041108) (lf 9150404814656219037748) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 140203907735787) (lf 1130484879457419272) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 434197) (lf 107213658636328) (lf 90170020102166) (lf 434197)) (node (lf 991287) (lf 9150449844055423057960) (lf 991287) (lf 991287)) (node (lf 761939) (lf 9298023804341949300790) (lf 761939) (lf 761939)) (node (lf 139104664576213) (lf 1130522264866586662) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 125906229469349) (lf 1008905279020490804) (lf 8707755012281399296048) (lf 125906229469349)) (node (lf 565315) (lf 918834384642424876) (lf 565315) (lf 565315)) (node (lf 843877) (lf 8855392024062220468288) (lf 843877) (lf 843877)) (node (lf 136905708437736) (lf 7305541231908302716936) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 1044931881915941000) (lf 116559171977288) (lf 135254426697816) (lf 1044931881915941000)) (node (lf 130306155323589) (lf 7527082325669036064814) (lf 130306155323589) (lf 130306155323589)) (node (lf 66528037642313) (lf 9150593979034708475980) (lf 66528037642313) (lf 66528037642313)) (node (lf 3260709) (lf 8707836055084459556872) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1597579) (lf 3506491) (lf 6124985642184786214924) (lf 1597579)) (node (lf 61026184060943) (lf 1008918479804039244) (lf 61026184060943) (lf 61026184060943)) (node (lf 131956429430988) (lf 9150449847353957941294) (lf 131956429430988) (lf 131956429430988)) (node (lf 1117024664621465768) (lf 1135030259721961550) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 13624254603) (lf 3244397) (lf 936856484162600974) (lf 13624254603)) (node (lf 29140480991253) (lf 1144052854756982908) (lf 29140480991253) (lf 29140480991253)) (node (lf 119311441649815) (lf 1144013269854912564) (lf 119311441649815) (lf 119311441649815)) (node (lf 1657386792662138928) (lf 1130531059214909452) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 14429642887) (lf 10939334700) (lf 91270471270436) (lf 14429642887)) (node (lf 1564851) (lf 1116985074618318888) (lf 1564851) (lf 1564851)) (node (lf 6510321749) (lf 1080963973643878454) (lf 6510321749) (lf 6510321749)) (node (lf 69827109511223) (lf 1130531062973005892) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 127005875314855) (lf 963870386754863158) (lf 8707755023276515573828) (lf 127005875314855)) (node (lf 1026937276495052932) (lf 5235081260) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7315726437) (lf 1008918473160097864) (lf 7315726437) (lf 7315726437)) (node (lf 1139548161054703804) (lf 8781316786604770230280) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 13221568645) (lf 3375433) (lf 7969732107153134878732) (lf 13221568645)) (node (lf 131403519221903) (lf 136347495546947) (lf 131403519221903) (lf 131403519221903)) (node (lf 14430134419) (lf 1116988373153202222) (lf 14430134419) (lf 14430134419)) (node (lf 68727060930605) (lf 9371954912317672259668) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 13691363460) (lf 3342711) (lf 6493992585651732906004) (lf 13691363460)) (node (lf 1098977826827436180) (lf 783718698971414568) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 48934106603593) (lf 7896161325630509187124) (lf 48934106603593) (lf 48934106603593)) (node (lf 1085497268139327664) (lf 792714906532446228) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 156136825323532) (lf 136347495456812) (lf 130852890460196) (lf 156136825323532)) (node (lf 8389107757) (lf 9298239969427482083368) (lf 8389107757) (lf 8389107757)) (node (lf 1826911) (lf 9298276005921082507318) (lf 1826911) (lf 1826911)) (node (lf 140204310421687) (lf 138004280246376) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 2751782921) (lf 918839888039215168) (lf 972891882009591878) (lf 2751782921)) (node (lf 48933166964745) (lf 117653516173356) (lf 48933166964745) (lf 48933166964745)) (node (lf 15906676901) (lf 1117010363385823304) (lf 15906676901) (lf 15906676901)) (node (lf 3187075) (lf 936839991085285384) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2617434119) (lf 3391829) (lf 7305793435686459179020) (lf 2617434119)) (node (lf 62126769446959) (lf 1135023662652096579) (lf 62126769446959) (lf 62126769446959)) (node (lf 117112149942421) (lf 9150666020136072118318) (lf 117112149942421) (lf 117112149942421)) (node (lf 1135039063399416012) (lf 9150666047623862812768) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 149536802717704) (lf 3539327) (lf 972891878654148628) (lf 149536802717704)) (node (lf 1107989974220161174) (lf 819747496393097256) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 8120967257) (lf 9298239976024551850036) (lf 8120967257) (lf 8120967257)) (node (lf 68727597867093) (lf 1130522263792844822) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1351843) (lf 1135002774548742190) (lf 129753513033766) (lf 1351843)) (node (lf 17114341567) (lf 98960878764076) (lf 17114341567) (lf 17114341567)) (node (lf 1585320401457348696) (lf 8855355995265201438784) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 66528440295513) (lf 16846225512) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 97318121824393) (lf 1116998271643877440) (lf 14497218648) (lf 97318121824393)) (node (lf 12249124504285601153092) (lf 1080987063388209196) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 16040927463) (lf 1117004865827618892) (lf 16040927463) (lf 16040927463)) (node (lf 3457297) (lf 107761266884616) (lf 3457297) (lf 3457297)))) (node (node (node (lf 4899020805) (lf 3375457) (lf 8560262104693537964044) (lf 4899020805)) (node (lf 105564995961000) (lf 1117015865977405536) (lf 105564995961000) (lf 105564995961000)) (node (lf 65426915254343) (lf 864790089736650804) (lf 65426915254343) (lf 65426915254343)) (node (lf 140203907735727) (lf 1130511267736879112) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 117110136283283) (lf 1080956280485314600) (lf 96767089967126) (lf 117110136283283)) (node (lf 434217) (lf 963862685005971496) (lf 434217) (lf 434217)) (node (lf 778315) (lf 963870381587365942) (lf 778315) (lf 778315)) (node (lf 139104933028021) (lf 1130537658029604902) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1026919682362613922) (lf 1135006073083625524) (lf 1062963873080770608) (lf 1026919682362613922)) (node (lf 1614019) (lf 1008906378532012076) (lf 1614019) (lf 1614019)) (node (lf 1892581) (lf 8855401031261475225664) (lf 1892581) (lf 1892581)) (node (lf 136905574121688) (lf 76974940848136) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 15772016811) (lf 123158389325896) (lf 135255768875116) (lf 15772016811)) (node (lf 121509793800333) (lf 8855247898978539700270) (lf 121509793800333) (lf 121509793800333)) (node (lf 108807751488355205487820840) (lf 9298239989218691383372) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3211559) (lf 127552476479496) (lf 3211559) (lf 3211559)))))) (node (node (node (node (node (lf 1106053) (lf 3391789) (lf 5534662810227242549260) (lf 1106053)) (node (lf 59926672416781) (lf 136352529055816) (lf 59926672416781) (lf 59926672416781)) (node (lf 8707854109071898132620) (lf 7896026214343152943150) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 136905372803303) (lf 963886874261880910) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 92368171745412) (lf 3539297) (lf 134149814779916) (lf 92368171745412)) (node (lf 3691421747) (lf 1144037459110920259) (lf 3691421747) (lf 3691421747)) (node (lf 103367511432038939215151174) (lf 9150449850652492824628) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1080995317913796782) (lf 1130533257969762312) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 954862087049461892) (lf 1144006675268616232) (lf 972891878788366358) (lf 954862087049461892)) (node (lf 991273) (lf 918826688195428392) (lf 991273) (lf 991273)) (node (lf 1810643) (lf 1144014369366540342) (lf 1810643) (lf 1810643)) (node (lf 139104664461493) (lf 138002669371440) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 30239724199943) (lf 864791194952532022) (lf 9002983982254581809200) (lf 30239724199943)) (node (lf 46734412161093) (lf 105557948629036) (lf 46734412161093) (lf 46734412161093)) (node (lf 1925351) (lf 9150593972437638709312) (lf 1925351) (lf 1925351)) (node (lf 1007723) (lf 7969633025762309292040) (lf 1007723) (lf 1007723)))) (node (node (node (lf 2483101701) (lf 3506497) (lf 7969660049559096819724) (lf 2483101701)) (node (lf 61026049777679) (lf 1135019269370642508) (lf 61026049777679) (lf 61026049777679)) (node (lf 131956429430988) (lf 1116988373153153070) (lf 131956429430988) (lf 131956429430988)) (node (lf 15906726059) (lf 1135043453861691470) (lf 15906726059) (lf 15906726059))) (node (node (lf 1155085) (lf 3457393) (lf 1044949472289554446) (lf 1155085)) (node (lf 64324987297813) (lf 864783491727196200) (lf 64324987297813) (lf 64324987297813)) (node (lf 135804653068487) (lf 8855355988668131672116) (lf 135804653068487) (lf 135804653068487)) (node (lf 132507192074449) (lf 1130484879860072462) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 188437) (lf 10939383852) (lf 7969876235535350530084) (lf 188437)) (node (lf 2056363) (lf 9150539916047970631720) (lf 2056363) (lf 2056363)) (node (lf 8389369941) (lf 8855401025763917086774) (lf 8389369941) (lf 8389369941)) (node (lf 113038991888536552793096246) (lf 13154345028) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 8486322024707362447522) (lf 1080963973643788342) (lf 13960249412) (lf 8486322024707362447522)) (node (lf 98531217821735768159698950) (lf 138546787188780) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7315693637) (lf 131948912164936) (lf 7315693637) (lf 7315693637)) (node (lf 14093884496544902529118) (lf 7305586267904576503816) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 13221666949) (lf 3391821) (lf 7305658327697637818380) (lf 13221666949)) (node (lf 8781442908838841073806) (lf 139646433083459) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 46734814781461) (lf 9150539919346505515054) (lf 46734814781461) (lf 46734814781461)) (node (lf 110016382146554406048989228) (lf 9372062998708729348180) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 9961593105863866925062) (lf 3391869) (lf 9002803822876323872788) (lf 9961593105863866925062)) (node (lf 3691307031) (lf 810740296735686696) (lf 3691307031) (lf 3691307031)) (node (lf 6510288983) (lf 9371900851529957670964) (lf 6510288983) (lf 6510288983)) (node (lf 7986896947) (lf 1130531059751780372) (lf 7986896947) (lf 7986896947))) (node (node (lf 1564823) (lf 139651063988268) (lf 8560081975002093977638) (lf 1564823)) (node (lf 138551351550132) (lf 918829986595848236) (lf 138551351550132) (lf 138551351550132)) (node (lf 8523604055) (lf 954868679756546112) (lf 8523604055) (lf 8523604055)) (node (lf 135805189939383) (lf 2056400) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 57727649128485) (lf 107215269249088) (lf 8707836089169320017990) (lf 57727649128485)) (node (lf 57730333745161) (lf 139646433083436) (lf 57730333745161) (lf 57730333745161)) (node (lf 1892455) (lf 1144037459110920264) (lf 1892455) (lf 1892455)) (node (lf 3350935) (lf 7305703361494888349704) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11208302727) (lf 3408215) (lf 107761535320076) (lf 11208302727)) (node (lf 4362477613) (lf 1080981565829988419) (lf 4362477613) (lf 4362477613)) (node (lf 134704738771093) (lf 819754093060210740) (lf 134704738771093) (lf 134704738771093)) (node (lf 69826572574767) (lf 9372081019704308629600) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 10134659219) (lf 810740302842593320) (lf 13959856148) (lf 10134659219)) (node (lf 3691421737) (lf 9297978760649094119464) (lf 3691421737) (lf 3691421737)) (node (lf 136904298930389) (lf 864791188845625398) (lf 136904298930389) (lf 136904298930389)) (node (lf 68727329169461) (lf 1130538756467507222) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 29140078370853) (lf 107214463893556) (lf 7969876242132420296752) (lf 29140078370853)) (node (lf 17114325167) (lf 1008905279020367916) (lf 17114325167) (lf 17114325167)) (node (lf 15101321433) (lf 963875879145553984) (lf 15101321433) (lf 15101321433)) (node (lf 8121131097) (lf 16846274670) (lf 8121131097) (lf 8121131097))) (node (node (lf 128104447385737) (lf 1144019869408149568) (lf 15973613678) (lf 128104447385737)) (node (lf 12249124504285601103884) (lf 1135039055815114796) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 16040911047) (lf 9150539935839179931724) (lf 16040911047) (lf 16040911047)) (node (lf 3391773) (lf 9002902895471056437256) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1597573) (lf 3408175) (lf 7231763265011608305676) (lf 1597573)) (node (lf 90673421238059478307651596) (lf 139651063988296) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 61028197523471) (lf 9371765740242601426990) (lf 61028197523471) (lf 61028197523471)) (node (lf 132506789388457) (lf 1008923970718318670) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 11275411590) (lf 3260771) (lf 7969741115451901263886) (lf 11275411590)) (node (lf 12282388627) (lf 1135039060579942512) (lf 12282388627) (lf 12282388627)) (node (lf 103367511432038939215052822) (lf 98961281581108) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1974385) (lf 16845438984) (lf 1974385) (lf 1974385))) (node (node (lf 3691175955) (lf 98966985670700) (lf 1107999867609726998) (lf 3691175955)) (node (lf 516139) (lf 8855355982071061905448) (lf 516139) (lf 516139)) (node (lf 1827019) (lf 8265060179407863906358) (lf 1827019) (lf 1827019)) (node (lf 9298276040563618513076) (lf 1130534360165761072) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 88859811084653856798556166) (lf 100060390514742) (lf 127555160834096) (lf 88859811084653856798556166)) (node (lf 97926681115941660810297348) (lf 963875879145439276) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990891) (lf 9298239982621621616704) (lf 1990891) (lf 1990891)) (node (lf 2056427) (lf 6051198663690790535176) (lf 2056427) (lf 2056427)))) (node (node (node (lf 4630618117) (lf 3195205) (lf 9002677717688710758412) (lf 4630618117)) (node (lf 91277957943850287122137102) (lf 116553870327875) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 7718232147) (lf 7822338317239982850094) (lf 7718232147) (lf 7718232147)) (node (lf 9224444023324234301610) (lf 8855401042256591503444) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 5167751181) (lf 3178869) (lf 118756785979406) (lf 5167751181)) (node (lf 134702322573461) (lf 954855485616783400) (lf 134702322573461) (lf 134702322573461)) (node (lf 8191327264458147414166) (lf 954862082686828596) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 132507057856689) (lf 1130511268139532302) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 729111) (lf 117653515894819) (lf 9002902910864219226148) (lf 729111)) (node (lf 4362575917) (lf 9298122875837170237480) (lf 4362575917) (lf 4362575917)) (node (lf 1024093) (lf 8855446061760190873654) (lf 1024093) (lf 1024093)) (node (lf 140204444672231) (lf 1130531063107223622) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 1384489) (lf 1135007172595253302) (lf 118760409858116) (lf 1384489)) (node (lf 126457193447558) (lf 963882476215304236) (lf 126457193447558) (lf 126457193447558)) (node (lf 6778560549) (lf 1008922871206674504) (lf 6778560549) (lf 6778560549)) (node (lf 115457101795695841518534718) (lf 6493992579054663139336) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1006706695) (lf 3539277) (lf 91268860657676) (lf 1006706695)) (node (lf 1450033) (lf 1008922871206674499) (lf 1450033) (lf 1450033)) (node (lf 64327135043605) (lf 9150548926545760272430) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104396091621) (lf 9371954913417183887446) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1006739465) (lf 3539325) (lf 7969876226739257507860) (lf 1006739465)) (node (lf 65424633159703) (lf 8264952085320225423400) (lf 65424633159703) (lf 65424633159703)) (node (lf 53332287332425) (lf 9298122882434240004148) (lf 53332287332425) (lf 53332287332425)) (node (lf 16577880275) (lf 1130538756333289492) (lf 16577880275) (lf 16577880275))) (node (node (lf 122058542596238) (lf 107214061289518) (lf 9002902911963730853926) (lf 122058542596238)) (node (lf 8523358271) (lf 1008901980485435436) (lf 8523358271) (lf 8523358271)) (node (lf 1843423) (lf 1116998268757803072) (lf 1843423) (lf 1843423)) (node (lf 9150697582724241866934) (lf 1130537661385048152) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 3288670217) (lf 963875884313002048) (lf 9003074066341757288518) (lf 3288670217)) (node (lf 5302231115) (lf 1117009263874179116) (lf 5302231115) (lf 5302231115)) (node (lf 7047274535) (lf 1135043453861691464) (lf 7047274535) (lf 7047274535)) (node (lf 3514795) (lf 8707655911099364409352) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13355835527) (lf 3359067) (lf 8707754992490189996044) (lf 13355835527)) (node (lf 62126769446953) (lf 1135024766928781398) (lf 62126769446953) (lf 62126769446953)) (node (lf 9003002018649834406084) (lf 7896026217641687826484) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 69826438291535) (lf 9372081032898448162936) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 945853788350218387) (lf 107213658587176) (lf 118757188632596) (lf 945853788350218387)) (node (lf 532535) (lf 7896071247040891846696) (lf 532535) (lf 532535)) (node (lf 136354476007638) (lf 8265006136212335362102) (lf 136354476007638) (lf 136354476007638)) (node (lf 139104933028083) (lf 1130511269750145062) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 88255274414891845003001860) (lf 954870335466537012) (lf 936857585955946544) (lf 88255274414891845003001860)) (node (lf 12953575601) (lf 1144013269854748716) (lf 12953575601) (lf 12953575601)) (node (lf 15101305041) (lf 1135012667535769664) (lf 15101305041) (lf 15101305041)) (node (lf 136905775456473) (lf 5460866824533992112136) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 8560081976655523119240) (lf 112163272884296) (lf 129756868477016) (lf 8560081976655523119240)) (node (lf 112713566560397) (lf 1144052852273938476) (lf 112713566560397) (lf 112713566560397)) (node (lf 15503777959) (lf 9298122895628379537484) (lf 15503777959) (lf 15503777959)) (node (lf 3522845) (lf 1062963870396416008) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1597575) (lf 3359035) (lf 8707502790911056789516) (lf 1597575)) (node (lf 26941189316623) (lf 963882483530252364) (lf 26941189316623) (lf 26941189316623)) (node (lf 12322920488879339913230) (lf 7896071250339426730030) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 9150666052579048063144) (lf 1144031961552699470) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 9814001136676590682123) (lf 3211625) (lf 936845489046159374) (lf 9814001136676590682123)) (node (lf 3557187621) (lf 1135043453861691459) (lf 3557187621) (lf 3557187621)) (node (lf 122610110881991) (lf 1080962874132201524) (lf 122610110881991) (lf 122610110881991)) (node (lf 62129722695729) (lf 1130511268005314572) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 14429642899) (lf 105557613084716) (lf 129752439291926) (lf 14429642899)) (node (lf 1548467) (lf 963862685006020648) (lf 1548467) (lf 1548467)) (node (lf 2056395) (lf 9371864823832450269238) (lf 2056395) (lf 2056395)) (node (lf 9298276040562678857908) (lf 1130512371275055172) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 96218610196615) (lf 100060793167926) (lf 936857587298123844) (lf 96218610196615)) (node (lf 1026937276964839618) (lf 1135012667535654956) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1990819) (lf 112155421147208) (lf 1990819) (lf 1990819)) (node (lf 114852565098911132447113276) (lf 7305577260705321746440) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 9463472261) (lf 3211591) (lf 82472767504396) (lf 9463472261)) (node (lf 105015240155303) (lf 123158389325902) (lf 105015240155303) (lf 105015240155303)) (node (lf 16309199059) (lf 9371864819434403758126) (lf 16309199059) (lf 16309199059)) (node (lf 68726792478765) (lf 8855446078252865290324) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 112159649513604) (lf 3162487) (lf 936831195797438484) (lf 112159649513604)) (node (lf 846776247694688404) (lf 1134999473395957800) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 9076798001593970114710) (lf 1116991671688085556) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1085498367919587504) (lf 16845488142) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 729097) (lf 131952334995500) (lf 118758262374436) (lf 729097)) (node (lf 499765) (lf 9298167911833444024360) (lf 499765) (lf 499765)) (node (lf 14832804045) (lf 9150666024534118629430) (lf 14832804045) (lf 14832804045)) (node (lf 136905775440055) (lf 1130538759688732742) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 57727112241189) (lf 1144021519950659638) (lf 130855037943876) (lf 57727112241189)) (node (lf 57729259987013) (lf 1135019264605519916) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638241445) (lf 1144030862041055304) (lf 15638241445) (lf 15638241445)) (node (lf 1148555359906676926) (lf 90169080578056) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 1543626759) (lf 3539279) (lf 7969786150348663422988) (lf 1543626759)) (node (lf 62125695688749) (lf 1117009263874179139) (lf 62125695688749) (lf 62125695688749)) (node (lf 134704738771155) (lf 9150593962542034059310) (lf 134704738771155) (lf 134704738771155)) (node (lf 9298240007368016167116) (lf 9298276023513268551766) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 1225005487863463944) (lf 3441023) (lf 7969885233938512265236) (lf 1225005487863463944)) (node (lf 135801968320663) (lf 9371756729744811786280) (lf 135801968320663) (lf 135801968320663)) (node (lf 8120901717) (lf 9298167918430513791028) (lf 8120901717) (lf 8120901717)) (node (lf 66528306159669) (lf 1130511268676403222) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 319523) (lf 1008913530592428078) (lf 8781623047872106397734) (lf 319523)) (node (lf 12953575607) (lf 1144009971319816236) (lf 12953575607) (lf 12953575607)) (node (lf 1843297) (lf 7822338327135587500096) (lf 1843297) (lf 1843297)) (node (lf 66528440393833) (lf 1130533264412213352) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 97318121824421) (lf 1008913531800387648) (lf 1044953874765250648) (lf 97318121824421)) (node (lf 1053954476615417994) (lf 1117010363385823276) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 7986798663) (lf 963882476215320652) (lf 7986798663) (lf 7986798663)) (node (lf 3162383) (lf 936856483759947784) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1122313) (lf 3490139) (lf 1044949472155336716) (lf 1122313)) (node (lf 132503030849705) (lf 1080987063388209219) (lf 132503030849705) (lf 132503030849705)) (node (lf 9003002017000365523092) (lf 9297978767246163886132) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 132507192090799) (lf 1130485978969063432) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 696341) (lf 1008898686447255592) (lf 7305658333195195957270) (lf 696341)) (node (lf 4362510377) (lf 918826688061177896) (lf 4362510377) (lf 4362510377)) (node (lf 761931) (lf 918834384642572342) (lf 761931) (lf 761931)) (node (lf 139104664576181) (lf 1130531060959739942) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 125905424130181) (lf 1008913530995081268) (lf 9002902917461288992816) (lf 125905424130181)) (node (lf 581699) (lf 100060793061420) (lf 581699) (lf 581699)) (node (lf 942181) (lf 9150539929242110165056) (lf 942181) (lf 942181)) (node (lf 136905708437720) (lf 936825697433911304) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 1400875) (lf 116553870278723) (lf 134155988795496) (lf 1400875)) (node (lf 114912724033677) (lf 810743595673223214) (lf 114912724033677) (lf 114912724033677)) (node (lf 66528037642281) (lf 9298167931624653324364) (lf 66528037642281) (lf 66528037642281)) (node (lf 3309861) (lf 8781623031379431981064) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1335443) (lf 3350935) (lf 6493920523659648335884) (lf 1335443)) (node (lf 61026049810471) (lf 1080976073842098252) (lf 61026049810471) (lf 61026049810471)) (node (lf 15034097868) (lf 95662746697774) (lf 15034097868) (lf 15034097868)) (node (lf 1117024664621449384) (lf 1144037459110920270) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 11476787339) (lf 3342701) (lf 107761669537806) (lf 11476787339)) (node (lf 64324987412517) (lf 1144052852273938499) (lf 64324987412517) (lf 64324987412517)) (node (lf 135804250415255) (lf 918833285265195060) (lf 135804250415255) (lf 135804250415255)) (node (lf 1657386792527921200) (lf 1130533258238197772) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 14429905047) (lf 13086818348) (lf 7969786163542802956324) (lf 14429905047)) (node (lf 1564843) (lf 1134999473396236328) (lf 1564843) (lf 1564843)) (node (lf 6510321741) (lf 1116992771199713334) (lf 6510321741) (lf 6510321741)) (node (lf 66528440148023) (lf 1130533261996294212) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 127004935774343) (lf 963870381587324982) (lf 108864805060676) (lf 127004935774343)) (node (lf 1630279) (lf 117653516124204) (lf 1630279) (lf 1630279)) (node (lf 7852597349) (lf 1135019264605519944) (lf 7852597349) (lf 7852597349)) (node (lf 1139548161054572732) (lf 9076464691784659927048) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 10000375941) (lf 3408201) (lf 8707601870102859120652) (lf 10000375941)) (node (lf 131403384971407) (lf 138549404860494) (lf 131403384971407) (lf 131403384971407)) (node (lf 16309182611) (lf 1135002771931119662) (lf 16309182611) (lf 16309182611)) (node (lf 62129722466349) (lf 9150666041026793046100) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1171471) (lf 3449251) (lf 8707601874500905631764) (lf 1171471)) (node (lf 9002857884217955877012) (lf 7895990182247599030312) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 66526426882133) (lf 8265096207105371308084) (lf 66526426882133) (lf 66526426882133)) (node (lf 7986913395) (lf 1130500273425743892) (lf 7986913395) (lf 7986913395))) (node (node (lf 156136825651220) (lf 136352529055788) (lf 134151425392676) (lf 156136825651220)) (node (lf 1024061) (lf 810743593928343596) (lf 1024061) (lf 1024061)) (node (lf 6510338135) (lf 9372062982216054931510) (lf 6510338135) (lf 6510338135)) (node (lf 135805995245751) (lf 138004548681836) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 7046766631) (lf 918839882200670272) (lf 1044949476047650886) (lf 7046766631)) (node (lf 57729259986953) (lf 123151745400876) (lf 57729259986953) (lf 57729259986953)) (node (lf 16443547845) (lf 1135024762163740744) (lf 16443547845) (lf 16443547845)) (node (lf 3195139) (lf 8560036922513145774088) (lf 3195139) (lf 3195139)))) (node (node (node (lf 4764917767) (lf 3424597) (lf 936856484028383244) (lf 4764917767)) (node (lf 7583703087) (lf 1135023667417153620) (lf 7583703087) (lf 7583703087)) (node (lf 134705007239381) (lf 9298276001523035996206) (lf 134705007239381) (lf 134705007239381)) (node (lf 1135037413930598604) (lf 9298240000213807661152) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 149536802701320) (lf 92369915838504) (lf 1044949472692207636) (lf 149536802701320)) (node (lf 1107986125593821334) (lf 7896026211044618059816) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 8120901705) (lf 9372026952319524274228) (lf 8120901705) (lf 8120901705)) (node (lf 68727597867061) (lf 1130531059885998102) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1368227) (lf 819754099167117364) (lf 130853024677926) (lf 1368227)) (node (lf 12819292335) (lf 918833285130780716) (lf 12819292335) (lf 12819292335)) (node (lf 193520556818524) (lf 9150503900445091135552) (lf 193520556818524) (lf 193520556818524)) (node (lf 8121147497) (lf 1130534364192292972) (lf 8121147497) (lf 8121147497))) (node (node (lf 128104984289447) (lf 1116998268757762112) (lf 1062977069367787624) (lf 128104984289447)) (node (lf 12249052438445024641036) (lf 1117015860944044076) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 16577798375) (lf 1135019264605536332) (lf 16577798375) (lf 16577798375)) (node (lf 3522833) (lf 936857583271591944) (lf 3522833) (lf 3522833)))) (node (node (node (lf 335881) (lf 3408225) (lf 8707836057283482812428) (lf 335881)) (node (lf 131953275027624) (lf 1135030262339436640) (lf 131953275027624) (lf 131953275027624)) (node (lf 48934106488855) (lf 7822284277342989189172) (lf 48934106488855) (lf 48934106488855)) (node (lf 140203773485231) (lf 1130512367248523272) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 117110136283269) (lf 1080971124227833896) (lf 936856484699471894) (lf 117110136283269)) (node (lf 991285) (lf 1008898681950765096) (lf 991285) (lf 991285)) (node (lf 1007711) (lf 1008906378532159542) (lf 1007711) (lf 1007711)) (node (lf 136905641205973) (lf 1130538757541249062) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1026913085091496068) (lf 1135014320561684532) (lf 13960085552) (lf 1026913085091496068)) (node (lf 1630403) (lf 1080963973643681836) (lf 1630403) (lf 1630403)) (node (lf 1925349) (lf 9150548936441364922432) (lf 1925349) (lf 1925349)) (node (lf 2056315) (lf 6493893499862860808200) (lf 2056315) (lf 2056315))) (node (node (lf 15771984011) (lf 131948912115779) (lf 134156391448686) (lf 15771984011)) (node (lf 130305886822541) (lf 9150395804158429397038) (lf 130305886822541) (lf 130305886822541)) (node (lf 108807456308923179341512744) (lf 9372026965513663807564) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3260711) (lf 129751499767816) (lf 3260711) (lf 3260711)))))) (node (node (node (node (node (lf 1138821) (lf 3457325) (lf 6051171644292049518604) (lf 1138821)) (node (lf 59926403915789) (lf 138546787188803) (lf 59926403915789) (lf 59926403915789)) (node (lf 8707854107422429315212) (lf 8264961095818015064110) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132506789404841) (lf 1008922871206674510) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 9195012228) (lf 3162467) (lf 936830095883141134) (lf 9195012228)) (node (lf 12282405043) (lf 1117024659922944112) (lf 12282405043) (lf 12282405043)) (node (lf 103366625961301253300994070) (lf 9298023803242437673012) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1144046262788374702) (lf 1130534357481406472) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 954862087049461892) (lf 1144021519011135528) (lf 1044949472826425366) (lf 954862087049461892)) (node (lf 516157) (lf 7822338313941447966760) (lf 516157) (lf 516157)) (node (lf 1810635) (lf 918834384776822838) (lf 1810635) (lf 1810635)) (node (lf 139104664330421) (lf 1130522265537675312) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 56628540203047) (lf 864791188510081078) (lf 9076770958549554233392) (lf 56628540203047)) (node (lf 55531042086981) (lf 918839882200645676) (lf 55531042086981) (lf 55531042086981)) (node (lf 1990887) (lf 9298167925027583557696) (lf 1990887) (lf 1990887)) (node (lf 2072827) (lf 8559928836122088685576) (lf 2072827) (lf 2072827)))) (node (node (node (lf 4630585349) (lf 3522881) (lf 8559955859918876213260) (lf 4630585349)) (node (lf 91277957943850287122169894) (lf 1144026466477916236) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1728595) (lf 1135002771931070510) (lf 1728595) (lf 1728595)) (node (lf 16040943819) (lf 1144050653250650190) (lf 16040943819) (lf 16040943819))) (node (node (lf 106507) (lf 3482023) (lf 1062963870799069198) (lf 106507)) (node (lf 93091568025196665124454420) (lf 92363808931880) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 135804653068439) (lf 9150503893848021368884) (lf 135804653068439) (lf 135804653068439)) (node (lf 132507192074417) (lf 1130485979371716622) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 5972877333) (lf 13086867500) (lf 8707745998485074772004) (lf 5972877333)) (node (lf 1126004373065187498) (lf 9298113868637915480104) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 761941) (lf 9150548930943806783542) (lf 761941) (lf 761941)) (node (lf 140204444672243) (lf 16845930564) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 8486285992611741450374) (lf 1116992774085738550) (lf 8560262135479863541828) (lf 8486285992611741450374)) (node (lf 127008023044231) (lf 139646433034284) (lf 127008023044231) (lf 127008023044231)) (node (lf 7315693605) (lf 136347495546952) (lf 7315693605) (lf 7315693605)) (node (lf 14093884496544902529086) (lf 936831194992132104) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 13221798021) (lf 3440973) (lf 936839991353720844) (lf 13221798021)) (node (lf 8781505959783715651726) (lf 139651063988302) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 64327403610181) (lf 9371900848231422787630) (lf 64327403610181) (lf 64327403610181)) (node (lf 139104396091627) (lf 9372081013107238862932) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 11745222795) (lf 3416479) (lf 96766955749396) (lf 11745222795)) (node (lf 7986405415) (lf 7527082322370501181480) (lf 7986405415) (lf 7986405415)) (node (lf 66526426882121) (lf 8265105214304626065460) (lf 66526426882121) (lf 66526426882121)) (node (lf 16577896691) (lf 1130533258775068692) (lf 16577896691) (lf 16577896691))) (node (node (lf 1826967) (lf 864786796906020910) (lf 8707655927592038826022) (lf 1826967)) (node (lf 1564735) (lf 95662746484780) (lf 1564735) (lf 1564735)) (node (lf 8523604047) (lf 963875879145504832) (lf 8523604047) (lf 8523604047)) (node (lf 9372063017957968363734) (lf 1130531064315183192) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 2751766537) (lf 954868685058244672) (lf 9076770970644182138950) (lf 2751766537)) (node (lf 12101460469257547055112) (lf 963886874261880876) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 7449944167) (lf 1117024657037197384) (lf 7449944167) (lf 7449944167)) (node (lf 3416479) (lf 936845488643506184) (lf 3416479) (lf 3416479)))) (node (node (node (lf 13355786375) (lf 3424599) (lf 936857583540027404) (lf 13355786375)) (node (lf 62126769446957) (lf 1117010363385823299) (lf 62126769446957) (lf 62126769446957)) (node (lf 134705007206597) (lf 7527091336166825705524) (lf 134705007206597) (lf 134705007206597)) (node (lf 62129856700463) (lf 9298276037806919712880) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 14161191059) (lf 819747502097350696) (lf 8560262109091584475156) (lf 14161191059)) (node (lf 450613) (lf 864783492264230952) (lf 450613) (lf 450613)) (node (lf 123159866687700) (lf 7527136373262611120182) (lf 123159866687700) (lf 123159866687700)) (node (lf 112434676557187077582258228) (lf 16845553686) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 24741763391493) (lf 918841538447507508) (lf 8560172052492199690288) (lf 24741763391493)) (node (lf 2089151) (lf 1080962874132037676) (lf 2089151) (lf 2089151)) (node (lf 15101321425) (lf 1008911876090347584) (lf 15101321425) (lf 15101321425)) (node (lf 8121032793) (lf 1130538762775740532) (lf 8121032793) (lf 8121032793))) (node (node (lf 128104984289417) (lf 1144019866924638272) (lf 16376266868) (lf 128104984289417)) (node (lf 114912724082885) (lf 1144046255204073516) (lf 114912724082885) (lf 114912724082885)) (node (lf 16040911015) (lf 9371900864724097204300) (lf 16040911015) (lf 16040911015)) (node (lf 3440925) (lf 108860778528776) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1138823) (lf 3457327) (lf 7305550241306580729868) (lf 1138823)) (node (lf 90673421238059478307602444) (lf 954875276826345539) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 12322920488879339946054) (lf 864786790799114286) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 136904835899561) (lf 1080981565829988430) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 11275411588) (lf 3309923) (lf 91268994875406) (lf 11275411588)) (node (lf 16308953267) (lf 1144046257687216240) (lf 16308953267) (lf 16308953267)) (node (lf 103367511432038389123694614) (lf 954862082686779444) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 62129856946281) (lf 666609718919331852) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 5838659603) (lf 107214463729708) (lf 13959872534) (lf 5838659603)) (node (lf 417835) (lf 9298077839840896450600) (lf 417835) (lf 417835)) (node (lf 2056415) (lf 8855355989767643299894) (lf 2056415) (lf 2056415)) (node (lf 9298276040563618382004) (lf 1130537658700693552) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 88859811120682653817520134) (lf 107214598111286) (lf 129754184122416) (lf 88859811120682653817520134)) (node (lf 97926681115943859833552900) (lf 1008911876090232876) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1925315) (lf 9298276011418640646208) (lf 1925315) (lf 1925315)) (node (lf 2072701) (lf 6124985639985762959368) (lf 2072701) (lf 2072701)))) (node (node (node (lf 2483200005) (lf 3260741) (lf 81373255860236) (lf 2483200005)) (node (lf 97318524510375) (lf 117653516173379) (lf 97318524510375) (lf 97318524510375)) (node (lf 5839151123) (lf 7896125293534955274286) (lf 5839151123) (lf 5839151123)) (node (lf 1941613) (lf 9150548947436481200212) (lf 1941613) (lf 1941613))) (node (node (lf 5167751181) (lf 3277173) (lf 130851414065166) (lf 5167751181)) (node (lf 103915996881045) (lf 963862685005742120) (lf 103915996881045) (lf 103915996881045)) (node (lf 9076798002144061571222) (lf 963869282075787316) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 132507057660081) (lf 1130522263255973902) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 172041) (lf 123156241842220) (lf 108862657576996) (lf 172041)) (node (lf 532541) (lf 9371909852132142661672) (lf 532541) (lf 532541)) (node (lf 15101305045) (lf 9150593966940080570422) (lf 15101305045) (lf 15101305045)) (node (lf 140204444672215) (lf 1130533262130511942) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 26940786663461) (lf 1135014320695902262) (lf 127556503011396) (lf 26940786663461)) (node (lf 1035945575395639430) (lf 1008918473160097836) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15906709733) (lf 1080980466318344264) (lf 15906709733) (lf 15906709733)) (node (lf 1148555360443678942) (lf 7305649318299359805448) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 1543577607) (lf 3359055) (lf 7231916387398939181068) (lf 1543577607)) (node (lf 26941189365801) (lf 1008922877850550356) (lf 26941189365801) (lf 26941189365801)) (node (lf 102762089264516544363790356) (lf 9298122879135705120814) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 132507057823949) (lf 9150666042126304673878) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 3288457229) (lf 3359103) (lf 8560172037099036901396) (lf 3288457229)) (node (lf 100617327796375) (lf 8855247895680004816936) (lf 100617327796375) (lf 100617327796375)) (node (lf 66526963769429) (lf 9371909858729212428340) (lf 66526963769429) (lf 66526963769429)) (node (lf 16577880243) (lf 16845537300) (lf 16577880243) (lf 16577880243))) (node (node (lf 1843393) (lf 1008901980485435427) (lf 108862791794726) (lf 1843393)) (node (lf 4228309039) (lf 1080959575597105196) (lf 4228309039) (lf 4228309039)) (node (lf 17114587351) (lf 1135012667535720512) (lf 17114587351) (lf 17114587351)) (node (lf 9372063017957162926262) (lf 1130538760896692312) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 7046832169) (lf 963875879145463872) (lf 129755660517446) (lf 7046832169)) (node (lf 15772262603) (lf 1144030862041055276) (lf 15772262603) (lf 15772262603)) (node (lf 7986864231) (lf 1144050653250650184) (lf 7986864231) (lf 7986864231)) (node (lf 3547567) (lf 9002803816279254106120) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11208417415) (lf 3391835) (lf 9076689873965052117004) (lf 11208417415)) (node (lf 7583703081) (lf 1144031961552699459) (lf 7583703081) (lf 7583703081)) (node (lf 8117540287063797563540) (lf 8264961099116549947444) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 69826438291503) (lf 1130480481410842632) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1220629) (lf 918826693899681832) (lf 129752305074196) (lf 1220629)) (node (lf 8120705079) (lf 8265006128515753967656) (lf 8120705079) (lf 8120705079)) (node (lf 136354476007636) (lf 8855301946572114755638) (lf 136354476007636) (lf 136354476007636)) (node (lf 136905641320661) (lf 1130512369261789222) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 88255274414894044026257412) (lf 963869287243235380) (lf 7969885249331675054128) (lf 88255274414894044026257412)) (node (lf 12953559217) (lf 864791188308672556) (lf 12953559217) (lf 12953559217)) (node (lf 15101272273) (lf 1144019866924728384) (lf 15101272273) (lf 15101272273)) (node (lf 136905641238745) (lf 6493884492663606050824) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1044928033423917192) (lf 5235081283) (lf 130856380121176) (lf 1044928033423917192)) (node (lf 130305886871693) (lf 6715425586424339398702) (lf 130305886871693) (lf 130305886871693)) (node (lf 9076870068535266164902) (lf 9371909871923351961676) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3178789) (lf 13959757832) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1204363) (lf 3391803) (lf 78074720927756) (lf 1204363)) (node (lf 61026184060967) (lf 1008918477656555596) (lf 61026184060967) (lf 61026184060967)) (node (lf 100949364644899552838074382) (lf 8265006131814288850990) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1080992019110461608) (lf 1080987063388209230) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 9597722763) (lf 3342697) (lf 7969786151448175050766) (lf 9597722763)) (node (lf 3557187605) (lf 1144050655733727352) (lf 3557187605) (lf 3557187605)) (node (lf 122610110881943) (lf 1116991671688036404) (lf 122610110881943) (lf 122610110881943)) (node (lf 13577312605488510992432) (lf 138002669076492) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 118209782145171) (lf 107215269134380) (lf 6494001601647080685604) (lf 118209782145171)) (node (lf 1548459) (lf 1008898681950814248) (lf 1548459) (lf 1548459)) (node (lf 1126021967398977738) (lf 963870381587415094) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 2023543) (lf 138002669535300) (lf 2023543) (lf 2023543))) (node (node (lf 127005338443943) (lf 954863182198366262) (lf 7969885260326791331908) (lf 127005338443943)) (node (lf 954875284410613892) (lf 1144019866924613676) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 8929278100447367282850) (lf 954875276826345544) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 139104664527069) (lf 936830095480487944) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 10000343173) (lf 3293511) (lf 6125057699778824273932) (lf 10000343173)) (node (lf 97318524477583) (lf 131948912164931) (lf 97318524477583) (lf 97318524477583)) (node (lf 14295916691) (lf 954858784151945262) (lf 14295916691) (lf 14295916691)) (node (lf 62129722662957) (lf 9150593983432754987092) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 13691363466) (lf 3252619) (lf 7969669061156398088212) (lf 13691363466)) (node (lf 1098981675319574692) (lf 6715398561528040243240) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1777753) (lf 1135006070466002996) (lf 1777753) (lf 1777753)) (node (lf 1085498367919390896) (lf 1130485979774369812) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 1261056275651919880) (lf 131954482479148) (lf 127554355527716) (lf 1261056275651919880)) (node (lf 8389107765) (lf 9371954888128416448552) (lf 8389107765) (lf 8389107765)) (node (lf 16980353237) (lf 9298239977124063477814) (lf 16980353237) (lf 16980353237)) (node (lf 136905775308983) (lf 16845946950) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 3288670247) (lf 105564055601216) (lf 134153572876356) (lf 3288670247)) (node (lf 40136939708425) (lf 1144026463994478636) (lf 40136939708425) (lf 40136939708425)) (node (lf 16443613413) (lf 1008923970718318664) (lf 16443613413) (lf 16443613413)) (node (lf 9408965512754617893054) (lf 6494001586253917896712) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 2617368583) (lf 3277139) (lf 9002803818478277361676) (lf 2617368583)) (node (lf 3288719401) (lf 1117009268907638868) (lf 3288719401) (lf 3288719401)) (node (lf 119311307530389) (lf 9298167915131978907694) (lf 119311307530389) (lf 119311307530389)) (node (lf 1135039063399416036) (lf 9372062999808240975958) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 149534520999944) (lf 3473791) (lf 8560181044298291658772) (lf 149534520999944)) (node (lf 855784546461073558) (lf 7084369471799921393704) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 66526963769417) (lf 9371954894725486215220) (lf 66526963769417) (lf 66526963769417)) (node (lf 68727329415253) (lf 1130512368188047382) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 352291) (lf 1080959579020197934) (lf 118758396592166) (lf 352291)) (node (lf 12953575599) (lf 819754091852234796) (lf 12953575599) (lf 12953575599)) (node (lf 1585320401457348696) (lf 7896125303430559924288) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 66528440393817) (lf 1130534363923857512) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 92919941079177) (lf 1080969474624847936) (lf 1062968273274765400) (lf 92919941079177)) (node (lf 1679437) (lf 1135024762163740716) (lf 1679437) (lf 1679437)) (node (lf 7986798631) (lf 1008918473160114252) (lf 7986798631) (lf 7986798631)) (node (lf 3375377) (lf 7969876220142187741192) (lf 3375377) (lf 3375377)))) (node (node (node (lf 73735) (lf 3539291) (lf 1062963870664851468) (lf 73735)) (node (lf 132504104607919) (lf 1080987068958376032) (lf 132504104607919) (lf 132504104607919)) (node (lf 9003002018649834291348) (lf 864790089333997620) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 140203907735783) (lf 1130494775062216712) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 5704687637) (lf 1008898681950724136) (lf 91269531746326) (lf 5704687637)) (node (lf 532533) (lf 92364211814440) (lf 532533) (lf 532533)) (node (lf 1007709) (lf 100060793208886) (lf 1007709) (lf 1007709)) (node (lf 139104933028069) (lf 1130533259983028262) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 125906229436549) (lf 1116991674574110772) (lf 108863462883376) (lf 125906229436549)) (node (lf 614467) (lf 954863182198259756) (lf 614467) (lf 614467)) (node (lf 942183) (lf 9298113881832055013440) (lf 942183) (lf 942183)) (node (lf 1121531563521933528) (lf 7969624018563054534664) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 3154485291) (lf 116561319460936) (lf 135255500439656) (lf 3154485291)) (node (lf 130306155323533) (lf 7896017207143898185774) (lf 130306155323533) (lf 130306155323533)) (node (lf 62129453998121) (lf 9371954907919625748556) (lf 62129453998121) (lf 62129453998121)) (node (lf 3326245) (lf 9002983960264349253640) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1597587) (lf 3375425) (lf 7231790286609372577804) (lf 1597587)) (node (lf 61026049810447) (lf 1117004865827602499) (lf 61026049810447) (lf 61026049810447)) (node (lf 16107839692) (lf 954858784151896110) (lf 16107839692) (lf 16107839692)) (node (lf 7449976939) (lf 1117024657037197390) (lf 7449976939) (lf 7449976939))) (node (node (lf 13624270987) (lf 3285391) (lf 936857583674245134) (lf 13624270987)) (node (lf 3557072917) (lf 1144052856904466556) (lf 3557072917) (lf 3557072917)) (node (lf 135804116164807) (lf 7822338320538517733428) (lf 135804116164807) (lf 135804116164807)) (node (lf 132507192107241) (lf 1130534357749841932) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 118209782145159) (lf 112155286667299) (lf 8560081973902582349860) (lf 118209782145159)) (node (lf 2056383) (lf 7896161319033439420456) (lf 2056383) (lf 2056383)) (node (lf 8389402717) (lf 1135007169977630774) (lf 8389402717) (lf 8389402717)) (node (lf 69826975260759) (lf 1130534361507938372) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 100617059360903) (lf 963877534855512118) (lf 972891881875374148) (lf 100617059360903)) (node (lf 47834058006599) (lf 123151745351724) (lf 47834058006599) (lf 47834058006599)) (node (lf 7047258181) (lf 1144026463994478664) (lf 7047258181) (lf 7047258181)) (node (lf 1139548160517701820) (lf 81372987424776) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 11074117765) (lf 3424585) (lf 90169349013516) (lf 11074117765)) (node (lf 131403384938639) (lf 138546787237955) (lf 131403384938639) (lf 131403384938639)) (node (lf 8929188018558074372242) (lf 1144009971320078382) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 68726792429645) (lf 9298239993616737894484) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 3154239499) (lf 3187075) (lf 936845489448812564) (lf 3154239499)) (node (lf 1098981675319459988) (lf 8264925063722461151272) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 5973401685) (lf 8855392017465150701620) (lf 5973401685) (lf 5973401685)) (node (lf 7852679251) (lf 1130511268542185492) (lf 7852679251) (lf 7852679251))) (node (node (lf 156136825651212) (lf 138549404860460) (lf 7231916401692590342182) (lf 156136825651212)) (node (lf 12953559221) (lf 819750793317302316) (lf 12953559221) (lf 12953559221)) (node (lf 6510338127) (lf 9372080996614564446262) (lf 6510338127) (lf 6510338127)) (node (lf 140204310323415) (lf 138004682899566) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 57727112241161) (lf 918841539252813888) (lf 1062963874557165638) (lf 57727112241161)) (node (lf 57730333745221) (lf 131948912164908) (lf 57730333745221) (lf 57730333745221)) (node (lf 16443547813) (lf 1144031961552699464) (lf 16443547813) (lf 16443547813)) (node (lf 3219847) (lf 9002758780282980319240) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4765048839) (lf 3473749) (lf 7969876222341210996748) (lf 4765048839)) (node (lf 35737416605737) (lf 1144030862041055299) (lf 35737416605737) (lf 35737416605737)) (node (lf 121510599237781) (lf 9372062977818008420398) (lf 121510599237781) (lf 121510599237781)) (node (lf 1135039063399366860) (lf 9372026976508780085344) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 5570207763) (lf 92363473387560) (lf 1062963871201722388) (lf 5570207763)) (node (lf 1107989974220062870) (lf 8264961092519480180776) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 123709622509781) (lf 9298276004821570879540) (lf 123709622509781) (lf 123709622509781)) (node (lf 66528306044981) (lf 1130533258909286422) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 1400995) (lf 864790095440904244) (lf 134151559610406) (lf 1400995)) (node (lf 1564855) (lf 98961281417260) (lf 1564855) (lf 1564855)) (node (lf 193520556818520) (lf 9298077853035035983936) (lf 193520556818520) (lf 193520556818520)) (node (lf 8121147481) (lf 1130537662727225452) (lf 8121147481) (lf 8121147481))) (node (node (lf 128104447402121) (lf 1135012670153392192) (lf 15570960488) (lf 128104447402121)) (node (lf 12249124496039062568972) (lf 1135030259721961516) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 15638257863) (lf 1144026463994495052) (lf 15638257863) (lf 15638257863)) (node (lf 3358995) (lf 7969885227341442498568) (lf 3358995) (lf 3358995)))) (node (node (node (lf 598025) (lf 3473761) (lf 118756651761676) (lf 598025)) (node (lf 131954281685166) (lf 1135030259721961539) (lf 131954281685166) (lf 131954281685166)) (node (lf 65426915254295) (lf 7896071253637961613364) (lf 65426915254295) (lf 65426915254295)) (node (lf 140203773452463) (lf 138002669043720) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 98966046916740) (lf 1116985077504344104) (lf 107762206408726) (lf 98966046916740)) (node (lf 532521) (lf 1080956277062434856) (lf 532521) (lf 532521)) (node (lf 680011) (lf 1080963973643829302) (lf 680011) (lf 680011)) (node (lf 136905641205941) (lf 16845684774) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 8412526037914533249156) (lf 1144013272338382900) (lf 8560262124484747264048) (lf 8412526037914533249156)) (node (lf 1663171) (lf 1116992771199516716) (lf 1663171) (lf 1663171)) (node (lf 1990885) (lf 9298122889031309770816) (lf 1990885) (lf 1990885)) (node (lf 1024123) (lf 7231763262812585050120) (lf 1024123) (lf 1024123))) (node (node (lf 1053937981793255562) (lf 131954482479176) (lf 135256305746036) (lf 1053937981793255562)) (node (lf 8707854109071898132676) (lf 819750794525327406) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 108807751456828358694338600) (lf 9298276018015710412876) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3309863) (lf 130851011411976) (lf 3309863) (lf 3309863)))))))
set_option maxRecDepth 524288 in
private def p34955 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x127e24f8516a6ab084406548bb807a02ca45ac7270b2d0b4e029933885a30b4416983269113207445d4831918222242bc41a982ba06a23e1c7c3106122b645688bf1169025e04b80caa6a700f49a8c09901614d3e00b80b8a69b055402892ef8bae4bba9a5c373004e0e329a4c6210d094d1e23c93458582048299fc37b267d4c969928654a68707ec1935341804e12ca99fc04507354cf60aa85d9031d4cee41b933103194ce61ba85d508f60e8a44bc89710014cde00280150b7a11841cd533582aa030c0c65333a4be20d2998c8790ffd4cbe2cd85fea65b178c3a8858d0d15125e24b84930a2d4cae2ff92e926534b3c4495327842e0632992c58d0e1512ce1b985a9088e0e32258c4b10a1612ca93cc07324f14c8e21984aea6431b1c2de8596a63f11241c6531d8b7a118496c488786f6221a98ac2cd2629225e40e88970bf54c6e2ea848307450ebe031808a85bf17a403383ae85bb0b7418d82dea31700d48c552c582a64b1298ac15526294c660aa82c7037a063c96e8600a62f1ecc34553158b9a016c0c743a986fa0ea21d6c06d07590afe0b880fd05770afc18a82baa4bb01cc92e531389320ea2988c33106560cb45b5530f8a12140c1b087b2a61b1cc4233471582b600fc0bc470f860a0bfc642465f8e2a15fc387465b8cbe15f432d530b86320c4c3da53098efe14a405692b70c8208344648807914e201a983c6dd0dc235da982c5cb0bfd4c0e0fb822aa60317040c052ff88b6145a3e8c2690fa14bf604b80b0a5f71b1c38652f9815a41da97bc35d05ad48861158781244105ae0a9802b040e05aa3a7c0e502091d2e3a585870e9d4bd60ae81ab8bd606aa979c55109554bc63a4874705aa12b28c5c097016510d621a86d0a30f461c8c552ef858e063a976c0130b2d4bae2ec92e986ea0e82973c37500be0e8a972c7f3115f227c45752e3850e0c9a970c04502014b7e0ae85e70b2d4b763448892a5b71b6c565485d917a217296cc37b00760e6a96bc5970f161b3428b52d585e60c0c67252d380061fbc45f87b8918b054c92a816e8f8f23143e3887d0ab54b461b9838aa59f22fc41952cd858e2b62965c15302d54b260318086a58f176c30946c98f161b2428b52c5853e1684017816ca587167c1df85fea5831c1c3ce52bf81ca040205dc55306ce1ed205bc0b7000e02ea959d2b30ab54af63c4854f0e861eca95dc35b0f121c9c3d9529586964a52381c7030de6165a95cc7810e321e9295bc33b0c821e4a95ac55d25670dac440888310491e7e3c4835b0a961ecc2f183410a661e7c310810887cb152c95743df87be13d41f252b18f0e14dc37c87a0a43714a431c921aa55f1e241ad87b4a55b14e43cf52ab8cc64792084c7870f3a1e7c36385b70b2d040e13b86b4811f040c0048108811b023c002808c8f7f01141cb47bd80061efc3de52a98c4e0f521d8c07107614a9e3c487270f66142c36852a58aba1eac951d21710f51f8645e87e087630df425485e90761462e8bf875f2315461e3b3875d230d4a861b287b6a53f16cc1ca529d8d26171c300528386fa4a0a233c3610f61116622c84670a2d4a6e0ae85e103ba069a94cc53508094a5e14382d8a52b0cc41b55293917e224a948c0e502411ede3c487b687570df41d5528f8866145a3e1c7c311614a363f88894a51717040238398a51321e441847f191821fc2943c6c70e990eae24d83aaa50b177c93f528389360eba3fbc0e500860acc08247c58f8a1fda11ac235045e0c9a940c37d075549fe1be83aca4fb17942f68242a4f30df493c52258b761962429d22510a549ee3c481ab0bce17ac3db52798bda0eb293bc5eb035149d60ae81aa909f213c468887aa4e714d4237527186fa0ec2937d2590ab949b61be85ed076149ae0ae85ed035549a62198474916f2344427489b916e226a933c6c70e1549962988400a4c714cc1a192618f0e1e7a92fc8c1105949762f681a890c72344431525b8fca21f23e5c7cb10a520164638804a4b3486443e486b910621aa3e4c7c910cd495e1398370a4ab20c443c87f4a4a714e420347b18f121ec2928c82d11822252927c34d06a6303a926c6210cad22864508698a4970fa428b52498bba184a30ec57b0e91186e30d857b0c39491e2c3858d0d0149162bd857d0d01233e3e688ca9143233c46888a0914b1f2c452522d867248b2921c7810a8e198c3d2523b866a48ea920c15f02c20c9a909c7810cc6484a91fc7f9117e20aa91ec3d10a2d489e3bf9226a4771dfc29686dd0f2148e641087e5918e1f9291bc331065a2e9291ac37f0702145a919c33b0a5a482a918c429091148be31d820ca45b14b431d8792a45714b409e5229a43220823e8c77f067618ec34c88a111461f443e3884f118a1e4c90ac4f12429489e2968790910f16f41cd48278fde1a2645f87f88d0f1a1c2c286888f9f1f3c41348118f9e20423ddc7bb110e15e2910d2210f55489645388d6a44708ac910c8d7101f229c407480b91a2202a90fc43308e148760b881eea4371a643c988a32433231c462521791a2233a90ac4f50825484e1a685470f5648461b5920f919e234440f520d86960cbc128836b0152209409f87cd8f9a1faa905c0a9027e482606c92078fca231c3ec5205815202ac5d952038a7e1572900c521065e04f22b0c3cf07fd157e2b084f10abd) (ReplayFast.packedGroup 6 0x102611d80968807100c2838408a68b1a249aa933d002e4d129aac5d900be1a249aa818ca7f708fc9fcc5e724e949ee11f927a88bf0d7c16d445788be115a9c7c05d271d4a1e2f582d5250d4fde35e84b30e4a21cc41753f580ca4daa9f9c7ed027d4fc61aa83708fa7201c3e953ef8ab6205c43e53ed850e0ad29f5c5eb034d4fa61478434a7cf07ec2cb53e5867e0ada995c5cb0b3e4caa9f1c629013207fa9f0c1b711014b062f192c0a7bf15342b853dd86c20c9a923d2470ea14f6e2998798a7b31794938483380b620ca9ebc53107fd4f562cf8767031d4f4e07d80eca7a316743b185fea79f053c6a653cd8b524e529e5c21503194f262d98398a78f0a1c15b53c583ce02329e1c03b2783019c04353bf83be4ef60328088a6eb17743b49374a6674ccc1d153bb8a221002301c1db00ca4ada300c267242515ce30185730c014ee62358886a76f019c940521b8eba486a9d9c067245d4e7e2a9814ca7030f44051536d8ede11d29acd3210b3e00c444a925f27294d1e2e592e8a677015c10a85cd03194c862cf85fca6374cc499e53198ef61b1c3bc53098b3a1d8c30152f18b720e62963c60f0eda1dbc3688596a583491c3a352b9a48a4b1a88cd2b9223e06dc88c52b9837a073c88b52b7847249ee2f381a6a45f177c93846c9a46a1b22916c5eb25e1486e2e69318a4171dfc90d48d18672482a463c03d270122fe2cd9346917b17349cf48b98ba24cea453c33b2611227e0ae927a91230cec917488f86f64eca40ec06f103911de1638476911b0dec990488b80be4d62441c3752635220602f936c90f31dfc95b479f8f0e4b021f2c79f07c921de2a292b88f2b1dfc3ca416982a605a20b7c15302dd05b60a9816c87130dcc1c4438f86e60e3a0c8c155032106260aa818887470dd41d1418d82aa06320c5c15503151e9e3c087a68f5b1e043d647a98f021ea23d2c7810f4920a63bf922c8f231dfc3c843a586ea0e923c9c77f0f251eae3c087aa8fdb20a43f647dd90521f7240cc883103121d644188809097220c425443190f210c23e0c8790f8120de43c88369093229c4244841914e21023edc8a70fb520fe45e883e902722f44094817918e205a3dcc8c70f71211646388449037234440d40e391a2038a04ac8d101291f7e44f87de90e7227c45c4003917e000a2bcc8910af121c6447857890df22342bc486d911615e2280c8770a012166438850090af21cc280481b90da140240cc8750a01205e43785008863216421847df90ae10c2188c81b06211f4e40c83108f73205c18840e38fbe038a04ac7d30129000e3dc80028f831f0400153b58bca0ea29b8c05926e14cf602f933c85a70eec16943ad86fa0eb2980c15b260110d63c5843482d7169c0b552eb80be4baa985c54b26154aa61bf92a8a55b1e1c95652c583924b123dfc37b0f7d0eae03883aaa53f0dec94f528380e24a0a368c78b0da107fe0af81fe8f5f1e243d747b38f121eca3dac7890f69069e0ae81a6834b05740d243d586fe0f520c0c15b030105fe0ad817e82f7056c0bd417d82b605f20d1c15d03450e5e1bd83968c5b1e34316479d8f0e1e723cdc7870f351e663c38798887f0e0421f417982b605e23d0c7870f41489e19e922687330dec1cc439586f60e5293bc06f24ed4d6e035935aa57b0d8495e40bb8f1202ea935c07324d54a2e1bd928aa7670fd41cc53b186420c7416c53af804216240d353ad886612aa9d5c1db01114e763468680871b0efc1c6418f8b9a05549ce818ea75301940ae81db046e069a9d3c68f0bf14e962f4927ea743019c93f538181fe005c058535f80ce4a4e2f2927e85bf0df424c82de8ff3172c3fc929326091fae3f583111106206a40ec0e52741200640e8800a68f073c9c04833837a4d7a3fcc15506ea1fe4419818f268e0e8a9d1c47902414e8616a8120a63f00dc96448c187a2101241cc061010d20b600380ca88974b742fe44458242002404243a18bc618842cb438d80624b0c928931e871700c41ba87fb1002230440e882d10720e2c1c683a30742112c2228543079a219e280886709114e7e0de875d25de4e7696e85fea4ef057416a9276a50f1dac943539b8592120c67d53138bd24c4a9ccc87d10b7231c42d531f86e6167c98f538f86ea4e3a364c6c90a2e03ac21f52ff88d24bfa9cbc155044a06329cac37307194e4e0aa818ea6bf05542e6935ea7230d0c193533b82aa4dc4112933a835701bc0ae82d503554e3e23e83a2a64f0554993538d88c613aa9c5c48527131404433c867117a21c29c3c06d24e14e162cf85c70d2617f29c1c07324d94e0634a85fc893f129424f537f900215e440e889088af115c28b537d8a6a11c223bc1bb00a2175c3ac8476a54b1504952537b8076022a3eac8bf0fa94de62d9933e91672004374881d11654dde01d8086a67f118c99f481591a2205418853758d8e1d1a9b9c5af0c421a7c32c53718ba21034974536f889a2b2a9b6c2c52679497601b80869113057492e4477a5de1af43928889100111ce239850508ed4ce602f933887370dec1cd536b806e02129b4c57d0d094d9e288850d09554d9601a8084a6c70c5c1205361806a021a9afc2c5031d4ce699c933125df0554977535d8c3e19129adc23725354d661ba82cd26364cf4998d331106d4d5e00b800901610fee1fd83ed0a2d)) (q (ReplayFast.packedGroup 6 0x1922acac54b06c21ecaac9c531083215c2ac8c52729e155e62959578ab1f15042ad558d8e0211c2ac5c53d0a42156aac4c67b0175561e74c8516ab0b09a446852a38ab64a8c3d45583897248c287ac35d21e951462a99450ab030f342918500aaff1bec3cd557d8a5a04faabdc0ab1a8155e6055813eaaef0d9433d87b0916b1cb445a557586ce154c05d87b30cee22d29cfc367273d4eae03293aa87f300fc0c043eb87d60fe428b54438b96009c2cf9443260a135426593332729510e01388951126497c96793950f0b12fca9e47838f061e143dd534f807a4d3ca2153a78b364e9aab9c06503be4dea9eac1bd27a955c60319290a6634e3c9989418aadf137426d84cb1b6d55b62f28680a64b16dc992556b854a05b2ab4c00524fd112e225818caacf1a043979488aacb0b140c7556387e6195245cc05f1171558601985ad25954bb600a92ecaabf0f5caaec59f25a149be9378792aab700fca6555598e860b82aa2c6ad0bc25512aabc6ad0b5e1962aaac5e30d09554e01b8100aaa30edc974554f88c21c42aa6c59b037e17f2aa5c52d067a1e4aaa4c7ed119a1e4aaa3c1b7058a2adaaa2c5af0c2d550e39784aa929b10344a655358b7200eca9a55418dda1b42a88c0432a2154fe2ed8680aa7b014c1d1553b8c424b7aa9cc6210f6954de2dc953587e60e62a99c6f90f3954c6163895caa5f161432e552d8bc21862a95c0ab173154a6352841eaa4f16c43b78612aa4b17840d3552389320b6aa90c0ab12450b2e0fb8781041a511c401921710161eb416582268f3f14dc1a1879eaa3f02bc09f46498c92193c2cb551d87020df4256551b8aa21cdc08e84aeaa331e343138516aa2f1484a40551581fa1c042394115822a046c01055138a821e042908816aa230acca73550f86f60dfc1ff550d8c9a191c2cb550b8dea1c142cb546f8a8251bca84d2a30ab5541e130807d01b948860fb80c3244154162c3857b0e21488612983530ce24882a81c651080d540629094f0a8df0d44a3754ff8a4253c4a7ed25b0ab553ee29f94f98a4253c4a7bd25b0ab953d62af80d929e71f74442420f8a221434257420b841e0c2410554f1867202a409f54ef8846100aa76d1a11fd60edc8de54eb8c460f52a74c429097e1142a72c32d04a25392a73c5bf03010926397854f0f650916124831d048953960fb820ca9c7064c16e54dd8cf65372a70c71705b1537e0c993b1048552c638c94b085a30b440f754dd86ca1ed2a6dc6710455536690787a8a9af14cc93054d58ce2488c3d640ed887603b2a69c0ad210553461a09260a99f01ac0d154cd815e0832936c3b124da0b62a65c5bb02f9204611588110825523e077948ea99314a43c954c781ce5316366843ea98701bc0d1417b8b7605eaa60c7310f6552fea5b88cf028152f640487cd028152ee405822aa8df1504a3754b983ee095410654b78c8214a43ca48798a5221e2a5ac61103e552ce1e683e0a96310a425e8488a95f0f2c1c183fea95b1bec3ce48a18cc6151c45054ab89f211420cfc19f25ed1f063e088708d3b151434e5493869a1ea2a45c5472925228e4669478866f0cdc372879090d721ac24444fb91421a6427d948b114552a61c1846ca94f19943d554a5850e0ae2a51c50d080952862dc839aa93f066416b549da4521e4aa4dc5330f3952662de8398a92f485c3d5549583664512430c7ed10c1524e33187aa8d3b1c643d445f58bea09bc34e5491886612b2a47c6d3057152361e68412914322843d5548b908a0f82923c5e3248d52262f483a8a90f1c6c3d654858ce21eaaa41c71b0e46393aa40c0f3027951fe3d58853082551f6219846ca8f7151ca3854798db6489aa3bd28b20c5206640c88d8a8d702bca35547586ae091a22ac4550a2d51ce39187a8a8e30d44a37c71b0f5151ae1c2946b28ce0f7aa36d46707b951ae1998523015e03e40a05469a8ce050242ad2450bb6185a408c81110a9519e42487e890d721ac46c54658bd24e82a31c84b119551862df817aa8bf0f5428b52f188e211b402292f0a8bb119432f545b808605e287ac19304813ee62da817a9f4b05ec0bc857b000a069a7d0c0712501013e0278fa500be01747d04fa5809e3ee402d8fa4809f013c028805321e951662da9457807205f2a0dc1c128355156019942924aa12caa29c5d903194e46388870b050e4e429fdc06b27f551461b387b2a89f152c3d9544d80da4a4aa25c6a50c2d4f3622693cc87170b041c59392911f1704447527b80d649eaa24c5cd0ece4b0aa23c81510060832a22c03f02f912562e08494a88700f408354418b82011c0be417f808616fc159817ea87f01041cb543d81364aa2a1dc62903fd1256023839a892312542488516a8730f9c28b54378b66223a9dcc0452771223e020888ea86b0f84a19c84910ad4c9e2e99326a86300f40585429854250a2a17c071250950b62d692d0a857177c1d654298b5605b2a13c29f158950963588616a8470f3c3165421850e0b6aa0fc6b1050150764168086a83700ac10092caa833016c1629392a82f217442c541580ca021a946c033076a05b49469304a8274ffc44a54118af649faa07c7f1112a17f2a06c039075d502e01c8086a81316d40be54078b8205faa02c1db0119500e01c8178a803019c94253ff8fe205b29fec03901092b7616e82c515b9) (q (ReplayFast.packedGroup 6 0x5bbe36996eeac8359045bd56f383924512b57c7ed2d5d5bc6054969caddf315cb129630addb16dc2d886b2add702a45ef56e98dfe165c45a86770f615b9e289850908dd5b963f4880704155b8e0fb880704115b86b70825304ae2ac2b70cabf04c22d32b6fc55324691ede2ed87b6adb7030c06c54958bd61dca27dc25d06a6199427d511fa40e037288bc5272db53eb602893928397072c88f94951f95072e7d681bf0396445aa3fc54728fd5b76293832f2db703d409e56d9a9162c5ab6bc4d51c0d5b56030806504815b4e3c394510176154c2f1964cada33f448a481b322453eb67d681b51f6d5b3e6218c492d9b03d4a7456cb8b12163c34056c985e62b7ab63c00d003e0402b62d36b006e004408056a985e25aa2b61c55102360532b60c5e10c29068e00781a2ad7f02ac09d56bd867a55e2b5dc33d24555ae62f58778ad6f49dcae656b59a5e1c6469156b3876a3f72b58c28705ad575e03195d6abd301f4af4969cac730cf42969638ad5f23343ca565facbe3f42b56d6ab039e3a0ab55ce7903a63c223dbc5dd0f6d22a63e688a8ad530c1469756a79eb6072477456a59eb6074c74656a38bd601ac0d356a18bba1d22451c33d24561fb4451569f887e145ab4ed57d240e0352b4dc86129d15a66b4981bd03763feab4bc3530d390aa61548326ad2b232c3e6959aad273f040e3911aad234444b47c1291ff122ae03181208fbb1a6c3ee88aaad1b0b6438b87acad1701bc95b568986ae0dc2b43c0632d0b01840a6444580c61112b41c06503515a061828e60acff2cd41788d30acfb0d641b8567b8fca04ea97ac1f303d6019497a53f983e607ac03293f8acf300dc15d549f8232527a47ac2ff11e959de2a294a6a46312fc918567582160532b33c6712ccd59ce0618e1aace31cdcb37c11d05b559b626e84d31c6d59ae00281a2acd301f403f8afcaccf030c1165665a5ca1ba244fc55306ce227ab31c3310f21598638d8c06acbf41640669098acbb151c3d4565b81ba59660b1807503e5595eac88e38acab02a4b2a820902c60ad415d82830e02205471c87e32b2159564018809102a1f34141959105721c0471c56538bc61d42a9cc2bb057216ec18d95390cb1591e40580bb0cc2591ab28c0bb28a219843978e4b1c36030c2a180d90fae1f6445b87e5082613d409f5575817619ccaba42bd8b760af26fbc20d0c5e18f49568df6ac1f583cabc564f8fca5642b26d235021158360b182b69c6b2f6cac88e34913f227cb0695ccac9719449565649865e55e2b23cc5717be386c0fb95b8a90b151ca425645aaf237cab21c19305b15906ad78d2cac671f941329632ac7f184435a563d82c60aea919d233156158eeac48b36ac731e4c467957cac6f140ca515635ab5e2d32b19c82106d558c6ad98b4cac5f56cc5bd562d873e1042b15c283102958a6296833d2c4a04f2b01c0c92c05589e0618253246558964679226ac4702a4ad99621a9ca587e40387e8ac3b02f49cf561baaf230c2b0cc06f034d585e25f8e36a97707dca5d95b2ac2b1c2c15d56138156584642494b2ac1f48e41b555c38a521904ae155818852560244fc1ab113e01ac9cf53698af64da2b06d3fb113e582e037814cac1307d419356079cb656bc5ee53e786420c5c9f3560586420c5c15b5603818e0082b00c28b0da157fe15b82b92bfb010c0be55fb925e24cc2cb55f994e629dc2cb55f785161bc495355f585120082af9c6ff0ee552eea5d87e2aa930cec29695492b65571e3a095c6abcf090caf38246abe30f3c1e881fea7cf49049f38326abdf09641328b4cabdb00fca0455eb977a2d3403e95c4abd334640618c06abcf01ac0d455e580fa036a453c265114d578e14583269bc755e46f155e1aaf22c2a51aca3501862552aefc3af273d577644992cf26e1576e00b8120abb31b342cb55d780c24e7aaeac82702d1574e04e81feaba35144aaa80baab9f1984ae6c5530f5d572e37488af10dd572633f8596a52b096494a55c78e76165aae2c0c301b5570e05694b2a99b1904a6652a18aa64a82ae0c7e52af156fe33e9422ab7b1cc4a2848a7866221e445388cd061a1f3c1b555bb86be0c9aadcc0c3045556de28883fea99318e4a6455b582e607caad9c52d29e156c613a86750d6956be414852d119e53c20d0c5972b5a068416c55ad8e561cd42cb484b9096202222fc28708bd56ae403820cab5302b4a8346758cea19e42cb52a58f024a92ad0c5392b41510e1da9442a6631764998554d8b9a5532946c5ad25194f561df93d4a6570ed499554a786a6529aac1c53d2b054e9e2e393a6aad716acab5555180a65542910c5472441540e29c9502a9030cd4a405449837a5122a12c5b328494f2e02b93ca88630de421847df86f21f7aad3c3392a3d51ce1a89472aaff0d0cabf557d867a55f2ad2c06726c950b6019942caa8b0774aa2545380be514a19bc525066d568e1e09340a79b00c49e654b7867652da943c49d250d4cee0dc933aa6270df4989488380ba220a1fcc5bb07f1535e1a094d6a8b30794a2c5301808e4c021d0c35b255e0e843d955a18f0e50e2acfc51d0ab9547e295951eab3b148419a84db0ab6496ca8b548f867a14b43f29219027a523c913559b8a4a03d419e813ca5ef064c97b54738a8a51caaccc3ff08061444052847501de04e2acbc72b0e6a) (ReplayFast.packedGroup 6 0x52cc61c47a7823a5ac237ac34d06d5061e0a88003067e1bd43d387d72dfa061c5ef96eb1cc207dc6eb828705e634c20c3c6f50f4e1f5cb7e833f0006061c05481f71c3a0a1c6eb41878a5a0cf43d387d70dea0cfc0018bdb17ba061c1438355056e0ae402180ef1c0e48ac4518be10fda2f243c488cd1c69061e3d38bdd0fae0bccb204185830e06143e04e358aa653243c98327175e18bcaf8853525fe4d4420347d78dea0cfc00187d717be5bac19c825303ee375c1418e352dd22f7c0fb8253069e20543c096471cc938d619c87e3100604e446582089baf0ce415b82b902c603bc71a47d78dea0cfc001877f067a1f5c054825303ee56cc3f187e9100e08240b182b705060a1c40a97032df209e46eb47d78dea0cfc0018bdd0fae0a1c15c8e0717c25be413c8e3b860a2ac2703c33d01de48ac3f1921706a65c1a3ebcbdd05e62dea3d3c6f5067e000c70396fd0fae0a1c15b82b902c603bc3d38bdf2dd60ce471d47a786aa5bf419e922b0fc61fa490b88072b7a1e9c406c0a903ee08223d3cbdb17c20d4c33296770f4e20345e847d78dea381cb7e833f00061f5c19c80a903ee3874698834f242a1e0473296fd2ca1485605483392caa03bc09c87e30fd2205440382832c1a082270ec1f701520ce4b7e877f2b661f8c3f48807041222440b18d2d056e0d3cb1547d78dea381cb7e800317be1f5c5ed4b9f89c2487a4a7d48b17791f5e1ac833d16f60cfc1b8894f1c3a092405d945117a2198438b81110fae0aec077922b0fce1f845cf8e5da46604da5cfc4c9173d1f5e1248bd103c61dec5de84b7018610ac3eb923301b538765bd834f067a2f843328e1d0516397415d80ef24561f8c3f49217114a1e9c38b87730be21a6a72ecbe103c2078c3bd87730e2e1e9c46987e5222e2f242708b9f0ea201fc2f18ffe9c3b0adca4781e311a61dcc38b87a69c0f1bd419f800306b20dc412682791c0e0a1cade82b7057257fc0b180ef0c161dcc38b87371c3a0ce40548e3b83ee38d6b7a81389c3b2f7c5f08bd1067a48ac1a985450fc6485c3d686711779381e19f86f506b20dc413c824d000659fc6ebc77f067a253c05481f72b661f8c3f488070412058c15b8283102a0d3caf48ade929f2ac41788b7a919703bcb1e48c3acce2ef2407c0610109203638b966e8deb0e845a680a90de91e5e2a8814c8deb0cfc62b96310fd21f6c5a6835906e209e4a838abe8857150c45b8863082613fc24443a198ae58d462940038006054206ad22906d502fead99656812b0d4c06194da800702fc04a80bb28a2178c330833f06b60dc412687872482154c38286f50e0e1bec369829301aa10ac40681f72e02202c1d080c32aaa08ac1148629069e05549c889a11a5a34bc0018d20874302a43c3833f06b6490438286f50e0e1e5c1d08e17255a02dc2108dd70c7a41da3cbc7870036003453b96c7246a293c05885390f2e03d450d863d205120363c3833f06b6490438286f50e0e24cc5e495fb074203d431492ad064e02dc2108baf055a18de0559022885702eca2885e30f0e0cfc1ad924106e21bec13c86732a1623e41828a7a81ab1c1437a8707067e25545a68c430742542c05485272b2230e495686730fd230c462988490c7a52ca060c2872cdd02fe04a83590e0e1bec19f86d30c6e02fc060825303ee0354215959129e238d471d84f10cca0d4c91194a6885702a4129920881ab02a4129964b2412378a060cbe117ba2f241a9852701ea135406096fd17b619944619117061208ac406880f10b6235c22884f9294d0306b258371175e093413c80ab2d7e2ac43f4807d0fb6035205fc33f052602f406080c3017e5c1412981f70856385c70e8e191c0e19941a996d70a4e03d44619590885702a419c83592c96378c3f487e7100e1f8442e820d041218bc2d392610a0614640a6810b1c32381c0a980f509aa04dc228807d00f20de421592d291871f8c3f3921710ba52ac3d54637812a0d6438286f50e0e1bec3c3833f0da60a4c4a78953169a31546218c590152149c07a959109aa1f8c3f487e7242e1f6c42e96cf08a2154427c8637029a02f44618c5304d2000c0fa830d272259843d448c386e2093413c80d500fa2afa31bc11d05e6301a04ad6ef11865bf446580a92c9e3974b3996ff116e386c33392152b09000e05483390a4e03d4ac884d50fd21f9c3ed880710ba0354106820908a2009403e80770c6e05b427f842b0fde025400156e9850e34c2b27d6ef11865c3c465d6fd0da62f7c19e9705244e232446587db0f9a036c097922aa46701fc5cf4a3581ea228a461c33f06b2230c3c492410aa65bbcb7c92af049a09e433086730d5219dc3519451111a1b1cb8880a9146a2a04b398b350b2e01f438480d51c72593c3ec4a3581520ce40fb95b30fc61fa44058807041228d4b4e8229036648ca51ad4510d8e030c51a8b172dd20c1470c571197be2ef455880c300fa5a7405280ab08062ebab87c6d32df54b4e969816cae1b154408e814c91875bbc46186d32df639949108e1aae1717a43a448c397be2f841a986d3244e230cb84d2172e0f52145de570581862ef2b81c34f06a634cab80c8030fc60ce40548de3041a18bc9564de3867256446f148d98f9a2362b7fc7d701b15bf612e825317b55beeb1295b2adf30d6c1b856f78c221aeab7ad61f0411)))) (q (q (ReplayFast.packedGroup 6 0x40cac48d32820758ec0818d3385ce5902081c6112b661f8c90b82e71a6634642a395492df618bc36981032cd31dcc33087170f4958ee001963b19a631bcad997350fc6485cb8d958919ad58ee17395e985fa34baa6ace192c4e31521c3d6d7166a14b455894f10fca20843f1880b00062b3419a95e9049a58ec1c38277157e07dcb3494d5166d59a6ade82fd166558ee126827b15de0a0437a963aabd30544b6b835f166a14b455894f10fd2201c3f180a90efe000c566833506e20c54b70852d156253c43f688cd00062b34b948ab1033e02a400192d32bd22ca458b808d15fa59a4940839f1ee557a656680f3118e57a45948b1715fa59a4940839f1f295b865588acd157e5b840fb820905fa0a5459988152b7a0d4c59b5613ac262322b9bc28f0dde10d2116d0590e2a448a114c22d061a08a2b9ac00316ca56bc668573390121f34b98c0f302715cbe3178402ae5b1fb4466923a901b0594406572b85f60c146695729a4762cca2e1c3910b851bf637e86ef21455c9e2969480ae4b1bf43bd57238d4e02eab90c3350a4e03e409e571f806e03fab8ed6bd119e5322b8dd47b19615b5eb7a80032dad5c661a8948aae2f1c5ca495715a42632c2b89c0a92d9256cab88c0a92dca56caa03c047280d5c3e3f2921924560a8c9135707806e004407f570184ee5a22b7fccd52dfe2fe2b7ac0032de95bfe5b2962719615bd617882fb18dd5ba62d8870cadaf2b341738adead8b00240088084ad6b1bf42cb56af8a5a0cf4b57957cacff0e041bd846cac6b00fc01e82b4929f253c5ed471b8e365ad4699471b8e36398c38e8e4c8e371c6c3918e488dd7445c5e446e78dd615d437355c9869a522a851c67d2b911cd62d0816c8007000c0a844fb800a040205fc3070f51000e27d80bf000658d41ab83430f0e0a1c19381f926864904b748273046a08c43cf96c52d620b64b86967f028e044cb7796d70b0e15ec39a843f09d229cc85185392bd6108483950a38f0e534428b865907d2428c83980cd1fd15bbe95f8e34add30d0cb4456d786860034a8596d38572010c15b56c5a86248a2b54c42120a513eeb1a80bf068613ec3ce85392bd602dc2109078ad03003c00280b489f7000c1ab80bf06860dc413986fb09f559feb628a76aceb006c00680b0acdb0d0c38385370f41598601a93aaac6b000c1ab80bf068609dc1b85607a9662c5aa9cc07f01b538ee1c980fd24e529f629a84070a2211d253bce3500720ad2539d66d1b5a13546e044fbacc25aa45994387ab5e2cc205fc15114e62f7c5408a7d000602fc1ae82872c6a093419f82732686067c59a84fb2dd60e1cb27968094e7054400180bf050e58d419f827704e6067c53996071c7656bc1828b3094e7000c12695392b5e000c143835d268629dc53996752c9e02a41c3c2b9070e4dac7465539850e0d749a18933125e2ac4a9c964f2bfe0adc15c85b526d65a947fd82352b3306f47e048cb815a037205fc1512c6a000c13980bf2cfe5aa459a40bf800658d41398277049a59fc5ef96eb166a0ce4a8387d90fca232c05f94f10272569c31787010a3203bc6fa82bb2882108cacc48cb86721f9440280bf0272082c38088caacff58d400182732cfe2dec56f962f01525b22b3fd635000609dc139967f2b5e0bc455856c98fd21f6ca83567f9a5a0bc4598567580fa2cc2b39c5b50b620aeab38c58d0b0a1d32b04ce5b2c1256ccb0f8890833f04640cf566f8b6e195a0bbc177057552563029494accf057c0ae8242acc35aa4b644e35856a38d40be56578b76195ab2ac1970489594633087a4ac9f0a1c37f86f103414d0e3c69342ac8f04640898020ac1b58340378240ac6b58d40a8563d867e0dc2b1ac33f2d12000aaf1c78b2bc558c601e803f057558aeb158ab104d22cc2b15c26104de2f6ab06c2470482179c0d4560981522f72af7c34329594a3e29a928eabd702a40558baea8770274a1d55e9a6ca00d4addc00f016154e603e8ab0a12b3f1c84a80cd20a538ae26a8e2aa9b714e4956864b2da5535604a8b16a98302f4b3a54ababae021aa53c7e529e1527e363861d0e154e469079373865a0daa9a8c07f2b894b4e1af9670942f285c50d8020a45338d4a2282b4a4472f7c1298c56a42b0d84a604e35856a16fc15c4e1d86be0b62408c353018619c42a383cd1021381e1af949e9bc70a1cadd4093abde024c60b4dd7812a2ef23ebce5f012a385a3eac2b70b7657fa3e0c54729a913ee03e8b3487bf07ac0f9806524e9061eaf88326812709641298b8e800705443e080932dfa061c1a180030f3e1e6c3ce862f0a06146429c8de317b62ebc05583df17c20d6c957953906e218849b980ef04fa1964b5f81730fd20adc3ed828701ba01d444f81ee87bf02ac27d4387ac12375a062c62f0c7a1e8429c8c3081272d343e08c5304d202a40c3834300060a4c3cf879b0f3a310c31785190a72564461887e90fb6201c424958507c203741ef820b2966024c0268025070e058c15b831b06e209f40d6816d0fde1f5406247c1830e0d0c001879f0f36592c31787c10fae378e19c80a904a607dc6f188a3ac3e08323ebc003030e0d0c3ce85190f3618bcb2587d70fb20d641b8824d04f257ac55847d7975e02ac42294b317791f06001818706861e7428c879b0c5e592c3cf8b4d186202a46f187e91092) (ReplayFast.packedGroup 6 0x312329c0c506ae040c1a088a10206031432980b70152314c13996a898a702a419c8b3116165784295863d0fd22124b03465386ae0d0432988a1849a0dc2329c34106ae1e1c92094db0006194c4508acd19ae09cc1a893f118dd2286054833906824ab4317830d2e660832329c3570682194c92b8b368ca70d04956862f0006194c66886cb914232c2329c0a906725cc41a085390f3a4ab4329864b0c5e0d5c3c380a906721f8c3f487e7242e1f6c403885d041a07d419386cb18a634b4b4482732db134b61ab8b312bf2396c70b8273032e151c9f882431a5a1984a434c538da60d5c1a086f911962c84079852729d2036459480bd05ce5c3456f48cb86ae495a404c3410f39200e32986df8dee1e6236ac6d50dbe15e23e9c5df0b2d1a5e37c87988597001406540c5818a054214bc35f2e19088614f82970fa60822109c3330425031608183590682088455882270442000c5b2833502060d04062878706b24904a6d8baf2af21fa43ed8b4d2bd60b2a110c103068203143c383592482536c05b95eb0d2e0882375c0c311a11a5e00183410f0e0d6492080bb28a2178c2a986732c9a14dc05d96f904f21aa4566808f01e6408a110c00302060d04062878706b24904a6d95eb044233445fc90c519460ce4168d4b92c3e547a110c35902060d04062837104fa09343c3924129b657ac05d866128a20ccc1108c532c3630c417387e90c7a301c3ed8807114a082c465820d0d2e058c03a81f50be20b42110c103018a07dc199835906820dc412687872482536c05b95eb000603cc17e81390dd61fa4ade8807113e083431794d1256214640478e8f2036084c11088d08dd7396cb228df30fd218f4ad540c582060d041ac80c51562089c5f08b4d06820d4c40195eb0a721e74b84800316ca0cd43f186eb0df20bf45ee480380062d94079833502721fa43ed82cbadfa5c1406c422784f20dc2062c33902060d04062964b01520d640018371049a09e45668abf166e57840fb878106a6084a062c103018a0b2c11387cd868259f2165d703180e0d4462c4227844e0b2a1d0c7eb02710b2e12683410006334466b8bf918de199486281f701520ce410682cb101213c43e694f0844f089c1738c06844f07dc12680a906820e8411340c582060d041ac83710152000c062880319ae0d4c5fc4803849a0c3419c8341044e0d4c62980f302721fa4403820d0c5e18f49568c30844f0ce46fb8e5e818b0934054833906820d6400180c519a2335c5fc86650f0207dc862820d288e200c4048283242e202c3e6822729e2060c278968ca18b18bc31e92ad194503161a080a90672031462c8e5f03ee37de07981390fd2201c6fb40c586b20d0405483390742314c07981390fd21f9c3ed880710ba036405e970d018a431417e8c54818b1e7406285190a6e082c15096cea18b1b4c37c8c430a4e5b3a1d0c78101520ce40fb83a085370a6c1044891912243d2699c6d3173d224619092f690270cf4b874103820605423ebc23b04fd0e1e11e943a82070e1c08187d71cc2000c17e8cd48faf1f5c698800305ce33523ebd6eb2b7a39943c0800319aa0cd45ef881318ae488c0fb8353074303cc09c82138fc61fa440a88071a65040e1c381030fae084c0018813074209e44488c5505fa2fe2448d5b30fd2201c3ed80a90676000c12988910c1a4314649807f2b8a32c2862c1f72b661fa4403833b0152094c10480032466514439d870d05420a7c82b88c7218948ce0fb82532b661fa440380a906760bf46998e6306a65b5a1d0d5b30fda23341d0825303ee582491d97348faf040c1c388130fad397601c94e69baf0b640c1822690270d6440947d7870e040c10995b30fd2201c3ed80a92b7a0cec1ac87d704f218441b8831525a6224462c8c490a8a56cc3f192172a925bec31786d32cd21ad2699c30f052a0822448c25303ee596c10447d7870e040c10995b30fd2201c3f1880b015256f41d0825303ee22443eb42138426000c5b28bdd11875cb4b93429983264ec414c94e284270d641098b4d102709cc1b882a7862a0c5c97b8299828643d2109d5bd17c2000c5b283350a5a1dfc1ac83531a6609e43088371062a5c9c96980f30fc61f9c3f68bd1242e1f8440988cd0a8a0a9c461829904250a9e2a287950c5e1ad433087ad0e2e0b6c3bc810b096e3972109d21706a6205410987ad0e2e0b6c3b9877902161b4c25b81372cb20a9a461c00316ca5c9c3f1880b11860c3c6eb48c380062d94b9387e710261fa43ed87e31016485c079861106a60cd43bf881511861b4c3b987170f5a48cc10f80da91870d4c0018b65066a0a9c0b181eb0306230a699cbe106a6000cb1d8b6482070e1c0818d32a7f30b9c5bd41038206000cb7f94d502060b9c19d8c072c5e094c0fb80a90fd2201c448820d041234b431781630c2209e49fc86b4a9ab57a408182e929a95b5e19d877f0fd656ca081c1031a6734cc5bd563bae4e1f8c90b894e9a67000c1738b648207000cb1d810318de000cad987e90fb602a44b8897504e634ccac480bb28a2334433e88b50c7609a4307965b2e2134ce1ac827306e20c5c00195b30fce1f843f487db0fc6485c0548cd72e6a0d443088cb10a8e34cc33087ad0e2e1c8c1648779198e12dc2708cbd192603d4b20c07f026d34ce0018247017a035c03f8c928207)) (q (ReplayFast.packedGroup 6 0x2cd426c9781161e2c0459d8753083644c48eb91d9233e5e2e31e82a1070a5584bc3d2e50dcd59ee30787690b5e5e04580860b0b661db40a78b352f0e59ec593853508e611b407785110866101c59680a50a7a1484a7ed4fd027559eebc08b350a362c04bc38b1d084614fc20191d9233e1564052844d2cf621f2bc4c07f1ff15e1e26084cd165a2c9cbc2c53528f95e0e89783b322515e061a0879aaeff41f42b79076a43f14bc26f921e8aaf14b42ab9259244d5cbe43e87e5243255f4aa580a52e5d5df61339372aef70cc4133863b293a4dcabbcc6fb2e995dde34c88a510fd5dd632886969cbb1a5ca28864b1cb95dce26d855eaee30d04b25576f86d25bd2bb6c5df07515dae19a813caed301aca92574986a63ef29d3d3a707860ef48b053af89564ebab5fc52b2d7d510e0299442ab7f0cbcba452578a82495aab5c1fb2b7d52161a99484aa2f00bcab5443d866a545a148c29108795d9e01291308ff3017c3fc534580d24d129fbc75727ed2b760858adca58f1824963526f8a3e49ba936c07124d95d9639b84aaa92f1504a4b855aa30713642688af8a2ab136c2628bd4a1570adc9dc82b4a11b455484690ab042e425a8aad1552306450abb1c339027d5d2619c9748a75f4ebc4fc84b913ed5d862f48750a75f13042668a4aa28305749d74fc79f8e06cc8a057418b665d02bafc7e52b355d7623082b8aeb7233c43c5759ad7a2fb2babd09501a2033c7ba575590fa1572ba9c00f000a02c2ba8c5ed0b2d577626c8ba69f0b5d447c280d3202507f60fe862ca74f459c1db91709fe357749d34fdfa34e3f5c7ef8ff09f973f2c7e183b51f895d4606780d11eed5d3e288850708e15d361a187a0a92f525c43d574b86360c4c15b4fbb8a820d3495a40e781ce04020e1c1af03863eeab56c34d25495aaeb5696aaae930cf45ca574780120a2407d8e34a7a710dc9e957458786467a468c52111a15ab60e696acae6b5aacb9a57438702164c2c48749095506de0db8fb6ae8301041cd573f8a821572b9ec32f027d469eb9e91a7076e470a7efc3b51fbd5cf61de83c3232d5cd67818e791e125cd4780573b86621bd2b9cc5bb0cb95cd6029932aae6757fc2c3870aae5b16c42da82b6ae5716cc1cd5729869a0352b8ec4d1098a38c2b8dd2590f214a8e46e826511d13ef62a092a2836f073c0e681b71f795a7e144832305165a7ab8ac15b02ba07bab84c15b2e115c461cc800b0b2d4f4e14493d2ae1f160c2c8865ca8af16eca2b552f8af654ba22ed28b08b95c3638482b688bb11bc159846c88ab117422a570982ba07a2b82d1bb23aa0ef47f457038b720e52b7fc3d917314f7603393fca28b1e2414393dc9f6f5bfc8a281d31f6d5bfe0dd81bd1f955bf626d84d109b236c2b7ac55502a15bae1968331127d2ae61298c1495432a8455c56e58a3e14746af55f5a48257d41934ab99572095c1298aa495732d041308ab8a2ab086c10a9154a30708948c156638b0e15ec38540d586620354b31511da0aa081c88e56e18372514ab6cc4db09a235d2860cfc9025e430287cd0f91f92048c8604e2f898a136c2688e2e9543099412c826b15415b5e26c83c780fe0f1aaedc00f2bb55ad62c985890e991bbe37796b4a473569c91c9372ad9f0d9c59b46978a6e1a5ab40c0af0c7a5b94ad342d1815e18f4168565982ca098c891562b8a565202b04c165190157660528406aa6716bc2db8772a9b716bc92650c58b7e1c32858d0b12a663352858c6dd21891d96856876521614ec60c993b121e9516e2dd8180a23f18243bc4df786ce56f412481208597001c165422da46a576428b40c5ad9e08b4ade96f501892cde3c4924129b508862a380c32c11084e29b846c8283084c1108140845b08b4b2c8b3700060bec66b494f8156447cabc46cb8aa24c8a116d659000658ac3658369045a2d941968df68e2b51840bd87152602516c53e422d8d960cacb2c962b069a0dac40f921706d20a0400180c5129e0594054822c8d97596400196810d963202862c6db19791b2e00186cb2e562b32365c0032e6a33546688b650682431405483392c56194c65e95910fd2201c106830d0d955b3e06280032e555aa6047902ead1b1894ae9568185f60312b34c3410ca5596e1129148acb306b4062564d851a4bdab22c3310f2558ee21c8516ac5f1ca421c84aaac3f5a049b0561b89c21c4a96bc5e925ad1cf639e84b4ac2300e49644dd781ee53a23d6c57b1bad0c3e3d68717061d583e0fb83330f715826338948cac0f539c0f755f983be1de2af5c73709c21dd2af4c5352bc3108c20255ab813e0f521f6c5350a2e0fb423a55338dc238e2086c39f00fe3f7a071c10d01c5547e19e971c807b00f407f5503851e0b6221ec43d0da15356854917d01a23fbaa43c08703d1511e1389212a8773fbc8728123221d4fe62c585910d014ac600b80090165495e2a285471c1948ae197960e9a6748ac91380ef1a650cdeb9088cf066d48ee40988d29baf15f434546538a6e54ca187c30f0506375a062c0c502a1040e3288798818b000c3298b650206031455893f904e648ce1a093f0a44718f472fd6110fd1397640188b49cb70dec1bf96752a05200e29c88029c2f07ac72e81f08ca7194c0a84df799025c546684d2d8d8e1d22629c3412e01228629594b28ca7040c1a086532e02) (q (ReplayFast.packedGroup 6 0x2d645c58b8f170e13341c291ab05424492131c263083631f46aa81652d01106e583863d18f2059420d9130960f2c1c1c28c791ab205942669132960f46a489384cd2c110b9657083890c1e16bc2da82e5160e353c573957f0d2e200c63b8d45170a350407c8165015e18f485e934f20792c1e1728ae10c1e16cc2d787690eda2cc4580869710062be45538b0715e92cc63b687690b5e16cc3078ae105ca0bd4598957f05fe2c02598cc990d2e200c6478b5b19162c1e31e8ff685cb2b841c4860f0b5e182c2da87690eda2c1c1728b3119f62b141758c6499f72cc43b687690b6a182c2d7860f07122b8458382e505ea0b8c56c4b3195c21db43b485b50c1616bc3078389160e0b9438b87370e6233ec59882f516052cc638b87690b6a16bc3078ae10eda182c1c48b0705ca1cdc3988cfb16620bd457d4b318eda1da42da860b0b5e183c1c48ae1160e0b9438b87370e622cc467dcc9b158a32441368afe9663151491d949285cb31dc17287311aa2350c922866322760a848fe42e595ce31dc1728ce4960f2c1c5988ce505e22b9a598cae70e6e0a1c6a382b7170a2cec31d91ed239e44e423e927722292c1e58382ed05fe1c5c56c87370e622bec57f8b02961b2c3439b87311b7d2c3667d872f1a0912e625c958a960f099c1368aa695ff0d342a294d92e752b861c4860f0c162b8457f82ff1a952b866c1876d0ed216d430585b30c1e0e2458391ad15c22c3417f9515097635ea586c76d0ed216d430585b30c1e0e246c18b07235a2b8439b8b0d09a65452586c2eb2f4d2b865788b0d16561cdc1768ae0961b12ec26091d716612c1e2da87691b060aec2d9860f160e2c34bc783b30782111c8968fe51f6636e40d8873711123efa896d36b00ca019c8a681b122595e3ebc78b0d960e1db42698b0d2f0b5e2c7fc4b0d8c1e182c1c48af10ed216d46c1974b057600dc17697a52f4d2c1e30785b30c161da43b68b0707660f04bd1876d0ed216d430585b30c1e0e246c1951505d65e9c3b485b50c1e360c15d8737050e0adc59d85b30b6a5e6c9fa8fe6960f1db43b485b50c1616bc2d9860f07122c345838d832a2a166417f8ab323da1904bc257a785fe2b82a8ad74b15e235cca8a808305e233bc39b8d7b09923fe4bd2c08b00c60194b5857a3a3ae13645984d838c16183c1c48d8319060bfc56757a18fca5aeabcfc535080d360e17d8d82a7cb0a8489451218b6616d489a91292f060f049d98fb49b07183c305838905ee2bc2586d57f0d2e200c3cc8533161a360c6ad8c831722352c5788d73070a05942669124961b2c3457f82f519292c368908acf16462acc5868b31099a03e40578385219a4d3c82f512185ea334465f8ff3197e0e146524b3b86260c541d8938305ad2c1e1c4860f0c16363417f8b3a871316bc30585b50ed25e04583838922420bec1788cdb27ca34daa2ac52f08d944863b687690b6a16bc3078b070712448404094552f1959668a783b3229551562da85b30c1e2c1c3b485af0712515489053c78846476a890d781278e44845d2965919314f1e1b7978105f60bc464c93c71a0536be1ec820716b90e263b687690b6a16cc3078b0707120234212d67b118a111c80081c722790e261c48b070b66182c2da87690eda5e7421248c5918a3f6a212d67b084a36ba6dccdb928fb06c47da4db9ad263f6c9c183b31fcd1096212942d1b7213140a780c4884b1cdc219846d0a5e14d4062842528fa13648ed547d85e233fa6d7cdaf010251f29f2c28727c947e628585709fef3fdc8fc579d8c1e0232890c33f2e960dc20e6c1cd038e44828afc03303625e748af87f5088e4a241c7579d82de06c4150915eaf375e0c0d8914eaf2314d4236515b8066111c1509798918b071c8944389af222c1c30785b30b6a16643b4915b011a515431d863900fa3f6c7da90010066111c1c482fb11895e66462838eaf2f44c415091e6a2b72c1c30785af0b6a5e5a89cd1390362456abcbd797011a3ff2bcbc1c722715e569c197938e6e2222bc8cb072f1f183c2da876d011a59ee89a81c71ff12c1e0a78b0689f7004427d547da85a3fe2a2ac08d285b04d47ed83b31f6304b47f383b11f552c1e3b687690b6a182c2d785b30c1e3ec458385992cf650b406284d128aa18ec0628aa7155a130429a947d155d50b61eb91ad23e25e148d686e5226a0f5c019816d0fea4a24a16978b2f1b02347fc578b876e5e2609491c907624442b3dc76d0ed216d430585af0b66183c7d88b070b322bfc598967b2f162c8c8f886e5159e0cfcba58371278a5e22bc5caff166259ec8d683d708825e1689a91f1006650a492ad255071d59ee26684c116465e145954b07960e5e2c57f967b16615e2ebc5863923da18e4a2ad1f9227246cca2a83b3239e0ec40969114af172bd4585967b89b2476621291da9fef47b422391b29fe713348d64b09a2720a848fc4b07960e2bfc57a863923da46cc89c945523f12c1e0468ff300fe3fe426984c9160e47645844ff39fe60e1426991ac9fe73fcc8d691d70c72107c8d14ff39fe60f047fb863923af2c8c264852f08da10cc5954ff7811a107c7f64ff3811a5e227d8c7690b5e5e0430785b30c1616d43b6875316762c04b3d8b0f23ae5e34046807f1f623fcc7fb978b1fad5e36bc084d309922c9c59691d98a5e51f28ebd7811602) (ReplayFast.packedGroup 6 0x12e220dc35b0f650bd62d6979885d706c499842638eda0bac13182f50836077c8ab9659076204b487b441b84c61db4a16978523590fc620d86e71fcd0bd63b6876905d6098c1f882f5285a04b409990ff263e434217ac76d0ed20bac308826307e206b41e083b308b60ec41c48fe723a607942d4844705ea00cca1487f525120e3c1eb841e88b71db43b482eb04c60fc4234845b03ca50b2234c76d0ed20bac13183f107660f048e994012001116e3b6876905d6098c1f883b308b604b4881445b8ea61db43b482eb04c60fc422385a9078206b422d8033054250a409687ef0fe63eac34488af2856079c374908921f615dc9e5445b8bba4e847da43f1a35a47c4bc281ad03ca079c89a9189006650a43f7868907e20ec48e485d92796050c85643f1a8521fbc344911111020b1402d91c9031250ac10a882e84c7098c3b683f10f8a00ec8ed812d2592443a1f8c76d04c60ec48879401025a5a3a131c37b05d6184401585dd08b650ac1f88263063e1e2c192878d1d6a559c2cb97111eca056c0ae83f31dd23bfc1258f61040e0894484426388b6098c22d85dd2ad10fc6a1b876d20fe116c1d8812d2069098e234802b0ed217741cd839907e20f9c97f826288d31294a44445ba86e0bac0d6802b0ed21db4253845b007607940f3953508d24214838903f20b2420c82682a10b56080c0b487ef0d122204964903488d3116c17581e700761db44629189025a11a2462d2c9010e0184067882fa15a04b48444469a59243ea22dc76d00561f0c022839b0732116c23483e7105e3fe4746812d0a2e051c7d5482f826a04a47a99111028e145a25dc2c12679129e0ef87c3008a0e6c1cc845b08d20f9c25d8ff91d1a04b428b84a71f5512ee09a81291ea6444428b84a7894e2072175c76d09760bac022803b0f851f167f791db077647023e1c7c31ff204cc7cf47c3826a04bc8764645ad2606eca3e42eb897600142ee876d05d649fc1c4c38923810bae25d802b0bba185c3b4876d0d561ac43228037007211cc15d82eb2f2a0bd43e281c1105d0bae25d86450056177430b86b10d5600e43b4803705761db423980050f860bd417587c5105f20bc44ec29f054243c2417cacb1546080c7fb47c5a31245dc1d9916a8f87177493f46458bba12ec002876d0836191493f86e7a33a0f048e446458056177430b86a50d623f9ca158fff1fa23e2410d83b11f56522493c87371f820914aa344bb8eda17743b4802b011a12ec32297891ff11916015876d0bba1da404684bb026a3ec22e8c12d1f5512ee30b868d08360e641eb84bb077640047f794372a6e50943528f7b1ffa3f447ff82050b46187c322889d0f8a506c0be8fb48977106c7fc91db286e5094212d07f01a6462220dc41b1ff20edc8d6441b87660eec7ed4389a3b60e740b342f5af0644d2175c1b1038259648a1426d83624522131cb9f075107369c4848e82df17649734167a34a0ecc8e0402b8c1e02342d9876d005646b43b6802b1ff21db4172978b005700ac1728ae10b6616bc2da85990ed21d4c0b3813502de40047da8033088e0a84bc3942882df16cc09a8fda82cf059c7fe83c12365059e09a863b0c723ed48008fdb088e5584019925480570b9430785b30b6a17743b6802b118a59ec1e083b31b723ed439b81b12d263f9c03981a880571db43b485af0b66059c01591ad06e62b8430785b50b32177489a91f123da054c0e081b100660a8431c86310c7646248ab816f0c065a0c3f787f523de1cdc94493b3071e472436b80558ba21eea015c16715c2183c2d985b50b321da42ee81cd0c76098c8db912927ca07040d8916b22964d6cb30860324ee5a0c84e9065236a43fc39b805500564ecc0b7919d0fde11f420685d1259e0e92131c16715c2073431d863905ca183c2d985b50b321da42ee876d0766098c39b96832f36457c88d83b100ce5694a159293160e40fc84590f300b644ec01682c5044a174c1c7923f0321098e1d98599276644848ad91d2839b0b9430785b30b5e16d42ee91b322720ecc03281a9239e1cdc9d94167af3a059c13182e5071216d43b6967b05e213246bf873719e5059e3b687690b6a16cc172826302ce1094a008b0705ea0bac0d881cd006e4efcb2c9156839b0b942d987690eda59cc63a8737199a12ec8d691f1089a43b20b3c76d0ed216d42d982e502ce16643a9826d0eda1da4172826302ce1d4ca0085b30b6a16640e69783083600dc9df81b12cb1106e2d9967308e60bd466141cda26a46b48f8803305420732136c8c52cf60f047da900100660bd40e6c6e725ca05ba0b3cae104da0e24307860b0b6a106c598828105ca2b8430785b30b5e16d42cc87690eda1d4c0b3918122d207341d981b11f9a45cc8a397932765059e0b381650c7a081c41781c71f863f3c1c787c30dcd20be67d838f193220bc8c288af0dcd33ee82781b1006a4efc89f4c9987660e3c41788af0dce45d4ad29056966309b41409122960f44a489e84472269106e570826d0712183c2d9860b0ed21db414091892326111c8b5426385ca2b841c4860f0b6616bc30585b50ed21db4abf869710061e64299826304da106c5838b3105ea328c1c2863d2346507c8b44b31899a4762583c26d05ea327c31e91e3283e463a20dc41b05ea2d8220dc41b05ea2d7220dc38505ea3fcc5b2426384c6))))) (q (q (q (ReplayFast.packedGroup 6 0x3ac410a80572796062497785c5058212a47ac4ae183ca075c0f0805d1e1206b434186891dea23140a18edc918b1e343c4805b28320b1499385c503122b847ab405d8d064b3c34481e103ae06b418f83231ab2584416b805d0b9a4cec46294190f16143c3c485131d4e018474c8ee51d523b5c256805f0ea24c9c2f18ee09d5317a41d64e999db6143c2898717058e4ce4257818b1dae085c9ec8ee0918b4cec2e688c51d4e3a6477282c7267a062c76b8217289a3b8274cc78905be3b5c02f945302de4c9c1088479265a3b82462c5cd283101760eb8323063e584416b81ad03c21a0c6ac92cf00721e2c3c48ed11d2a31d4777805d11060e8c77e84790ea2178c46288391d513a5601c93c0895312a43a84db9835a1a0c34492ef02863aca64cc78d064a0c7c3c485e319321a2a6c1c5e50d153566344831f06463bac2e68d5905b23c4416392ef267a062c02b8f031d561e24a268d051e1a19c467b4d598d1220cc76992cf1ab20ec47814d5990663b4c3c49453267a05bc10882c108f24cb478688b919f7050c755468383c2075c0f281ad0f0e20ac44986831e123bac2e693d11e1e16fc6ac8f1119f63c1c98e876b1e02499c2cf8441272a11940188ebc99f71734a2487671e024cbc67d8f0a9ab317343ae85ff265e167c7858f0119f754d47824c9982860902341c1e5035a075c0f088930d063d6a611c5e30d152cc63c6878b02b60dec2e0859695c30844345468380721e3428a878b0a1e14240ad868306fa2b842e092d70b2e17142f288bf27a22cc43b3875d1e9e4c747b34b31a53a3d74a9b8f3e95c30df43c685150f16143c284815b15c24b5c2cb85c50bca2cc478f8f230eba4a72598c59f270a17fc3ae8f6295c316ec2df8ae10b9a3bdc77d869526112b8645f93d11ebd1a0e01c878d0f122b845988c750d06084464c8eed18464c842f1939c99333cdcb7087ff106e05bc23c8f2700be1e242cf93210f8a22f4346875325823daa341c68318eb172c2e68eee8d071e343c48c750bc61a0c34693211e4d31d67b587890eba15cc346868698473bbc7768efd0eba1f12598c0390f1a1e2c0ad837b0b82165c2e285e3166222fc77b95351de12cc659888bf18464ce479795351e51308e8fd95351e852cc645f93d1160e4c741cc8f5f07e63d02570c325063e090c5708eef1e62174c94e938527a21d9c78a8f33263a3caa570cf650b964a7434993850bfa16642cd859d1e4e1d4c3498ae100be085c99387ff106e05bc23c8767160e4c741cc8c231e8210642764b079e9254d479c4ae19df61d9c98e8ef2918b4b3c344933b1df24dc477747f39e5a3c6c1db8e828923167c2ce8f20847f17640d793cb104e558202cc4190d4a02dc840823f083202dc02c8f7a838b06e402f844a80b3106405b84910d421a349af88c500b201849bb81c515c241b482590630b9606e42cf87f295c302dc0e2859b20e241342e581b90fe717f444981b900c24d540038086838b01849bb87f280b323149af8419016e124435081c500b11fce3f983b507722b823f9d05b077e1fca0e2d35f20e20ed41dc81c515c315bc82f41c580760e641cb857d0a5e3a8c83f856326ee114c28b800f07a9016620c80b70d1a01640e285a11662173458385fd202a225410187f115c12cc62d081c52096411410185cb281e2b8202cc4190d1a01648259015207a2c1c945859f20c50166346859b00b241148078b0780ae2c1a02cc59b0d1a172c02c9009200e06e401c85fd11264b3c2b792c920264e3c80240598b361a3402c904d160f06e410a844a918b4d7c20c80b709221a843468783118a41c481f85cb016e07142d085fd112a1fc4570820321052b865cc8b9b02d24b2cab083cd0a560cd4017946907b9231646283b920e123162b7907e905f080c81d47f38ade41a23c1c0650072075c04444918d52416211fc419016e1aa482c823f083202dc35286a10d52198434684910fe620bc2b780b703a2014c03a878328862c1c5708259154e23140f6928b20851e0e06885cb03a2014c1ba977f2092166caa6844b1126094c9678b9b0f0605ba583c1d100a6510c5708b9917362e141e6852b07ba535c4268ba50fda5af2570c253118a412c8218203251640da462c44b0b36420a417c4190d4a02dc84047f3877a2312248c419016e1a943f9882f0bca4a4c1d4800f000a15249548b071d36124483d83c115c24182248c56909212c1e1e183c5160e15a426f83971d2a1242583c54920be3a64570c39707324bfc48cc5bd243d20be835856f078a41a23f9c23f083202dc35286a10d1a03443f9906d289a40523f9c0d10fe6513480b47f3a08a41ac0dc80510b36112c1298259029e2e1211fc419016e49e483884190d5202dc11f81350fe508fe20c86a90d421a9405b868d105e42041de85cb00a60dd403a866101a224642cd85fd11264b3c9a3953d0f0609941018253047e15bc7c2900728864a2c806423f847e053c607491980ea4054bbf927b288651dc0f947838a8617f4449891917321e0c1e6852b291a21443f28845102e5afc1ee842926b123161dd856f20f520be0e990808fe715bc82a47c58b3e0ed498246e78b9a17fa2bbc05d09060e9225cc535277611d2225c5cd0895129e33292a4894b0cec31d926e85cb186c17285dd0c2d11a61a185332959116e07a96bb24b6) (ReplayFast.packedGroup 6 0x222c3ae85c9093206b49a68689112615dc6c1499f8eba12640d6868d1ab215cc1e18f27092a04a44cf4d5991261a249a68ae08f83013c1518499035a1f040948ee10d523b623e0c7c1111635642cd8d8382523b7a6acc75d0b9217ec44986891b064d346ac8ef89b072b84693c05111791f063ae85c90d1a222c6938ef71da23be42cd8d590bfe224c96788830f8135661de87c18f823bba693c68d11161d742e4805125de1a2444981291dc23b7c99783bd0f823b5a445c78d0f0e595a3e0c78d0f1255b22bacf2b1e323d2c2f28b308933078c02e81ad1d0639dc73a875d093215d44da8e870bca39f444587c107723a022bac1ad262a1a2444987fd10e60b1c3ae85cd00ba17ec2ba859f0b3a1c9473d8e8908fe12542308e80936b1e343c3868d0d1e595c7424499835a4c5434488930b9a01743c6878b0f12056c5988e7b0b3e1f142fd8e7d0d1a0df42cb85bb1d0a1a3c3408e86809f0a8c0f18323063e0b5c02e81ad0f161e2402789b51d0639dc73a8e8b0b9a20cc2f4868916621d443a488931cf612643a992c31d0126d65708b070bd226d2583c05106fa1e343c5878902b62cc42cb85990b7e2c1c6958d590ea212646934d599dca3d9c3b195649a4f1734028878b0a1e1e2428984af0e921d4cab285ff1daa3b8c76d8d27112934ae0948edc9a4f497cad14b078f161e245838f591e361d441e084991e8d2c1e3c58789078a0f0c7918f19043b12643a8404f8546078c191831f05ae01740d6821d1662013c3f98683160e30261de83c31e292c1e02e87c11cf9013e027878b0f122c1c6048e831cee3a2c73d82c50e92167c3a9818e981304a4583c78b0f123b747728ed71daa31d43a8874908f21d4c1d193290f89087602e821d1cee2b860948ed0843b017410e85e31d1626d60948ee4843b017402782a303c60c8c18f82d70bde08741628ee6933f04d40978edb08c63ada10ec5c503c601740d6850f0a264e4c3ff8837043a11e4256899f1dae04a473e499f80ba0e8c3e083bd1dba1fcc092849508c63b123e0c05d1d0639d41da81251cf63aa4739421d835a17149c98689112615ec0f1805d0f1a1e1c3c4874b0ea63cdc773821d04ea195c0948e831d0e3a142bbc59b0d1e17ea10ec7890e961d4c0d685c527261a2444981e3049a0174773821d0d1a04a474187c50bf639ec73f859b008e54dc74242238cc63d9210ec99f043a04a4743421d8f12089410e82230f8215dc68247c18cca1f0468d499f8aee2ffa36ccf47077a3a022bbcf5b077a3a32151c323063e0b5c02e81ad0a1e144c0ad81f10b6a0a8c36c85c50c12181c2ed85df096a3dac0278325063e090c19182d7135615dc462899f27363b424cfc789058e222c6828cff133e199477049ab864a0c7c12187891e063bbc79882c7042e267a2bbc325063e090c3c485771da23be41648483133e34ac3328d248aef1e2497782c70ffe20dc2bb8ee1133e085c769499f9816301438c8c0c8aef0b1c3c484830aee349c6958d25024a1d7c3318ec926f23d2a462cf37112f3c9c1db8e8c8db3056c191831f05ae01740f885b505461e343c5850f0a262cc42cb837d096a225c462876f0db226ac4da8f37133e0edc76a8f21090611da4cfce75058e120c4cf49b59d163cd41db8f22935739dc77783b71dd92316191831f05ae3bfc287851306fa12d43c48f6b058e26d44cf87191355225e1be86830db3143c289837d096a0c8c18f82d70f12263c4fc8a0d0e463bf41628ee48d071a0c7408f2b076e3c62341c6831cf60eec78a468387660f0473e42a38f1a1e2c28787890bba1d443a485970eda547202ec1ad03ae078402e86832c220a8ca3286d906460c7c16b8039064a1e2c28787890a2631d42568d590e961d442e083990ea6178c12188971e063bbc76b8f311e560b1434982171812301479484190982301a44bc3b91de63c1c7a58b071b061a4c2cd88968db30b7c4628b31092a118c36c8eab1dad1b6616f88c508c64c7457086d90ec63b2c0928ee28db3178c36c8ebd024a3b4a36ccc751b721a2444986d89b73360c76881251d71360e02f88811da64c9c77048c59e6e0ed479348b388ca1c2a36cc8c50bf50a8eb08868300ba07840eb81e5035a143c2898e9518ea12d46c182a31b721b6479b83b51daa3bb441982c509061d742b787fd024a139c4398ebf0e4a119435e8f208db33cd41da8f228547143c28984b5092a4c74220846305463b940928ecc85470c6419182b9063e0b5c63a86d91da23bbc75c8efb0592120c1518c6c8db31d7416386d91dc63adc76b859d05461af4459933c8db31d7441987fd10e61b642418eab824a3b0236cc2c70f0e04946948c6d0e4a1b647654d838a1e144c25a8c7506460c7c16b8d591b063cac24a8eef1dae3cd43b382c508fe04946938ec108d61dda754c5c1267d3a9e1768d8a9d331d747b54db99e520ed478b4d8387723bcc7838f4f160e017c3ae92ef0b361a5444b4d599ab20ed41dc8f189ab33cac1df8f1495c3166c2ce84911e8254d47af48c58d263d92341c1e51eb512a63c687891b0501760f2805d0d0612a4796468380ba07940d686830d12075c77a81e11e12231476e92cf0f12017c2ec9453267a05bc99393cb04220b046dc8479265a3d5a254c05d03ca06b4341868903ae3bd40f08f09118a3b743c5878915c2)) (q (ReplayFast.packedGroup 6 0x3cfcab18f5c833b1e343c38f0b2ac63c120cbc04700a62cc42f5819d0336065c3c6878b0b820dec96f83bd03aa224c96782991e223c34441937119f63b4a14cc3bd0b96224c967953d08f204bc09480d301a20a64159888f1db10aceaed81210196039475242999d224a44749405385320ef42e58053008e06b43be87f7004e510c1598f4d025e04a477188590ea61d747b3849d0ff10ace02381ad103a0acc4a4d443004e0ef42e580530efa04bc0948ec31d6e4a1c766875d10b31f1499588951126497c96782a32aba54f4291842908a20f342a19416903b16fc3c58787218a1c4c3a984410f8a494415147f785323c8409a812f02523c6475f8ed508ca1fda3e9c78b0f1217ac16a875085330ef42e58053008e07540d687d327a2224c967953d25d211e43c68789025e04a475f8ed5103a01bc072812102860a640cd8ead0d16103478f47d3835a011c4a483bd0b96014c0ea802728860a8caae8443131e224c967953d25d21f4c02381d902520f342a185230da61df442c87c924621c5c3b947d3877a172c02992cf25d20f34a9e854308f2148c220859d06ea1df43b1812910b21f243e992310d7a26aa3e9cf070fa63c124d5c0d301a20f3440d8817108621441f0948d0c3e28043dd47f98f161e243fc498f8b964f424a4c3bd0b96497c44a93d08ff317ac3a347d38ade13a23e0c78b0f125c2a2bbc3b5279915d679087611e310a8e2cf83c32695013e3c68325063e1e242f2944d04821a2a023c0471eb620c402e8319063e0c8c0f1804f0c1217742ed82d905460dc423bd2d51a020bb46a642a386460c7c16c815b0b6a0e2c2878513118a12541518eef1e6a26ac23c84ab08ee15da151c3bb06320c8c7a993791ab1013e0ad85b50716078c418804f0f1a1e2c59885971e6e0c7c1918f27076e15d416c82a3131e0b1c77f42a385462814179898e85473bf47888325063e184415182431ec6085c4a445759e4e0edc28485130aea1da43b6846d13ee3d4c2238f688aeb3c9c1db81ad0f161e243a3874908f212741608ae108d74c6c0b743a3893a1d1a1c5c78d0f160df43e940479062011c027810b035a1df41c5846b0b96014c1de8575004e167ca2187c526562254449812f24be1a24967934b25a20e8c220852308520f342a18859102e1f2443e84890ab24d347798eb91de215bc02180e5000604122bac3bd00a6172c77685751e461fe43e085728ff30ef402985cb0f12224c34492cf031a4e4c1d18211058211e49968f1f1172050c7564575a69a4b743fc446b8716011c02781ad08d63bb478a80510aea4d3434488930ff20f141d58f1891171abc44547f98b9a486c3e0d32f0d1a222c78e45759e2a0ec4791446b8716013c0d6859f078611ac3e0857524be22542ff86e718ea0ec477e4575835a013c1c5846b0f820f0c3fc8575136a3bec9e68eb8936b0f0c2cf878b0f1201440c782c1025e34f4760849d2ec11fe62cf83c3269611040278043257d1f061e1859f063e0c8c38b85c905b217fc44a889324be1a249a68eef1df601c4ad193cd1de63ae424d929088d70f0c2cf81ad0f161e1c2df846b0b9217fc44a889324be1a249a5934d08821c4c15989b488d716fc1e1859f0f1a14543c5850f0a121e1c0ad846b06fa165c96b85c50bfe225492f934b0aea1104159871288d70f0c2cf878b0f0e3bbc79a86e7112a497c9a581350882302c795438b808e013c0d6878b0f0e1e240ad87530eba1d8c7b485bf0e16431422082b32dce0ff41c5846b07864d2c41586890aea12743a58747058217142f48fad1ddd15d60978ecc88d71e3428a850f0a123c8c78a837d25ad0ff62cf8f268717013c02387530ec63da43c58787218a0acc2df870b136a0ef402996e70eba1d9c0d685cb0ea6042c3be87891d323c9c767849d07161d2a023c8310f820ff402387670ec63d32023c57510621f041fe804f1a7a03940d68ae1008e11ac2ce81351e9911ae1de81350ff203340348eae87fb34f42358e94808f06b42ba88310f8234f4570804f01ca0ef402385150a1e142428983fd026a1fe4add958687fb2cc43c3859b0b3a3a847af83fd2a5d3a562e0878b0f0e1c4c1598d3d826a04bc76147c18f823bfa4dac12f1d711f06418857516621704027878b0f0e26d42f1849d0f821184605c76b0e151f0659885c5035a3aa43e083bd1172302c9e88893268a04bc7524c0b825e3b2a4dac57510623dac1de8053117a486c2cd859d0d1a222c7af9511093120c602e8e8c8aeb2cc42e285c106f601742f881f10f1a1454287831f0a120c8c0ad85751cee39f40aa92d70bca0b647458e870eba0b1c4da8db91d0220c402e9511026639ca418ce8b0be206b43c48e890eee167435e8d35135234f42fd8275112a302c33588309b730c641918ea9092a356623082b9260115d679b85750b820dec3c685150a1e14240ad92d71dfe3dac028807f24352b8609a8ef2933f04d4795457788c23cca2bacb3107061a3444585771dde3cbc028859b0d1e3cc42f18f35117a0f1424a857508c604bc7604577966217041bd878d0a2a143c284815b25ae17942bb8f630d1e47ea2bbcb310bca0e0c2bb8f5d1df2166c02888bd078a15d475487c1825e3b222bbc68f026a3d247548499825e3b1a151c7892d95013e15181e3009e126469582a3009e12643e08ae1133e) (q (ReplayFast.packedGroup 6 0x3c1c2f5888b0c064ea47a48f4b1fe23aba0c7c7630b3a172c3be93d1112a224c92f8689259e15dc2918ec31d02063c9fa8ef2831f017c419818f02de3b6c16084792ae112663fc8197093206f4b5286931dfd12663fc83fd0ec63c9c2b7859d0b961b4c0458191008e1df43c38789064617fc5808b0315fa2254449851f2e923ef492f92cf15760d442f7852315b2010c746819f010d0ff63fc83fd01160644023877d0eba2254449925f0d124b3c7a984991e4219542918e89281a3b8c44088311df5148e2e58027269604a4a9e955125a210a42a183cd0a46219a24cc08b0322011c0ad85bf0bf2126479192cf0d121e343c5878911da2c0c2cb85eb0bc63bb478f92eb0ce2514a24cc04702fe16fc0c8878b0f0e220c3858441272a0a8c018849891071dac7b5475d9ea6172c0c880470f161e1c7b485bf02fe17e42ff87530e1611047938ecf00624e544158689025e3a34a068ee7110220c477f45f98116011c0e981bd0bf2011c0bf86931d1639cc94381251ce91a4e02388308cab074c0de8e890f063bea2fcc08d1ced12660468e7281171fe4793808b0d26167c34685d503221d7424c81d30bf2224c96788830caa3a32349c1910baa1a349908893259e220c2cf84990d264dc4773885982863ad232ac047281a1952349c0471eca3b9c77f86a9281a49ec7898e8d01a23ad232ac8311da1126602f88bc838b3a144458e788117022c0cb81910f1a1e247ad8f651e4e167c32a8f6109321a4c78986950d0e1a0410885e7038a3bfa349c6551ec21e24922859f0322011c34994451d460f64aae882b24be4b3c44a8883260a3b9c42c88c52d163bfa462c1bf075e3a3242cc78d0f16003401c92df1d1a06fc77f4693808e008c0be46558b3e0644023878d0f0e1e24aad85bb111619547518f1307ae00b4968882b0d12033c75a927b0d0e3bfc10896e081171fe404586930d1e223c789408b8ff2064404584991b8d022e0cb871701161dca2f7cf691e4e15dc767408b8ea60e740cb808b0af61fe438b86610bde17540c880470f1a1e1c369817f1e4e3b3c2cf80310bf22254449925f259e4b4444183d71dce19540378f6107b23a8c9b296a512923a32418c03927791fe60cb8f5a8117065c3c6878b02b620c42cb92ed0ff23d6c0c8849911fa022a24cc7171d31022e023817f032e0e740458859118a222c24c408b801a022a462c047120d1fe6023815b0f161e342cb800d25da065c1ce81910ff23d6c47e88c50116241e742888b10b123160c888c511fb1a3c4ff48c5808e0e740cb87f900ea2164447c88b1ec121663c496ab11fa241c34986632e6920c60cb85bb10623d843478f5a9063065c2df87f903221c5c3b98dc68ff33d6c3aa8f688db306ec9a645c1808e1e2c3c3817f2dce1c2a0cecf271ea64d047b441978b821b640ce86b1032e107a0cec0470b6a06740c8878d064a1e2c18f815b00fa23b42cb8f130bc2090c3418efe8db3011c2da819d1ec91a0e10b8aba8b83011c0468e8c832317040c8928b0db106762ed944a832f067402385150a12222caf68406832317040c88197092a23120cec0470a2a1424200955b07fd065e2e08191118a06740cb804702fe17040c88b3126f217743fc83f50d061dd430d47f98ff23ca20cec197008e067430d95ed0d051fe673f83bb1e711b660c888c48d07011c28a8509288210043558406833b065c2e08191008e1424289819d280e4db4341419d86320c8c38082b8832f06742e08191008e0c6419187f31d063cb4a0384950776065c36c47f7981239f41da8e7a833b06442e0804706320c8c3fb8e7d07720ed4740819d1cf51fde0c8804706320c8c1e183bd078a3c54795819d833a501a2e2ce7f077a3ca22e0c047011906460c88579808e510479343a7858e2b8a0c8c37d0f1a0c9428a878b0a1e0c7c28487890646056c1b9821d0b3e0f0c2bc829925ae165c2e285e50b82012c038806d00ce0e9c73a82e1049639c473b8e8b1d0e0b341128155180a300460681910cd21c7c9bf45c1843a0f0c746804727f915e610e83bf0786011c2b993dd1cfd15ce2df85bb0af6167c1b9831f06460eb4a08804b00e201cc0338e751cee3a047428e891ce217340278e870c3e08942b98e8b05ae01722b9c1550d7a0b342bc880103210ace023808a843b3d6c0ecc15b0b6a0e2a027c78d0f12179402781758d521a0202ec78b0f1217a410e40539112548c9c14047808e49e40ba8053008e076402e8e7d1e5a0f141e18f2b1b723c520bac0531e6e056c023829902e605d42df85bb0bda1704159883103aa07640d685090a261fe47848f0f1e1620743fb8572903b1e343c4868d0d1e1a0478647f982b6011c14c817302ea16fc2dd85ed0b820acc41881ad0f1a1e2440e888f0ff22162447c04703b220c40ad82990b7e0acc2f6817502e6207469548598ae604a477145738ec615cc44a925f05464f340948441011e3ada40ec5090a261fde941846d0fed1fe634686950d261a047ae47f78e9e34f22e0c2b31062014c0238f150bda04a409a8ed525063c62159c83100a6011c0ad85c1053236e44cf42998f1a1e2c1be975080a701740298e8c833b12540cbc4632eb9014e029804703b23d6a029c04703aa06b43c6878b0b960ef4029837b0b822cc496f85eb032e3a643c68787265e15cc346819d253a) (ReplayFast.packedGroup 6 0xbd601982f484270dec1c0821287e30dec1be83f08cab0efc7f045c186fe0e042e046038c2209d435a45c786fa0e04bb24499a22e0ce44a04389871a1264341838907fa0df47a983b31e6d0e261be837f06f60e041c485c18ada15e62b385168983209ca144499871a0df41bd84c102ce15e426085c109820e3400a849926c2171c2f7c3b71fdd171e260837d2381164e1e196b2893313041c6801f002a00341bd801b09320e1450b84030c5e195224cc4c10b1e16242c085930932171c3f688cd0bdd171e26096bd093117061bd855f10fa1f9490c85c12afa552c052862f080656cc4914579898215e2266c3b31fb913063c284c1099a180c53d45238a465aea266c4c1099a12cc1c6837d003e00341bd829301fe3e7c86c83b721a116762a29716899b13342608a4f0b3a1c0407989748b3b03bc2c785890b02007c00a800d0b260dec1c0801b08ea14d450b95fb09af5d6cad344c1899a0dec20e84c110fa1f9490c96bb2afa489caa580ef014a1b4c3178a7d2b6624aa260c38d0a5a157c2ae84b709ae130429d85410b3a295c52585c714c11e1600a800d010d1df643e855e8d27055c0ac87b8899b0e3434984cd0b36157a3aec33f2e011a4e19b84b28d0715bc2b2856b1e8a48d232ad6952a95180e46184b28bf30cfc2f8c287291d17be43c95fa8b3b0dec1c09273092216722e3c37d0702550a2e0c7e5243255f41ec954a895312a453845bf815651b22cec5352cfd166ebaf887c87fb15e42b683fc8af30dec8d245778fce21742274499949e286c29a84988967000c4ba44a9aa3a0df408e9742871b0e344fd84b30a5a0df41c084a90abe157429d853d0a8227e450684ab0e5e136c50244a989660cf41bd887d0fca4864b5d922701de1b4c23984a88aeb13444fb4523919e552a1c6c4b306f60e0429189ed0a620e344fb846d24e6124636980ef2c510e36298849907fa12447a9838c8a4712cc19e800d06f6006c1eb80ab2af202cc3f688cd244e1b4c29189f720ca124483f452386f60e04a2a44b3867a003400d84b7096627b429180b3015655e43f2887d2b1627ec2b790788ad31e242a592348a4712dc25989ed0a460cf429689f90ad227ec2ad8573ab8221f2291c57313f215a429145738a8627c22b4c4df09c627dc51a8a04896712cc2b4856f0a4515a624c85310a4727ec29f89f0896714b429184b30ade27ec2ad85570ad221f429a87e513ee1134b5d45698a5a0dec1c0855b0aae21f436987e52d7603bc226847513ed12ce25985238a5a0dec24c853113f65cbc2ad44b3896627ec2b483fc89670cf41bd855f0aae21f436987e524325aecabe954b01de02943178a7d0953445c4fb449986fe0deca8784010c5e0294b1c4491888e1124b1443fd86f63c9c1c6c56724690ace226838e843b178c351934883b344c4bb3942883a31ac430d41cf858e085c0c541c581ea2b2a0dfd3a71f9506e619d863b0a3e1e4a0cec03b110d0646237949908e1063e2a5842282ff00cc9ca40478a662022013c0472882009a0bac7330955022e3b38f5a80a708442544027831e0874013808b1e6e06e47464027831e009c7a2817f0b3605d402785f10322011c18f832303a606fc941805305ae3b8477c8ad905922c1a0bac0271e8a06740ba81351e9506fe2f685e91df2349c7b141758f1a1e242f28174833b009c7a28047033a17342e481351de63d3c09492771db506762f880752d5605fc2cd8191033a497c44a85fd265e1a5440e85e9230d06761be81910f1a1e2c0ad81351e9617942cb85bf0339009e7a281bf02fe064402387871d1a071492f81d3160215e4013955d0c822a9a0e2c5c70d1e166c0c8889503a617f20dfc08b1e6e06e601c80670565065e09a8f52831f022c79b417f81163cdc02381d902fe3d54aad888b1d363c2406993dd1d0505fe1be878d0f16056c0bf85e50b2e16ec7b0404fa4f2013a0bfc88f02fe49e4023818f1dd606fc9ee81c4831f011c0dc81d127ba39da0bfc18f1e26011c0bf8f5d2ab6515c74f80d31d0d05fe0c88047270a225492f817f032e009c0168e852b4a3a720cbc17f0b3e06440239395032e05f42bd85bf1ebe12cc7a492831b0615ca0cbc04301ea3b1a0bfc191008e532c0bf80232abd063e0c88047064a0c7c0ad8f1d1e3e3c042dd82991dda090c341417f8f1a1e1cb9c408b9e8a0644023808b096e073c3fc85cb031e05fc1fe8753032e510c961838d112639cc96780390b9612620cbc18f0116011c0bf8ebf032e049c76a4197831e022c023817f1d7e50340988e7a831f1fe42e581cf011612dc0c88491032e15d42ff8893259e4e3c76a8523031e1e1473d4523896e144c284846d0322011c57c4499a71e0ebc75b41978ff2073c04594430b9606440cb84471d121d9c0c792c31dc6224c967938e832f1fe404584b70a26142423681cf032e011c25b87670ef62c920e7c197039e3d6a1fec5bf0b81073e0cb808b096e0ff40c880470a2a14240e981bd039e1d9cb558e7b1cee071444584990b7e05fca2296e71ce6101c737844907b2365a24cce7b096e1424289846d1d12111c0968db11cea49dc3bb43fd8116065c1fe812d031e3b721fec3fd025a022a1fec6930072011c1d781bd1da1063e01c8047075d022e0c8804701160ff43fc84991e323d3c3b1818f03a606f40e78e811de6)))) (q (q (ReplayFast.packedGroup 6 0x1264354833f2cf90f6619f93f08713146424c86a10d520ebc1ec83890a3214842a0855d10fa1f942e38a212b4e24f22e3c5190a4215042ae887d0fca567437543d994561604006801b017206044a280af20b2420c1c6c203207d0e2628c83d912ea126435283af0cc20e2425b88cf09a2131400f800d06f60e041c680ff13324a945008a6d08de0d4428185c7135d0e261ec8917071225f22b4c35125490f6628c84990d4214846068697075e0dec2b4898312ce25b42a080f509a20ff486883d921dd245e52b843c8ad312642908c0d075e15a421e80f30fda2214876855d09a214ec1094569896e15a452389830a7e24ca471c4d107f9218624c83af0b1e162434545698a8224ca28cc4991cb612a625488e2899f01fc7ed85191fcd12a61c484ce89331264b6584a9096e2904259855f10fa1f9443085690a6a14e41c48a0d13c515a64308a5d0a6e157c43e87e50ad2245cad38a112401245e49580f5240115a648b95a7137d14661da8ffa893315a4b6584a90b1e160424c851929ae2a7c32c451993f25b2c2598519095215a424c834106b6163c2c08b3728a21964b6384e9093a1084884812521bd285629f855893f35b2c2548569093218bc1a092ad096659d425b837b0abe21f43f295011246108453d4499896e28542598a010abe21f43f283890931250629f94fe920f241c54689410c7a28922b4ca612d961e2425489f90ad12a7e254856f132515a6b6584a9096e163c2c086572cea2a7c52e84b30a5e15a254fc37f06f65e7a530c5532d95292e1a5836a94831a0c2544a158ad62182504d7770abd28168d291c1076a477a4fcc37f06f60e0422b845515c11fde18394c88fe71fdc3f949f7a9ee569a09fc339040a04fa254c22309660e242548a41099f53ec4a044a9899e14e443096ca8427088c25985410a7a298410984a885a30ce416844cf84461084267499987122a7a267c22309665b2c28c878907e228144cc83891412476c91a84cf0a6e27da4ccc223096614641f88a050a9e27e426191da9327163c2c0837f06f659d420084030a72195a28cc3af0aaa007c00a836710c21464b7a95bd049237dc67d96690a72108400d800d0166007c08089931496285407a8636932714f42628d27022226644c980ab07f9349e85a90330156284267dc36710c21464b7a95bd0aa64abc124801f002a37dc20d8717029a0e244d78a6d017a198429e84c50ab2044443d842b148131d609790b6981709c406d4a8186625322506ca0d24012876a7b948093ab0df41bd89d529da0ed450dc3bd1fa927561be837b232a164c8de490b909221fa479c4d10ab2496c88b48e3871229023d8c36704911bae4b395a7121d0ebe3d886eb2dea154c00a800d00364abcac480cb273e0ebc00d801501961604006817d2cea238c49388e1121601f412b80c31ef9238e2c48015034e238c13081cb0d4a4252471c8f311c602a4061825320151bae43085190aa61ec42c08015001a0934b7a92af04ee05f495b86a7010a5a6447088f30dd6238a3d8c5550f6209e40a847b1adea1ec4ade96f9068227541f8894893ab15543d892bd09d91ec6b7c833f001a16040c0831706b616243d8861107be537433d814b048d1ec600a85890f6219ec93a96f9067e16040068181002a0034a4349758a3e147451247b186b64abc3d8854f2d6925561a083709267156447cd25b087921863c496de901b5c844308450896712cc40689d4918b1c5ca10480d818a33ec12688c5150231d44aa8c0b12ea0cd450e82792ee223e44998a1b101a02a429594bc99f723143e68a80918b1e3c4624c7586ae31d46058975066a28742c0801f001a0dc41a08a8112660604b3a852d2d7602a43f688cd01fe1e5680e90190542080c3ca4c7584ee0312606c01f001a03fa605c293096528760778a1c93ab0bdc4ea4a1d943a03cc4ba8af91189302619f94a4966314e4af74b258df62c1e1a182b895f30dec1c0870715c314dc23a4a7ba34a0f6483c4a71850e0d5416b4a5d871228944a095a714af496c2af4a4f93da02bc48e4a1d81ea293a508c0f51421285e3088772941b0e2407a8a5c92cb259491a4a01871229724fdc34d1f7925960138ee913f62804150896494030df479b837b002a0034043889693f7009c18c8323056d26ae1bf83811ed2145a4cfc6a90175263ea4688b70fc50ff607a94fc8447263c11183fd07e200341bf83810036267c2b386ab083227b428b87871412247405a8641015a3a724c7c3f1131d088e11189ab044626d629993de8d030cbc90945c18a6611262a5857084470034111801b07e217042a585710a6202cc297801f06f60e345128a5d0156417483984490202408a2e0c7890b81088e4da83f10446163c2c48681071a29049558a9e936b0fc44da42238b82163c2c4868113fe27c41118a0c936b0e3454649ab8f0e17021fec37d002a00344cf85c107fa3cdc7a98f5b010e3a3403e9442933f0fc49ef898f8a6625261c48a08920f241c50e8641126d241e31c863b124523f62a484ac919f0dec46783b3077246ba467c37d06f646741df91ca918b0e2454048bda2e20efc8b0488f8a6615242b8488b840608fa418c20710610fc63c283f091070ed48b24867840241f2418c3d9124520768d383bb078a0f048cc47f987660ee47ec42138df2084a3dcc33f2df1) (ReplayFast.packedGroup 6 0x143c2898f6b095e11fc91781eb15b9014e0c18f53004e3ba41728f1303820c6418f83710646014c3fe887303160ec47b582d90ebe175c16381cf03d61de457141cf801a009c77481c10f1a1e2c91785df08f21c9435e8f690b62165c4d3898511ce184413889a283170b947898f5300a61ffc41b87fb0fe2009c77481c11e6e073c0c58f650ae64dc442c4573804e3ba41dc83b31e8a3d6c79394372a6a3a8c0b58f608a33009c3c58789156e2ffc97a82632d41073e0c18f530a1e0c7c191851305b212acab881331d9d062e0c18c9880a7009c77481c100a63cdc2ec93cb10b1014e0138ee903820ec47b585d7058e073c0c580531ec90b96172808d03ce3d6c28c85731ea60efc9bb8f268ae7146404681e71eb6501477f82e5004e3ba418f832324ba3b3c96287ef0d1220cc77392c9001200ec79383b51e6e0b7c24d82d90241146604681e71eb6501477f851905ca009c774831906460044002806700c63cdc77383b5077222047938f530ff64cdc3f882b7258a3b3c23181048a33009c77485150632142419181ad0ae65a9c0d88ecf056a3bfc14f966100ca5514751937b1ec2101c6d78f2685cb009c77482e5035a5a9c0d88eff2cc20194aa2937b0a310b960138ee906320c8c1728eff03b64eac01b8ecf056a509a172cf45030616047ad81e70d6215d41728f6a8b03009c77485a10b9a16047a987670bfe225444987f10d124b144198ecf263e3b9a2c0c5cd004e3ba42d0878b06321e1c3c483230b023b3c15a92c50fde1fc4344889510664f443738ee71ed21d4c74c849d25f615ec3a345818a1e0c7c01b925d25925a122bac31f06461c5c16c92cc8ae706b40138ee9038e06c474693f51dfd14667938f61004e3ba428a85091d46101c10396fe898710cc26f846c896703d409d44a9867a02bca5f44a786420c5c15a448189020bf417b8af289032b0c1818ad0838b03cc0e2440d881a2c842628b1e881b134425f8b2887fb09949b941678e32524a006c1670aaa00340a843f1881a47921d7c73729c50e262a587ae87030d843da437f8aa64aba1bec26f2bc9088e1aa942082fb136c48b40b386a6129a016d0992cb6464200fc27927e100360a784b307020034bb883af005a59a40be801f0a42156443e87e506fa54841fe892a805b053c259800d0a4200b4059855d10fa1f94a7885188167053c2598381001a5dc4290802d0ab221f43f294f12a4224cc1fe86eb0f3e24aa016c4b30a821202006c14f09661484016887d0fca21ec90b8381016653c40068553128a10f448785210446249c495948b15f20c1c109c0ef027900360a7800d07020dfc2108539246900b60a784b3070200b42ae855f0a7612dc26892af04250e060a784a909650df619c95a7027a03bc50880f315f21baa1bdc3072915088e88b8307067224dc493948b128905f625b83f10ae902e613c94b4816b529c43e40b3a9e224da044d119038206c4b79401b898653fa006c00d0036264a00fc541119d006e00d878506fa0dec2f7401b801a5dc44a440158a3e1572006c37d002a00341bd80b3003e46fc8d1801b011202d200dc37b0166007c8d1837d237e006c05c81df016902e6059801f06f6468c05c91310b5a06b401691e106fa46fc00d915100be05f40f3917b042e4c9c3fd87f1283641dc8c590a7048a25320bec37b0166007c8d1837d016a46fa05cc0b3003e0df48df837b2346006ca2c80b59fda0edc05c401f8036163c2c095570f9a197200dc58f0b02007c00a800d003605f432c857304f209dca6580b50112450489889d511da293c1c4417d81660df41bd91bf234647741da80b993da2474006801b016a4be2059c02d0c5e02cc359896d106102ce317802d01661adc3e68906816718bc2c485810166185c0f180b9226102ce317814f096616242c0837d001a0e0400d82790c3202d40be978129a259a43b787690a064ebc059417d801a160413c817d226200540448683044520c648e89ed0c7a27fa28cc4db127902e6006837b0036478c05c8a7b0a3241e23e3d0791fde0334854468384ee4a6c7f781b322a515ce01686b886ff0dfc1f8814f09662474a7d89f089330d4c33880c328fd0dfe28785090b120dfc34185732a4e1262341c78706fa0dec3c287f3129115ce18c831f0d620dc21bfc50906f60dfc2b996750801171e3e387928ae71e1c2c785810cba3cf4006801b016a009c1bd91311e2e20c474b4519840e248a0e1d13103863f1a24cc96513550e2682381b520e9088e47889030c822382016c02d02cf12cc3418222805b19842e385212d5a198428c85c7005a14844df8541254a1574183857281670fc45279072805b21841c485c70a82146424c86610a424a942ae830706a221ec43e921724321e94629837d238217541bd91a5003600340599079005a14842c785810cba29748f18167098a4fdc53d8791144925d613c967c916722cc15a45efa34a17bc8e0496d8f0a27524b3d17922c60ed48b645c792ce12641d78519145614742ae887d0fca171a4b3c49909030ebc467438989320ebc2408389119f14fc523438989320ebc28c848114560e24290855d10fa1f94b2489e88b8f28acad38944890315043c083890a32148433096ad254a15744df835110f621f44c49217116e1e944e283cd0826103c40b80bd09020a5c4e843898712)) (q (ReplayFast.packedGroup 6 0x54f208fc08b1ed6047c3b98f5b004e3ba40298e8d038e3bfc0f786d90aea1fec1e187f11e4e4b149dc8ece823f022c7ad805d00d2014c74680271dd2047c0e08f37038a05740cb8299111249ac7a985b703e608e413a83c51ec23d943478dc6838b01a40138ee91d1a071c77f81ef074d07062d081c7004a0ef49828d0105ce504a0cbc15d023e022c7ad805d00d2014c74685ed05324a0c2de8ee71e4e0b241e18d00823f022c7ad805d00d2009c77480531d1a071c18c83231ed20adc1508c9718e62b441de83c5059207bc79b8f530ae63b9a045c0531d1a065c02e808b1ed61db423d408b801a017402d80271dd2014c74681c7004a1e34191851301161dbc7b494290fde1a2436c8eff02ba178496381a88117003416f805d00d2014c013878d0f160c64191847f056e325c6398977058e0b2477f8ee70bc24a0c2cb8f370b66225a034c75300d211ec7b587590ebe3da423f8f5280d31d4c013878b06321e1c3c483231eb6022c3b18e991ea63da43a4949f0af6073a02ec05d05d6003402e815d00a6009c774878d0f160c64191811f1eb617842cb80690b6216cc2d7972d03ba3da444b8f611e260a841018b5a823f014c746811f031505fe0bf816c823f009c77485a100a63a341de805d038e009416a8e99260a04d409788951ea63b3c3f8942902da3da41498465011d017616080271dd2014c74681c7004a0c7c3c483231dfe0b6416b83b11e6e4cf43fd87f1285204d47b48f5302fe12740b693750b423d6a02dc0271dd2014c74681c7004a0c7c3c4832300b60b0402e81c11dfe0b5c08f80711e6e4cf43fd87f1285204d47b48f5326ea05fc39a8f5a8383143c18f806b2c1501a60138ee900a63a340e38319064616c42d9972d1ed2225c1508ac480bb0c7c19182d900de0b6a02dc0531d1a016c037818a80b7003402580130f1a145428785091dfe016c7b580691e6e01c402e87c125ae3b9c7a9802b0ef616f41628f5b27aa3c9a034c05b1ed63bfc0138ee900a63a340e3878d0f1217640e087ff28a650641088ee700d23ad41128c231ec9070677f85d900b63dac0138ee900a63a340e380250f161e2494481351ea607047b494290fde1a24a2994191dce01a424e8eb50ea208942f18f6483831e1c3c4876b293e4cdc23d84411e4e0a8c7ad405b9dfe012c0138ee900a63a340e380250f1a1e2497787fb0ffe1fc441b94291ed2070403480711d6a3cdc02d88b90aea3d947a281ef0d4a54fa0e0c0531d1a062e0948ee680b73a341698897266e3d4a029c0271dd20c94287831f0646144c1728f130382014c030806500ce018c75a82411dfe3cdc77382d7042a0b1428c8f6b096a120c6024053804e3ba41728f1303820c6418f85090646144c029805b05be062c1d1876d0ede0b6415b957303be4dac767847503890e8e029805b05be062c0138ee905ca3c4c0e083190a121e1c191851308fe3da415b83a32ae6077c9b58ad315a211d496d43a38f160c7c3c4832305b20b5c2ee83a288ff009c3c583190f0e0c8c23f42df804e3ba43c5878705260a847b4876f2dd1062e02d8053004e3ba41728f1303820c6418f83710f161e1c191818b05be11fe2d888b32dd10b7e23d8f6b004e0c641918f69056e0b7c0ef8eff0eb20b1c639447b8f161e24b5042df95822b0c1778ad08317016c02980271dd20b9478981c10632142419185130ede3da415b818b26d64dec7678f2708ea4dba0c5c00d0eda3dac3c683230a26077c96395311dfd016e029818b02fe016a0e7d2fb08ca0ad20bfc0271dd21e1c14982a1053e3da4767876b28b9016e7ad805303160b7c79b85cb004e3ba42d082e51e2607043c381cf00b64c747938033076a05b43fa87f1251222540bf92d10bfa22fc22083d70d1a4c947b0405b9eb6014c0c582df1e6e172c1728f131ed21d8c02d41cf9eb6014c0c582df1e6e172c1728f130ea6016a0c5cf5b00a6009c77482e51e26070418c831f06e20c8c7b58e9903161dcc98e8f27039e11ec16d847f251a3cdc2b9c5ed250511fe0138ee905260a7c767803708ca1d3a23dd31d1e4e009c7748f1303821e2c3c3847f1d9e00dc232847b05261c4c08285b701ca3d84773820305920bdc5b7447b804e11ec774447f804e3ba478981c1053e11ee94682eba4f23cda0e7cf6b004e3ba41728f1303820c6418f83231dfe07ac16c82c726d63b3c15a829f1581062e7ad8e991ed6009c77482e51e26070418f832303163bfc0f582d9074d062e7ad8f6b0b923a641728f1324f23cdc02dcf45004e3ba42d081c100b61fc444a85fb0f8a1a5479395351ec1016e0138ee9258a4974767405380a63bfc93c800d02ba3d4c0138ee905ca3c4c0e08319063e0dc43c6878b0a1e1e242898f3700b6062c0e784ab0bd649dc91682d50b2e077c3a9877b0b6e16f47ad8f611e4e080c9468b7105c62e120e7cf531e6e016c0c580271dd20b9478981c10fa63dac3af847b1b7657e457d418b9ea604b4773405b801a05743c6878b07720ecc7ad8f270bc216cc2cb40539ea6009c77482e51e2607040298ee700b63cdc9f082eb0ff61fc42b9405b801a3b9c02d82c5063e0c8c0c182d70f1a1e2c0c587c10bd2073c131802b1316165a0e7c1831ea6009c7748f1303821e347ad81eb0ef64f54473888d1e4d062e77381831ea6009c7748f130382) (q (ReplayFast.packedGroup 6 0xc064868301121f0bb44d3430185de0c044d6899b11ce1c6457f824d032d24364d882ef152d242e2a59592920f152ca6e48eb873e41ba472c4db28dd22fe1af815d02c20474aac41038a72040a455c54909be15c2440c0ef243d204e2a087aa8f2b02a409c45d789a2175a1c6c78906ce4902103d0bb203a081c861431981ea03cc4b5426d893a13b212dc8bf13ae09a4489425584aa24244a3826712ad095612a891304b624d212ac25104aa275a10dc15d02b609b489141af86b206ba10bc661005a086c10b908e835f06bc18c8370835f057c0b081af06820c9a0d7d241035e24fc296833f121a0e3449c80f7125e204c43e920312490e3649f833f0b0616543a988ab0e1a0cfc486815b2c5244f4077889c835f06bc284815b0f2a0e3482c879582b6081c1029122836705740ad90411ede06cc81c41cb83862a4c4bd86e114b1070e0e1896b0db625da0e1c6dd0dca294a0d7d241067e0ca4005801d02b6006405881c3120e03fc0d781971102239448088dd2afa14b407987ed119a1e520d7c01d001603fc0ae815b04c2225c03e8f8d035e3e3a0e1c5910b16160c0058013231e195cb8781c30d560fcc93f808702ba056c0f681cb037e23aa0e1c00b003202c419f815d02b6241cb8481c3207241040d888e512020a84b5741c3ae1205740ad81c31101241e0058013010d240e1ac83412481233e0ae8013003a058470e8120917f09941388934916b18bc39a40f7829e03da0cbc15d0016004c0ad948681ef03dc0cb88bf1169065e17b81969127162c009927e832f233c07bc0f7032e224a476d2131479065e476801d001603fc0cb80f305ee271c27289cd21da13244db48f180260064ac480ca91db257c478895d069214b447648f18a5a56f44bf834d11db1c0c486419781ee05740b080f5032e23b41af95bd117e0bdc4b7897f2dba15143f1921729c2524a476c0f701ea065c47688f10dca22d645a895c91e303dc07a819705ee25ea476d62912f60b8c4d641978882257c4ef81970a4e1b943f3885d29d22734467c8bf116a261245fc15d02c20d7c08e873705c1043629784e50ae103de086856f0016004c04388bf0b16138c93884e50b060e6c00e810501ee258c07a88ce81ef138c272858300160e6c009858b24e2021c2b780f7119e142448d80a9204523861509018919f3e5c86983b7219522fe08684e5003a002c082801312d627cc043807f0a1203cc7b680a91251043600e800b01fe043428488bf0016004c0a7808705ee03cc4db807f1ed922fe05482f7029e244a284c00b003202c2163c5332b26106432894a2832f5c844e3410d821a0584969895d032e0d0445a42c58df22e7a086c96912de162c005801324e2258c04384c90219065e00e88b300260b1409088b506b2490445f82e70a121e1c3c488b5003a002c07f815d12fe25ec09980f512d613845cf8ef30da60b1c0a7819712e122fe00e800b01fe3b3a45ac2e705da257a162c01d001622cc07f815d02be058445a82c5064e0b9c176835912bd0b1675c82c51d6d22d617388b3116a0b1c162858b0b2a0bb409980f512be25ac1ac9111248213843c487511dc922d60ae815f02c20b9c176812512be3b441ac83269167002c00e816102b60adc15a8701020122ae48686dd127d225e079890c912725ec17b89de91130c4c16b488181522372439c303015224e2430c64710c21ed4281850d24c20c5c316486186260c7493085070c59119e23f84668dd71cfc375485983264a5a41bd0952eae3e0c06990109067036ca79855c899b2074b8284cd10631fe47e9480d848e599c2ba47ff8a5603d425983850fd21f9c424885d07ba13fc22747fd931e55e23e9c543073e10523e6c5b124cd1f16a7980da8f8313142ad478582121eca3b3c6e108a11d8e39f873905311d7e262958a8eb322ac00492c88e9f02a445195008e6b0cc4a4e836a8e070cbc05496332ec51bf63f292191a651bbe07797a087b7242c1ed46eb8a9e1eba373c5330a9215c434b86f9243e130c02295368d070d0c3ce46758a9614cc3d981090f69197629380f9101919263ce85030f66490423d46178576510453e41098bc6498431081088bff1cc4aca45fd805e17f49ac889501ee4ffa2f6c06d2501175e28d855a8b9b184435c45c98a924eb2158c03f0562539a2e3c74d228a1d1a2e2c62301360f52006c00d1cb916de00695f48b5b00343774597801a591a2c7c00d2c9d162600690a28b03003437e4575801a580a2b9c00d27cd1466006957488ff0034ae3447b801a22d2225c00d2b2d0f96006953a834300340d043a7801a19d21d1c00d2b610c8e00695ac822b003408a42eb801a5432172c00d0c910b7e006950a85ab003496f42d3801a1c0a151c00d07c904260068108853300342cb4021801a008202ac37500a9073e30986190d6207a20e2d27f0b0a0f520e0d285000a4f220cbc51f0a823ef42ad83072e35062e28f85410b8d05fe01d8396823f2d840578c9e811717840ef968280d3018c9b0405d844a015c225405b8b8a3cea029c03b259100960298e8d00ba01a40458f5b00b6009479b83b1031500960138ee90b42071c01283bd260a04d444a8f530fe205fa02dc0271dd2022c7ad85a100ba01a402d80531d1a071c7b585c9023e49e479b83bd260a04a409788931dce3b3c96780e52746) (ReplayFast.packedGroup 6 0xc8e005847e85d7002c23d42e58016112a0d0c00b03410b7e00583a685a7002c1d142a380160c8a08ac00b02290a6600582ea84ab002c172421b80160b7a0d7c00b1119065e00582d2820f002c15140f980160a62010c0210017041c07c800b0435057e09381311f4503e6005819701f2057c47440f9801606ba07bc0af2c42569a06ad1a523be0f0c7f7401d8362456200cc5290e69002e005834501ee095400e827501f2093406a8019071a0bfc482438d84aa007413a80f901aa03dc126973b104a21d447588f480330cc4521838d1461004e2a484e32b25002e12a801d04ee244c13a88e90016004c00c80b10152021403e8f7a868b0954ac4801c81ef095400e827701f2277c13a8344803b03e407b801d127e53ec51e401d803a03da1b7cdf7273d03de07b80c482bb1b7489e40f781f203dc06a891313ae56bc4ef40f784aa03e42c585830016004c1b78273010a03dc30a815d12022374ad788fa85af050c16b415f81f2057a1a2c2ff120103de45980f684ab002c0098019068a124412a8913128e02c405480cb1382030c80b4255801600641b6836f029e49040588255125d12461a2801d01f2002c00c89df127e0db41b79241016209560548ea2803b15540058019016200740a8836d06de124492080ff1d460954767434581f223bc1a2852111e223b4906892491e3483449f48ef868a03e44ad88ed12950e3628f8fba868b03e406a8951125e000c1b48a3124422a0c1a2838c91db147c07c96eb049a14fc95a834b29f62422475c51f2405239e21984df095d234621984e126465e4c25646b9aaf254045da45f78d72188435d40818bee02041e448cf8192031c01085972c9922fe3088275115707c401c81ea851b0a34076407380e64a4a44bc72b051e0b6a21ac5370df21a5c32686470f3a1dc418a8605086a0a62449c02b2e49220629483cd0a0121ce2a695928ff310cca8d47a78b6216bc3cc47858012001409041b3836610f2259c53f0a7a2c52254c52709650ace29584a882cf15040b3403180620aca2e4c3bb0ff1171601396a68b2b14bc45545918d3e536a162c5370589163e26f85c88ae70d5494b44c38a5e130a0e8c1e703a1096e18e825a87df0fbc2e24141867205020c2c155030906861ae81a08a130d742c742c783062b7215ac5432c59097e19d94cc84b70c942b9421786820d6c0e5c785255d070e1ad824882c3093410b90af042a45720afc0d502a1041e12681af049a065c083415b84a6030c46840f981f2070c0a84107a54609ac1308912820314cc2b840f981f2072c2c585830c26057c0e5814f13b603e44eb8509122602a412f89b681f3053c2848101058e096c0af81cb0b06002c00e859513b6257c0ad8711020e271c07c86e12059056e0b0815f0a12040416389bb1226569c3f488490fb614ac4af81cb13b6096c29987870b22162c2ca80190f4e27041ea815b1126159c02c89b70a2e4c2c21989e50e8e273438c88ea82b7056c8988165040623a482996db04ea251a0b0c15f0a12040416389bb1226569c3f488490a56096c29992610c5e1e9a080c16102b60d0c3cf810105691e9ea5989c08203002c00e8100858f072c29985830b2a194420c82c70806553c3cc470d8686378a377c0a92e610c6621f945e82bf14240e587870632057c0b0832706be1c3218cc343003a002c07f815b10e60c0c81f902f053e25da12fc5f3210109560548896839711a407b41c38f0e240a0aec15d02b65a620d9c7e510fa1d7a06ac00b003a06cc06a84df0202070c18c84e309be072c2c185950e1643c20e1c1b301aa137c27186ee81ab06cc12a825f03860354386c303121d03560ae816102b6124418996b105b21d0c38680d5049a065c18182ff11fd1bbe2c1800b003a16540ad81012c290b761af87a68387097c12a81b30b06002c00e85950385097e4678255836603dc459831304aa24fc377832f04be48e451185492b262a2c12488ed1535097e49f824d04be065c480425581ee22cc18981b302b6092412a8943121a093417f819711b909560d980f711660c4c26b836901ee15240ad824905ba2434126825f04aa065cac988ee85bb0b74ac995af151d1c361a4834d023a26c2377c34d06922a6c45f89ac86031b4c44042dd944e135c4a141c38e1a03fc90f81c281ab14b4197836b0dde035212dc0a9015624820d9c2dd060206cc29683031272096cad78a8684b7241c05d8959147219841a581f704a253c43f1880b2b71070e0e183192c5106ce16e81b30a964854009801d11e204849cf41b385ba0da405d854b242a0c040058013003a0064058825b1bee4e7c3eb8197124602141a4891d11ce02a40d9492386d2096c005852d0026065c0428703123b05740ad96d111b9246e214865c86030c04467c30315250c0616e8a69002600742ff8121135a0c04088893f001600640588265015240c2180c36901764e7c11d88f104fd0b76467830114d224fc2a282ff05da24044d682dd0e2e0d340cb87a9049a4e42180c8cf069a0c0407b815b0a5a2434126819705fe1c0c46e425582ba057c126825527f2090a486c52d2e525cec377c6d310421bbc15d48cf86022a6c4a182ff120a02a4abe87ed119a233c4148a8e919f002c0098611010e5c52248c16102b60adc24882b48603162c2ca874706020b760ae88cf05b9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xbbc4d047b38ce6218225ac1af039a29fc2a786ef02a11046ae684330aa612d49cf41cd835e10444e9800312e628cc1b385530f661ed438b8661039a0be4531872f14f110460d7841114f2070c53180bb28a2198438b8a33039b14b43bf837906ea0ddc2a18857039a1f2c085961d082d0736296877f06f20dd41bb81cc882306bc47f86dd082123feb1281af0a5a23eea40841091cf0c0c53c48d785fa25ca434c551022a05321edc37306ee14741ed959e90cb134426d8a5490bf13442628a5f03862922429ca3b098a070c517451b86e60de428d844e90a329d4ae48a32907f151c51946eb8cee1baa41ec5090a9e10cc1b381152b9a053425ad44d096920ee29f8a3e81830d9c3a180c0903329ac0e189e0902f14fc52247f9941e29244e4854f03951f269cc855e8f6f06bc0a842178aa6085a377c537042d131e2a981ca88bb0bdc4b9441192e6000c0d7c14f10a606ba1e3c37906ee1e042a2881a835f0f1c22e814f13ce152c0d789cf13720d9c3fc89c2878f053c263845d13ba27240d7845d139e15144dc878106f20ddc20889e10a5a205c41e84c9078d10462a681af08ba273c4dc8653062610444e144c788ba0de41ba88191076151438c814f137227243db89bd098e14b424289e110ca1f243f288d50dde276492189c28ddf1174b25879f065224543778960907706bc22e814f139d2066295814f0f6f06bc22e89b9139e131c3c0837906ea0ddc2a28719271511261b98377015614ac1ee41af829e06bc22e84df139212dc22e89b906e60de429380f510a106be22e814f0f6e26f44dc81af1392134c41f41af88ba053c40c89e70a5e11240a7845d0f6e26f440c89e7035e107a3dbc14f08ba20644f3890b13b214c44dc854906e6214c4e4843300fe1ec41b389dd0be613743db886910764d7c05d485388ba26e41b9837901ea134c2938851889e217c42083c69033053c22e8819137a11743c088510a8e270a41fc45d13720dcc1bb852b01560f1c41f83dc90a314ac473481988ba053c2a488192b26276240cc45d029e270c0a7845d0a8e23fc331881910a621443e58987060e1f9446b811d0f4a1c5c88b86cb1391239e1b9837906ee02ac47d48df879e03e241dce8128723f5a40cc35110a51ede1b983752386465c2d987b70c250c0690c87e52d760c04913445d86061172370c54911cd16fe37682de88bb16fc46f84b708ba287c2728909141d117646f84b708ba153437084e309ca20ec486890f10320d9c4848a490ff228b240cc83b0a9a24245248a5f0a5a20644cb835f1205243641d854d2c96200c1898345120724245248a5f145a151420846e188ba1b8454a964b06860bdc4bc46e18dc2299c501854d120628ec54c854306ce1042370c8df096e137c37048df88ba16fc2a688df2b26287a46fc54d0b7e564c4f5890d1426237c2698a0f0866546c176899091bf16fc4f5807f11bd24362df854d2b2627ac03f84c911bf0dcc1ba892490d30dcc1ba88de907724244fa445d88ba09c4176883b069a24344f7899500fe0cbc1b588230fb6210460583c7017a132414b8a2e907720ec51d8a450bfe265241dc54d1076280c4d48a9906be1fe495e8a669077153441d83670f6217fc4ce87f9131920ee2a68a0b13660d7c3fc8a6f09c6047439b86cb12411fe62a1841088bb2a244fe87f909ca11723fcc869152227f451b85470a9a117417689a506be10443fc8a6488230de41ba837709920f1c41d88b710c61044a60848692531e1c925869690d327f41bc8375146e51443d8871714ca13242a18485078e210443448df9fd246ec9e1919e908f0ea4940857b000a0e6222eca5109a6211a0d7d4510e7e02ec339873901f2152ca6e92bd113e1e241eb852f0866145c9548007002e52ac22e846f035e487a22ec52f0d4a1aa41eb80ff08ba56d40448059015e237a493c3990985248e1d49489124524967fc91ad27864722456c8ad0dd1248e33b8388878f0dcc1ba83c6908f2424528483f907e211a40cc78106f20ddc2a2881928e5248652f84d312112476138922a92270d94248490f9212296a486c34d10a51b864848a548cbb1b8432e490986e60de42bbc52701ea15dcb6e4905850e4b4a429d48b10a623fa481c52d069a1c0c3bf837906ee151440b88d30d3a24ea480c7e52d7923fe2a3837506ee198c20745bf86e60ddcb24852b0b7d23eea1983dc91eb30244d9401984e20062478c6392a950d861b0849091df1544a4848ed867e4b8a474c38d02992376064814c8b5b3fec0dd915889eb0a1c58344998b5a13d424c458b8b16496cb1548cf8a525cfa459c37706f2205a446c35d29bd212e19e926e904b0b9c1768c848f4314cc3d04811a162334c71b86e51cc11d8e1ae827329bd19d61aa827325ee538c0c983210e2e594412145ad86a619c49524597ab36134452b458b8a3a5cfa2c4c1f704a620422c1c25303ee570c425825e83970d6c1a08539039516060998f90802b209443a85410029006631c80188aeb03cc07a8c8e854b0a94b32816c8a3307849fe400b8016233a21ac00b0869072e00581ca842f002c10b44678016119a284c00b0ec5042600581088923002c33a400d801600321c5c00b071508b6005822c88ff002c2d6447b8016165a225c00b0a110e9e00585888747002c2c0438d801615d21a2c00b0a31) (ReplayFast.packedGroup 6 0x129210fc21f0622147c5ec8bd522aa5dcc461946f10fa2d8c2fc8b78843f0c4428f835917a62f64a8f8541043e165c5d6884b10fa2f1c31787e5243210f4abe96bb244e2d8c05280ef0da60cfc22e82bb14fa0ae45bc839328820c84144856904e6198440640db8142036c24345378a8212d206dc0db0a821d7429b40db8eba333c28f8e150a7e24cc26c8dbe8143121c05080da8bd30294af44583870601fc2f983c8814317a405085828d4f2f54ad78e4e8b071cfc475887d0fca4864abe959b2d765af4913954b014a03bc369862f0b0631043538c2e8e7f383c70897732a3e28d443e8dd51c0a1f9490c957d2d76489caa580a501de1b4c31786a7abd21926276974e8b07133429f815b018623ac5e9887b2a3e199c42588b70c5e104c1e586d0899b383cad78bba814317a405084cd17ee0bf462644cd8c92230c657815b16c50286a288553255e19dc2f48359067e171c190833f28a206bc2a992af0ce61e241c393e303fe4e7c00380a10f7209e435186a70d5238d4aef96ef2532115c97f84cd1b3230846d185831739171eaf185c68c9338440ad8bd48bd302ec2a9841b0e5a17a432495af2a3e55549a486270da32eec5d688eb10fa1f94abe959b014a57a45e346499896383c0ad8bd28bd356f41ac86490bd22fdc1738c048bd30d64ade889f0c920d14305855308361cb42f4827903e20f7c01c94aa8bd317a40ad8b6305ce2de2324c33f044e19245a59713157919262f4815b16f20bc455745e99a2e0bc458a40db81b6121a25ac4db29fd036e06d85e909690a76084921704a60d4c0fb88150f561ea410481590d8a19bc14e95ca8bd3150429bc51f0aba21f43f295b3087a2d8a25acc5117b2056c70a4417896e1dea06dc35901b5087e28f88eb0aba150470a40db867e147c06d8227043e0c46a7c95af0a82394a10fcbd9169602cc5e940db867a147c3bf8417096a1504a7c855d16962abc43e887f10ea0d4c03e948f0fb64a9406d8283043e0c4225acbd92e262cba243c4b5090e17a4709853f0a6e3334290893309b236f229bd5bd1a520cfc46585368bd33954bb9887d0fca54045eb453785e22cb225ace590a8212d228dc265157112d6a7c8bd6890f313c5eb815b1c25112666382fb1651105e20b8b4b04c22af220bc25304ae2aba1edc72d07110f1e32080f686f31844234819303d6385c45f93db0c9a06021bbc009087d0dce272959281d303a41b94375869a0cb4a42825124210dce03781208617198cb564015802a5cea0d7c5e9078d04263db84b502120c2c0d784d9141506be0d7873f021214843bf83730a7e22cc43e88ea86e70c2c08484db10a50c2e0d7873f021214841bc83770efe4fbc1b983750abe21fc42096d7021214fc4f741af821214841bc83770da20c2c0d786490dde14ec9f741af86161b441ed830b0da2042429081af06f20ddc9f78f5109de070c27343db86d2042429e855f10fa211442d83db08921fe21edc41702110c2e36884b502120c2c52f80f50f92146a185c4b5021259a454c84870aa210cc40b8537096a1e1c084852106f20ddc2ad93ef2b3a21f418589810fca04f4b36870701de0f6c23a83eb1451121e25a966915320424290837906ee121c2ad93ef2b3a21f418589810fca04f438382f301de23d2368c4b502121b44b3487af09b62a623d7c6d10aa61bba39fc369096a042454e87af09b6131439f47af821220ec08485210ab621fc420837306ea5b5c503473f90322a521edc1090c5e0f6a397c5bd07291b4625a810910be2192324c53706e6202479284611ea112d608485410a420de41bb95132ea9121e084853d0a8229ba242c537032e1e6222ec7011811105e07a851a878f49c41d8806d273d0bbe39892150a160a3c987930d0cee19cc14c86df01f10a3e147954085d31e1caf7957f06861bec28285030c9a191c32482eb06361b443d786770531085e34b84e1086a193432381cd8e661ca407c4109835e04245428217039a293210bc1af042e274c47381af042e274c0848a8505de29fc29682e9143214d41978417103e20841e386fd14c5105e0d78109150a085c4e982ef14fe0bdc4b987012e760bb412689a105fe24c414388f704a20afc4a992f7001643d41f1c1f908f50bbe0d782e91432085c4e98109150a0d34177830314f25dd453a977d12610bbe0d7821713a6207c90b845d035e0ba450c821713a60424542966d0ca22142162c0ef05890ba60d782e914fe135c49842e98a5606bc10b89d306e60ddc17787e9109224c4057830307c60ba453c42ef835e569c49842e98c5e1a5a10bc1af042e2934174852d14fe59a453c800311ad0ba60d7837706f20424542878105d2206c3f181af11f50ba60d78109107e2a1210bc1af02122a140e6c78106f20ddc293800312e65c843f1883f103504260d781cd149a042453184bf035e000c0d781cd149a042453189732e4228cc17487e2839b06bc0e68a7f042e29e4b3489d30a6e57bc4b995bd05c6268210bc1af039a29fc29b8303042e274a174c54306f20dd41bb88b710c6121c085939f090a02f438b95cf082d0426a2881af0e8626843978a790e7e073453f837306ee12d4526852705de1f2c17489730686086c08489310f3614e419c862f143202bc1f193f310991f2e0d7867301890bbe0d7854f255e274c3978a790e86)) (q (ReplayFast.packedGroup 6 0x1dd2199c27106660cbc1bb92130fbd0dde3fc833384e211a419787d10a4e0bac20b870285d72f649098bba801b097c0a882d1001a5b3c1a1881704fd0036a2880bb0bc614cc2a68803001a215c39382eb26920f3ca8c8377087e4d5c929427f84fe0ccc6bd8d65105a36043318d7d171a02a46a385f30fba1cfa199c82d04be05445c680a908d231fc19980f302720a163f487db0e7e351a13fc2d104be09fc6be96cf0686219213fc2d104be05445c680a9105a11a42ff8c7f1a8e33ac1428857001a023c60a827f01e61cfc75d834f2c1e1f62168c2d108921fdc22482d104e219ec34c8dd50d0237ba34cc7f9069a247233dc25f02a20b44224867b12260d0c40b444985a2097c0a884690892097c0a882d104e20cbc34c885f08d2247420bc34d082d1a660a8825f05a217fc23488088cf720ac13f87b685a30b446bd8d5702a2097c33d8d811aca198c4168b8d0c7a569c454869890cb0bf463f4861884e50d233dc52b0156244c1948b8d1aca488cabc42d1982a355c6bd82d117190cae33d886129ba140cabb872d0e4e0cac36fc2990dbd1ff606187fc86570bac950429b900a0cac1a581f70536583a42bc0bb28a2200c42b485f9bde484c6ea48578e4e0e9a366c6cd01d610fa429ce2f09d24622428c26b04c22e32421caaf04ca2bb241dc5eb0ea120b641d882c8a37146c421484d9ca6520c692426f84de2abc1348b2a84df09bc1308bd2908b224c17547cb8b461f2a336c66d0cd21f2a421cb4b04b22e3241fd6bd24b6233a41dc26504d235ea416cb8d04e22f4a415c82b182a09c4625482b84b209746bd4819867a14b431c961329910fa61f4969e8f971f2c9ae47b7816e0a9c82c46a78a3e157492c887888bb074cacc42a7815602a45d6425f81420a9c12f814f0f6e35fa12fc2a704be35fc0508819105639444838e59069a1a9c197836b10421f9422e854d06e65b74718482b854e097c6bf8e13065e484c72c845d054e097c6bf80a10bfe0bb46944819854e313c40c834b1c26030c197836b10461f6ca9c8dbc90330a9c12f8d7e8d4f0a9c12f8d7f0d4e1ede1328bd68d4f0a9c12f8d7f1bda0284915834d0692396469485ff08bb0c0c72a444381561b42153c0a10886117400086a70f6e1ffc132973b054e0c0caa495af1cae18bc7298611083209d435d47b786c60f5c4968bd9069a1edc40f8821242e4864aa592271776168c2a3948b0f56524c334866d26ba1af43e547b785ee2d8c176973b06062de4126827104d62f545e98aaf0832216430882e50d751afe03f80d68d4f241c3db82ed06061afc2ff86a68f6f1edc2ff830317a91ede1768b788887117400080a10f6e20641a6852d0e062eb42218bba903337bc4538bd88f6f241c3db95af2a3e2eb240bc30305ee332a153d73b054d202617b82ed18d91ef62d187258dd222bc3de44438606151c29682f70efe592405583cd0fc61fa43f6963905da485c45b881b1092233431f821f29261b0c1ee92270e4a110c45647f98606395a3fbc3031c9d117600080a10fee2d2c13287f908ba1ffe41087e52b651fe6296870306920c0c60285ff18991fde12c929510461f6c296920d1776030ca9c8b9c8f97226c3e547df860638423e8ce05242638ca36ac32328a10dde1bb839a8213042436a4185821206123e5c10910d91f2608488708f7b042443747bb82121eea3dcc1090f791ede6f488a717a51cd61818dea868f14a431c920b0e6a19841a387b48003097c00047afaea64d821f0c63907c11afead78d248c6703cc07a8cba88db07dc129820c84bf053c0504001814200043d740e184a607dc12f40db8156134c3ff40018a9a1edc6c08001083203846be80db1aca11b460a8b8d2b6602a4aa487e30fd2485c3ed947b19d6351c1b1807f01ba035ca83824d040602f45769131029a43d40b883e288db48845c640e1800210643db8d810a9a21cc1b984b71ae2351cacd80f500fe1f8c3f392170fc204dc0858d65290a30548728fef06c6237492e40018f6e36046ab8d6502125af43f688cd244e1b4c05596390c6618fc3f387e10fd221243f188b7242e14b44e5877f0a8e0f34440821f07ba109c35f886f0f760e0c221882b1ae21f7c297846d000203c407084b72c824e523dbc907182a359406187b71aae10646a3807f1fde42a4aeb882d29551ede06196bd01561fa43ed80d700fe351a3d7cd7b2b5e2e3239fc07f01b91b46904957c8ab318e429494b31086212490b88c90fee522a266c56f1ff112962b791ac890f199c06187d088bb4a54b9d8c5088930bdc664441785ee333a207c2f719410a9e17f8b2e843f19b43d285d5081d0286050815081b735f44618c7e8143028472580db018a56247068c4901862f4412996f100fe36da06dc0a1018a028472680db04ee087c0018cc705ce348c1538448843f09dc46593f116520bc469140db8142392c6248003198e14b4a4087e310162f4412981f7012a3832050c4870142036cac4821f099a14fc47594f910fa2f4c8aa87e52a3e212c2cb85572d7618bc5e386d301de1924368421f8aa6106c95d80bb074e00acac495bd043e133429f84a5082e2de419f88cb05e2117220bc51f094a157447c8b62843f147c7078bd30a7e56cc05487e511c621f471685590746105a06dc0a1090e036c10f445d955e129459543118a7e) (q (ReplayFast.packedGroup 6 0x409481d904920f6417c2ec83b5036a17f24a4c6411cd5251eabe95a717d92516ad380af11451fae3f594f08843023c876429d883a0a745a294fb18550a76290829c86ef52045ae433b8bae496cac84223823a088a14ec41d2dea155414e842106760ddc0e18dfd0d0e377c33391e486ef107414e80b50a7e157443f87db02b6030c5d8825d2a72252205acba91bb602d4bb9433b86a60ddc952429d883a5bd414e833b0386377c0ad8bb68677107414e833b02b62ecc5db92bd0c6b0bcc5b9433b9bbe376c95e82f31a0d0a7620e829d128e251426884991ba6085c6ee429d883a252c2a08781128e1d4c4a284d1067653c4b7d954901521f8c3f485a30c6a201c14e494b89322ea24a4cd9529f62e624a3c94509b612646ed494586a61504a4b867129fe2ea21bbc67106ed250e6ed88e51a0d250626d84d11799240605a855e8b1724042c58b6a927f147441f8b8128de2fa2432c0c310c924f6055907e9277136c71348ed89b236aa0bbc70901fa05da20ec555083a23b249cc4d909a2307a476c0b711d912ae07d80fd00410a3614684aa926f1344705493598be30fc5aa84db128124ce05b8555084223b6055907887c3094c12e8be687a714a41f042af92420f4a154c2af055100063c7800090b30d544764601865a1802147c72b051d1f363b487cc8b530d7442c40318b5200c22fec59f0bf91bf619e86fc901b0d8c406474f86721d3a3cdc7b3068624bc10d85050f36193414c85092c0124c61a5834d186924be1a1821b0f39238e5cb84d71ac11f26b728d5f1b262e542a089f68c7f5b9431f87c90a82157443e87e50b2e238c6aa463f9abe364c6bb8b950a8218fa3e4c5971af118fe28e87c8886310c431f4251869609449b9492d97260bcc5b740ad815a094cb6d48e3ab7e569c88b8b8a8f9302bc471470586861c143cd463f8c7e1f22495c30305da2dfa494c303176524965f3863917d90f4e1e98c1904d22d021e9c25d04a62e420fec3d303f92486138825904ca2d3a3a1c1eb281607c2208c11d0e86104248ac5df095523d6b4388f4922747047f783bd23bd23a6a6781a286eb1544b1741a3852e068c474416182860dd2016c1610059243eb7e91da884b10947fc490d89b2136c61249098a422392481c60d01f10e962ec83a491ff136c2688de491f70ed47c048f782663e5a479c8f3187523d69b593fd0575027e04f94ea8c3b15fc30e48f3987e51bc60048e9852e59ac434446f886611bc474808688df00ec01b846e91d3018c033949091cf041492e428d835612b208bc117051923762ef81f08f4f1e9c85441bd8a0a140c0ba401d803a06f40e4911a803b007489b48d7a85e12aa467c06b00c207c22c0d0c1026a1602203c5030a1a101a464cfc9025a3e8a069c06128390346b2f80d11f12034c80b40d1acbe03440678f7a8247436c7f48123220922ce1e283bf1fa922be29088f28b37166c2eb48ad8df622b4592454f8a9e5372456d6d3257d22a628295b691371bfc305877a91271c242e1488189b6380243cc349123921d607a8de690e319cc284486fa41e4a52076c0ed087d21b612c8a4a90cb1984a46485f88661384a8d46cb89c21b2c1bcc4e10e660de2428c0f518f9210e0558d5c905b477c34791e2905743940978fee904b3fe440bc0cd20fd202622491108fef189cad547d18fee16b43e88cf08ff309c412c8c5a8fef16b418182f718e51f7e1768d1c8fbb0bb469d47d185fa318a36dc6db190a363c3728d748db74c1c64386db18f91ede57982f315ad16b6179882488bb11742d647a7a2fa033c83c46f38f8a157a34cd0a923ca470445c91528cf74394092910e8b27023402442a9804e0aa228dd4ed0b26286c8ca4449824a43b221fc36311d110de21c84ae882f071428b440f8af61c4c3b94379886611fc0e683912f210dde3328dd886eb04a4887433382464392175d10f02523fba169c4db09a23822168c2ed1a7d0a161768d1e820b00440028104812f38bc7158e48801b097c0a88533001a0a143288799083215342b8809705a2093428d86bb0d6e1e9c16f86f309d50b4612f8151001a0a1404b964b0686205c1684097883214cc2a685710ca21e64b2583130f0e200cbba86ed0ede1aec35982df04f60b4cba982b126c2025c0f7814d05aa0f3c36442d3880a100c1e78495263a0b540f742d1ac960d0c6b28c7f05a2592c1a18c7f01e60ca45c680a902720bec57687e90fb614cc32887991006184437682d31a8e4d4460a42d185fa35f2142c25f02a2003414288511086146c12682d104ca0c0c5ea846906f22d8c1718b7885a32144421851b049a0a9c2998d57171a359429595a70fd22124a59862f24c20d0c63f82fd05ce35f41bc8cea850b05440068285016e0b44153907885a3097c29982eb05a2103a175c25f0686498435787b685a30a9cb2487e90fb6037403f82f719210a161538d57171a0a14ad3427f8c960a8a006c2d104fe383c0068e53069a151c4168bd301520bb49b983751a4a207c4118c4b06be485c3ed949305ee037438b8cc900fa216459542d184fe054412f800d06660b4419782710ff2484c17b879f195d0b4612f815105a209fc00683330a9a09c429984691006139437c86530d2e0cbc9ef83130c960bac49483f3015210dc23980ef01fe04e43f487db01b202f40a687850546) (ReplayFast.packedGroup 6 0x2d409f81b90a4210743e0887b242e51cc68887192486250a0dccd0f121237e209fcde91a160d4429088e51bd659a46f084d1292e198c6ea40b5827e005412883410f0e150420e80b50a421f0443e87e503721bec448957e837314842c540b58a4210740dc83410f0e1f0443d887d242e1f941bb82871bc617e43348719248602d2334cde52b222eca31fd4ff168917e6b3687070c4a489415b43778f8221ec90b887d0fca0ebc38c92430c7d06e6290875f0cd221f209fc0df083a00542a081b91bd659a46f084d1027d06e62a084db027f53fc5d640158a42037c20e825104be1f0444287cf10fa13141bb80151bf6357c1a6977d1769005690c813f037200545c3413f9ab60cbc09f8bb086ef037c20e825104be1f0443d921728e621f490c83771a26343c4148b7286ef107412880df04be1f0443e87e512ee1f0443e85f92432107433481b90fca0dda334c7e50d4d00561a680152c8a1a44a4b454fa8e6044443544f58e6a13144fd87190cd10cb617b8caa84a3148406f841d0d72094419684c50f8221f43f2920129020bb407784f5195621d44998d1489eb21f43f2920101de0bb4a4096dd060627ec38b86c306861c8427a86530a9d1c86688871f92663792361cc9f075e1b0c37c8a16865b37bc2a0830305ee37ac650879f0faa37842a785d684a30cbc4b187c1110a1f3c176832d1a2a0c0c7008bb704a230d417f83e316210cb619787c1110a1f3c43e87e529025b74262830313f60bfc38f872112d60cb490c87bd176a2c3c12883e318651ef61a69497031604fc3c8861f123e1ef24b5cdff027e2eca4b1cdef1bda2eb409f84d91b3104fe1a685412566563c0c5887d0fca04fa35cc5210d7125364a687e28d731ae44b6841d01be15543e0887d0fca25ac4b8879f12c60cea4b8c6232cd214724b5c96d0f8221f43f2841d12e225ec19f87c110fa1f9443d921712ee17c4abe897d28e625aa4bec0a916e525dea788bb492e325b43e0887d0fca10744b846b9883a25b44bb86b90f8221f43f2897d29e22e1a4bec7c110fa1f9443d9217098a14f420e897d12ff53fc5db497d8f3e0d0c20e897d0d3a5a5c18391172e0230b24bec4c50a7a1074a7f8bb28d7325dc3e0887d0fca1ae44bdcd5f2b662e1a4bcc2a903f2008235cc7c110fa48643f2887b242e1ae47008e032d76489c07786d318120bcc68a46b9a4321f94a3989790d3a0c1c09e80ef0d72489c3698c092b662dca4bcc33f1bfe17c468849778f8221f43f284c50a7a5204a7f8b5c92e71f0443e87e512e3520465495b306ed25b620e80df1bde355c06f841d0a8215544b68deb12e252046508963014125c63f2887d0bae37844b7d66904bd25b62a084db28de56742ad8d0b194221f4143833f0fca523c6f6879f1bc20a9c254496bab662eda28ec51d06ed25a64319582929b218c91846cf817619ccac4945106ce1e24367832703fe574c4a6424f849e5b8a4b2c1110e4648c24b1c3592cd21becabf963d0d5a139c3bd47d586861becabf82870c9a191c3ea82a3142d2586151877292bf1b946eb495d88f610fa3e0c53d0f81256e1348b9292b3171c4aac38703fe2536aed939e928f555434285e70ae52516274907e917f0bcc67448919bc61894912960487c709d40c988bf001643d41f1889089eb1bec27a486b8e4621aa49fc0ef12671c1c27a4911860e1a72471c2fd18f510d634b84350c9a191c15148818ef20b6c16c86110c0a58623e4c2ed16e51b0e17f82f7158d0a7617b829c8cd30bdc653463580fa098437940df81be5bd2311d48118f1153e43e87e52dba0bb4684433b9ac22e1c6aa854106750cb61a6887d110a1f943e7920106d60bb40998d1316e604fc0c5429d85da319a06fc32d03860a742a780df0c4637f45db85212b5e53c40548e030fd20d043ed88cb2a0e2c42311c32d01be188c2a085210aba21f43f2887b242e53e41bb8ba9120a5c645b946238a9e037c5d894fb1bb10cb606f832d0a42188c05a92bd0a7e53e431a8bb2865b153c06f85210cd202d42a0855d10fa1f9443d921724861c5ca7c832d04460dda334c5410cd11a9ea788bb08cd337e425a8bb08c7f05f464e454f853a037c2a7863f176e53ec6ef463f8eba14842a0855d10fa1f942c5462381be2edc44085fd8a4224022c5d4f906ed1476a409591193d0ebea408ca6865b2ecc4728b7284cf18f4133830c81bf24cc06f854f0539037ebb780de842f04741d740df92660a741b180df0aaa054413b895481bf0cb42c580df053a1d7428e86230bfa1f9443e9203042d188e3ae851d0a82157443e87e52d7a25322c5c58b0a7e150410b458b8a3a157443e87e52b4e5d6449f84db2d7a2fa2196c32d0aaa05441a0829d04ee4fc2196c55502a20a7428e832d042e02ac901887d0fca251a196c51d0a82157443e87e52b4e0cb2218d3f1062a4b4a196c27707b2162a10fc6230cb1085e1968bc481bf147423c863f0f92110447182170a820f34acf86a710f621f44888b6f242e22dc3f292192a2615a41a895bf0f52087cb5d87930d8619a406f8430865b135c714430d865a48e4186894492af09d433c965492a70d34bbe4951832607ba387d36b14ed085e6b18b89042e135c6b6448189020bec387494da902569c5b5494b8fca21f4bb945fda902569c5b645d98a8254243d241b5a0d2)))) (q (q (ReplayFast.packedGroup 6 0x169e06187c51429145606194f487c31544374878d079e4a3a0c3c515030d0c263f292190612391cac88bec8613148419e859b0f262f3c31d8e40845748643f2833d2afa5aec3c980a501de18bc30b40b3aede02cc00a85a702b61264598822b2ee22e5a115c49902b608ac26d8bea84571484901887b101612640ad85d70186056c29f8be707c22f3c33388af06120c1c11545d7893259b43178be707c2199c50445a7802a14fc290815b0932480c43e87e52432169c2908bed172e0cf42cd957d2d761e4c3c88359067e2f3c05280ef0c5e1b4c11386168b4f1484901887f0fb61264061815b07c254e45d340b3816600520acc5410a42156c43e87e529fe5af434940b3aede02cc390854102b21944bb88b312cda5b64a7f8b8882b31c841eb866f0e6207dc19c83530a821e0434685212a0202a412987eb0fc61fa43f2874f02b2485c403887d0f52204c10485cf0d8a19ac2d387bb1132190cb7d87570bad19be1a9868d0a42525cba4866b0cde1504290855b10fa48643f294ff0cba0cf43c886bd0d271504290855b10fa4864a4b8781067a062c3c886930f951c865e295010fca21f430a8daa81671c84392873509b214840598da48e6b1504a7f47258e421c94398c4d917351c961a98521292e19945df47219c4609743908e290a722f140fb95010e9e1f94317887d2ef224ec2af4721ab5e2f1238fc25f0a7a5c74a7f47058b362dda37dc5410b3503ee2fc945081d74f4c07d80eb26f90ba629c87072cda10cc1f5926882cf0ba40b3411382264f4a375ce290cce39aa374c5510e021384365843306f2235c3b846cfa9f62fd2361cb5129f630ea360cb5329f630f235cd50116a11a9e2aa879f09d238bc8ed4669ab662f0232ed5011785196618187dc8c7f04fc69d4633aa022fb2318c72b2e6d188e6718499196d185626c855e8baf1b040ac85410f56175c33787248bf31d0439d82550b4511fe398930d0ee619cc33b847e8bcb448c7dc94031f4a3eda2ddd3490af649322d5c52d2ef5168e20192990722237a2c5c54f1fd115ce11c96b68a9f22cc19d451d9fd65c141dc8fdc89ef01141cc44f589ea04cc09a8f9a89eb43a40978ff4890b1214ab78e4881cb0394970415fa1f2057c859812b1f2113ce2f180f881ff001407f437786ee025a265c0f50a4e5a6a233c54512c90dde265961682cf0ddc1a180bb08ce19dc0b344bd8c4e0b520c2c18524fd06e618a8888832f1ecc0dc819689230a1cb9686152d8217742b944898c1203e2242c4c90996370214dc7e52ec604e427b829a86471bb495341978f6612140cb864d06460a62233c6eb0f350c8e19193e8885f10a425e865c82af055c0ac881487a70cc41e99463299110b61a18490883b535c02386ed05321814323864d08d209e470b82d50bd617342b7911e87b70d740c982a32a050ebe191959486170c2c1d4437f8a6624ba1adc67707b502be295863d015e397cad3433ba34247541e08fea861717b40c242bd9fbe207441841d58c125ae20c2c5e524f209120b3d4510d9e1d3209dc0b5030a00543cf841d0a42514438b8167027614f426287c1022221ec431923129fe2eaa09dc41d01be061405a879f0a42378415384d101ea295c09d4167883a037c0b382bd1a150616b7a855501be028420e85210f8221f43f289770aaa037c050841d002a059c05a82bd022214f426285210f8221ec43185530616106c38b8489085e10b4ac1835b2c7a1d4c43e92190fca0cfc149957d2d76552c913802901de168c36986e9057622c4944803105e204bc19d837f119607840ea86a70c7e3f04053818486ff23d49458fda867702d419f841d12ea2c14a7d8aa8861710740b3855501be028415e85210f8221f43f2957d05e6481215ec4c50a7a53fc5b940b582ce107406f80b5057a003205ac0b5002a154c20e80df0a421bbc047830b0f8221f43f2851c861718cc15380b7205d0af60d9829d853a31e2152c5ab054906163188184843701f412b86f2837315ec0dc4167802a107406f8167061656f419d875f10fa1f9410d92012dba03bc181871e843721f43f2852106ee086c3c483431bc60a1c5c383392b2204f46aa80ef2cda1c1c31282bd0cb10dde3d980bb28a219dc39d832305321c1219dc00d04371e241a18de306fe514431487410646086c38285bb2c090c2e0b380152b7a154c20e80df061656f4290833b0f8221f43f2862306060eba19dcca11bd6567429f8dd48617005420e80df0aaa1bbc47f84e9011e43b4128c0f301ea327a0dcc67708cd059eb7a8521083a037c12f87c110fa02d419f82870fca523c4bb40b58a42037c20e897304bd005606f841d002a37bc262853d12fd005612880b5002a107406f800d027e343c673841d0a420c2c683413f898a15041a887230a9e13cc7de4015827e059c26280b5002a1e1c128841d06be06e41a182871bc617e419d8521115a23144fd41b9883a14843e0887b10fa485c3f2862305ee0d34652948b1939059e05a801504a2107406f81b906ee1e7c29087c110f621f490b87e509ea1c640b392431aa513d66ae96dd1bc90dde29087c109ea496c31141b99ab60c0c6fc413f816a094420e80df1bd2355c290830b1ba902d606f841d04a2005405a813f037259a429087c110f621f490b87e528e63424ac88b728373037c20e8251002a) (ReplayFast.packedGroup 6 0x171c2a992af0ce603ec4aa407980f21b043618a35169253ec61b40a7868a193c2044085806a5bd4042803501471b3c59e4085802a1554bb880a72ee2028c2a8808518c2317429b8b52810b147c042890d004a4a3caf88859016a53ec47940b596aa2d444728b3e81471554bb880a3014f02841ac833f044e1b0428f833f0f8221f490c845b0be2489c369822b188e04fc60140a3aee21b041f08085810a24e429f851f0ab621f43f294fb2b362d22042c7210df630da041c551251d01de26d8b68807f1484ac2401b8a7a336400d8b66806b01dc05a8035010a051c5b484db0a422d7c5ad807f0b4d00d601a813b0aa601dc05a96f503961554957866128a21c5c05380a10a7a131405180830a3e480c061887b043610ac01f810b04f24e7c16580d309da4bf421240a7a55e19840e587890a42051c5b48b6b16be136c51a853f16c2029c1e5928e828f53eca8087e510fa185464640b580ee5dbc01a81590aa6155405a815b08f214f42628161242a106c05d87170cc2051a0b0d4ff16b1056e0ad84c70f6231fa0adc0a103862d6464195af190d056603b80350aa60d9c3c485550f620d1405d95bd0af615f4330931702a21c5c0a3c555016a072c050853d098a028c28f87c110f653fc5af8b57022210aa06ac39f2dad03464a59500806b00d403b80d116da53ec65c40d18a82126404140a3a9fe2daa041cb5f096a32d201ad76f00ee058401a80832cd2023c0ac8555084603d4872408584ba094c5b3408380ee00d43118083010a035405181f302b601942aa842301a249e4043803b1409028e98086870146075c0a340d580ee00d43118083010a03540ad81db0aaa108c0689279122505be1de91c082b701dc01a862301060214343814703dd05665b0815b1959051e2aa842322a6479411280d32151035698081e10147155421180d501a1021603b80350d0e5dbc0b085550846034426c82630abe21f490c851f23b647948f4876f0b9e479c35e80852cfa45f419482190f26187c348815919b902160d681e303ba079c8a98fef03b2209c36c4083806a01dc13e8083007e095c04240898112500c0db4085a31a07242f24083806a01dc7dc827d007e095c89181b1038e45247e880652a4900d6bb7807702c200d4bb8801480d707ac455945a807f2b240ad8aa2806b5dbc03b816106b2155401f80a10a7a131403586230a3e156c43e92190c46147c00280150aaa021411382790c220ca44559383010600dc01a803b0f221e4c369862f0ef629f427340838c2202e49808082810b05bc04293832a4a069c9f585870af652543bc871308c20234041406b807e01dcbb7816100d6050c0a382790c22233c04380a2828f155405084c5101e05e40b786452d225da40c3406b80ee00fcbb7816100d609e430880a3282a07ac01687ad0301028e3088279017207c498093830107133c068406b811a01dc0b781790aaa00fc05084c5002a5dbc0b083590c8a4e0c03581470146020cb484187a706020e2aa84e701a2133c04184631f5604947cf40d1991a126464d40a38c161814a9281a52ea6225c07c82552c6e1ac435293f1062e508a035c14d298606ac037961908f60b3ca9285870af652541e888810b8a1154389403f80d60b2c14b80052ede01dc0b080a304f2184401f80390e860f7c2c3857b292a586c0ea403f84f202e401f80d081475dbc03b816106b2068c0b78085811a19147dc845c80d702140a185512ede01dc0b0835900d6089c13c8611119e0c549698087030d01ae407817902de1914a6788d12d465da403581a7112e103a042c0df2ede01dc0b0835910d20f442a8814d02360a5c0428227062e028c9b081878c2209e405c81f129ce525493a40858aa2053408d829700ee23a40bc80850c8a05be564849915a9058663d8499191103c658e94791625038e4a69116816705ccb864077816601dcb7a40a7814e213c50a40a78186104a03bc077027501e6a2880bb0ce6142432785e3067e154c1b38371133e061a03bd4510aa6072c14487890176058432195550c4e59c49478789067e0d9c05d95550c520c9c14182890c8659c423c86612cfa093413e81ad0a4208744a0855f10f621fc40588b70fb6199c29f80c30b4e1454a9c82290826105403b8079014e055427f846b02de20d43dc80f101c508762fe815b05a505860b080fb817619cc19f8789050e007c42c83d9070e4f8c0ff899f273e03ec1b74161867e59f419f828928a202ec33984fd0bc6154c0e5824d043a267cb918279030e058227ec5e306ce25620c3c789251e1ce428483d10b461c24b1880b082c3227c05d85550a420584169866729fe13f429e8283030e0282333cbc1178628d45dc44fd83ee53fc19c9501015213f43f487eb100e0d3c1048adb02c600720b0c53f018620cc0b090a88c87251c31488588c2f2f8c5f28a351795061e2a983670f120c9c0c383870c524a3c9cf81ff06df001cb774289827615540e18553083602ec1b3963d043a55fc38b9215067e1e24204955504fa18a431383270512185c38095e9057e5d4c97e836e8c2f02ec33085550142148429e84c50c2e0444a7f87051701185e29e84c50f8221ec4319583085653fc5dc442b818610aa204c3672c7a02ec0e1855308361cb495d833f044e0d1444d899f09ce5d1c2d1975308120dba2ebc8bf1ad5)) (q (ReplayFast.packedGroup 6 0x176c12d401d809a2cc4149803506c615540a8833f06e2007403780bd0296050c11b8231007e028c47a8645055215540b740a3809a0a4c01a83630dfe1da43b780a30962097c26281a481470cfc1c59401064e0aac322406f803a15540a8833f009a2cc4149803506c601bc3cb825f098a157c43e80a310aa0324190824b027e06a400284fb28120aea064d72d2bfd028e36980de80df00742aa8151067e0a4c01a8363014603240b38321049604fc03781a88193215400e40a3803a0a4c01a855502a20cfc0268b310ede2154051825f098a06c2051c3630236028c125813f0351028e3b787690de21bfc19081fb04b65bbcb1a966f0bbe4d9c0de95e0812f061c589401d852600d41b1855502a20cfc1b8804d1662025c05e80c9046e00fc00e851902c1025e149803506c615540a8833f009a2cc4097814d0f2e14ec0518773248e0344aff8097051620ea051c04d1662097c2908293006a0d8c36986ff0de206ec04b81c70ea2028a0e3c6d304be14842f580a38ef212dc2ad80df10f9025e14980350aaa092c19080a3012e10343be41bb8aaa594c273877881e30294078412f8aaa054419f804d052600d41b1812f0ef61dcc24e92770f0a5bbc190828b2ca6092a097c293006a0d8c2aa8151067e0dc4097822f0aaa06ec156808d02df108c415412f811a0134369855502a22cc4149803508ba04bc20684b30aae1c7c55a412f88ba0d8c8c1845d0aaa108c7f791db23be04bc24d816f0d3104be19f8371046606ec156812f21c906ee012832682cf5b4cb77413f90aa178412540fb82e259e206fc53d061204fc29087c110fa216c3f2950101bd03c629081670f8100fe01f818729f6165c55a403f963200fc555404d8aaa0a4c01a804d02f209dc0a840cd83f6091a063c1730b85013609d80f10aaa06ec0a88179052600d406682310192031c026847906c60cfc2628f5301f616dc88880fd089103c6066804d08f2052c2aa84e91c5e3d4c0bc8293006a08c405e836302a20cfc139832701e214e495683e90d4d0336066813a82b71174a048644819b05e40268479052600d41b18555019a02eca2882330cfe171c19f8150819b0a4c01a8555019a04660ad8150819b05e40268293006a0d8c2aa80cd029a1434287811902a206de143833f046a29c208cc1190f3e13140db80a502ce157a0dbc5552bd218bc262855f10fa4864aa584c50abe21fc452887d0fca21ec90b863328e618fc57285f51a6d046623c855509d238bc9e340cd836e071c08c828702f20134149803506c615540a8833f0922131438780cd24524d4c1548859056e11947a940cd850e1e7c0a3847b01fa4fb4013823508ba03320e3c04d08f21114aed8785016213140dd8825215906ee02684790aaa13b20dbc04d08f215542748e2f036e046414390ad0aaa054419f870f2dde3fe4b1a8816836f013423c8e2f0aaa13a40d8d5db0f0a42b42228ff90162205a0d3c15b2de9069688891c9090647ca0bcd6f5067e0a4cb44803482cf21f43f2887b242e1484a78957d170251cc5f640fb867e16dc42c878481bf5b345bb40cd8efa025e3f29501291e2ad2026d6f5009a0a4c3ae8034809b155402680df04be02dc153879f012e2512026d6f5052600d42aa804d04be131c29c879f29a2056c04b84e904de214c06680bd028608dc8888a7122ae1bcc3a581bb058d033612f85550f3e13a404b90ad0d4e0fdc83f80cd2f190136b7a8293006a05e40b3804d01f6056c0468293006a3fbc0a193d3221e0e3407e833281f70a4c01a80bd034901360b3855107ae5bd4149803506c615543cb81a702b60094046861b251e3fbc8ef90a907a20134434802301f60e4c136849b099e46948f491c10b3e4b442ea9332834f059c2aa96fd09de476a0d2c15b01e35bf4078855f10fe1f6c1be86350c2d03c6b7e855f10fa48643f280f1030e5404acd8ab483470f444344187964e2c8c1888aac81e31974078866882f31544149803502ce05e406380c9030e243c0b38179052600d42a880c70192061c2aa84ee830f1e1c25582e882f30a4c01a83630aaa1e7c48787970a721e1c2a8849709de0f4417480fd10d1059e2aa842282c30dc411b845c82b70cfc465415986061f7a0a3c1f9270103ee2198e3a81a315fc2bd8750817f31d47d440b584a64c0a053d42301f1028e22e801d2bfa29da050d26b05190216bb8813a80f30d0cb254035806a028cb7a8079006a029c00a808516620cfc2aa80bf098a136405089050a4202d49018c1c817f157c43e87e52a022d4c2f880b590f621f490b87e52a022d545a78b3f2e322d1a053c13b2dea01e401a8555010a070c2a981cb014213142af887d0fca14f420d872d255e1b042dd86850b3655f4ad983cf0bd22d22042c0a7002a029c04280b509b6131462640b5810a0cfc2af887b10fa485c3f286b9017e1484a808b55016a2d2c143869d291e0c1c5a9893f027902fe43d887d242e1f94a808b5516922d2c4889116810b02143cf890d017e150449a40bf8a4253fc2ad8b55016a2d2443d8223115e485c38b80be814f04ec2a981cb010b2434042855f10fa21fc3f29219108254042cb957d2d76552c9138b51169e2d2405280ef0c5e1b4c53e85831685021662e80d116a501e604280352dea028c2aa813b014e0cfc0b38553255e19dca28836700f2) (q (ReplayFast.packedGroup 6 0x546c24311802a2d92184c01519450c1e00a8cbc85d3005464042d3802a3342167c01519a50b1e00a8cd4857b005466b42b7802a2dea156c01517bd0aae00a8bbc855300545d742a7802a2e3a152c01517b50a3600a8bc8851700545ee4289802a2b3213fc015157d09f600a8ab084e7005456f426f802a2bba136c0151669098e00a8b20849f00545854239802a2bf211ac015166508ce00a8d18846300546b3422f802a2c5a115c015186108a600a8c38844b005460b4223802a315210ec0151be1086e00a8cb08433005470c4213802a370a102c0151b1107ee00a8e6483f3005473141e3802a31620eec01517c1076600a8dc483af00546cd41cb802a37020e1c0151925068e19c87948317432c0b9d0dd076a434a059c709050e05cc05982bb0652084a0bec4ad274a12ba09fc2df04b6091a09ec397287e00ec7ba413b8f161e3407c412f86ca513a08bc015066e36b206acbe517da511c5e140c5802a37d470d8e650b12315a03bc07712b6362a049c58b03465d1419d4085802a024a040c04d2d322b9a03bc27104ca2f8a001c015000500d600a871a803b19943388e208037031400ac01d03961504a7c801b2dea0da40408001039615042cd813b002a0cf429081c3006a2d8429a8b5b09b218540c5887d0aae18bc3f286fd0da604f4abe8b6901de02944728a7d00ee2d5a040c1cb0a82006c2cd813b002a0cf429081c3098a1d7ca7f818b10fa21fc5b0862f0fca48644208b5f027a55f491380ef014a1b4c53e838301aa2d6a03bc393022e0a5a00dc1cb0a825bd400d81c3010a01da00dc1c3025e150400d94f916cd006e097801b107e1504b7a851f03ae070c01a95af0aba212c5ae887d10fe18bc3f292190fb62104b5d957d244e03bc05286d314fa0e0c09f84d900fe02041e48aa30d2a1a3c13995390bb215a405e871727622d5a097c01b038604ec66e95af16d9006e0e181cb0a82006c03bd4f916d5006e0e585412dea075c0e19669003653e403b401b83ae072cb7a96690036150429081c3006a53fc2ad81d916d221ec472921716ae0c1408e817c8037150429081c308f2006ca7c915516d21c640978b5e839714840e1813b039604ec26c8c9a83af075c2a081c303ba1344a7c8b6083bb14840eb85410ab621f43f2887b242e070ca7f81dd16c22d7c1bd911683b353fc5b141d78276070c2908cc509a2072e4808b6c8387070c48b813b2bba53ec476417d96ae19d45514117822e0e3201ac03502fa070e2a08521143905f601a813b02fa10f43f2887d0c2a23ac6d5417dadea072c01a8521087a1f940be887d0385072e01a813b0a4223e490189370abd070e09d81c32cd2480c71441c38276480c71341b38606336209dd6f503c6154c00e81b303b2075c2aa81f903864aec05d825f0a420e9c29e855d03960774ad7859710fa04ec4258b610fca18bc0fd41f9803a06cc0ec81d70aaa04ec29081cb03ba56bc5b48b5f2ee60cf42cb84db0a7e21f49378b610aae1f9431786d32afa04f4ab580a501de29f4af4839307220f4441e864883bb007465994fb16cd072e00e8b6b29f632da0d9c5530366072c09d41b383ba070c0d9825e83bb075c0fc81dc83f70e44abe80a529dd07660ec81e3898e04ea0ecc1d7006a078c0ec825f038607e621e88c30fca1fb443e88cd0c2a371c4148ba283c700d40ec825f03860776290843d0fca21f490197731c49075e04281d72b12070c12f81d9836600d20ebd589006a148421e87e510fa075c30a92031b4d075e17e803483ab02ac5c341c99fba3f1410182011fc60fdc7b941c7849e1fa20dec2792c7d06ee33e83a3108a1dd20dbd5892b7a227c1a2860b04f207c445594aa83630c5caf341af835e5142044c1ad011106a629396cc834f38bc1bb41a58a8a52c20d1c4b70a9d067e2bf83da830f14944af4179adfa29ca0b7c03517f100be01782a482cf059c88e8205105d059e89988672301058631d8e0282b714e43b5880304fe1e6209fd50116b504be33185d8823324945db40fd850e4bda078c45307d503aeb9686188147118405140e9815625f206fc33911465d8a064c6392965009e1f586ba803b007414980270069028ea208463057501367ef82bd103a172432a401d827615540a881790146013400e8701052600d42aa833f04e65d1c07e838d01d6097c29e80c90aa6106c95d939f0ae6577c05d81af02b60e9c290839100561574267887d04562c02064c293006a013400e855501fa03ac380817904e60cfcba380df0146032414580f101d20e44068953329dd03a6190838d06c603a4af48657249a161412587512a8a1dca078c0f104bd03a6190838d06c614341e7843f01f203a409f824b248e1dca064d5ff01920344af940eb8e020d8c2a884e101d600941c681a3251d03f6380839301fa58c421184b881bf0cfc1b18287033e302415b96d312f1028e3cf801d803a04ea04bd1db221e11f48e0401d852600d400e80278eba5bd200ec293006a155408c801d009a2cc402687b104be14f4a288293006a0d8cafb80bb074e00ac37f87170aa615542908151067e0dc426288f5047608e42ad939f08ba21ec0858969012d007614980350aaa04640268555052600d41b1801d050e054419f83712686112c0b382b7004e06da037c76f057500761498035034e007201fc2450482) (ReplayFast.packedGroup 6 0x158c3b582d905b60b5431386c88a4b1aa4290d23302a1147e350851daf024f6c0a845198dee16fa083c38b0bfe035408384690a2b0b9c63b443589ca10d2270c86f29090e2e2ff834785da035606a8ce5029e0e2a06ac0d50a2a340206ac5191a060cc41c5851d0a96035467a84e119fe09c41a344e199ea0e2c28e87a30662241c5ff80bb28a2198458684e119ed035628c8d030a3a035467f95af16e103563d1838b28a22c3439380bb0bc614c42a5877f121610641b9825519ee12dc67c854301aa149421487e30aee52bc40d451d89fe14b43818b708a330e2c0a78ce50a2a340423482f718c914561b492d48a1f35346a28a351a9d03361ea8627019914261cc8919072d13fe1a4834d1a090e761ce84ad07660ee48b3413f86c6255c09f44fd85e6000c1d188c306e113862a187fc89b713f427084db09fb053c1f044e187c21b6c2a684e119be3304292870316d113861a6834b19c253745fe44db99821b6cb6e87ed119a337c0d9882916d1032629480c928c62a021b8c371070f136c1c383e889b70bdc00182ed074508c6a42823086f702ac05482a886e30dc41bd800305ce0b1a1d0c0a903ee0e821b8c00300365dc41a08371071a0e8c15b962b0fd21f6c11980ad082a59f21b8c37105ce0c421b8c01b2ee20b9c18495a70fd21f6c1b895a905110dc61a0897486bb084420a835d09b60c541b844db82864bda26cc76f0d650f761e683dc89a339a4a418d34899f49f493f44c7898e0bec17e8234898f0a2418282ce898b12d449344b98ba64e5a0eac0a903a912d62618045243d12ce07981b28923124486490d7077e4352248c49121ce0ecc867449187721242258c82d23c912b68bf888322dd12ae87d9189024e431a24ccbb32b5e37fa248c3b521991226303890282e703ec90e416182c205cc865812521f905ce1da8173024a4402242c0ab04a111ee17682f7074511ae174838785ce0e1a232c465044a0d4c1024465869a0d2c0f1445f8c22023222ec1c305ee0cca0bdc17b0b25104eabc80ab08250c1e07a830684af094c12b445b8f021dfc0fd445581563552225c54909c60402224c2ff060a362a222c51d2e0a0f141dd91bc887f10fc3db42f185fe0c141788cf0887f0c0c17f82ed15c510f661d866318bd0afe2bd9732843b0afc6ad814f043910ae27186e6857f10ac6fe834d057e37ec296870317610afe1818df9057e0872215c3031bf208742ff82ed1a1d10261b3842c857f11a422242a788661be408095a109850a962998682850350ac9cf8247876201c494995cc828f0c4417b82a6807f077c01f40d5adba33e2052c0a5000611a419787a301a902960058369014a0034138833115fe484c3918b74814b002c1a680a529160da400696770a8a524c3d587170cc22d1c1af828705b60da42d4828104e25cec41085f1062e02ce0a18246814b0cc41a688db0f9e0086138836a80172f4c215843d054a10fc5c884490bfe2f9c2348be506620d342a282ff1566002c5e596dd0fc61f9490b882129260dac38b85a9055d002e1438e07054a11a45f2852d087e2e442ff8be7069a1c0408982bf004202cc00594930f561c5c33085a903fa0abc45a400b854a10fc5c885ff17ce0cc41a688d311b61f943e795792afa0dac5d880a5055e002c0a340b38e02102438b82a3292623640594449887e2e44222c2f7036510fe0a782a4887b0a9421e814f172110f61768b7c88572f4c15284e517962e8425b80f5085606cc2348be52d761f8c3f392170fc201fc09b810b0222053c5be8b910bfe117c2ce8be688570a940a782f717210d16a2887270176178c36f8344882b105413b801a884b0ce4a5e820c83a7409c0e98f6c882b105413f800305f605ba06ec0dd240e04e220dc8c3000605ba20ac279029e006a209d2070e7d103e814813320f90586883812521b902fe05f813502663e2a08cc119081e18f40b0440f929237f212bc25704f9103613f80c3045d10263bb93e90c1e122214dc7e504b20cbc05495b305360b1a193c32706060bf41f4c00305d10c9e19382f700060b3a1b0c5b30b721aea169c3a927062372162c7870686378c1af854d06c211a429982870b1a1614312862b0e8e5d34b3686c905b506ce1698409033f067c65281b3058a32fa0d9c19f194a59243f488490a5602ac0d983e919b61a5c31794b319650b1606d8c94833f06cc16983e919b614cc5b380a9058a33242068cbf2dba1fa43f3880710ba06a436987990c5e53945fd819f10ae33720cfc2d3081a32fcb6e87e9100e0fa466d8b67015214cc1628cc90fce21740d486d30f3218bca728bfb0c961e7418a87e310c606cc401846718e20bfc567819f034110361628cc905a60fa466d8b67015206cc2a6869709ca04041fb8cb3192a132403f839f1eee4edc83442c587d2336c5b38265015206cc1978c9500fe03743ec87e52dba04e41628cbe87d30b4c0a78c8307d2103416985ff19ba053c641834d0a5a1c0c5b3440d85a606cc204c14f19050fa61768c70802b005424243e1802a20421efc01516990f6e00a8c5687b3005473043c9802a37ca1d3c015180d0e8e00a8c6e871b0054686438b802a33f21c3c01519d90df600a8d2e86f700546984377802a34821b7c01518850d6600a8e38867f00545e8433b802a392a19bc0151b0d0cce00a8d48864f))))) (q (q (q (ReplayFast.packedGroup 6 0x764053814f1aa1029e050852d014e13fc3818ba6814f029c17f8b02814f14b45d395af241a372c1f18c288143373c05083031aa102860a781d8811314148fc40498752161c2c280488103407c81383c31ed9017605580a917550126940800f00220c62004c08901421e3c0598371014e0174004856f009100263c780b306e214cc00486ab0c0a18443589261062606c2024c0890142029c02e832b0f1e02cc1b88469011e106405b853300124c643bd87790dee0e5405f92610c060c5404694610092159c04081cd03fa04540764081811a522441d804d068e020205fc08901421e3c05983710ef61de498c8469011e1abc14c85eb1c2e02343e140a78f1e02cc0a7837081431e3c05983710df2139434b86ab0ef501763c780b306e20224234808f0ade0174308808d014d017605f80890f1e1a34059837108d215bc2a684190a6600243bc93190ef61ccc37b829901f20e5493086b5062e09ec31681ad0a22028402e81ef03020014165927f046d01760d6808f016e519406981e1019a1244256901f2056409c80d9003081e169402e40cd811e02dc2428133036902fe044878f01660dc4234856f0a660d142a680bf011a034c308877926321dec41d8e170d5e49841898759029902fe044878f01660dc4234808f0ade14cc1a28419016e0024053877926320344a44883b072a01340cc8575095a02fc0e98143046d029e30886b115421602044c78f01660dc429993df014e05843c780b306e2139400480cd0c221acc317844b083a173413a84690a660d1404480db01aa0b9c1768c76811303cc04482ed10a1036e006807f016e023c25b824d03164e0c09086d30ed6036c0bd87590f0a581a0bdc17b03c2065404480e9052a40620cac111058642e20bdcf9d1eda3e2c16480e882434c4c3b940cd814e1e3c059837108d20334272814f02421e3c0598371001213649ed40a78012194405386b282c31e3c059837109ca00241ca97032dda4f6a066c78f016626d41b840b3819a10d429980b30c9a191c15186510faa00242a6835f011e02dc0b086ab0c0a1844aab929f0ae20a640bd876f0522540c44b879d2c320c5c4064161819a02cc32887d5086a023c1af814f0c9a191c151862f05de1de43b984b709c61b4c376800d053204841f1819b05b201ac141824d01b702dc06d832f05ee05845ae825112622fcc0548e8f07410586197841317e203dc5ad40db81b6246c19a8d4508263552090c62f02420bfc17d80db98ee31e406d8c7c824304845638acb01b62b12090c2f715ce2a94574946b15d5033605986510faa0544b34812081970dbc1f18262816700240599771014e1acc20c8150816702cc0b092608167032c066851d0dee02cc18a8313068203e415181a105b2066c13d40cb819605862998160819753440a8800924c20c5c316850d06520c4c18a94d103fa15f40ca86b301661a5c3ea868d072a08b413a856f11021cdc59d800d035a02dc126808f1c0e032c0a681ab046e01d40f0825b0aea132424281b484b7124425680dc846f023c05b84f5009a15d4256901b200622e4810422d862e18b4286856f04f60c5c18983150ef208b411b82d6845b092c93b814c832b033405980090c161ac4302861101f2065413d815104b614cc9ed862d0ede14342b841958c16181406680f901660024a68978104ee0db4283876f0ed22204190862c819b1bb414785050f3102ce91980b302a1029e302860b0012040cb2586ed062e029a059c0090d6a14cc9ed92610ede1da418a8313062e0b6c059888080e301c417f82fb05d101c613782f70511002600480cd00e205863c783710faa1a5c090c041011e02dc1bd902e819b1e3c00483710d461482038d77102a1010607983068013002429993df00821a7c3b793da80831394004844b08d20104081808f276a01c42ba835a80e30334272804102064f6cb81800900e1033602084e502064f6cb8186a30c8e1934234808f0012112c4b082d5061603340b0851a819b01049ed86a30012112c16a864d05be19e432389610a661e7418984e5020611a404780470f0e15d40cc806b27f6065485a95db02421534066822d05210b5602093db0c9a191c299879d06260c54351846900d6179c1f283230d15066606a8111001902265f78b5718ce03dc631404189ca002422584690a661bdc37685190ed64ed404486a3011e498418a831305aa066402081db25b20b640b0c75902c1010628d9301110e0e540f78041097a10120ccc51901121a8c0cc42d58a661a8c9308313062a535c1ce9301263a221c1ca8041080a189c16a82d92d3207bc56c8ac505c62b9a1cec5330d464984a6b839d0ac2100c16a82b104f65d4c9b081ee873b15d4047835b895a02dc8114199a9ae09ea044c00908961bb437b93b50a32139423485f70d7603e416a86512e0601ac1ad808900e22aec5818af5154e162457b4071811a146a004c78f00120dc42b786a10f1e00241b8841900b212b4299926106261a5c28f86f7072a55fc3528199276a5134949854900e205320ccc08f090a1242004c51f0dda1bdc28c86a10d2e55fc35286a90f0e48cc29285330832498402c8395062a0c4c25685370a6a0e7455087791c2e1cdc15181990c4e01340438009298a15e229ac4e30a6914de9da944d052d12b6054952a873b0e7445e84ac8a6b) (ReplayFast.packedGroup 6 0xbf405a40478032008419980170812354200bc0210032029c02380190042026463b8333002e1e7c6a78d4310e60272023c0190042026463b80170142008400c8b85017e0ccc00b84df1a8e151427280b5013231dc02386d30a5e135caa495b3004a350431787e30832485c2a6869d28e2493c06a811301a2145c1e880db0806118c06640dba8620fb2068c4531151033653e88c10726257205fc0190042029e5c280210032005c6a5809918ee56bc050c79f1a9d026602386d30032008419980170a5e026427284df016a351c36e80f30e32353c3cc862f170a02a40d187e30fd2485c4248d431142350408192431a950266023802100320ccc0508d4f013202d42a680f31a86151c0538d4b0cc62e1413481a30fc61fa490b88a50f4a1d5434d40a78a8e011c369801900420ccc00b852f0f02564c3cc8d412af618bc978852b079a2182050c047002e008400c83330dba02d46a1809d01b6352c2a68372813b151c29680470da600640108333002e14bc3c08d412af65af41e687e90fda1404424842729520f72023c0190042011c6a78099016a005c3cf80d08133006401083330142005a023c02100325bec5c240178042006404c8d4f067a005c0238d470a8a0ccc2a68d450f02445c3f680db1a96564c06640998042027404c8476813b008400c8b85004200646a28333008e351c04c80b5085e31dc3c383431bc60a1c1af854d0a4e53c43f18863034a0c140858ae7029a4bdc04e82c503fd026601080191a8a011c6a384bf01ea0ccc29980170a9a11a405f8101014e023c48d8b850da602a43cc83f72049005e0108019008e351c6a28333096e15ac2758017017e029c19a82e712365c845c280d50da61fa4054835f02b61e64a4d88070c5e0c5417d846d15ce590c6074017804200646a2833301ea011c275856b0ade12dc6a384290a8a149c3c08d4f067a566c3f187e90fce218c40d880710ba119c1e581a9030e113c06a86d318ee0e0c06d8d4b170a02a40708d4108020ffcb18862f05ca02c42368773002e026460786ad0b222032070c0210032011c6a38d452b361f8c431846701aa13ac5c280db1a961fa440387db2b52038457383e3181d036e0108019016756bc5c240478032008402380b50166034617e8c768167008400c80b30666011c05a80d105e60352068c533068649843c3835f023a378c312837f0e8a5082023c0b3004200646a28527066611a40048c771a962e14ac280bd052e011a059c02100322e146a780d1016602d2068c0190042135c6a08333002656bc6a540b38042006451a8d448043053c010403dacc6036a010c0030042234c00d81c301e600f446181172c52148c05a80b301aa1b4caf5862f03860bec11c8611037a1dcc23f86610e2e076492b87a481670b9c0e1404785ce035201ec1c301e6084c1b883412ee2007c0eb8239011a02ac03e8f7b1f3e4ac401e402180361f9400181c301e65c9cbb582130a565dc40eb4019808e034400c8021185202cc6e88dab090e2e9a023c0470241036617c819e808f03b41c580d1003203b40238c291b96152427182590012564c6e88d9f1b56030c22140d1804200640238303016a0bb417f80d101a902ce01080b281a3085c58140b381da006417b8c9b08d20482010c0ed05da035418185ff0169006600c80b31735006606c802100320d3407685470f5202cc46988db17421f9490c87cf2e760934135852d2a962a9c068862f08325bdc09040d98e2e00840598b9b09c22d0c17682f701aa2d6c2d482ff154d02ce010834d0ffe0ff2010c0b3246e0d340768369174a099401080b506d6207c41092170fca1a740068da90a8e0bb4a4980d50e2e047437095911b6500861a380b3003237245d280ed0a9a00843f1880b05fe2c0413283e3184e07dc04a8da8804303b4ad395911b3a0dcc6d94019869a0064010881f1042485c3f2948b01b20cbc012834d01da0da45cd959129e202a46d084f102721ea407787170266003438c80a1016904ce2a6928f0866137c37083d124e604561c9811481b30d346d485ab17350086197834d0041006605981330a5a0d3400c80d901a104ce1a6891d1b3902ce07680b302430c0c05a40ed86d2000c22e40db81da47d406d91fe81db03b43aa876123e503b68fb875723d5036e3ad91f0816b02d46e780db1a9a0d345d180ed0e0502d60e580b5279d03b629685271b9a36c43cf82f7192d02d605a8dc706ce072c17b8c97085a3734ad78ba2816b072c4838c2501b635341a580bb1b4e198419780c310da207c40580b51745036e0a781ca81b31f94410834d07fa2e62068c4ad2e7903366a08d472b02350a05fc4690012053c2ba808f017e352c63b8d41066a02ac05b8b850c6e09a42b7894f026a409205fc4690166041c17b8c9a81670da417b80a7814211a46478c77001211a40d996dd0fc6485cae48c8c814311a400481070856011c05081b316b631dc3008c8c8143002429984690d2e1be427280a105ee2e146a58653062e0ca4189862f015209a409c80dd0fd201d403e87db100e2b9c17380d9041652e406a80bd02c6303c4a8819304961dd401586210545028607780f308e211cc0d98b5b18ee02241f982671915011e0508dbf03b2029c6e88469193602fc6da84bf12361b4c02380b2817f07642348c9b2cd202ce17b8d50814f)) (q (ReplayFast.packedGroup 6 0x1fec400810927fd07f604488fc83e300141cd41e18e3a13420ecc14f02c9075e03f8f88838f1f6c02641658102059420a827704f201fc17d827d081a01ca0b2c0db2ee209e4156826d082a02a40b240db84f209340e3814f082a000c06d81d304f2000c00484c681b70204055852901b609f407981f70c8210920e9c26d05f60b1a0e3c279038e053c12741c783a6053c154837b02cb0ce404080f302ca071c0d141d3829e10520e5d21710160c3c40a41c38d8e13ca0dfc1b1025635d20c8c52f0321005e1e0801683770f0c00b41b5877e005a03dc07b002d06c626e80168357132400b41a9877a005a0d2c3bb002d06861dc8016833f0edc00b4199876a005a0cac3b3002d062e1e28016830b17cc00b40e1a4fa03820c0c4df054d007600e86ea82f7015c25c417989461b320b8c5b325b105be152800282c710b4001416188d2000a0add3b72eda024a0a5c5b309ed03fe00880fe827f25bc0064133a42a0dc2098d3230866235a095c4d3002d049e00694d104bd048e3948436824318f4a69407f80fe005a08bc7d3002d044e288849f09420b82083c0f51ae9040e0918103024e04c47d34103a1b642d40958f968127024c00b40efa76e0b4a076c0f51af1038e22480e281d706cc17e82f71b15038e5788303167103869c193870481037e1cf8016808709e41aa808101e6089c30883151c0e010c3a1878324ba2382013c02701b70bec040402781020cd4079837b02721f8c45b809501b6009c154827d2b7a0f8c0ee83df04420aaa013c08101e6025406d833506f604e43f688cd01be52dc013824e81bf0024136861108fe0f8c06240db85160f2411a82b307b20d0400f40d5810203cc1bd80b700065aa205fc41b07b5025617e80818102000c00d809507460d441a782bd2b1205ba04ac003062202fc163852d0152025406a831700060c4410d80bf058e56cc3f487db0036054413c80df01b605ba06fc0c304a654e400b40db86ba43d206ac003062202fc163852d003602a40a8801f012902fe00d8003062202a40a8878f06825dc41b88309003e14ac04ac09505110206001815101020b1c1a0801b06e2007c1449771061202ac2958311012b5b24a78408180060c4400180bf057a02040b795b304a607dc3f1880b012a086a05fc151000602040b78553255e198410d80c30622094ca5d40818006006c04095890579020600183112b661fa43ed80a90102541c144408180060c4400d95b30fda23343f1921702a214b419e87930c5e086c2a387ab0f52198438b876309fa180c167407384a65bc2026c73f002d009e079801702a20cd409c82fd0fd221243ed804d004e0f2439f8253044601ccae1821880e7314c1ec404d800603cc06680438c22000c079801700fe054413c81f303e24c0402181bd00e6013405b80be80874c041fc945b00860202066c7af01aa40ba013d77100fe033405482fd07b2009c11182532d3a030c10c40d5ae0e4972013c35704f2009c0c9835d04820c5c46540cd85fa0a2a026c0f3000601fc3f9804d02a203540df9771118e023c05f80cf0152033415582ad0286052cb9384570fc60f2c1e788b7056a0bf412f86cb051503567ca8f93076a3e62068c27d05f60c42066cf8711f63dfa05fcf711ee60ed47bc40b586c649f4267830b075a5b0a059c0f301ea2d82050c64f01420952053c027002d028609d963a804f009c05e805b029e1f4403c80a106060bcc5b780a719e5028603f80a11b1e2e4c053c0a92b66481c35f40a185da1f745bf82652de100d60bc84ef0cbe023c1f0804121d5009e01380a1029e5dc413b958904be0c2c01a874b014e08cc1798218814f13b41cf8015238d0286013836301420c9c2a68419029a576c3c280b1259220da013c02704ee028613a808b85e210fa013c3630aa21e5c02d84190142255c08d8185011620dc013860d027e04ec21c83fb0bdd022e1b1879700b6053c08d818508321f44050931f010e4d840b8803b094e090404580a680b7000c27e837d05ce0b3a013c419088a026402d8493004d029e0538967019e419c83a83b520b9029e84d909f076a4292050c0a708320282053c3630f2e583418b8321011a046c0c280a1029e1f44b2580a7013203ac2ca82be814f510485540a18006131a04ec445002d026628d8016808f013400b4021870a005a00cc48d09f2122a00bc0190042005c6a88367008e351c95e824908ed011e04c80210032011c6a7833d002e354419995790fc61fb445b88cd11e2352c4838d430176303c2a18864813300640108d410132011c28780190042350404c80471a9e02740598d4a813b006401080171aa202d46a18333120e303c06182fd18ee2e1400c8021002e354419980bb0ce619844838c0f28a2011c6a7852d067a02a412981f729e252ecb4e80df0fd20d3c03e862f100e035457382090daa1cec24481631125026600c8021008e353c04c95b31709026600c80210666005c6a885ff01aa14543f188630032008419980171aa2152c0238d4f067a350c2a185ff01aa0444a28871701c635141b98d4b09ca14c4296877f01325634213848f1036102cac28b84813300640108333002e35442a583731a961394a2880bb0bc6350c29880471a9e1e240dd8c0f2ba24d2412e80c30c4e1b4497f95d8808f00640108333002e35440238c77020e) (q (ReplayFast.packedGroup 6 0x84c3f18611116e01040de82ab0cc2030c08b406b8002006c05b837b04ba084a01ac01b006a0f8c12b4035806a006c004846500060214988836b10421f940a3829b2b660f6a020c255033601aa01ac3e90036002419b82052e4e1f8c90b80350462089201ac29300e1000600d800100060104047815103b258a4863878f07c20204372828d04a60984065400180020ab401a8150800305440008035aee20352000c15102ca000c163800108620bf41ec400186b2149c0548003058e00040fd845b006a0bec136805500eb0d4c0fb82530281015600483e307b501460f491ad02923fe201ac3e109d2069c09c40018aa600d490a8001064d00d6001826b000300d40018000806b5624bb880268003020401a83690aa604cc90a87b1044200043f3885d030e0b9c1bb404587ce011497f972a806314bc043878509be11ba00ec01d0b66183400d803103be49e4019c0db234900c600e860d0c1e06b42da91310b6616c42bd8599234a454cbcb803302da1fbc3448031025e02ec9b4821128a647049d09313044500c634485b123ce16bc8f185b52262054c2bd8599257247942e9861f02f61eec85486bd075a47a48e084bb0c3900b68b59177032a4622011c1e902b900762d9860d003a008c211802d24f207a40c4402d9f82452c00b802c80471834211801d0b6615ec0ef93a1004600b62b791568047452c0ca914e803b15ec01683ad0c1e183401192b9084616bc2d893db01b2055420f83d70b6a16cc2cc81ad00a201d401882631ffe3f6c7da8fe70c3e00cca1487ef0fea1a2402a9289003a514a018c1d1224601848b582a1006605b43fa925d251200c48634075a326079c800405180ea01ec1318051236e067c8e9405180a216640849129233a50a43f7868925de4cf48dc82c10c3904260288155033e474489785d30c3e50a43f787f50d121eec944818d003b0e3c36b801c805b183c3068023257203640d6802d03ae16d42d985b100fe3ffc8008fdb1f6a05ec01984c0805b4ae42d785b10b6a16cc2cc81d12246060c1229099231e45ac8c9802d232200cc084821680470a0430680230b66063c0f4c239034a005c8ce418f884606262b7815d899a12940a4c19f2391008e0a4860d0846053c06c857d0af64e84ae885b30ade183c0e8815d00ae060c2da85af0b6216640d6821106ca0904b0291232bae52ac9b0925d0046063c3f786890b5a06220c7d2cb02da0a7c103415da12e42440ca909282931834211856f0306063c06c85b502921ed49b4823b047a07a4b6a925d028612aa06cc1830c1a108c06c814f0c1a108c2d885b5049a07a4307856f040607fc3b2815d26d1080e030925d057601dc17e830301d609a45ac41ff849a1d9412281fe81b3060c30684230c1e02f406c815d029e07fa0aec24d0c1a183c03e88cb00ed03660c18215051e057405e857b0b6a09340f493a10c1a108c2d985af0b624f6c101924526d201f41b282411196581406c8271172a2d6436e913d236e08fc8e940d981b22e42101c215017a09340c185b50b6609145a7869123a246d4445913a82bb02f42da824d0c1a108c2d785b10c1e080c1348265052a091403e92450f420d9414882412c0a06cc465815d1b190a3e05e857b030616d412681e92742183420f83d7084616cc2d785b10b3206b41478269052a091492283650482581458481b2852b053c157429184d2093403b8c5b00fa232a147c215051e15bc8e291a9047e44ca147c28f236206548e6428f851e466c893945305425752147c195088e44ac15082f480bf017c1d242898512467c7ea81a523290a261448017033e46ea144cfdd032a3fa2056c0ad22dd04be1c4812f26d10a0e4948b8684ff13dc97f827d8af6093c007927e84f746947f781bb23bd09e65b4879f179909de369816e84c73ff48e7819f236507860f0884c849f15f41c883d4845703cc07a8cc2823f41dc8d18021023d088e8ed91a5002e3fba01ed285007a49fa110d6bb03d703cc040401981be06ac00c41dd83b2006a0dbc1d9015202dc82c41398cbe010404790ea817308b405c81a5035247aa06dcfef033e4702062c3e725fd02e67f391c1239615bc0c591c8815b3f240cf9164812b06940ca8fc280fb0c4c9b140438c224c0405c81eb00765052013c0c5000602dc1bd808101b603cc19a8139203a1fa404787db036e025401380ad0012010c03e40ad84460f2410c80ad051506de1bd8081066a03cc09c87e910920dc4173826e818b0dec04080f3066a04e43f187e9116e212404a8213036e08ac11483df2b86031411141b784a60aa4155828b044206dc0ee407d800602dc1bd808100fa093c13194672c5501f6040807d1ede5b14b8f80f3203903160048371055a0f8cade80c484df08cc1c695c3056d09ae23d846a84cf19cc36a426384fa093c11795c304d90976021802684b70b9c040425984c208bcae1824e80e30f8c0384257800601c2125c29f21c10926a1586a5048908e67ed81951fcd08de7fd81b51fb508d67b88f73032a3dda116cff91ff606847f3421b843641ec835819520c1086e10d905f033241a210dc1a1036a416a10bc43d18b5084e12b827f04c20f7a105c3af0ce60e02104c20904ca09645a442099716094c60941ff8ff2306c12e8d8a817f02fc11141e189a2078438c8d388213054c2e9817b0c3e) (ReplayFast.packedGroup 6 0x384024411f809a00e40b180f3023e4edc0948e7e82c70eac01c411f81e600e405681c5276e01340b14039815a0134019804d00720424035867a816701348e0403981a2013405680f302121d4c0a1814503e20234964961f0eb201ac0d680392262081c0c3876f0eda077c9e2861105b20c5410281c302d207e4059811f04a1061e0c38251053e02ac83a905d251a419a103c1f1259200e4084806b2c3e0134056806f030e41e407a805c83e30134082c033015b01340f88109040e02b40a592d9007620e404692c90af615f42dc836104ea1acc9cf868a815b042424a820b263a0414ba5803b107202b4964814c820b081c105803b25924c7408492d90b7200ec41c8495009a44c49cf92450962021c0d981051139082e103804d03e2052a103c10926f205c4026882a83e303cc08481f0838b03ccbb6402fa21642d487e9131221a1af4226802e816712cc115863b016506ee47b8fe88353045c03a4123a34a048c8ef40a381b6028a0b1cfa7220e06ec87e40a382c6045cbb6804d014602340194163809a028c0468109022e0264240808b06be0a1c9c1926d2d61028e06d80a28297477c8e081a91fdd028e08480a30901048e0cc91c081f30bdc18184da808b01140a5402b81e604bc09183cf041e00ac07c4153908e04bc1038163000e001493f81c50af60e5422c8152840f09fc3df41f1a5020ea42bd81f0840b421c85f80cf0f5e408a101c0db001907fe0ac85d683fb476c7f781a5238107ee86581b521b9040e27d810282bf419c0ca905c803f007ca17815e83f31e7432d41f7a39e46cc0ca91ec83d7176c021407b809a021203ac07500f647ac0dd91ac830f43748698199219503ee0b3828281130a2406d81bd001a0224043806303190226044828903d20644046818725e607ac01b812f03ca44c406b80b90f9a047407d81c3053907ae9798187051200dc0f4812f032202340f2913103d6035c05c87cd023a03ec0e18c6b05da31f20c1c1f3108e0094219812f01e2145c13e839909ee00140c141f3a53e0e540bf83970af655a404e41eb804204ac8cf41e9825e03c423741bd8356037c8dd4191837a06420f1c0b503bb038406b41c38542092a058c12f0a0e035a04dc0b1016e026c0b641bd837a070c8d041cb839607440ebc1b52395074e0548b9083a306640ca91ea839746740a781c9834246ba0e1c195237906f60c881a1036a46520dbc2431541060e0788183000e105a0d3c32f0de9068e05a923c833f04bc02180711229066e2d8802b0ee906468cf8041a37606648ea4001808200020c7d2630001009e01380008047008c000418d83fa00020c4c20b0001061e47e8000830706440004181899a0002009c013000105ee932800082db4f5c0004169a9360002044c0890001059625a800082c71424000415d911e00020a9c4c500010436086800082a306040004101820200020a7c4a5000105264918000828f0c040004141a89e000209fc58f000104e62618000826b1704000405980b20002099d593000104be2a48000822f137c000410989ca0002079c4e3000103c6297800081df152c00040e18a9a000206dc14f0001036620c800081af15c400040d58ada0002068c56b000103362b38000817314cc00040b58a620002042c085000102b62b28000812b1654000408181e2528202dd691026a1742026c56f0001011e05c80008087186c00e8612803f02b400f809522c1007e0568095002e3f1200dc72b2a05000e38481c280030004001825b056d000e04082e701a201fc000801f0036020406a852d29021fa43ed805b009a098405487e70fc2212407983570006059413782730c22089c02180d7019a0c5c05e81f3016a51d404c80470d4212dc09b810b029a1e5c2858503080e139c46382b108e9016e000805a81ab00041b8401f81aa096c00f40d58002096c1b882b72c4e08ca068c001070d032e03f8f7480af015c99a40c3885212fc2bb40bfa3e2474c0d091f4810b01d403d84a5037647aa03dc18b002e46ba03ac2371ff101ce3df8399049e4bfa038c61b003a4922035c4fb24b901561b38162808300249ed86b50b62077ca964035815602a45d4403180124812013c0630061007e00083a6802b16840b440018002007c2a98411004e1bbc90a81eb01020cd401a80bf00fe005402082ad0152094c06e404181025c9c3f387e1026e042c17e939f051602f40394035803e562400d4027803e154c90a8326803f010402a801b03b2009c1ae819300fa007a013c0410036009c020801b006a5dc405f808105fa07e410c9221051501560018035098d010619380358002217c01a966900d60cec0fd854508b618c41af8003058e0cd403881eb03a6006c3088055055a0d4c0fb81a304a606dc3f18041039619840de407183ba00d2035c03500d601c4001801b07c60342038c0030002217c09f8211082a0d7cad9801b0fd24fc41f187db10920c5c070804d04c20964117871501be01fc04681c91f5d01ae00080352cd2116c035801b00e2078cad982530fd21f6c0264071800214b442f81d9000604fcad980810fd21f6c038804d042607ac054807f01de033411480df1ee6231c7ca404d81520132038c0a900e901ae01a83df00d6000c18897270fd21f6c03f95c5055501ae035801b049a0f7c000885f067e18c400183112e4e)))) (q (q (ReplayFast.packedGroup 6 0x4bc04a80d7016a4a7a002cee7221e000407380ef2226033c88185df250a007ca00976d000a006c7d5812f00564a3c88880172e5643fa067d10f019e3eac0d280d8819f03bc889910f278a43ec0749111032a43fca1b803b206a20e4067908881df443c06c81b50342062c87f910327863eaa074c04d221d039e004910e81b3013488840d38b72038428b83eb043d031ea2888710175030e1fb961e815b048c02680f28147097c07f879f09f5026604c906681372da46708cb50c02321203ec07d0405026683a819920b901f606f800280f706ac0064075803601d203cc0e10a2d01d605184ea80e7006c09940598256436a027c08900050106ade82ed1a2500f61798ea6806b0f9c28b80c5298d00c603881eb2b99007e2ef8042802b02a45f5400381b600540208d6f007a514400f80ef00061d4c00081ff006206242fc81770c9e0e4404d401f8082000c3a980151ade00d400f403d80060c0c0008b89016e02a483c403589d64af40ff40158002005401a8108802b000c06d801500f200c618188e2802b036c00a8001012a00c4001401581b6000c0068041007a358c00a842f18f62e240b795910da6132a020c303000500f600f8003001a0c0c0518b89007a35b43cf88e2807b000c18180012b6655243f1862f242e21dcb4b8661182209d435b40318606005200fc00100061d4c00f80db0062063408e81fe8063000400f8095025e04cc0f9815d0006088c011c75300ce519401e401f8006000400f976d0046078c144830301b6587c6a980ab0131008e00f800101c2035c09980ac803f0384009c00101ae04cc078809d03e64edc0c840038006004c00f801b0002008c0f980e10265008e00180010249007e00d80010045004e00d8001012a004c0f9801f00620274a328778806300049429401285e040a00fc01b0002007a011c15b003f064422f82888007000c06d8d6a80070da40ff801f1c4e562461d80231c1203c400080ef01ae028c05d867328a2099c0cb801d1c4a2f0417b83c72c4632d46ed862f0006031a011c001003e389c05d844102560bfc58d8159257a099c0a48e1109d6007402080c2803f007c7128bc10002099405482f7196a063c03c862f1bb602dc07b905305fe30ec13a8b1a803f0d342968703178100566b18a351ad9002620f800180fe036400086b10d5e076400f808d2c3e076c13a80d3009a002401180150a3a063c018807b043500c69d093b70306541200ac009011a00549d093b72782161c2bd8183052e1c2c0b987d08047038401d92c9010e0e640a6800f0b7a0c6c189831f06be01cc15c87d08013036400487790ef65194018810500c5007e02680010d62036401281a900e900060008181003e0004026804701b606ac0068001003e0134027802301c20364945929f279216cc09f949102ca49dc2ee8769039d013e06c95290176036c0d5800d0362000400f804d01c2184430380b7240a08d494f93c9027e52440b2811d1a59000606c961f003e013406d800128b24a2c10d807b002b00c40314001803e013406d80d90002013c35286a100b20754018961f0d1a059c04681ad05ee47ac8e49135002a172c2d087f1112a0c0c2fd404f81b6013400f8001011a0364b0f8031009e1aac308893d01f5013e35a953500c500c606c808d035600340c1817f006218440e54031825606c47218bcd037e229c6f2400181b2587c06a8031009e050c964803b00f6086c355800120a241540ca904e80f7036403d40018012587c930818f000201f407380e9035604ac0068183041103a60b3908d16a1039e0d88167211a0bf459e4031801203643508059006206c405580fa809f0364b0f804f0d5654d410d807b825200c2027c00924c2063c00081b90fa1007e06a804d01b6038406c9279003e587ca0093a1276e060ca3293c126be161c2bd8585000e00dc35a83d5009e145c25080e706260d7ca97800900f61e72073d3b701c203649e08007274216141ea961f28024d7c35a804f0a2e128401b857b0b0e51940c19279029a034c121952f06420c5c004879d022601ee38882930956002406c807b20fe455c88891f3059a03a203dc1b1025606fc1328278809f03643c3952e803f49e406d80d9003e4a2c0e0815303da0c7c192804f036e39e200fc0d5009a036c07080d900f654a4355828103864a14a17942b2eda177c0078005029a0a5c18e831f003e127c1ea858d0e92184455088c8803f04c410784af01ce18b421c801f09122a820e1d2790d6209220d4c1530459061e00d877482ff05fc0c1c11703d102760498183013905f6219817b833e06a20b4d42f00a1058e6ba8e43179a37941e38c4482bf24ac496412986060752092c0e10219047e00d8778821302dc83c406380c64722082c03b293103ce03191c903ae4672031c1d100c502b6078929e8133057c839406f825e05f2031c1c92359012600d8100807301348ef402f81c2053200dc04d005e03cc024976d015a00cc0248039015a03cc0318759011a4d841af81df003a18240bd801b11bd00be0568049013202343b6810900de239c0f281ad01b603cc006976d0ede1d4c017812521a6120c871406f8092026404681e5021201ac037409981e60124bb68104809302b40798109009202641d5943b09f64a02024c0f3276e02b4091403981a2047c07980390212) (q (ReplayFast.packedGroup 6 0x184b2e966d0e0e18bc000820d019e07d4001402f869a14b438180448033004c01780870a5a036c02282f72b66483402987e30056035404b8863018216a407e800d0e2e042c00c402f80aa005617b8052802709c4042801506ce009c01981350062004c05e9451005e12740364027809a009a019c01501b600cc0138037822e007a019c015010a02d4a2880bb0bc600dc0ee803300be439404780570cb100ce13895af179a514405d85e3006e02d40ee832f2dba03d43f29629104203e41b5803300af03040364015865e511c00a8e6d2b5e2faa014c0570051007e002800d1f42037c059801e802b036c197944704e2005417b809b012203d43cf8e4481230cbc03f80dc80c70034031801e810b0cbca2380851c0202bc5f54085810a481424c80c9015e2fa2042c05505ee329c0578b688063036c1b38141010a178c01b917d014242a2013c031004d01ee00d92f3012207341e780788047006c01183b1023d0006000807a80eb000403a403b800200ea070c00102f900ae000802a81b300040e940d78002067a068c00103d5012607080488063000401840cf80020782065c00101d5031e070813080e3000403840c581c20542052c001014901de0008076815b000408c40a780022482051c001055d028600087d6813f000469c409d800239aa04cc0011cd1025e0008c5a810f0004733408581c21ed2040c0010cb501f60008d3680e700046b9406980022f2a033c0011c7d01860008e3c80bb00046c54053800206ca027c00116f9011e0008be4808b00045f140438002087201fc0011b1900f671295af178100de000804d0086009e0138022802b02a400a8bc10d022e4a019c34916fd0086010814f234900a60008433030605ea013c2470009008e0228046803f037c0d591c8802f1a5c37c88030c96061c15180068027000407081170f0e006c0d78031015a0e4c01f80810a39003e012800781c202d406b8005004e1f0c062803680071e1c38640018006000400281430f4e01a4a6a400383b2001c0068003010a003c00f80ac801f001c03e80012eda4702001c0e100060004009976d0379001e00080070f5e025400b814b2e8200ca003c001012a003c04280e1012e0764003806100020404099816300fe01740118f74801f000c0078097000200a49e280952e560b2c3e340298006003c00fc03d01b1003e000800f08061ab4091400f800e014c0008089022e003c0f3805d0131003e003800100ba032a003c00101c6019c0738007278a00ca003c0e901ce019c071809d0146013c0688007001e14441e78073003e033c07080c70d16029c08e873c803f038c34f80e7000200148e081430051003e0708001014205b2003c007009e034407480e3013a028c09d801e800f038402780d10002144400780cf2a321fdca1e800707a9003e00094eb013e0fbc003c007001e021c41b404f81ce019c000804e81d3039c0338441000201b4027c1e3009d039e22080e3013a4e84000801680cf11040719741000a050c0b8806681c71104071806b01ea00048724017802e001424d806c81c71104071849501b2014c93c81ee81c7000413d40d98002052a02bc43300ad00760f3801c814f018405340d580a6038a025c0db0095034e00d819a8017018400540cf80021ada066c05315e1030e0018bbe817f000c68d40b98006387a051c60d00a50276303805280e71224029403f88c201b200ec01d007d0186070807300c102161d5800480c30384000801b021a021400280610ef20ec4079409784ea014a048c0e10036144c0ba813a8117000c71140858c22014a03dc0b90f0e10cc069813880eb1d9c2288277036501b600d84ea80a7036c029406780021f1a032d42f250a01b401740639f4217b4017406180364a7c397877a80bf03d4721405ba42e0d342a387ab02ae19b202bc0e103460452029c08d0002005c002801b00ea0474045404b8f6201ea022c0f3007b014c002403b883e027201bc08502d2001201ac1610841007e24b80048023000c6b44005807600d4008801f000a00f401b93c1025a0134031403d806a0014026803c807700d4026803b000a00f609688088077007c04681e5278a00dc9e08839277e00d4008801f000a0134016812d2392053c89a9157215a08fc445820103ee030c83f40358022007c0468035278a07940ef867b24ba018403391c1234a44c48be9153215208fc10087af20f100d600f80110246019c92e867a805700f469a830319dd00a600183f12151004600880290cf5004600f803b010e0044014802b003e00ec04393c30052028c04b801b271900ae04a95528053013400f95350076001404693c3010e06b4007806501aa00a40bf93c925160e6409381ab022216f48f691c922ae44d499e80bf0ff61fc40b5951720fe22ec8764029803e00ec0438065011a06b441c93c3009a54d41fa802b005211e44778495006a47b48e490ad22ae47ac83f91350b9605ac3f78689259e015c02f4035825a0012014c0d5019a007c01d808700ca012c04681ad10724f0c0269535000a049c02283f5004a06ac088810f2392455c83f933d0906055404887fb23e61ee401a802921d90116856847d214100ae06a80cd003e4f0c026953502e223bc093802503560114404401f80b60134175401783fa088c00b91db23be062c7f74017aeda) (ReplayFast.packedGroup 5 0x1400f8d6a800b036c00080071ad600140048433030600dc005c0d700750026003800101b6210c0048d5d00fe35d40df813d0041001600080db000e01fc6b5800b001e041c0028fef21ca046c92e400f804a036c04180370161002e01280db0002001c6b5805d009a009c0028d9102160474678971911aa1f84014800101b6001c03f8107037e04da003c00101b6006c005802500fe004c0078015000a04740038d6301ea04ac876806b0301005600d80951ac6005401940138022354c004951f009235b2007c0db001a06ac012801b001e004c00b8d6c8027036c0098010801f00446b180f5001e35b4009d5af1711002e000800b0026006c012801901060f3c1bc86cb018e008a00cc013016a006c06d800502860514011806501a60dd403d8179030e0064028808d278a0074051802c8033006c072819d0f85005603584fb002a0394970843b00dd005614492850125004e3d8801b01b600240248015002607cc044801900d613ec942803a803301fc0dd90db280207ea00ac0090129004e07a80ed00e6355422a85591aed003e00d80348017036c00f40018002004c005803100320f5c00d80db002a003c17b805305da00f404f835f120a018a007c0db0036003c1af885f00c50056017809d069a151c0208067002a1c5ca4988db0f9e0ff40234015830e1c0400a40418a4e1c0c023403d8a5a1dfc197834d0e0601a407a96dd2c52148c3f186e30dae016a018c001002600c4ad78331288e006406d82ed000a007c08e8b82806703d402c40318026000400c802f01b60cbca238005003e0474168400b8002004c01780b70102002c1388681006200cc01e80ad061a2fb201ed5bd024221e45c040338082380a018c00b04e21a0401895af176e56f43e44031879a02ac1e9400b808600cc453800b00622414176804e8067010c0238265061a48e41a68349015a56f403e40318f620054018832f288e0cb2018c819065e511c17b8ce2805f00bc0048048805f058400d80db000a007c0a1814500460314032808f06ea1f0c0b8808d03ce0074053802c8027004c0004019ab7a1ec400d800500fe00ba009c0130032058417b8cb92b7a0bb4634402f8eb2012c7fc401980322f14ade82ed16e9006600c95af0a5a022c38195bd069202fa00cce292b7a0a12009c34d003200bc13280a900260ff2017c2f701862f0c5af82712e76029441081470fca5b745dc401985ee05840298b5f04e202a400989528003000405c8271065e00f45e080a905ee32d402a8e270dea004e0e388228003004c00c8099005e021c1a6832f01b601dc02281a701521c0c40f882105ee149c90b880500a6))) (q (ReplayFast.packedGroup 2 0x4002800b00e603d426a80d909521f9c18280cd10ba149c03a8429001a00ac06582dd00060a5c0c781932d19002e0008303000206c403f800b003e0042005c005004a03c40c18117086601e400580e107ce3fa2005c005022e10cc00540098002061401c91ea800f06047f740058ea6000606d8001000e) (q (ReplayFast.packedGroup 1 0x9a4051888d02bd002e0008009011a079c0d8800a801300040d880090005002e8c4804d22f9000e00083030002000c0058073146a00fa001c0010606) (ReplayFast.packedGroup 0 0x1b600040d8807f000e0014001808d0012034403881e70016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34955 : (runProg 6 (evenMask 217) (s34955,get4 s34955 0) p34955).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1.H1 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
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
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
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
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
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
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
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
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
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
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6187 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h12 h14 h28 h40 h64 h72 h76 h78 h79 h80 h86 h100 h103 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u92 := (R u28 Z1413 28)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s34955 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3506,(R (R Z6882 u64 64) u128 128),(R u1 Z5 1)⟩,⟨Z1107,(R Z4577 u100 100),Z1107,Z1107⟩,⟨Z1972,(R Z5524 u103 103),Z1972,Z1972⟩,⟨Z2653,Z5815,Z2653,Z2653⟩⟩,⟨⟨(R u8 Z160 8),Z3762,(R (R Z7026 u64 64) u128 128),(R u8 Z160 8)⟩,⟨(R (R Z1253 u72 72) u86 86),Z4704,(R (R Z1253 u72 72) u86 86),(R (R Z1253 u72 72) u86 86)⟩,⟨Z2203,Z5603,Z2203,Z2203⟩,⟨(R Z2834 u103 103),Z6004,(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),Z4306,(R Z7362 u40 40),(R (R Z507 u76 76) u78 78)⟩,⟨(R u28 Z1431 28),(R Z5380 u100 100),(R u28 Z1431 28),(R u28 Z1431 28)⟩,⟨(R u45 (R Z2312 u13 13) 45),(R Z5669 u100 100),(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨Z2988,Z6456,Z2988,Z2988⟩⟩,⟨⟨(R Z934 u86 86),Z4467,Z7668,(R Z934 u86 86)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5452 u86 86),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2509 113),Z5742,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6739,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3615,Z6908,(R u65 Z34 65)⟩,⟨Z1165,Z4612,Z1165,Z1165⟩,⟨(R (R Z2080 u72 72) u103 103),(R Z5545 u100 100),(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨(R u113 Z2708 113),(R Z5833 u103 103),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3826,(R (R Z7144 u64 64) u128 128),(R u65 Z239 65)⟩,⟨(R u28 Z1322 28),(R Z5313 u86 86),(R u28 Z1322 28),(R u28 Z1322 28)⟩,⟨Z2230,Z5619,Z2230,Z2230⟩,⟨Z2869,Z6092,Z2869,Z2869⟩⟩,⟨⟨(R Z562 u76 76),(R Z4334 u86 86),Z7507,(R Z562 u76 76)⟩,⟨(R u93 Z1493 93),Z5398,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 (R u14 Z2333 14) 45),Z5688,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3016,Z6560,Z3016,Z3016⟩⟩,⟨⟨Z980,Z4495,(R Z7742 u40 40),Z980⟩,⟨Z1788,(R (R Z5469 u86 86) u100 100),Z1788,Z1788⟩,⟨(R u49 Z2526 49),(R (R Z5761 u100 100) u103 103),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3209,Z6766,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3656,Z6959,(R u65 Z68 65)⟩,⟨Z1195,(R Z4644 u103 103),Z1195,Z1195⟩,⟨Z2136,Z5566,Z2136,Z2136⟩,⟨Z2754,Z5849,Z2754,Z2754⟩⟩,⟨⟨(R u8 Z306 8),Z3868,Z7231,(R u8 Z306 8)⟩,⟨Z1360,Z5340,Z1360,Z1360⟩,⟨Z2247,Z5635,Z2247,Z2247⟩,⟨(R u49 Z2902 49),Z6200,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),(R Z4364 u86 86),(R Z7570 u40 40),(R u14 (R Z696 u13 13) 14)⟩,⟨(R u93 Z1530 93),(R Z5420 u86 86),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2385 45),(R Z5708 u100 100),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3043,(R Z6620 u40 40),Z3043,Z3043⟩⟩,⟨⟨(R u28 Z1000 28),(R Z4522 u103 103),(R (R (R Z7775 u40 40) u64 64) u128 128),(R u28 Z1000 28)⟩,⟨Z1833,(R (R Z5485 u86 86) u103 103),Z1833,Z1833⟩,⟨(R u113 Z2558 113),(R Z5780 u100 100),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3325,(R (R Z6817 u64 64) u128 128),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3715,Z6995,(R u65 Z115 65)⟩,⟨(R u8 Z1213 8),Z4672,(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨Z2176,Z5586,Z2176,Z2176⟩,⟨Z2787,Z5866,Z2787,Z2787⟩⟩,⟨⟨(R u1 Z421 1),(R Z4256 u86 86),(R Z7269 u40 40),(R u1 Z421 1)⟩,⟨Z1412,Z5359,Z1412,Z1412⟩,⟨Z2271,Z5651,Z2271,Z2271⟩,⟨Z2962,Z6280,Z2962,Z2962⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4427,Z7643,(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1592 93),(R Z5436 u86 86),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R (R (R Z2461 u16 16) u40 40) u64 64),Z5724,(R (R (R Z2461 u16 16) u40 40) u64 64),(R (R (R Z2461 u16 16) u40 40) u64 64)⟩,⟨Z3066,(R (R Z6688 u64 64) u128 128),Z3066,Z3066⟩⟩,⟨⟨Z1027,Z4547,(R Z7808 u40 40),Z1027⟩,⟨(R Z1948 u40 40),(R Z5502 u86 86),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u113 Z2605 113),Z5796,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3434,Z6850,Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3533,Z6888,(R u65 Z21 65)⟩,⟨Z1116,(R Z4584 u100 100),Z1116,Z1116⟩,⟨Z1976,Z5528,Z1976,Z1976⟩,⟨Z2663,(R Z5820 u103 103),Z2663,Z2663⟩⟩,⟨⟨(R (R Z190 u72 72) u100 100),Z3767,(R (R Z7067 u64 64) u128 128),(R (R Z190 u72 72) u100 100)⟩,⟨(R u93 Z1286 93),Z4711,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2212,Z5607,Z2212,Z2212⟩,⟨(R Z2838 u103 103),Z6020,(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨(R (R Z511 u76 76) u78 78),(R Z4314 u86 86),(R Z7372 u40 40),(R (R Z511 u76 76) u78 78)⟩,⟨(R u29 Z1470 29),Z5384,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2316 109),Z5673,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z2992,Z6472,Z2992,Z2992⟩⟩,⟨⟨Z957,Z4472,(R (R Z7672 u64 64) u128 128),Z957⟩,⟨Z1733,(R (R Z5456 u86 86) u103 103),Z1733,Z1733⟩,⟨(R u113 Z2513 113),Z5746,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z6747 u64 64) u128 128),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3620,Z6912,(R u1 Z40 1)⟩,⟨Z1171,Z4619,Z1171,Z1171⟩,⟨(R u45 Z2084 45),(R Z5550 u100 100),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u113 Z2720 113),(R Z5837 u103 103),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u14 (R u8 Z261 8) 14),Z3831,(R (R (R Z7151 u40 40) u64 64) u128 128),(R u14 (R u8 Z261 8) 14)⟩,⟨Z1341,(R Z5318 u86 86),Z1341,Z1341⟩,⟨Z2235,Z5623,Z2235,Z2235⟩,⟨Z2876,Z6120,Z2876,Z2876⟩⟩,⟨⟨(R u28 (R u12 Z573 12) 28),(R Z4342 u86 86),(R (R Z7530 u64 64) u128 128),(R u28 (R u12 Z573 12) 28)⟩,⟨Z1500,Z5403,Z1500,Z1500⟩,⟨(R u45 Z2337 45),Z5696,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3028,(R Z6572 u40 40),Z3028,Z3028⟩⟩,⟨⟨Z986,Z4503,Z7749,Z986⟩,⟨(R (R Z1812 u100 100) u103 103),(R (R Z5473 u86 86) u103 103),(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u49 Z2530 49),(R (R Z5766 u100 100) u103 103),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨(R Z3234 u64 64),Z6772,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨Z87,Z3675,Z6964,Z87⟩,⟨Z1199,Z4651,Z1199,Z1199⟩,⟨Z2151,Z5572,Z2151,Z2151⟩,⟨Z2763,Z5854,Z2763,Z2763⟩⟩,⟨⟨(R u79 Z343 79),Z3877,Z7248,(R u79 Z343 79)⟩,⟨(R u28 Z1370 28),(R Z5344 u103 103),(R u28 Z1370 28),(R u28 Z1370 28)⟩,⟨(R u12 Z2251 12),Z5639,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R u113 Z2927 113),Z6220,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u80 (R u79 Z758 79) 80),(R Z4384 u100 100),(R (R Z7577 u64 64) u128 128),(R u80 (R u79 Z758 79) 80)⟩,⟨(R u29 Z1554 29),(R Z5424 u86 86),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2409 109),(R Z5712 u100 100),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3047,Z6636,Z3047,Z3047⟩⟩,⟨⟨(R u28 Z1004 28),Z4527,(R (R Z7781 u64 64) u128 128),(R u28 Z1004 28)⟩,⟨(R Z1844 u40 40),(R Z5489 u86 86),(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R u49 Z2577 49),(R Z5784 u100 100),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3333,Z6822,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3721,Z7002,(R u65 Z125 65)⟩,⟨(R u8 Z1217 8),Z4686,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨Z2180,(R Z5590 u103 103),Z2180,Z2180⟩,⟨Z2801,Z5870,Z2801,Z2801⟩⟩,⟨⟨(R u65 Z446 65),Z4270,Z7274,(R u65 Z446 65)⟩,⟨(R u28 Z1417 28),Z5364,(R u28 Z1417 28),(R u28 Z1417 28)⟩,⟨(R Z2291 u76 76),(R Z5655 u103 103),(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z2970,(R (R Z6400 u64 64) u128 128),Z2970,Z2970⟩⟩,⟨⟨Z905,(R Z4438 u103 103),Z7647,Z905⟩,⟨Z1606,(R Z5440 u86 86),Z1606,Z1606⟩,⟨Z2472,(R Z5728 u103 103),Z2472,Z2472⟩,⟨Z3080,(R (R Z6708 u64 64) u128 128),Z3080,Z3080⟩⟩,⟨⟨(R Z1036 u92 92),Z4552,(R (R (R Z7817 u40 40) u64 64) u128 128),(R Z1036 u92 92)⟩,⟨Z1953,(R Z5506 u86 86),Z1953,Z1953⟩,⟨(R u113 Z2615 113),Z5803,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3455,(R Z6856 u40 40),Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3543,(R Z6893 u40 40),(R u65 Z25 65)⟩,⟨Z1148,Z4596,Z1148,Z1148⟩,⟨(R Z1999 u40 40),(R Z5534 u103 103),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨Z2672,(R Z5825 u103 103),Z2672,Z2672⟩⟩,⟨⟨(R u1 Z195 1),Z3774,Z7108,(R u1 Z195 1)⟩,⟨(R u93 Z1299 93),Z4719,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2217,(R Z5611 u100 100),Z2217,Z2217⟩,⟨Z2844,Z6036,Z2844,Z2844⟩⟩,⟨⟨(R u12 Z522 12),(R Z4325 u86 86),(R (R Z7382 u64 64) u128 128),(R u12 Z522 12)⟩,⟨(R u29 (R Z1483 u13 13) 29),Z5389,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u109 Z2322 109),Z5677,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z2996,Z6488,Z2996,Z2996⟩⟩,⟨⟨Z962,Z4479,(R (R Z7684 u64 64) u128 128),Z962⟩,⟨Z1755,(R Z5460 u86 86),Z1755,Z1755⟩,⟨(R u113 Z2517 113),Z5751,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R Z3181 u64 64),Z6752,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3639,Z6920,(R u1 Z44 1)⟩,⟨Z1177,(R Z4630 u103 103),Z1177,Z1177⟩,⟨Z2107,Z5554,Z2107,Z2107⟩,⟨Z2736,Z5841,Z2736,Z2736⟩⟩,⟨⟨(R (R (R Z294 u72 72) u78 78) u86 86),Z3848,(R (R Z7171 u64 64) u128 128),(R (R (R Z294 u72 72) u78 78) u86 86)⟩,⟨Z1351,(R Z5322 u86 86),Z1351,Z1351⟩,⟨Z2239,(R Z5627 u103 103),Z2239,Z2239⟩,⟨Z2885,Z6148,Z2885,Z2885⟩⟩,⟨⟨(R u12 Z580 12),(R Z4351 u86 86),(R (R (R Z7545 u40 40) u64 64) u128 128),(R u12 Z580 12)⟩,⟨(R u29 Z1504 29),Z5408,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2357 109),Z5700,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3032,Z6588,Z3032,Z3032⟩⟩,⟨⟨(R u28 Z991 28),Z4510,Z7760,(R u28 Z991 28)⟩,⟨(R Z1817 u103 103),(R Z5477 u86 86),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2550 113),(R Z5771 u100 100),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨(R Z3259 u128 128),Z6799,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3682,Z6973,(R u1 Z91 1)⟩,⟨Z1203,Z4659,Z1203,Z1203⟩,⟨Z2159,Z5576,Z2159,Z2159⟩,⟨Z2774,Z5858,Z2774,Z2774⟩⟩,⟨⟨(R u8 Z359 8),Z3881,(R (R Z7256 u64 64) u128 128),(R u8 Z359 8)⟩,⟨Z1401,Z5349,Z1401,Z1401⟩,⟨(R u12 Z2255 12),Z5643,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z2942,Z6244,Z2942,Z2942⟩⟩,⟨⟨(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80),Z4402,(R Z7607 u40 40),(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80)⟩,⟨(R u29 Z1566 29),(R Z5428 u86 86),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 (R u79 Z2421 79) 109),(R Z5716 u100 100),(R u109 (R u79 Z2421 79) 109),(R u109 (R u79 Z2421 79) 109)⟩,⟨Z3051,(R (R Z6651 u64 64) u128 128),Z3051,Z3051⟩⟩,⟨⟨Z1008,Z4532,(R (R Z7793 u64 64) u128 128),Z1008⟩,⟨(R u109 Z1906 109),(R Z5494 u86 86),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2587 49),(R Z5788 u100 100),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3341,(R (R Z6828 u64 64) u128 128),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3737,(R (R Z7008 u64 64) u128 128),(R u65 Z129 65)⟩,⟨(R u8 Z1221 8),Z4692,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z2185,Z5594,Z2185,Z2185⟩,⟨Z2807,Z5960,Z2807,Z2807⟩⟩,⟨⟨(R u14 (R u12 Z460 12) 14),Z4280,(R (R Z7291 u64 64) u128 128),(R u14 (R u12 Z460 12) 14)⟩,⟨(R u28 (R u12 Z1421 12) 28),Z5369,(R u28 (R u12 Z1421 12) 28),(R u28 (R u12 Z1421 12) 28)⟩,⟨(R u45 Z2297 45),Z5660,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2976,(R Z6420 u40 40),Z2976,Z2976⟩⟩,⟨⟨Z923,Z4450,Z7654,Z923⟩,⟨(R (R Z1654 u92 92) u128 128),(R (R Z5444 u86 86) u100 100),(R (R Z1654 u92 92) u128 128),(R (R Z1654 u92 92) u128 128)⟩,⟨(R Z2482 u128 128),Z5732,(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨(R Z3099 u128 128),Z6721,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R Z1040 u92 92),(R (R Z4560 u100 100) u103 103),(R (R Z7831 u64 64) u128 128),(R Z1040 u92 92)⟩,⟨Z1961,(R Z5511 u100 100),Z1961,Z1961⟩,⟨Z2628,Z5807,Z2628,Z2628⟩,⟨Z3489,Z6863,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3594,Z6903,(R u65 Z29 65)⟩,⟨Z1157,Z4603,Z1157,Z1157⟩,⟨Z2070,Z5538,Z2070,Z2070⟩,⟨(R Z2678 u100 100),(R Z5829 u103 103),(R Z2678 u100 100),(R Z2678 u100 100)⟩⟩,⟨⟨(R u65 Z226 65),Z3810,(R (R Z7117 u64 64) u128 128),(R u65 Z226 65)⟩,⟨(R u28 Z1311 28),Z4727,(R u28 Z1311 28),(R u28 Z1311 28)⟩,⟨Z2223,(R Z5615 u100 100),Z2223,Z2223⟩,⟨(R (R Z2864 u40 40) u64 64),Z6076,(R (R Z2864 u40 40) u64 64),(R (R Z2864 u40 40) u64 64)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4329 u86 86) u100 100),Z7495,(R u79 Z555 79)⟩,⟨(R u93 Z1488 93),(R Z5393 u103 103),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2329,(R Z5682 u103 103),Z2329,Z2329⟩,⟨Z3005,Z6544,Z3005,Z3005⟩⟩,⟨⟨Z970,Z4488,Z7735,Z970⟩,⟨(R Z1761 u100 100),(R (R Z5464 u86 86) u100 100),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2522,(R Z5755 u100 100),Z2522,Z2522⟩,⟨(R Z3205 u128 128),Z6758,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3651,Z6947,(R u65 Z64 65)⟩,⟨Z1181,(R Z4638 u103 103),Z1181,Z1181⟩,⟨(R u109 Z2121 109),(R Z5561 u103 103),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2748,Z5845,Z2748,Z2748⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),Z3855,Z7186,(R (R Z298 u78 78) u86 86)⟩,⟨(R Z1356 u92 92),Z5329,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨Z2243,(R Z5631 u103 103),Z2243,Z2243⟩,⟨(R Z2891 u128 128),Z6184,(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),(R Z4358 u86 86),(R (R Z7560 u64 64) u128 128),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5412,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u109 Z2363 109),Z5704,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3037,(R Z6604 u40 40),Z3037,Z3037⟩⟩,⟨⟨Z996,(R Z4515 u100 100),(R (R Z7768 u64 64) u128 128),Z996⟩,⟨Z1826,(R (R Z5481 u86 86) u103 103),Z1826,Z1826⟩,⟨(R u113 Z2554 113),(R Z5775 u100 100),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3317,Z6809,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3704,(R (R Z6981 u64 64) u128 128),(R u1 Z101 1)⟩,⟨(R u8 Z1209 8),Z4666,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z2170,Z5580,Z2170,Z2170⟩,⟨(R Z2783 u86 86),Z5862,(R Z2783 u86 86),(R Z2783 u86 86)⟩⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u40 40),Z3885,(R (R Z7264 u64 64) u128 128),(R (R (R u8 Z377 8) u16 16) u40 40)⟩,⟨(R Z1408 u92 92),(R Z5353 u100 100),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u12 Z2260 12),Z5647,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z2953,(R Z6264 u40 40),Z2953,Z2953⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4410,(R (R Z7622 u64 64) u128 128),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 (R u79 Z1582 79) 93),(R Z5432 u86 86),(R u93 (R u79 Z1582 79) 93),(R u93 (R u79 Z1582 79) 93)⟩,⟨(R (R Z2457 u16 16) u40 40),Z5720,(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,⟨(R u28 Z3056 28),Z6668,(R u28 Z3056 28),(R u28 Z3056 28)⟩⟩,⟨⟨Z1019,Z4539,(R Z7800 u40 40),Z1019⟩,⟨Z1943,(R Z5498 u86 86),Z1943,Z1943⟩,⟨(R u49 Z2591 49),(R Z5792 u103 103),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3393,Z6842,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z152 8) 12),Z3756,(R (R (R Z7015 u40 40) u64 64) u128 128),(R u12 (R u8 Z152 8) 12)⟩,⟨Z1245,Z4699,Z1245,Z1245⟩,⟨Z2189,Z5599,Z2189,Z2189⟩,⟨Z2820,Z5984,Z2820,Z2820⟩⟩,⟨⟨(R u14 Z478 14),Z4296,Z7336,(R u14 Z478 14)⟩,⟨(R u28 Z1426 28),(R Z5375 u100 100),(R u28 Z1426 28),(R u28 Z1426 28)⟩,⟨(R u45 Z2302 45),(R Z5665 u100 100),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z2984,Z6436,Z2984,Z2984⟩⟩,⟨⟨(R Z930 u86 86),Z4459,(R Z7661 u40 40),(R Z930 u86 86)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5448 u86 86),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2505 49),Z5737,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R (R Z3103 u92 92) u128 128),Z6725,(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩,⟨⟨(R u93 Z1082 93),(R Z4568 u100 100),(R (R Z7847 u64 64) u128 128),(R u93 Z1082 93)⟩,⟨Z1967,Z5516,Z1967,Z1967⟩,⟨Z2649,Z5811,Z2649,Z2649⟩,⟨Z3498,(R (R Z6868 u64 64) u128 128),Z3498,Z3498⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3527,Z6884,(R u1 Z18 1)⟩,⟨Z1108,(R Z4579 u100 100),Z1108,Z1108⟩,⟨Z1973,Z5525,Z1973,Z1973⟩,⟨Z2654,Z5816,Z2654,Z2654⟩⟩,⟨⟨(R u12 Z161 12),Z3763,(R (R Z7030 u64 64) u128 128),(R u12 Z161 12)⟩,⟨Z1254,Z4706,Z1254,Z1254⟩,⟨Z2209,Z5604,Z2209,Z2209⟩,⟨Z2835,Z6008,Z2835,Z2835⟩⟩,⟨⟨(R (R Z508 u76 76) u78 78),Z4308,(R (R Z7369 u64 64) u128 128),(R (R Z508 u76 76) u78 78)⟩,⟨(R u28 (R u12 Z1432 12) 28),(R Z5381 u100 100),(R u28 (R u12 Z1432 12) 28),(R u28 (R u12 Z1432 12) 28)⟩,⟨(R u109 Z2313 109),(R Z5670 u100 100),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z2989,Z6460,Z2989,Z2989⟩⟩,⟨⟨Z936,Z4468,Z7669,Z936⟩,⟨Z1712,(R Z5453 u86 86),Z1712,Z1712⟩,⟨(R u113 Z2510 113),Z5743,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R Z6740 u40 40),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩⟩,⟨⟨⟨Z35,Z3617,(R Z6909 u40 40),Z35⟩,⟨Z1166,Z4614,Z1166,Z1166⟩,⟨(R (R (R Z2081 u72 72) u100 100) u103 103),(R Z5547 u100 100),(R (R (R Z2081 u72 72) u100 100) u103 103),(R (R (R Z2081 u72 72) u100 100) u103 103)⟩,⟨(R u113 Z2713 113),(R Z5834 u103 103),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z244 u77 77),Z3827,(R Z7145 u40 40),(R Z244 u77 77)⟩,⟨(R u28 Z1323 28),(R Z5314 u86 86),(R u28 Z1323 28),(R u28 Z1323 28)⟩,⟨Z2231,Z5620,Z2231,Z2231⟩,⟨Z2870,(R (R Z6100 u64 64) u128 128),Z2870,Z2870⟩⟩,⟨⟨(R u12 Z567 12),(R Z4336 u86 86),(R (R Z7511 u64 64) u128 128),(R u12 Z567 12)⟩,⟨(R u93 Z1495 93),Z5399,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2334 45),Z5693,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3018,Z6564,Z3018,Z3018⟩⟩,⟨⟨Z983,Z4498,(R Z7743 u40 40),Z983⟩,⟨Z1789,(R (R Z5470 u86 86) u100 100),Z1789,Z1789⟩,⟨(R u49 Z2527 49),(R (R Z5762 u100 100) u103 103),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3211,Z6767,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3671,Z6961,(R u65 Z69 65)⟩,⟨Z1196,(R Z4646 u103 103),Z1196,Z1196⟩,⟨Z2144,Z5567,Z2144,Z2144⟩,⟨Z2755,Z5850,Z2755,Z2755⟩⟩,⟨⟨(R u8 Z310 8),Z3873,Z7233,(R u8 Z310 8)⟩,⟨(R u28 Z1364 28),Z5341,(R u28 Z1364 28),(R u28 Z1364 28)⟩,⟨Z2248,Z5636,Z2248,Z2248⟩,⟨(R u49 Z2907 49),Z6208,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R u80 (R u79 Z755 79) 80),(R Z4366 u86 86),Z7571,(R u80 (R u79 Z755 79) 80)⟩,⟨(R u93 Z1533 93),(R (R Z5421 u86 86) u100 100),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2393 45),(R (R Z5709 u100 100) u103 103),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3044,(R Z6624 u40 40),Z3044,Z3044⟩⟩,⟨⟨Z1001,(R Z4523 u103 103),Z7776,Z1001⟩,⟨Z1834,(R (R Z5486 u86 86) u103 103),Z1834,Z1834⟩,⟨Z2574,(R Z5781 u100 100),Z2574,Z2574⟩,⟨Z3326,Z6819,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3716,Z6996,(R u65 Z116 65)⟩,⟨Z1214,Z4675,Z1214,Z1214⟩,⟨Z2177,Z5587,Z2177,Z2177⟩,⟨Z2795,Z5867,Z2795,Z2795⟩⟩,⟨⟨(R Z429 u13 13),Z4260,(R Z7270 u40 40),(R Z429 u13 13)⟩,⟨(R u28 Z1414 28),Z5360,(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨Z2274,Z5652,Z2274,Z2274⟩,⟨Z2963,Z6284,Z2963,Z2963⟩⟩,⟨⟨Z883,(R Z4430 u100 100),(R Z7644 u40 40),Z883⟩,⟨(R u93 (R u79 Z1593 79) 93),(R Z5437 u86 86),(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,⟨Z2466,(R Z5725 u103 103),Z2466,Z2466⟩,⟨(R u28 Z3067 28),Z6696,(R u28 Z3067 28),(R u28 Z3067 28)⟩⟩,⟨⟨Z1028,Z4548,(R (R (R Z7811 u40 40) u64 64) u128 128),Z1028⟩,⟨Z1949,(R Z5503 u86 86),Z1949,Z1949⟩,⟨(R u113 Z2612 113),Z5797,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3451,Z6851,Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3536,Z6889,(R u65 Z22 65)⟩,⟨Z1118,(R Z4587 u100 100),Z1118,Z1118⟩,⟨Z1990,Z5529,Z1990,Z1990⟩,⟨Z2665,(R Z5822 u103 103),Z2665,Z2665⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z3769,(R (R Z7094 u64 64) u128 128),(R (R Z191 u76 76) u100 100)⟩,⟨(R u93 Z1287 93),Z4714,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2213,(R Z5608 u100 100),Z2213,Z2213⟩,⟨(R Z2839 u103 103),Z6024,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z512,(R Z4316 u86 86),(R Z7374 u40 40),Z512⟩,⟨(R u29 Z1472 29),Z5385,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2318 109),Z5674,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z2993,Z6476,Z2993,Z2993⟩⟩,⟨⟨Z958,(R Z4474 u100 100),Z7676,Z958⟩,⟨Z1735,(R Z5457 u86 86),Z1735,Z1735⟩,⟨(R u113 Z2514 113),Z5747,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6748,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3632,Z6913,(R u1 Z41 1)⟩,⟨Z1172,Z4620,Z1172,Z1172⟩,⟨(R u45 Z2090 45),(R Z5551 u103 103),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u113 Z2726 113),Z5838,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u14 (R u8 Z262 8) 14),Z3832,Z7154,(R u14 (R u8 Z262 8) 14)⟩,⟨Z1342,(R (R Z5319 u86 86) u103 103),Z1342,Z1342⟩,⟨Z2236,Z5624,Z2236,Z2236⟩,⟨Z2878,Z6124,Z2878,Z2878⟩⟩,⟨⟨(R u12 Z574 12),(R Z4344 u86 86),Z7534,(R u12 Z574 12)⟩,⟨(R u29 Z1501 29),Z5404,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 (R u14 Z2338 14) 45),Z5697,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z3029,Z6576,Z3029,Z3029⟩⟩,⟨⟨Z988,Z4504,Z7751,Z988⟩,⟨(R (R Z1813 u100 100) u103 103),(R Z5474 u86 86),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u49 Z2531 49),(R (R Z5767 u100 100) u103 103),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨(R Z3235 u64 64),(R (R Z6778 u64 64) u128 128),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨Z88,Z3677,Z6966,Z88⟩,⟨Z1200,Z4652,Z1200,Z1200⟩,⟨Z2154,Z5573,Z2154,Z2154⟩,⟨Z2768,Z5855,Z2768,Z2768⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3878,(R Z7249 u40 40),(R (R Z349 u72 72) u103 103)⟩,⟨Z1375,Z5345,Z1375,Z1375⟩,⟨(R u12 Z2252 12),Z5640,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨(R u113 Z2928 113),Z6224,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u80 (R u79 Z759 79) 80),(R Z4390 u103 103),(R (R Z7596 u64 64) u128 128),(R u80 (R u79 Z759 79) 80)⟩,⟨(R u29 Z1555 29),(R Z5425 u86 86),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2411 109),(R Z5713 u100 100),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3048,Z6640,Z3048,Z3048⟩⟩,⟨⟨Z1005,Z4529,(R (R Z7786 u64 64) u128 128),Z1005⟩,⟨Z1871,(R Z5490 u86 86),Z1871,Z1871⟩,⟨(R u49 Z2578 49),(R Z5785 u100 100),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3335,Z6823,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3722,Z7003,(R u65 Z126 65)⟩,⟨(R u8 Z1218 8),Z4687,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z2182,Z5591,Z2182,Z2182⟩,⟨Z2802,Z5871,Z2802,Z2802⟩⟩,⟨⟨(R u65 Z447 65),(R Z4274 u100 100),Z7275,(R u65 Z447 65)⟩,⟨(R u28 Z1418 28),Z5366,(R u28 Z1418 28),(R u28 Z1418 28)⟩,⟨(R (R Z2292 u76 76) u100 100),Z5657,(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨Z2972,Z6404,Z2972,Z2972⟩⟩,⟨⟨Z906,Z4442,(R (R Z7651 u64 64) u128 128),Z906⟩,⟨(R (R Z1630 u16 16) u64 64),(R Z5441 u86 86),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u80 Z2474 80),(R Z5729 u103 103),(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3081,(R (R Z6712 u64 64) u128 128),Z3081,Z3081⟩⟩,⟨⟨(R Z1037 u92 92),(R Z4555 u100 100),(R (R Z7822 u64 64) u128 128),(R Z1037 u92 92)⟩,⟨Z1956,(R Z5507 u86 86),Z1956,Z1956⟩,⟨(R u113 Z2616 113),Z5804,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3456,(R Z6857 u40 40),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3566,Z6894,(R u65 Z26 65)⟩,⟨Z1152,Z4599,Z1152,Z1152⟩,⟨(R Z2001 u40 40),Z5535,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R Z2675 u100 100),(R Z5826 u103 103),(R Z2675 u100 100),(R Z2675 u100 100)⟩⟩,⟨⟨(R u1 Z207 1),Z3793,Z7109,(R u1 Z207 1)⟩,⟨Z1307,Z4722,Z1307,Z1307⟩,⟨Z2219,(R Z5612 u100 100),Z2219,Z2219⟩,⟨Z2847,Z6040,Z2847,Z2847⟩⟩,⟨⟨(R u79 Z550 79),(R Z4326 u86 86),(R (R Z7387 u64 64) u128 128),(R u79 Z550 79)⟩,⟨(R u93 Z1484 93),(R Z5390 u103 103),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2323 109),Z5678,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z2997,(R (R Z6492 u64 64) u128 128),Z2997,Z2997⟩⟩,⟨⟨Z967,Z4480,(R (R Z7686 u64 64) u128 128),Z967⟩,⟨Z1756,(R Z5461 u86 86),Z1756,Z1756⟩,⟨(R u113 Z2518 113),Z5752,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R Z3182 u64 64),Z6754,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3642,(R Z6924 u40 40),(R u1 Z45 1)⟩,⟨Z1178,(R Z4631 u103 103),Z1178,Z1178⟩,⟨(R u109 Z2110 109),Z5557,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2742,Z5842,Z2742,Z2742⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z3849,Z7176,(R (R Z295 u72 72) u78 78)⟩,⟨Z1353,(R Z5323 u86 86),Z1353,Z1353⟩,⟨Z2240,(R Z5628 u103 103),Z2240,Z2240⟩,⟨(R Z2887 u128 128),Z6164,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R u28 (R u12 Z581 12) 28),(R Z4352 u86 86),Z7547,(R u28 (R u12 Z581 12) 28)⟩,⟨(R u29 Z1505 29),Z5409,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2358 109),Z5701,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3033,Z6592,Z3033,Z3033⟩⟩,⟨⟨Z992,Z4511,(R (R Z7762 u64 64) u128 128),Z992⟩,⟨Z1820,(R Z5478 u86 86),Z1820,Z1820⟩,⟨(R u113 Z2551 113),(R Z5772 u100 100),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨(R Z3260 u128 128),Z6803,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3684,(R Z6974 u40 40),(R u1 Z92 1)⟩,⟨(R u8 Z1204 8),Z4662,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z2164,Z5577,Z2164,Z2164⟩,⟨Z2777,Z5859,Z2777,Z2777⟩⟩,⟨⟨(R u8 Z365 8),Z3882,(R Z7257 u40 40),(R u8 Z365 8)⟩,⟨Z1404,Z5350,Z1404,Z1404⟩,⟨(R u12 Z2257 12),Z5644,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z2946,Z6248,Z2946,Z2946⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4403,(R (R (R Z7611 u40 40) u64 64) u128 128),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1568 29),(R Z5429 u86 86),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 (R u79 Z2424 79) 109),(R Z5717 u103 103),(R u109 (R u79 Z2424 79) 109),(R u109 (R u79 Z2424 79) 109)⟩,⟨Z3052,(R (R Z6652 u64 64) u128 128),Z3052,Z3052⟩⟩,⟨⟨(R u28 Z1009 28),Z4535,(R (R Z7795 u64 64) u128 128),(R u28 Z1009 28)⟩,⟨(R u109 Z1917 109),(R Z5495 u86 86),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u49 Z2588 49),(R Z5789 u103 103),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3361,Z6839,Z3361,Z3361⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3738,(R Z7009 u40 40),(R u65 Z130 65)⟩,⟨Z1232,Z4694,Z1232,Z1232⟩,⟨Z2186,Z5595,Z2186,Z2186⟩,⟨Z2815,Z5964,Z2815,Z2815⟩⟩,⟨⟨(R u14 (R u12 Z471 12) 14),(R Z4284 u103 103),(R (R Z7319 u64 64) u128 128),(R u14 (R u12 Z471 12) 14)⟩,⟨(R u28 (R u12 Z1423 12) 28),Z5370,(R u28 (R u12 Z1423 12) 28),(R u28 (R u12 Z1423 12) 28)⟩,⟨(R u45 Z2298 45),Z5661,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z2978,Z6424,Z2978,Z2978⟩⟩,⟨⟨Z924,Z4451,Z7655,Z924⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5445 u86 86),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2490 49),Z5734,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R (R Z3100 u92 92) u128 128),Z6722,(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩,⟨⟨(R Z1041 u92 92),(R Z4562 u100 100),(R (R Z7832 u64 64) u128 128),(R Z1041 u92 92)⟩,⟨Z1962,Z5512,Z1962,Z1962⟩,⟨Z2645,Z5808,Z2645,Z2645⟩,⟨Z3493,Z6864,Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3595,Z6904,(R u65 Z30 65)⟩,⟨Z1158,Z4604,Z1158,Z1158⟩,⟨(R (R Z2077 u100 100) u103 103),Z5539,(R (R Z2077 u100 100) u103 103),(R (R Z2077 u100 100) u103 103)⟩,⟨(R Z2679 u100 100),(R Z5830 u103 103),(R Z2679 u100 100),(R Z2679 u100 100)⟩⟩,⟨⟨(R u65 Z227 65),Z3813,(R Z7129 u40 40),(R u65 Z227 65)⟩,⟨Z1315,Z4730,Z1315,Z1315⟩,⟨Z2224,(R Z5616 u100 100),Z2224,Z2224⟩,⟨(R (R Z2865 u40 40) u64 64),Z6080,(R (R Z2865 u40 40) u64 64),(R (R Z2865 u40 40) u64 64)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4330 u86 86) u100 100),(R (R Z7500 u64 64) u128 128),(R u79 Z556 79)⟩,⟨(R u93 Z1489 93),(R Z5394 u103 103),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2330 45),(R Z5683 u103 103),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3006,Z6548,Z3006,Z3006⟩⟩,⟨⟨Z971,Z4490,Z7736,Z971⟩,⟨(R Z1762 u100 100),(R (R (R Z5465 u86 86) u100 100) u103 103),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u49 Z2523 49),(R Z5756 u100 100),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R Z3206 u128 128),Z6760,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3652,Z6952,(R u65 Z65 65)⟩,⟨Z1184,(R Z4639 u103 103),Z1184,Z1184⟩,⟨(R u109 Z2122 109),(R Z5563 u103 103),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2749,Z5846,Z2749,Z2749⟩⟩,⟨⟨(R (R (R Z299 u72 72) u78 78) u86 86),Z3857,Z7203,(R (R (R Z299 u72 72) u78 78) u86 86)⟩,⟨(R Z1357 u92 92),(R Z5330 u100 100),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨Z2244,Z5632,Z2244,Z2244⟩,⟨(R Z2892 u128 128),Z6187,(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),(R Z4359 u86 86),(R (R Z7563 u64 64) u128 128),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R u29 Z1509 29),Z5413,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2382,Z5705,Z2382,Z2382⟩,⟨Z3038,(R Z6608 u40 40),Z3038,Z3038⟩⟩,⟨⟨(R u28 Z997 28),Z4518,(R Z7769 u40 40),(R u28 Z997 28)⟩,⟨Z1827,(R (R Z5482 u86 86) u103 103),Z1827,Z1827⟩,⟨(R u113 Z2555 113),(R Z5776 u100 100),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3318,(R Z6810 u40 40),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3708,Z6992,(R u1 Z102 1)⟩,⟨Z1210,Z4667,Z1210,Z1210⟩,⟨Z2171,Z5581,Z2171,Z2171⟩,⟨(R Z2784 u86 86),Z5863,(R Z2784 u86 86),(R Z2784 u86 86)⟩⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u40 40),Z3886,(R Z7265 u40 40),(R (R (R u8 Z378 8) u16 16) u40 40)⟩,⟨(R Z1409 u92 92),(R Z5355 u103 103),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u12 Z2261 12),Z5648,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z2958,Z6268,Z2958,Z2958⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4414,(R (R Z7626 u64 64) u128 128),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1583 93),(R (R Z5433 u86 86) u100 100),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R (R Z2458 u16 16) u64 64),Z5721,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3060,(R (R Z6672 u64 64) u128 128),Z3060,Z3060⟩⟩,⟨⟨Z1021,Z4542,(R (R (R Z7802 u40 40) u64 64) u128 128),Z1021⟩,⟨(R Z1945 u40 40),(R Z5499 u86 86),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u113 Z2602 113),(R Z5793 u103 103),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3395,(R (R Z6847 u64 64) u128 128),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u8 Z154 8),Z3758,Z7016,(R u8 Z154 8)⟩,⟨(R (R Z1248 u72 72) u86 86),Z4700,(R (R Z1248 u72 72) u86 86),(R (R Z1248 u72 72) u86 86)⟩,⟨Z2197,(R Z5600 u103 103),Z2197,Z2197⟩,⟨Z2822,Z5992,Z2822,Z2822⟩⟩,⟨⟨Z495,Z4298,(R (R Z7342 u64 64) u128 128),Z495⟩,⟨(R u28 (R u12 Z1427 12) 28),(R Z5376 u100 100),(R u28 (R u12 Z1427 12) 28),(R u28 (R u12 Z1427 12) 28)⟩,⟨(R u45 Z2303 45),(R Z5666 u100 100),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z2985,Z6440,Z2985,Z2985⟩⟩,⟨⟨(R Z931 u86 86),Z4462,(R Z7662 u40 40),(R Z931 u86 86)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5449 u86 86),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2506 113),Z5739,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R (R Z3104 u92 92) u128 128),(R (R Z6730 u64 64) u128 128),(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩,⟨⟨(R u93 Z1083 93),(R Z4572 u100 100),(R (R Z7848 u64 64) u128 128),(R u93 Z1083 93)⟩,⟨Z1968,Z5517,Z1968,Z1968⟩,⟨Z2650,Z5812,Z2650,Z2650⟩,⟨Z3500,(R (R Z6873 u64 64) u128 128),Z3500,Z3500⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3528,Z6885,(R u65 Z19 65)⟩,⟨Z1111,(R Z4580 u100 100),Z1111,Z1111⟩,⟨Z1974,Z5526,Z1974,Z1974⟩,⟨Z2659,(R Z5817 u103 103),Z2659,Z2659⟩⟩,⟨⟨(R (R Z188 u72 72) u76 76),Z3764,(R (R Z7035 u64 64) u128 128),(R (R Z188 u72 72) u76 76)⟩,⟨(R u29 Z1255 29),Z4707,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2210,Z5605,Z2210,Z2210⟩,⟨(R Z2836 u103 103),Z6012,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R Z509 u76 76),Z4310,(R Z7370 u40 40),(R Z509 u76 76)⟩,⟨(R u28 (R u12 Z1433 12) 28),(R Z5382 u103 103),(R u28 (R u12 Z1433 12) 28),(R u28 (R u12 Z1433 12) 28)⟩,⟨(R u109 Z2314 109),(R Z5671 u100 100),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2990,(R Z6464 u40 40),Z2990,Z2990⟩⟩,⟨⟨Z953,Z4470,Z7670,Z953⟩,⟨Z1723,(R (R Z5454 u86 86) u100 100),Z1723,Z1723⟩,⟨(R u113 Z2511 113),Z5744,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z6741,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3618,Z6910,(R u1 Z38 1)⟩,⟨Z1167,Z4616,Z1167,Z1167⟩,⟨(R (R Z2082 u72 72) u100 100),(R Z5548 u100 100),(R (R Z2082 u72 72) u100 100),(R (R Z2082 u72 72) u100 100)⟩,⟨(R u113 Z2714 113),(R Z5835 u103 103),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z247,Z3829,(R Z7146 u40 40),Z247⟩,⟨Z1327,(R Z5316 u86 86),Z1327,Z1327⟩,⟨Z2232,Z5621,Z2232,Z2232⟩,⟨Z2872,Z6104,Z2872,Z2872⟩⟩,⟨⟨(R u28 (R u12 Z568 12) 28),(R (R Z4338 u86 86) u103 103),Z7524,(R u28 (R u12 Z568 12) 28)⟩,⟨(R u93 Z1497 93),Z5400,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2335 45),Z5694,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3023,(R (R Z6567 u64 64) u128 128),Z3023,Z3023⟩⟩,⟨⟨Z984,Z4499,(R (R (R Z7747 u40 40) u64 64) u128 128),Z984⟩,⟨Z1791,(R (R Z5471 u86 86) u100 100),Z1791,Z1791⟩,⟨(R u49 Z2528 49),(R (R Z5764 u100 100) u103 103),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨(R Z3232 u64 64),Z6770,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3672,Z6962,(R u65 Z70 65)⟩,⟨Z1197,(R Z4647 u103 103),Z1197,Z1197⟩,⟨Z2145,Z5569,Z2145,Z2145⟩,⟨Z2757,Z5851,Z2757,Z2757⟩⟩,⟨⟨(R Z326 u15 15),Z3874,Z7235,(R Z326 u15 15)⟩,⟨(R u28 Z1368 28),(R Z5342 u100 100),(R u28 Z1368 28),(R u28 Z1368 28)⟩,⟨(R u12 Z2249 12),Z5637,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R u49 Z2908 49),Z6212,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R u80 (R u79 Z756 79) 80),(R Z4368 u86 86),Z7572,(R u80 (R u79 Z756 79) 80)⟩,⟨(R (R Z1552 u78 78) u86 86),(R Z5422 u86 86),(R (R Z1552 u78 78) u86 86),(R (R Z1552 u78 78) u86 86)⟩,⟨(R u45 Z2394 45),(R Z5710 u100 100),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3045,(R (R (R Z6628 u40 40) u64 64) u128 128),Z3045,Z3045⟩⟩,⟨⟨Z1002,(R Z4524 u103 103),Z7777,Z1002⟩,⟨Z1838,(R (R Z5487 u86 86) u103 103),Z1838,Z1838⟩,⟨Z2575,(R Z5782 u100 100),Z2575,Z2575⟩,⟨Z3328,Z6820,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3718,(R (R Z7000 u64 64) u128 128),(R u65 Z117 65)⟩,⟨(R u8 Z1215 8),Z4679,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z2178,(R Z5588 u100 100),Z2178,Z2178⟩,⟨Z2796,Z5868,Z2796,Z2796⟩⟩,⟨⟨(R u65 Z434 65),Z4262,(R (R (R Z7271 u40 40) u64 64) u128 128),(R u65 Z434 65)⟩,⟨(R u28 Z1415 28),Z5361,(R u28 Z1415 28),(R u28 Z1415 28)⟩,⟨Z2280,(R Z5653 u100 100),Z2280,Z2280⟩,⟨Z2965,Z6288,Z2965,Z2965⟩⟩,⟨⟨Z894,(R Z4432 u100 100),Z7645,Z894⟩,⟨(R u93 Z1594 93),(R Z5438 u86 86),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u80 Z2468 80),(R Z5726 u103 103),(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨(R u28 Z3068 28),(R (R Z6700 u64 64) u128 128),(R u28 Z3068 28),(R u28 Z3068 28)⟩⟩,⟨⟨Z1031,Z4550,(R (R (R Z7814 u40 40) u64 64) u128 128),Z1031⟩,⟨(R Z1950 u40 40),(R Z5504 u86 86),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u113 Z2613 113),Z5799,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3452,Z6853,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3538,Z6891,(R u65 Z23 65)⟩,⟨Z1119,(R Z4588 u100 100),Z1119,Z1119⟩,⟨Z1996,Z5531,Z1996,Z1996⟩,⟨Z2667,(R Z5823 u103 103),Z2667,Z2667⟩⟩,⟨⟨(R (R (R Z192 u72 72) u76 76) u100 100),Z3771,Z7100,(R (R (R Z192 u72 72) u76 76) u100 100)⟩,⟨(R u93 Z1292 93),Z4716,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2214,(R (R Z5609 u100 100) u103 103),Z2214,Z2214⟩,⟨Z2840,(R (R Z6028 u64 64) u128 128),Z2840,Z2840⟩⟩,⟨⟨(R u12 Z515 12),(R Z4318 u86 86),(R Z7375 u40 40),(R u12 Z515 12)⟩,⟨(R u29 Z1474 29),Z5386,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2319 109),Z5675,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z2994,Z6480,Z2994,Z2994⟩⟩,⟨⟨Z959,(R Z4475 u100 100),(R (R Z7677 u64 64) u128 128),Z959⟩,⟨Z1736,(R Z5458 u86 86),Z1736,Z1736⟩,⟨(R u113 Z2515 113),Z5748,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6750,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3633,Z6914,(R u1 Z42 1)⟩,⟨Z1173,(R Z4623 u103 103),Z1173,Z1173⟩,⟨(R u45 Z2095 45),Z5552,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z2731,Z5839,Z2731,Z2731⟩⟩,⟨⟨(R u8 Z263 8),Z3842,(R (R Z7157 u64 64) u128 128),(R u8 Z263 8)⟩,⟨Z1343,(R Z5320 u86 86),Z1343,Z1343⟩,⟨Z2237,(R Z5625 u103 103),Z2237,Z2237⟩,⟨Z2879,Z6132,Z2879,Z2879⟩⟩,⟨⟨(R u28 (R u12 Z575 12) 28),(R Z4345 u86 86),Z7536,(R u28 (R u12 Z575 12) 28)⟩,⟨(R u29 Z1502 29),Z5406,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 (R u14 Z2339 14) 45),Z5698,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z3030,Z6580,Z3030,Z3030⟩⟩,⟨⟨Z989,Z4506,(R (R Z7753 u64 64) u128 128),Z989⟩,⟨(R (R Z1814 u100 100) u103 103),(R Z5475 u86 86),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u49 Z2532 49),(R Z5769 u100 100),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3237,Z6794,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3679,(R (R Z6970 u64 64) u128 128),(R u1 Z89 1)⟩,⟨Z1201,Z4655,Z1201,Z1201⟩,⟨Z2156,Z5574,Z2156,Z2156⟩,⟨Z2771,Z5856,Z2771,Z2771⟩⟩,⟨⟨(R u8 Z354 8),Z3879,Z7250,(R u8 Z354 8)⟩,⟨Z1380,Z5347,Z1380,Z1380⟩,⟨Z2253,Z5641,Z2253,Z2253⟩,⟨(R u113 Z2933 113),Z6228,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u79 (R Z776 u77 77) 79),(R Z4392 u103 103),Z7602,(R u79 (R Z776 u77 77) 79)⟩,⟨(R u29 Z1557 29),(R Z5426 u86 86),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 (R u79 Z2412 79) 109),(R Z5714 u100 100),(R u109 (R u79 Z2412 79) 109),(R u109 (R u79 Z2412 79) 109)⟩,⟨Z3049,Z6644,Z3049,Z3049⟩⟩,⟨⟨(R u28 Z1006 28),Z4530,Z7788,(R u28 Z1006 28)⟩,⟨(R u45 Z1873 45),(R Z5491 u86 86),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u49 Z2579 49),(R Z5786 u100 100),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3337,Z6824,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3733,Z7004,(R u65 Z127 65)⟩,⟨Z1219,Z4688,Z1219,Z1219⟩,⟨Z2183,Z5592,Z2183,Z2183⟩,⟨Z2804,Z5872,Z2804,Z2804⟩⟩,⟨⟨(R Z455 u77 77),(R Z4276 u100 100),(R (R Z7277 u64 64) u128 128),(R Z455 u77 77)⟩,⟨(R u28 (R u12 Z1419 12) 28),Z5367,(R u28 (R u12 Z1419 12) 28),(R u28 (R u12 Z1419 12) 28)⟩,⟨(R (R Z2293 u76 76) u100 100),Z5658,(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,⟨Z2973,Z6412,Z2973,Z2973⟩⟩,⟨⟨Z907,Z4444,(R Z7652 u40 40),Z907⟩,⟨(R u80 Z1640 80),(R Z5442 u86 86),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u80 Z2476 80),(R Z5730 u103 103),(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3086,Z6714,Z3086,Z3086⟩⟩,⟨⟨Z1038,(R Z4556 u100 100),(R (R Z7826 u64 64) u128 128),Z1038⟩,⟨Z1957,(R Z5508 u86 86),Z1957,Z1957⟩,⟨(R u113 Z2617 113),Z5805,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3458,(R Z6858 u40 40),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3589,Z6896,(R u65 Z27 65)⟩,⟨Z1154,Z4600,Z1154,Z1154⟩,⟨(R Z2002 u40 40),Z5536,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2676,(R Z5827 u103 103),Z2676,Z2676⟩⟩,⟨⟨(R Z218 u13 13),Z3794,(R Z7110 u40 40),(R Z218 u13 13)⟩,⟨(R u28 Z1309 28),Z4723,(R u28 Z1309 28),(R u28 Z1309 28)⟩,⟨Z2220,(R Z5613 u100 100),Z2220,Z2220⟩,⟨Z2853,Z6064,Z2853,Z2853⟩⟩,⟨⟨(R u79 Z551 79),(R Z4327 u86 86),(R (R Z7391 u64 64) u128 128),(R u79 Z551 79)⟩,⟨(R u93 Z1485 93),(R Z5391 u103 103),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2325 109),Z5679,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z2998,Z6536,Z2998,Z2998⟩⟩,⟨⟨Z968,(R Z4483 u103 103),(R Z7733 u40 40),Z968⟩,⟨(R Z1759 u100 100),(R Z5462 u86 86),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u113 Z2519 113),(R (R Z5753 u100 100) u103 103),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3183,Z6755,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3644,(R (R Z6931 u64 64) u128 128),(R u65 Z62 65)⟩,⟨Z1179,(R Z4632 u103 103),Z1179,Z1179⟩,⟨(R u109 Z2115 109),Z5558,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2743,Z5843,Z2743,Z2743⟩⟩,⟨⟨(R (R Z296 u72 72) u86 86),Z3850,(R Z7180 u40 40),(R (R Z296 u72 72) u86 86)⟩,⟨(R Z1354 u92 92),(R Z5325 u86 86),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨Z2241,(R Z5629 u103 103),Z2241,Z2241⟩,⟨(R Z2888 u128 128),(R (R Z6168 u64 64) u128 128),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R u28 (R u12 Z585 12) 28),(R Z4354 u86 86),(R (R Z7551 u64 64) u128 128),(R u28 (R u12 Z585 12) 28)⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5410,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u109 Z2360 109),Z5702,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3034,Z6596,Z3034,Z3034⟩⟩,⟨⟨Z993,Z4512,(R (R Z7765 u64 64) u128 128),Z993⟩,⟨Z1821,(R Z5479 u86 86),Z1821,Z1821⟩,⟨(R u113 Z2552 113),(R Z5773 u100 100),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨(R Z3261 u128 128),(R (R Z6805 u64 64) u128 128),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3688,Z6975,(R u1 Z99 1)⟩,⟨Z1205,Z4663,Z1205,Z1205⟩,⟨Z2165,Z5578,Z2165,Z2165⟩,⟨Z2781,Z5860,Z2781,Z2781⟩⟩,⟨⟨(R (R u8 Z374 8) u16 16),Z3883,Z7258,(R (R u8 Z374 8) u16 16)⟩,⟨Z1406,Z5351,Z1406,Z1406⟩,⟨(R u12 Z2258 12),Z5645,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z2950,Z6256,Z2950,Z2950⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4404,Z7614,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1580 93),(R Z5430 u86 86),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2435,Z5718,Z2435,Z2435⟩,⟨Z3054,Z6656,Z3054,Z3054⟩⟩,⟨⟨Z1016,Z4536,(R Z7797 u40 40),Z1016⟩,⟨(R Z1920 u103 103),(R Z5496 u86 86),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u49 Z2589 49),(R Z5790 u103 103),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3382,(R Z6840 u40 40),Z3382,Z3382⟩⟩⟩,⟨⟨⟨Z141,Z3739,(R Z7010 u40 40),Z141⟩,⟨Z1234,Z4695,Z1234,Z1234⟩,⟨Z2187,Z5596,Z2187,Z2187⟩,⟨Z2817,Z5968,Z2817,Z2817⟩⟩,⟨⟨(R u14 (R u12 Z472 12) 14),Z4294,Z7323,(R u14 (R u12 Z472 12) 14)⟩,⟨(R u28 Z1424 28),(R Z5373 u100 100),(R u28 Z1424 28),(R u28 Z1424 28)⟩,⟨(R u45 Z2299 45),(R Z5663 u100 100),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2979,Z6428,Z2979,Z2979⟩⟩,⟨⟨Z925,Z4452,Z7657,Z925⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5446 u86 86) u103 103),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2492 49),Z5735,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R (R Z3101 u92 92) u128 128),(R Z6723 u40 40),(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩,⟨⟨Z1042,(R Z4563 u100 100),(R (R Z7841 u64 64) u128 128),Z1042⟩,⟨Z1963,(R Z5513 u103 103),Z1963,Z1963⟩,⟨Z2646,Z5809,Z2646,Z2646⟩,⟨Z3495,Z6865,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3613,Z6905,(R u65 Z31 65)⟩,⟨Z1161,Z4608,Z1161,Z1161⟩,⟨(R (R (R Z2078 u72 72) u100 100) u103 103),(R (R Z5543 u100 100) u103 103),(R (R (R Z2078 u72 72) u100 100) u103 103),(R (R (R Z2078 u72 72) u100 100) u103 103)⟩,⟨(R Z2680 u100 100),(R Z5831 u103 103),(R Z2680 u100 100),(R Z2680 u100 100)⟩⟩,⟨⟨(R u65 Z232 65),Z3817,(R (R Z7136 u64 64) u128 128),(R u65 Z232 65)⟩,⟨Z1316,Z4731,Z1316,Z1316⟩,⟨Z2225,(R Z5617 u103 103),Z2225,Z2225⟩,⟨(R (R Z2866 u40 40) u64 64),Z6084,(R (R Z2866 u40 40) u64 64),(R (R Z2866 u40 40) u64 64)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4332 u86 86) u100 100),Z7505,(R u79 Z557 79)⟩,⟨(R u93 Z1490 93),(R Z5395 u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2331 45),(R Z5684 u103 103),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3009,Z6552,Z3009,Z3009⟩⟩,⟨⟨Z972,Z4491,(R (R Z7740 u64 64) u128 128),Z972⟩,⟨Z1765,(R (R Z5467 u86 86) u100 100),Z1765,Z1765⟩,⟨(R u49 Z2524 49),(R Z5759 u100 100),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R Z3207 u128 128),Z6762,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3653,Z6954,(R u65 Z66 65)⟩,⟨Z1190,(R Z4642 u103 103),Z1190,Z1190⟩,⟨(R u109 Z2128 109),(R Z5564 u103 103),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2750,Z5847,Z2750,Z2750⟩⟩,⟨⟨Z300,Z3861,Z7210,Z300⟩,⟨Z1358,Z5334,Z1358,Z1358⟩,⟨Z2245,Z5633,Z2245,Z2245⟩,⟨(R u49 Z2895 49),Z6188,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),(R Z4360 u86 86),(R (R Z7565 u64 64) u128 128),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u29 (R u14 Z1510 14) 29),(R Z5418 u86 86),(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u45 Z2383 45),Z5706,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3041,(R Z6612 u40 40),Z3041,Z3041⟩⟩,⟨⟨(R u28 Z998 28),Z4519,(R Z7770 u40 40),(R u28 Z998 28)⟩,⟨Z1828,(R (R Z5483 u86 86) u103 103),Z1828,Z1828⟩,⟨(R u113 Z2556 113),(R Z5777 u100 100),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3319,Z6812,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3710,(R Z6993 u40 40),(R u1 Z103 1)⟩,⟨(R u8 Z1211 8),Z4668,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨Z2174,Z5584,Z2174,Z2174⟩,⟨(R Z2785 u86 86),Z5864,(R Z2785 u86 86),(R Z2785 u86 86)⟩⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u40 40),(R Z4254 u86 86),(R Z7266 u40 40),(R (R (R u8 Z379 8) u16 16) u40 40)⟩,⟨(R Z1410 u92 92),Z5357,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u12 Z2262 12),Z5649,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z2959,Z6272,Z2959,Z2959⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4422,(R (R Z7629 u64 64) u128 128),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1590 93),(R Z5434 u86 86),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),Z5722,(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,⟨(R u28 Z3061 28),Z6676,(R u28 Z3061 28),(R u28 Z3061 28)⟩⟩,⟨⟨Z1022,Z4543,(R Z7803 u40 40),Z1022⟩,⟨(R Z1946 u40 40),(R Z5500 u86 86),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u113 Z2603 113),(R Z5794 u103 103),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3399,(R Z6848 u40 40),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z158 8) 12),Z3759,Z7017,(R u12 (R u8 Z158 8) 12)⟩,⟨(R (R Z1250 u72 72) u86 86),Z4702,(R (R Z1250 u72 72) u86 86),(R (R Z1250 u72 72) u86 86)⟩,⟨Z2198,Z5601,Z2198,Z2198⟩,⟨Z2828,Z5996,Z2828,Z2828⟩⟩,⟨⟨Z505,Z4300,(R Z7354 u40 40),Z505⟩,⟨(R u28 (R u12 Z1429 12) 28),(R Z5377 u100 100),(R u28 (R u12 Z1429 12) 28),(R u28 (R u12 Z1429 12) 28)⟩,⟨(R u45 Z2304 45),(R Z5667 u100 100),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z2986,Z6444,Z2986,Z2986⟩⟩,⟨⟨(R Z932 u86 86),Z4464,(R (R (R Z7666 u40 40) u64 64) u128 128),(R Z932 u86 86)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5450 u86 86),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2507 113),Z5740,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3105,Z6736,Z3105,Z3105⟩⟩,⟨⟨(R u93 Z1088 93),(R Z4575 u100 100),(R (R Z7850 u64 64) u128 128),(R u93 Z1088 93)⟩,⟨Z1969,Z5518,Z1969,Z1969⟩,⟨Z2651,Z5813,Z2651,Z2651⟩,⟨Z3503,(R (R Z6877 u64 64) u128 128),Z3503,Z3503⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3531,Z6887,(R u65 Z20 65)⟩,⟨Z1114,(R Z4583 u100 100),Z1114,Z1114⟩,⟨Z1975,Z5527,Z1975,Z1975⟩,⟨Z2661,(R Z5818 u103 103),Z2661,Z2661⟩⟩,⟨⟨(R (R (R Z189 u72 72) u76 76) u100 100),Z3765,(R Z7045 u40 40),(R (R (R Z189 u72 72) u76 76) u100 100)⟩,⟨(R u93 Z1281 93),Z4710,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2211,Z5606,Z2211,Z2211⟩,⟨(R Z2837 u103 103),Z6016,(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨(R Z510 u78 78),Z4312,(R Z7371 u40 40),(R Z510 u78 78)⟩,⟨(R u29 Z1468 29),Z5383,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2315 109),(R Z5672 u103 103),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z2991,Z6468,Z2991,Z2991⟩⟩,⟨⟨Z954,Z4471,Z7671,Z954⟩,⟨Z1729,(R Z5455 u86 86),Z1729,Z1729⟩,⟨(R u113 Z2512 113),Z5745,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6742,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3619,Z6911,(R u1 Z39 1)⟩,⟨Z1170,Z4618,Z1170,Z1170⟩,⟨Z2083,(R Z5549 u100 100),Z2083,Z2083⟩,⟨(R u113 Z2719 113),(R Z5836 u103 103),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u14 (R u8 Z249 8) 14),Z3830,(R Z7147 u40 40),(R u14 (R u8 Z249 8) 14)⟩,⟨Z1332,(R (R Z5317 u86 86) u100 100),Z1332,Z1332⟩,⟨Z2234,Z5622,Z2234,Z2234⟩,⟨Z2873,Z6108,Z2873,Z2873⟩⟩,⟨⟨(R u12 Z569 12),(R (R Z4340 u86 86) u103 103),Z7526,(R u12 Z569 12)⟩,⟨(R u93 (R Z1499 u77 77) 93),Z5401,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u45 (R u14 Z2336 14) 45),Z5695,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨Z3026,(R (R Z6568 u64 64) u128 128),Z3026,Z3026⟩⟩,⟨⟨Z985,Z4502,Z7748,Z985⟩,⟨Z1811,(R (R Z5472 u86 86) u100 100),Z1811,Z1811⟩,⟨(R u49 Z2529 49),(R (R Z5765 u100 100) u103 103),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨(R Z3233 u64 64),(R Z6771 u40 40),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3674,(R Z6963 u40 40),(R u65 Z71 65)⟩,⟨Z1198,(R Z4648 u103 103),Z1198,Z1198⟩,⟨Z2150,Z5571,Z2150,Z2150⟩,⟨Z2762,Z5852,Z2762,Z2762⟩⟩,⟨⟨(R u79 Z340 79),Z3875,(R (R Z7237 u64 64) u128 128),(R u79 Z340 79)⟩,⟨(R u28 Z1369 28),Z5343,(R u28 Z1369 28),(R u28 Z1369 28)⟩,⟨Z2250,Z5638,Z2250,Z2250⟩,⟨(R u113 Z2921 113),Z6216,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u80 (R u79 Z757 79) 80),Z4378,Z7573,(R u80 (R u79 Z757 79) 80)⟩,⟨Z1553,(R (R Z5423 u86 86) u103 103),Z1553,Z1553⟩,⟨(R u45 Z2396 45),(R Z5711 u100 100),(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3046,Z6632,Z3046,Z3046⟩⟩,⟨⟨(R u28 Z1003 28),Z4526,Z7780,(R u28 Z1003 28)⟩,⟨(R Z1840 u40 40),(R Z5488 u86 86),(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨(R u49 Z2576 49),(R Z5783 u100 100),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3331,(R Z6821 u40 40),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3719,(R Z7001 u40 40),(R u65 Z118 65)⟩,⟨Z1216,Z4683,Z1216,Z1216⟩,⟨Z2179,Z5589,Z2179,Z2179⟩,⟨Z2797,Z5869,Z2797,Z2797⟩⟩,⟨⟨(R u65 Z441 65),Z4266,Z7272,(R u65 Z441 65)⟩,⟨(R u28 (R u12 Z1416 12) 28),(R Z5363 u100 100),(R u28 (R u12 Z1416 12) 28),(R u28 (R u12 Z1416 12) 28)⟩,⟨(R (R Z2290 u76 76) u100 100),Z5654,(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨Z2969,(R (R Z6292 u64 64) u128 128),Z2969,Z2969⟩⟩,⟨⟨Z895,Z4436,Z7646,Z895⟩,⟨(R u93 (R u79 Z1595 79) 93),(R Z5439 u86 86),(R u93 (R u79 Z1595 79) 93),(R u93 (R u79 Z1595 79) 93)⟩,⟨(R u80 Z2470 80),(R Z5727 u103 103),(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨(R u28 Z3072 28),Z6704,(R u28 Z3072 28),(R u28 Z3072 28)⟩⟩,⟨⟨Z1034,Z4551,(R (R (R Z7816 u40 40) u64 64) u128 128),Z1034⟩,⟨Z1951,(R Z5505 u86 86),Z1951,Z1951⟩,⟨(R u113 Z2614 113),Z5801,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3454,(R (R Z6855 u64 64) u128 128),Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3540,Z6892,(R u65 Z24 65)⟩,⟨Z1121,Z4595,Z1121,Z1121⟩,⟨(R Z1998 u40 40),(R Z5532 u100 100),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨Z2669,(R Z5824 u103 103),Z2669,Z2669⟩⟩,⟨⟨(R (R (R Z193 u72 72) u76 76) u100 100),Z3773,(R (R Z7106 u64 64) u128 128),(R (R (R Z193 u72 72) u76 76) u100 100)⟩,⟨(R u93 Z1293 93),Z4718,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2215,(R Z5610 u100 100),Z2215,Z2215⟩,⟨Z2841,Z6035,Z2841,Z2841⟩⟩,⟨⟨(R u12 Z516 12),(R Z4320 u86 86),(R (R (R Z7376 u40 40) u64 64) u128 128),(R u12 Z516 12)⟩,⟨(R u29 Z1477 29),Z5388,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2320 109),Z5676,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z2995,Z6484,Z2995,Z2995⟩⟩,⟨⟨Z960,(R Z4476 u100 100),(R (R Z7681 u64 64) u128 128),Z960⟩,⟨Z1737,(R Z5459 u86 86),Z1737,Z1737⟩,⟨(R u113 Z2516 113),Z5750,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3158,Z6751,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3637,(R (R Z6916 u64 64) u128 128),(R u1 Z43 1)⟩,⟨Z1175,(R Z4627 u103 103),Z1175,Z1175⟩,⟨(R u45 Z2096 45),Z5553,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨Z2734,Z5840,Z2734,Z2734⟩⟩,⟨⟨(R u14 Z267 14),Z3847,(R (R Z7169 u64 64) u128 128),(R u14 Z267 14)⟩,⟨Z1350,(R Z5321 u86 86),Z1350,Z1350⟩,⟨Z2238,(R Z5626 u103 103),Z2238,Z2238⟩,⟨Z2882,Z6144,Z2882,Z2882⟩⟩,⟨⟨(R u28 (R u12 Z579 12) 28),(R Z4350 u86 86),(R (R Z7538 u64 64) u128 128),(R u28 (R u12 Z579 12) 28)⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5407,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u109 Z2356 109),Z5699,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3031,Z6584,Z3031,Z3031⟩⟩,⟨⟨Z990,Z4508,(R (R Z7758 u64 64) u128 128),Z990⟩,⟨(R Z1815 u100 100),(R Z5476 u86 86),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2549 113),(R Z5770 u100 100),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨(R Z3258 u128 128),Z6797,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3680,Z6972,(R u1 Z90 1)⟩,⟨Z1202,Z4656,Z1202,Z1202⟩,⟨Z2158,Z5575,Z2158,Z2158⟩,⟨Z2772,Z5857,Z2772,Z2772⟩⟩,⟨⟨(R u8 Z356 8),Z3880,Z7251,(R u8 Z356 8)⟩,⟨Z1400,Z5348,Z1400,Z1400⟩,⟨Z2254,Z5642,Z2254,Z2254⟩,⟨(R u113 Z2934 113),(R (R Z6232 u64 64) u128 128),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u80 (R u79 Z813 79) 80),Z4401,(R (R Z7604 u64 64) u128 128),(R u80 (R u79 Z813 79) 80)⟩,⟨(R u29 Z1564 29),(R Z5427 u86 86),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2420 109),(R Z5715 u100 100),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3050,Z6648,Z3050,Z3050⟩⟩,⟨⟨(R u28 Z1007 28),Z4531,(R (R Z7790 u64 64) u128 128),(R u28 Z1007 28)⟩,⟨(R u109 Z1905 109),(R Z5493 u86 86),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2586 49),(R Z5787 u100 100),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3339,Z6826,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3735,Z7007,(R u65 Z128 65)⟩,⟨(R u8 Z1220 8),Z4691,(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨Z2184,Z5593,Z2184,Z2184⟩,⟨Z2805,Z5956,Z2805,Z2805⟩⟩,⟨⟨Z459,Z4278,(R (R Z7286 u64 64) u128 128),Z459⟩,⟨(R u28 Z1420 28),Z5368,(R u28 Z1420 28),(R u28 Z1420 28)⟩,⟨(R (R Z2294 u76 76) u100 100),Z5659,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨Z2975,Z6416,Z2975,Z2975⟩⟩,⟨⟨Z908,Z4446,Z7653,Z908⟩,⟨(R u80 Z1646 80),(R Z5443 u86 86),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u80 Z2479 80),(R Z5731 u103 103),(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨Z3092,Z6719,Z3092,Z3092⟩⟩,⟨⟨(R Z1039 u92 92),(R (R Z4559 u100 100) u103 103),(R (R Z7829 u64 64) u128 128),(R Z1039 u92 92)⟩,⟨Z1960,Z5509,Z1960,Z1960⟩,⟨Z2626,Z5806,Z2626,Z2626⟩,⟨Z3488,(R (R (R Z6862 u40 40) u64 64) u128 128),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3591,(R (R Z6900 u64 64) u128 128),(R u65 Z28 65)⟩,⟨Z1155,Z4602,Z1155,Z1155⟩,⟨Z2003,Z5537,Z2003,Z2003⟩,⟨(R Z2677 u100 100),(R Z5828 u103 103),(R Z2677 u100 100),(R Z2677 u100 100)⟩⟩,⟨⟨(R u65 Z221 65),Z3800,Z7111,(R u65 Z221 65)⟩,⟨(R u28 Z1310 28),Z4726,(R u28 Z1310 28),(R u28 Z1310 28)⟩,⟨Z2222,(R Z5614 u100 100),Z2222,Z2222⟩,⟨(R Z2863 u40 40),(R Z6072 u40 40),(R Z2863 u40 40),(R Z2863 u40 40)⟩⟩,⟨⟨Z554,(R Z4328 u86 86),Z7489,Z554⟩,⟨(R u93 Z1486 93),(R Z5392 u103 103),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 (R Z2328 u77 77) 109),(R Z5681 u103 103),(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨Z2999,(R Z6540 u40 40),Z2999,Z2999⟩⟩,⟨⟨Z969,Z4487,Z7734,Z969⟩,⟨(R Z1760 u100 100),(R Z5463 u86 86),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u113 Z2521 113),(R Z5754 u100 100),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3201,(R Z6756 u40 40),Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3649,Z6946,(R u65 Z63 65)⟩,⟨Z1180,(R Z4635 u103 103),Z1180,Z1180⟩,⟨(R u109 Z2116 109),(R Z5559 u103 103),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2747,Z5844,Z2747,Z2747⟩⟩,⟨⟨(R (R (R Z297 u72 72) u78 78) u86 86),Z3854,Z7181,(R (R (R Z297 u72 72) u78 78) u86 86)⟩,⟨(R Z1355 u92 92),Z5328,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨Z2242,(R Z5630 u103 103),Z2242,Z2242⟩,⟨(R Z2890 u128 128),Z6172,(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),(R Z4356 u86 86),(R (R Z7556 u64 64) u128 128),(R (R u12 Z587 12) u16 16)⟩,⟨(R u29 Z1507 29),Z5411,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2361 109),Z5703,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3035,(R (R Z6600 u64 64) u128 128),Z3035,Z3035⟩⟩,⟨⟨(R u28 Z994 28),(R Z4514 u100 100),(R (R Z7767 u64 64) u128 128),(R u28 Z994 28)⟩,⟨Z1822,(R Z5480 u86 86),Z1822,Z1822⟩,⟨(R u113 Z2553 113),(R Z5774 u100 100),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3263,Z6806,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3703,Z6979,(R u1 Z100 1)⟩,⟨(R u8 Z1207 8),Z4664,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨Z2166,Z5579,Z2166,Z2166⟩,⟨(R Z2782 u86 86),Z5861,(R Z2782 u86 86),(R Z2782 u86 86)⟩⟩,⟨⟨(R (R (R u8 Z375 8) u16 16) u40 40),Z3884,Z7259,(R (R (R u8 Z375 8) u16 16) u40 40)⟩,⟨(R Z1407 u92 92),Z5352,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨Z2259,Z5646,Z2259,Z2259⟩,⟨Z2952,Z6260,Z2952,Z2952⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4406,(R (R Z7617 u64 64) u128 128),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1581 93),(R Z5431 u86 86),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R Z2456 u40 40) u64 64),Z5719,(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,⟨Z3055,Z6660,Z3055,Z3055⟩⟩,⟨⟨Z1018,Z4538,(R Z7798 u40 40),Z1018⟩,⟨Z1924,(R Z5497 u86 86),Z1924,Z1924⟩,⟨(R u49 Z2590 49),(R Z5791 u103 103),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3392,Z6841,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z146 8) 12),Z3741,(R Z7011 u40 40),(R u12 (R u8 Z146 8) 12)⟩,⟨Z1236,Z4696,Z1236,Z1236⟩,⟨Z2188,(R Z5598 u100 100),Z2188,Z2188⟩,⟨Z2818,Z5980,Z2818,Z2818⟩⟩,⟨⟨(R u12 Z475 12),Z4295,(R (R Z7331 u64 64) u128 128),(R u12 Z475 12)⟩,⟨(R u28 (R u12 Z1425 12) 28),(R (R Z5374 u100 100) u103 103),(R u28 (R u12 Z1425 12) 28),(R u28 (R u12 Z1425 12) 28)⟩,⟨(R u45 Z2300 45),(R (R Z5664 u100 100) u103 103),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z2983,Z6432,Z2983,Z2983⟩⟩,⟨⟨Z929,Z4458,(R (R Z7659 u64 64) u128 128),Z929⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5447 u86 86),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2496 49),Z5736,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R Z3102 u92 92),Z6724,(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨(R u29 Z1044 29),(R Z4564 u100 100),(R (R Z7842 u64 64) u128 128),(R u29 Z1044 29)⟩,⟨Z1966,Z5515,Z1966,Z1966⟩,⟨Z2647,Z5810,Z2647,Z2647⟩,⟨Z3496,Z6866,Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3614,Z6907,(R u65 Z32 65)⟩,⟨Z1164,Z4611,Z1164,Z1164⟩,⟨(R (R (R Z2079 u72 72) u100 100) u103 103),(R Z5544 u100 100),(R (R (R Z2079 u72 72) u100 100) u103 103),(R (R (R Z2079 u72 72) u100 100) u103 103)⟩,⟨(R u49 Z2682 49),(R Z5832 u103 103),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3823,(R Z7137 u40 40),(R u65 Z233 65)⟩,⟨(R u28 Z1321 28),Z4732,(R u28 Z1321 28),(R u28 Z1321 28)⟩,⟨Z2229,Z5618,Z2229,Z2229⟩,⟨Z2867,Z6088,Z2867,Z2867⟩⟩,⟨⟨Z558,(R Z4333 u86 86),Z7506,Z558⟩,⟨(R u93 Z1492 93),Z5397,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2332 45),(R Z5685 u103 103),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3011,Z6556,Z3011,Z3011⟩⟩,⟨⟨Z979,Z4492,(R Z7741 u40 40),Z979⟩,⟨Z1770,(R (R Z5468 u86 86) u100 100),Z1770,Z1770⟩,⟨(R u49 Z2525 49),(R Z5760 u100 100),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R Z3208 u128 128),(R (R Z6763 u64 64) u128 128),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3654,(R (R Z6958 u64 64) u128 128),(R u65 Z67 65)⟩,⟨Z1193,(R Z4643 u103 103),Z1193,Z1193⟩,⟨Z2133,(R Z5565 u103 103),Z2133,Z2133⟩,⟨Z2751,Z5848,Z2751,Z2751⟩⟩,⟨⟨(R u8 Z303 8),Z3866,(R Z7230 u40 40),(R u8 Z303 8)⟩,⟨(R Z1359 u92 92),Z5335,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u12 Z2246 12),Z5634,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R u49 Z2901 49),Z6196,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),(R Z4362 u86 86),Z7568,(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u93 Z1527 93),(R Z5419 u86 86),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2384 45),Z5707,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3042,(R Z6616 u40 40),Z3042,Z3042⟩⟩,⟨⟨Z999,Z4520,(R Z7771 u40 40),Z999⟩,⟨Z1832,(R (R Z5484 u86 86) u103 103),Z1832,Z1832⟩,⟨(R u113 Z2557 113),(R Z5778 u100 100),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3320,Z6815,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3712,Z6994,(R u1 Z104 1)⟩,⟨Z1212,Z4671,Z1212,Z1212⟩,⟨Z2175,Z5585,Z2175,Z2175⟩,⟨(R Z2786 u86 86),Z5865,(R Z2786 u86 86),(R Z2786 u86 86)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4255 u86 86),(R Z7267 u40 40),(R u1 Z415 1)⟩,⟨(R Z1411 u92 92),Z5358,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨Z2269,Z5650,Z2269,Z2269⟩,⟨Z2961,Z6276,Z2961,Z2961⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4426,(R (R Z7631 u64 64) u128 128),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 (R u79 Z1591 79) 93),(R (R Z5435 u86 86) u103 103),(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),Z5723,(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,⟨(R u28 Z3062 28),Z6680,(R u28 Z3062 28),(R u28 Z3062 28)⟩⟩,⟨⟨Z1025,Z4546,(R (R (R Z7807 u40 40) u64 64) u128 128),Z1025⟩,⟨(R Z1947 u40 40),(R Z5501 u86 86),(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R u113 Z2604 113),(R Z5795 u103 103),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3401,Z6849,Z3401,Z3401⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z159 8) 12),Z3761,(R (R Z7021 u64 64) u128 128),(R u12 (R u8 Z159 8) 12)⟩,⟨(R (R Z1251 u72 72) u86 86),Z4703,(R (R Z1251 u72 72) u86 86),(R (R Z1251 u72 72) u86 86)⟩,⟨Z2199,Z5602,Z2199,Z2199⟩,⟨Z2831,(R Z6000 u40 40),Z2831,Z2831⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z4302,(R (R Z7361 u64 64) u128 128),(R (R Z506 u76 76) u78 78)⟩,⟨(R u28 (R u12 Z1430 12) 28),(R Z5378 u100 100),(R u28 (R u12 Z1430 12) 28),(R u28 (R u12 Z1430 12) 28)⟩,⟨(R u45 Z2306 45),(R Z5668 u100 100),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z2987,(R (R Z6448 u64 64) u128 128),Z2987,Z2987⟩⟩,⟨⟨Z933,Z4466,Z7667,Z933⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5451 u86 86),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2508 113),Z5741,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6738,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R Z1091 u86 86),(R Z4576 u100 100),(R (R Z7852 u64 64) u128 128),(R Z1091 u86 86)⟩,⟨Z1971,(R Z5522 u100 100),Z1971,Z1971⟩,⟨Z2652,Z5814,Z2652,Z2652⟩,⟨Z3505,(R (R Z6880 u64 64) u128 128),Z3505,Z3505⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34955 ok34955)
