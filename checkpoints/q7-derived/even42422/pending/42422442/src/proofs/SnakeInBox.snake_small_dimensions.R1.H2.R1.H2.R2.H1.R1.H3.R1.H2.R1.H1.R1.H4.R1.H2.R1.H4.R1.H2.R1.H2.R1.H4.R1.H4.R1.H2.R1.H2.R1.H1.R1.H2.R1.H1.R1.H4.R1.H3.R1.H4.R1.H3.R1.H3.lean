import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1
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
private def s31063 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473755) (lf 1153056758496673872) (lf 57349)) (node (lf 15637733513) (lf 900815587817930776) (lf 15637733513) (lf 15637733513)) (node (lf 128106595147973) (lf 8855392024062220468288) (lf 128106595147973) (lf 128106595147973)) (node (lf 7584161893) (lf 6051171644292049518604) (lf 7584161893) (lf 7584161893))) (node (node (lf 1677795335) (lf 112161125400600) (lf 1677795335) (lf 1677795335)) (node (lf 1466419) (lf 6420241642551826022428) (lf 1466419) (lf 1466419)) (node (lf 1712209) (lf 140747891392526) (lf 1712209) (lf 1712209)) (node (lf 1657386792662171728) (lf 9076870019049658892302) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 14161191059) (lf 783720904101576748) (lf 14161191059) (lf 14161191059)) (node (lf 3825655861) (lf 9297933719155262193694) (lf 3825655861) (lf 3825655861)) (node (lf 14430134423) (lf 1130531062973005892) (lf 14430134423) (lf 14430134423)) (node (lf 7986815033) (lf 8707800033984021921814) (lf 7986815033) (lf 7986815033))) (node (node (lf 1286173) (lf 963882476215304259) (lf 1286173) (lf 1286173)) (node (lf 4228243487) (lf 8265006130714777223212) (lf 4228243487) (lf 4228243487)) (node (lf 141302345474257) (lf 8707529810309797806088) (lf 141302345474257) (lf 141302345474257)) (node (lf 3260709) (lf 8707800052675719594040) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1597579) (lf 3244397) (lf 1153056760912593012) (lf 1597579)) (node (lf 11745452171) (lf 864791188308672536) (lf 11745452171) (lf 11745452171)) (node (lf 15638012041) (lf 9298240000213807661152) (lf 15638012041) (lf 15638012041)) (node (lf 1941613) (lf 1153035863212032012) (lf 1941613) (lf 1941613))) (node (node (lf 13624500363) (lf 138546787147800) (lf 13624500363) (lf 13624500363)) (node (lf 93091568025198314593337380) (lf 9297942725255005323292) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 123709085556937) (lf 1130511268676403222) (lf 123709085556937) (lf 123709085556937)) (node (lf 141303419314385) (lf 7305793440084505690132) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 117110136283269) (lf 1008901980485607470) (lf 117110136283269) (lf 117110136283269)) (node (lf 516147) (lf 7084369466302363254814) (lf 516147) (lf 516147)) (node (lf 761939) (lf 140754334302278) (lf 761939) (lf 761939)) (node (lf 9445872513900345131228) (lf 7674674287159932289060) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 999903581552459918) (lf 1135024766928781398) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 17248559289) (lf 7896071250339426730030) (lf 17248559289) (lf 17248559289)) (node (lf 1925315) (lf 1153011673687425032) (lf 1925315) (lf 1925315)) (node (lf 3424565) (lf 8560181070686570725444) (lf 3424565) (lf 3424565)))) (node (node (node (lf 10000343173) (lf 3219847) (lf 10000343173) (lf 10000343173)) (node (lf 12684992653) (lf 954873077803057176) (lf 12684992653) (lf 12684992653)) (node (lf 100344827939109294114947084) (lf 1130504670667014152) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139104396091565) (lf 8781325797102559870990) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 7527046286980775231620) (lf 963856087936163868) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 9002857885867424645268) (lf 7527136358968959959068) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1744981) (lf 1062939682415673380) (lf 1744981) (lf 1744981)) (node (lf 8389566565) (lf 9003056024455457079316) (lf 8389566565) (lf 8389566565))) (node (node (lf 84023517546408279848181766) (lf 1008913531129298998) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 2056371) (lf 7896107270340352737310) (lf 2056371) (lf 2056371)) (node (lf 2056395) (lf 140754334580840) (lf 2056395) (lf 2056395)) (node (lf 141304157438144) (lf 1153035864822644772) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 6510092313) (lf 918820090991050776) (lf 6510092313) (lf 6510092313)) (node (lf 117111747322053) (lf 7896071253637961613364) (lf 117111747322053) (lf 117111747322053)) (node (lf 15906709733) (lf 8560172030501967134728) (lf 15906709733) (lf 15906709733)) (node (lf 3162439) (lf 1153051260133146692) (lf 3162439) (lf 3162439)))) (node (node (node (lf 2617368583) (lf 107212852920344) (lf 2617368583) (lf 2617368583)) (node (lf 16040452263) (lf 1135024762163740696) (lf 16040452263) (lf 16040452263)) (node (lf 130305886822541) (lf 1130538755527983112) (lf 130305886822541) (lf 130305886822541)) (node (lf 7449960495) (lf 8781478919489890746382) (lf 7449960495) (lf 7449960495))) (node (node (lf 1006739465) (lf 864777994370547742) (lf 1006739465) (lf 1006739465)) (node (lf 135802102669479) (lf 9298113862040845713436) (lf 135802102669479) (lf 135802102669479)) (node (lf 14832803989) (lf 140754334040102) (lf 14832803989) (lf 14832803989)) (node (lf 7986896951) (lf 1153012774138593302) (lf 7986896951) (lf 7986896951))) (node (node (lf 1677910025) (lf 1008911880586788928) (lf 1677910025) (lf 1677910025)) (node (lf 12953559213) (lf 9298167906335885885470) (lf 12953559213) (lf 12953559213)) (node (lf 15101304989) (lf 140754334679156) (lf 15101304989) (lf 15101304989)) (node (lf 3326217) (lf 1153035864956862502) (lf 3326217) (lf 3326217))) (node (node (lf 10847144907794593103878) (lf 1080950779503951896) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1035945575395639430) (lf 7896107283534492270646) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7986798663) (lf 9002947931467330224136) (lf 7986798663) (lf 7986798663)) (node (lf 3457359) (lf 1153052359779008582) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375457) (lf 9076870068527682142312) (lf 77978150488493595035746308)) (node (lf 15637880997) (lf 1008901980485435416) (lf 15637880997) (lf 15637880997)) (node (lf 114912455614601) (lf 9298122889031309770816) (lf 114912455614601) (lf 114912455614601)) (node (lf 15638241481) (lf 1153003977374351372) (lf 15638241481) (lf 15638241481))) (node (node (lf 9740205143286557491204) (lf 116561319460888) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 12148170899) (lf 7379472334386467536924) (lf 12148170899) (lf 12148170899)) (node (lf 663629) (lf 1130504671472320532) (lf 663629) (lf 663629)) (node (lf 141303419363565) (lf 6789077440436839301140) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1220629) (lf 963864884029186092) (lf 1220629) (lf 1220629)) (node (lf 3825639449) (lf 7822203200455068467230) (lf 3825639449) (lf 3825639449)) (node (lf 14430036119) (lf 140750642249755) (lf 14430036119) (lf 14430036119)) (node (lf 206715971502136) (lf 8707908120375079010326) (lf 206715971502136) (lf 206715971502136))) (node (node (lf 846763051944411276) (lf 1080976073842098252) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12953575599) (lf 8265096202707324796972) (lf 12953575599) (lf 12953575599)) (node (lf 827427) (lf 6124994647185017716744) (lf 827427) (lf 827427)) (node (lf 3211559) (lf 1153035866164822072) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1089541) (lf 3441009) (lf 1089541) (lf 1089541)) (node (lf 24741897609229) (lf 963870381587218456) (lf 24741897609229) (lf 24741897609229)) (node (lf 15772262603) (lf 1130480481410842632) (lf 15772262603) (lf 15772262603)) (node (lf 68727060930605) (lf 9076861010750892507148) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 5167620109) (lf 878288799225069596) (lf 5167620109) (lf 5167620109)) (node (lf 99517816152213) (lf 7822230220953321111580) (lf 99517816152213) (lf 99517816152213)) (node (lf 131955422757064) (lf 1130537656955863062) (lf 131955422757064) (lf 131955422757064)) (node (lf 9445818464107210014928) (lf 1153029266679037972) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 954862087049461892) (lf 864790088998453300) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 11584834534455200006170) (lf 8264961087021922041886) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1558296054108602394) (lf 1071971070926241872) (lf 1558296054108602394) (lf 1558296054108602394)) (node (lf 7986864191) (lf 7674737337554715590692) (lf 7986864191) (lf 7986864191))) (node (node (lf 6509813789) (lf 1135030259721961539) (lf 6509813789) (lf 6509813789)) (node (lf 581699) (lf 8265060175009817395246) (lf 581699) (lf 581699)) (node (lf 1597603) (lf 1153012773199069192) (lf 1597603) (lf 1597603)) (node (lf 3359035) (lf 1153030369411907652) (lf 3359035) (lf 3359035)))) (node (node (node (lf 11074117765) (lf 3441021) (lf 11074117765) (lf 11074117765)) (node (lf 8707709974640019669132) (lf 1135017065582231576) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130306155323595) (lf 1130512367248523272) (lf 130306155323595) (lf 130306155323595)) (node (lf 9298240007368016167116) (lf 6789140487533087719438) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 3154370575) (lf 1080953531236483100) (lf 3154370575) (lf 3154370575)) (node (lf 31339772698647) (lf 8855301932278463594524) (lf 31339772698647) (lf 31339772698647)) (node (lf 64327135043605) (lf 1130538757407031332) (lf 64327135043605) (lf 64327135043605)) (node (lf 7852433461) (lf 9076861015148939018260) (lf 7852433461) (lf 7852433461))) (node (node (lf 100615985488007) (lf 900825489529700416) (lf 100615985488007) (lf 100615985488007)) (node (lf 9224227824150015983770) (lf 7822338308443889827870) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6510321749) (lf 1130537662727225452) (lf 6510321749) (lf 6510321749)) (node (lf 3195139) (lf 1153051257985663012) (lf 3195139) (lf 3195139))) (node (node (lf 1351843) (lf 1080949679992307736) (lf 1351843) (lf 1351843)) (node (lf 8412670172896167502018) (lf 8855355988668131672116) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16443613413) (lf 9076680864566774104072) (lf 16443613413) (lf 16443613413)) (node (lf 3342663) (lf 8560226107782356140102) (lf 3342663) (lf 3342663)))) (node (node (node (lf 4765048839) (lf 94568939094040) (lf 4765048839) (lf 4765048839)) (node (lf 8781505959233624260750) (lf 6346391615862070296604) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8707854109071898132620) (lf 1130494775330652172) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 132507192058031) (lf 1153029266276384782) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 5435940873) (lf 954849988058832926) (lf 5435940873) (lf 5435940873)) (node (lf 135801968418967) (lf 8855446047466539712540) (lf 135801968418967) (lf 135801968418967)) (node (lf 121510330671253) (lf 1130531062167699512) (lf 121510330671253) (lf 121510330671253)) (node (lf 7986667575) (lf 1153022669743390742) (lf 7986667575) (lf 7986667575))) (node (node (lf 3825410069) (lf 1080969471201927232) (lf 3825410069) (lf 3825410069)) (node (lf 12685058205) (lf 7527055302971760164908) (lf 12685058205) (lf 12685058205)) (node (lf 16980353229) (lf 6789032397843495747592) (lf 16980353229) (lf 16980353229)) (node (lf 3522835) (lf 1153051258119880742) (lf 3522835) (lf 3522835))) (node (node (lf 11745419399) (lf 819749693805658136) (lf 11745419399) (lf 11745419399)) (node (lf 40136939708425) (lf 8855446061760190873654) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577798375) (lf 9003056017858387312648) (lf 16577798375) (lf 16577798375)) (node (lf 3391829) (lf 8707908152260916215888) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1335429) (lf 3195235) (lf 9076870070726705397868) (lf 1335429)) (node (lf 1908873) (lf 864790088797028376) (lf 1908873) (lf 1908873)) (node (lf 14027399365) (lf 9298077857433082495048) (lf 14027399365) (lf 14027399365)) (node (lf 7449976939) (lf 7305793435686459179020) (lf 7449976939) (lf 7449976939))) (node (node (lf 1138699) (lf 123151745048600) (lf 1138699) (lf 1138699)) (node (lf 8929043885775664726162) (lf 8264916049926136627228) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 794705) (lf 1130531059751780372) (lf 794705) (lf 794705)) (node (lf 132507192074449) (lf 7674584206371291693076) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 46732801187861) (lf 1080958479508570156) (lf 46732801187861) (lf 46732801187861)) (node (lf 12416639157) (lf 9297942726354516951070) (lf 12416639157) (lf 12416639157)) (node (lf 15101255893) (lf 1044943975603830854) (lf 15101255893) (lf 15101255893)) (node (lf 2072701) (lf 1153051257046138902) (lf 2072701) (lf 2072701))) (node (node (lf 8117414155484147122316) (lf 1008922871206674499) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12819226783) (lf 8264952088618760306734) (lf 12819226783) (lf 12819226783)) (node (lf 1990885) (lf 7674521149379438624776) (lf 1990885) (lf 1990885)) (node (lf 3375405) (lf 9003074058645175894072) (lf 3375405) (lf 3375405)))) (node (node (node (lf 4630585349) (lf 3424627) (lf 4630585349) (lf 4630585349)) (node (lf 11068532865973856059404) (lf 900825483422728216) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1679437) (lf 1130484879457419272) (lf 1679437) (lf 1679437)) (node (lf 110016824868412175078228012) (lf 1153056753933271052) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 112710479093899) (lf 864780749122306076) (lf 112710479093899) (lf 112710479093899)) (node (lf 134702591025301) (lf 7084369465202851627036) (lf 134702591025301) (lf 134702591025301)) (node (lf 1728595) (lf 140754333909014) (lf 1728595) (lf 1728595)) (node (lf 13651122103080490516530) (lf 1153030366190682132) (lf 13651122103080490516530) (lf 13651122103080490516530))) (node (node (lf 47830836387863) (lf 963877534721294388) (lf 47830836387863) (lf 47830836387863)) (node (lf 1548443) (lf 7527136360068471586846) (lf 1548443) (lf 1548443)) (node (lf 2056413) (lf 140751448268880) (lf 2056413) (lf 2056413)) (node (lf 25636487230) (lf 9002902910864219226148) (lf 25636487230) (lf 25636487230))) (node (node (lf 532511) (lf 1135039060579942512) (lf 532511) (lf 532511)) (node (lf 1630403) (lf 8855401021365870575662) (lf 1630403) (lf 1630403)) (node (lf 7852597349) (lf 8560117987306438590472) (lf 7852597349) (lf 7852597349)) (node (lf 3375425) (lf 9002947964452679057476) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13221798021) (lf 3383707) (lf 13221798021) (lf 13221798021)) (node (lf 11142328842320922066958) (lf 1080976068271767576) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 130305886871693) (lf 1130531058946473992) (lf 130305886871693) (lf 130305886871693)) (node (lf 9298226494919463764140) (lf 8560027918612425900046) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 96217938911371) (lf 1134992876326379548) (lf 96217938911371) (lf 96217938911371)) (node (lf 65424633159703) (lf 8265042150715703230492) (lf 65424633159703) (lf 65424633159703)) (node (lf 12544308434414017740820) (lf 1130512369261789222) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 139104664330421) (lf 1153056754470141972) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 819742003734659206) (lf 918839882200670272) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 8389140541) (lf 9298077834343338311710) (lf 8389140541) (lf 8389140541)) (node (lf 8389369941) (lf 140753327317100) (lf 8389369941) (lf 8389369941)) (node (lf 3416479) (lf 7674728331454972461094) (lf 3416479) (lf 3416479))) (node (node (lf 10773348923200854310916) (lf 810734797835190296) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8412670172895966150788) (lf 9298167918430513791028) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16443547813) (lf 8707754990291166740488) (lf 16443547813) (lf 16443547813)) (node (lf 3375437) (lf 9076734941847163109446) (lf 3375437) (lf 3375437)))) (node (node (node (lf 13355786375) (lf 98966985670680) (lf 13355786375) (lf 13355786375)) (node (lf 1581231) (lf 7084261378811794538524) (lf 1581231) (lf 1581231)) (node (lf 7449747471) (lf 1130538755796418572) (lf 7449747471) (lf 7449747471)) (node (lf 131957436268718) (lf 8781587005880947834894) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 663565) (lf 1008893184392585246) (lf 663565) (lf 663565)) (node (lf 7010591510958326464662) (lf 6715389548831227346974) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 65426780905495) (lf 1130537659237564472) (lf 65426780905495) (lf 65426780905495)) (node (lf 135805928259798) (lf 8707745990788493377558) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 237595) (lf 918844280247222339) (lf 237595) (lf 237595)) (node (lf 16980091037) (lf 8264952087519248678956) (lf 16980091037) (lf 16980091037)) (node (lf 15101321375) (lf 9076437670186895654920) (lf 15101321375) (lf 15101321375)) (node (lf 3277079) (lf 8560172056890246201400) (lf 3277079) (lf 3277079))) (node (node (lf 127005875364007) (lf 954857684640038936) (lf 127005875364007) (lf 127005875364007)) (node (lf 57729796874309) (lf 8265042170506912530496) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040911047) (lf 9003074032256896827400) (lf 16040911047) (lf 16040911047)) (node (lf 3408215) (lf 1153049061915164752) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 1335431) (lf 3178857) (lf 1153056760375722092) (lf 1335431)) (node (lf 3154485291) (lf 963869282075574296) (lf 3154485291) (lf 3154485291)) (node (lf 13490495625) (lf 9298167931624653324364) (lf 13490495625) (lf 13490495625)) (node (lf 15906726059) (lf 8560181039900245147660) (lf 15906726059) (lf 15906726059))) (node (node (lf 11476770955) (lf 131952334995480) (lf 11476770955) (lf 11476770955)) (node (lf 64325255864357) (lf 7379481341585722294300) (lf 64325255864357) (lf 64325255864357)) (node (lf 6510223437) (lf 140747891441684) (lf 6510223437) (lf 6510223437)) (node (lf 132507057856721) (lf 8707691946493453205524) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 117110136283283) (lf 1135014320024813612) (lf 117110136283283) (lf 117110136283283)) (node (lf 516157) (lf 7822230222052832739358) (lf 516157) (lf 516157)) (node (lf 15034138836) (lf 1130534361642156102) (lf 15034138836) (lf 15034138836)) (node (lf 1711436585126035516) (lf 1153056754604359702) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 105014031999119) (lf 1008923970718318659) (lf 105014031999119) (lf 105014031999119)) (node (lf 12953575609) (lf 8264961095818015064110) (lf 12953575609) (lf 12953575609)) (node (lf 1990887) (lf 9076473698983914684424) (lf 1990887) (lf 1990887)) (node (lf 3408175) (lf 1153052358839484472) (lf 3408175) (lf 3408175)))) (node (node (node (lf 2483200005) (lf 3424633) (lf 2483200005) (lf 2483200005)) (node (lf 130303739125925) (lf 1008911876090232856) (lf 130303739125925) (lf 130303739125925)) (node (lf 59928551661581) (lf 1130493675550572552) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104127639725) (lf 6051207674188580175886) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 774704907278172292) (lf 900827138327379996) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 9002857885867424759972) (lf 7896026204447548293148) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14295916691) (lf 936838887815544859) (lf 14295916691) (lf 14295916691)) (node (lf 16577880275) (lf 9002947938064399990804) (lf 16577880275) (lf 16577880275))) (node (node (lf 84022336846697872777953286) (lf 864791194952532022) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1564827) (lf 8855301933377975222302) (lf 1564827) (lf 1564827)) (node (lf 1826971) (lf 1130534363923857512) (lf 1826971) (lf 1826971)) (node (lf 141304224555201) (lf 8707800041680603316260) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 532509) (lf 810733698323546136) (lf 532509) (lf 532509)) (node (lf 46734412161093) (lf 8264961099116549947444) (lf 46734412161093) (lf 46734412161093)) (node (lf 7315693605) (lf 9076626821371245559816) (lf 7315693605) (lf 7315693605)) (node (lf 3178821) (lf 9003056050843736145988) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1543577607) (lf 3506559) (lf 1543577607) (lf 1543577607)) (node (lf 11745452175) (lf 1080980466318344216) (lf 11745452175) (lf 11745452175)) (node (lf 121510062301325) (lf 1130534357481406472) (lf 121510062301325) (lf 121510062301325)) (node (lf 7584210991) (lf 6789149494732342476814) (lf 7584210991) (lf 7584210991))) (node (node (lf 95667109314694) (lf 783713201077731358) (lf 95667109314694) (lf 95667109314694)) (node (lf 93696104730989123407757334) (lf 7896125283639350624284) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14295916693) (lf 1130534359494672422) (lf 14295916693) (lf 14295916693)) (node (lf 1103514964915290292) (lf 8560027923010472411158) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 963870386419851398) (lf 954870336271843392) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 4094009373) (lf 8265105202209998159902) (lf 4094009373) (lf 4094009373)) (node (lf 8389369885) (lf 140753461166107) (lf 8389369885) (lf 8389369885)) (node (lf 3383707) (lf 8707800042780114944038) (lf 3383707) (lf 3383707))) (node (node (lf 12148056197) (lf 918821190502694936) (lf 12148056197) (lf 12148056197)) (node (lf 1035945575462789314) (lf 7896071254737473241142) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7449944167) (lf 1153030365385375752) (lf 7449944167) (lf 7449944167)) (node (lf 3490125) (lf 9076843028238220197958) (lf 3490125) (lf 3490125)))) (node (node (node (lf 11208417415) (lf 105557613084696) (lf 11208417415) (lf 11208417415)) (node (lf 1974445) (lf 7895918118056491204636) (lf 1974445) (lf 1974445)) (node (lf 1504246260973486094) (lf 1130531059349127182) (lf 1504246260973486094) (lf 1504246260973486094)) (node (lf 62129856946281) (lf 8707908115977032499214) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1543675923) (lf 1080971123556745246) (lf 1543675923) (lf 1543675923)) (node (lf 9076653869361651826838) (lf 7822194193255813709854) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1540295949585793046) (lf 1130512371275055172) (lf 1540295949585793046) (lf 1540295949585793046)) (node (lf 135805122822326) (lf 8707754997987748134934) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 1286299) (lf 1008916280780783688) (lf 1286299) (lf 1286299)) (node (lf 532543) (lf 7379562415175108132908) (lf 532543) (lf 532543)) (node (lf 15101321425) (lf 7231790284410349322248) (lf 15101321425) (lf 15101321425)) (node (lf 3522847) (lf 8560181064089500958776) (lf 3522847) (lf 3522847))) (node (node (lf 1515687) (lf 1135001672419213336) (lf 1515687) (lf 1515687)) (node (lf 12101532530700077023300) (lf 8265060184905422045248) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 15503777959) (lf 1153052355618258952) (lf 15503777959) (lf 15503777959)) (node (lf 3539287) (lf 9003083079038570184784) (lf 3539287) (lf 3539287)))))) (node (node (node (node (node (lf 155653) (lf 3490139) (lf 9076861061328427384936) (lf 155653)) (node (lf 1515685) (lf 918829986595848216) (lf 1515685) (lf 1515685)) (node (lf 110514274869385) (lf 9298113881832055013440) (lf 110514274869385) (lf 110514274869385)) (node (lf 7584161865) (lf 8707502790911056789516) (lf 7584161865) (lf 7584161865))) (node (node (lf 1677795333) (lf 112155286855704) (lf 1677795333) (lf 1677795333)) (node (lf 3691421747) (lf 6641602571436743295004) (lf 3691421747) (lf 3691421747)) (node (lf 5436448841) (lf 140754333843470) (lf 5436448841) (lf 5436448841)) (node (lf 1657386792662138960) (lf 1153052356020912142) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 12013723795) (lf 864785697394393132) (lf 12013723795) (lf 12013723795)) (node (lf 4362543159) (lf 6715398556030482104350) (lf 4362543159) (lf 4362543159)) (node (lf 14967038151) (lf 1062957274601717828) (lf 14967038151) (lf 14967038151)) (node (lf 7852597305) (lf 8781587010278994346006) (lf 7852597305) (lf 7852597305))) (node (node (lf 1946329101) (lf 1008918473160097859) (lf 1946329101) (lf 1946329101)) (node (lf 516143) (lf 8855301941074556616748) (lf 516143) (lf 516143)) (node (lf 17248821457) (lf 8781316786604770230280) (lf 17248821457) (lf 17248821457)) (node (lf 3309861) (lf 8781587028970692018232) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1335443) (lf 3285391) (lf 1335443) (lf 1335443)) (node (lf 15771984011) (lf 900819985864507416) (lf 15771984011) (lf 15771984011)) (node (lf 8560226109437932765320) (lf 137997836312584) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 62129722712141) (lf 8707908114877520871436) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 7453250302387237781643) (lf 138551552344088) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 93091568025198314593337364) (lf 7084360458003596869660) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 132505178579145) (lf 1130512368188047382) (lf 132505178579145) (lf 132505178579145)) (node (lf 17248952553) (lf 7674728321559367811092) (lf 17248952553) (lf 17248952553))) (node (node (lf 810733704834072708) (lf 1080971124630487086) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 516139) (lf 7379517371482252951582) (lf 516139) (lf 516139)) (node (lf 761931) (lf 1130531063778312272) (lf 761931) (lf 761931)) (node (lf 9445872513900345000124) (lf 7305793448880598712356) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 8191210140077751713934) (lf 1080987063388209219) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1153027620231151800) (lf 8265006131814288850990) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1925283) (lf 7305658325498614562824) (lf 1925283) (lf 1925283)) (node (lf 3359031) (lf 8707755023276515573828) (lf 3359031) (lf 3359031)))) (node (node (node (lf 11074084997) (lf 3375485) (lf 11074084997) (lf 11074084997)) (node (lf 15906218125) (lf 963880277192015896) (lf 15906218125) (lf 15906218125)) (node (lf 100344827939107644646129676) (lf 882790748243132424) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 132507057627309) (lf 9076473702282449567758) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 918828892453707908) (lf 1008895937198424092) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1499191) (lf 7822284264148849655836) (lf 1499191) (lf 1499191)) (node (lf 64327135158341) (lf 1130533259848810532) (lf 64327135158341) (lf 64327135158341)) (node (lf 8389566549) (lf 9076843000750429503508) (lf 8389566549) (lf 8389566549))) (node (node (lf 100615985488019) (lf 1080963977066709046) (lf 100615985488019) (lf 100615985488019)) (node (lf 1400987) (lf 8265042151815214858270) (lf 1400987) (lf 1400987)) (node (lf 1663131) (lf 1071986464089030764) (lf 1663131) (lf 1663131)) (node (lf 1157563658807279808) (lf 8707908128071660404772) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 794689) (lf 954848888546885656) (lf 794689) (lf 794689)) (node (lf 125907840344261) (lf 8265006135112823734324) (lf 125907840344261) (lf 125907840344261)) (node (lf 16443580645) (lf 8707745983091911983112) (lf 16443580645) (lf 16443580645)) (node (lf 3211591) (lf 1153052359644790852) (lf 3211591) (lf 3211591)))) (node (node (node (lf 4764852231) (lf 89620801110040) (lf 4764852231) (lf 4764852231)) (node (lf 12819226767) (lf 1080987063388209176) (lf 12819226767) (lf 12819226767)) (node (lf 8707854109071898132676) (lf 140746615382024) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 909415) (lf 9076626824669780443150) (lf 909415) (lf 909415))) (node (node (lf 122893) (lf 878307491057238046) (lf 122893) (lf 122893)) (node (lf 135802102669463) (lf 8265105201110486532124) (lf 135802102669463) (lf 135802102669463)) (node (lf 16443416773) (lf 1130511270958104632) (lf 16443416773) (lf 16443416773)) (node (lf 974951) (lf 7674674279463350894614) (lf 974951) (lf 974951))) (node (node (lf 3825410071) (lf 1008911876090257472) (lf 3825410071) (lf 3825410071)) (node (lf 12953559197) (lf 9298239963929923944478) (lf 12953559197) (lf 12953559197)) (node (lf 14832804045) (lf 140753998102555) (lf 14832804045) (lf 14832804045)) (node (lf 3457291) (lf 8707908129171172032550) (lf 3457291) (lf 3457291))) (node (node (lf 10847144912192639614982) (lf 1134993975837704216) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1646665) (lf 9298059833138968330294) (lf 1646665) (lf 1646665)) (node (lf 7986798631) (lf 9076734907762302648328) (lf 7986798631) (lf 7986798631)) (node (lf 3490127) (lf 9076897071433748742214) (lf 3490127) (lf 3490127))))) (node (node (node (node (lf 1106053) (lf 3408225) (lf 1153052362060709992) (lf 1106053)) (node (lf 15637717129) (lf 1080959575597105176) (lf 15637717129) (lf 15637717129)) (node (lf 15638012103) (lf 8855446067257749012544) (lf 15638012103) (lf 15638012103)) (node (lf 16175145161) (lf 7674584201973245181964) (lf 16175145161) (lf 16175145161))) (node (node (lf 13490004103) (lf 117658683621400) (lf 13490004103) (lf 13490004103)) (node (lf 16308936883) (lf 7527046286976412385308) (lf 16308936883) (lf 16308936883)) (node (lf 7583965257) (lf 1130512368053829652) (lf 7583965257) (lf 7583965257)) (node (lf 132507192107217) (lf 8707538824106122330132) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 29139004497941) (lf 1008900885470511148) (lf 29139004497941) (lf 29139004497941)) (node (lf 4362543129) (lf 7895990176750040891422) (lf 4362543129) (lf 4362543129)) (node (lf 16577650839) (lf 140750642962500) (lf 16577650839) (lf 16577650839)) (node (lf 2072827) (lf 9076843001849941131286) (lf 2072827) (lf 2072827))) (node (node (lf 990878240020267148) (lf 1135019264605519939) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12953575583) (lf 8265105209906579554348) (lf 12953575583) (lf 12953575583)) (node (lf 106994141370981130044981282) (lf 6789077433839769534472) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3260711) (lf 8781695115361749106744) (lf 3260711) (lf 3260711)))) (node (node (node (lf 872488965) (lf 3457393) (lf 872488965) (lf 872488965)) (node (lf 59926403964965) (lf 1008906378532012056) (lf 59926403964965) (lf 59926403964965)) (node (lf 13758980235) (lf 698136016694919176) (lf 13758980235) (lf 13758980235)) (node (lf 62129722466349) (lf 1153051256375050252) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 5167751181) (lf 774708756574732316) (lf 5167751181) (lf 5167751181)) (node (lf 134702322573461) (lf 8264952078723155656732) (lf 134702322573461) (lf 134702322573461)) (node (lf 131956429430988) (lf 1130538756467507222) (lf 131956429430988) (lf 131956429430988)) (node (lf 1990771) (lf 7674737328758622568468) (lf 1990771) (lf 1990771))) (node (node (lf 954862087519248516) (lf 900818886352986164) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 1564861) (lf 8855256897381701435422) (lf 1564861) (lf 1564861)) (node (lf 1827037) (lf 1130534362313244752) (lf 1827037) (lf 1827037)) (node (lf 25636552814) (lf 8560181053094384680996) (lf 25636552814) (lf 25636552814))) (node (node (lf 253977) (lf 1135030264486920288) (lf 253977) (lf 253977)) (node (lf 614467) (lf 8265096203806836424750) (lf 614467) (lf 614467)) (node (lf 8929278100447367282850) (lf 7231952413996934955016) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3391803) (lf 8560226106682844512324) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13221601413) (lf 3473789) (lf 13221601413) (lf 13221601413)) (node (lf 1433647) (lf 954875276826345496) (lf 1433647) (lf 1433647)) (node (lf 114912724082829) (lf 936833943771676680) (lf 114912724082829) (lf 114912724082829)) (node (lf 9298240007368016167084) (lf 7231862345302922264590) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 253967) (lf 1080949679992627228) (lf 253967) (lf 253967)) (node (lf 65424767508519) (lf 9298023790048298139676) (lf 65424767508519) (lf 65424767508519)) (node (lf 12544308438262509879364) (lf 140754334023716) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 68727329169461) (lf 1153051256911921172) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 118208171532423) (lf 900825483422752832) (lf 118208171532423) (lf 118208171532423)) (node (lf 1548349) (lf 7896125284738862252062) (lf 1548349) (lf 1548349)) (node (lf 6510321741) (lf 1108015258624950299) (lf 6510321741) (lf 6510321741)) (node (lf 3219847) (lf 1153056755543883812) (lf 3219847) (lf 3219847))) (node (node (lf 1368227) (lf 1134992876326060056) (lf 1368227) (lf 1368227)) (node (lf 7822338331541218279556) (lf 9298077846437966217268) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15906676933) (lf 1153029265873731592) (lf 15906676933) (lf 15906676933)) (node (lf 3408201) (lf 8707800060372300988486) (lf 3408201) (lf 3408201)))) (node (node (node (lf 9597689991) (lf 107213926793240) (lf 9597689991) (lf 9597689991)) (node (lf 1433773) (lf 6420178592157042720796) (lf 1433773) (lf 1433773)) (node (lf 8707854109071898083468) (lf 1130504670935449612) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 131957436268774) (lf 7674737325460087685134) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 663567) (lf 954870333990141982) (lf 663567) (lf 663567)) (node (lf 105015642742935) (lf 9298167905236374257692) (lf 105015642742935) (lf 105015642742935)) (node (lf 134704470204565) (lf 1062950677531951160) (lf 134704470204565) (lf 134704470204565)) (node (lf 7986896951) (lf 7305793441184017317910) (lf 7986896951) (lf 7986896951))) (node (node (lf 31337759285257) (lf 1135012670153392192) (lf 31337759285257) (lf 31337759285257)) (node (lf 16980091061) (lf 8264925065921484406828) (lf 16980091061) (lf 16980091061)) (node (lf 14832738461) (lf 8707493781512778776584) (lf 14832738461) (lf 14832738461)) (node (lf 3195157) (lf 1153052357631524902) (lf 3195157) (lf 3195157))) (node (node (lf 12282290311) (lf 864785690750451736) (lf 12282290311) (lf 12282290311)) (node (lf 57729796874311) (lf 9298167919530025418806) (lf 57729796874311) (lf 57729796874311)) (node (lf 15638257863) (lf 9076842994153359736840) (lf 15638257863) (lf 15638257863)) (node (lf 3424597) (lf 8781695128555888640080) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1597573) (lf 3228003) (lf 1153052362329145452) (lf 1597573)) (node (lf 15637880969) (lf 900818886352863256) (lf 15637880969) (lf 15637880969)) (node (lf 128107132035269) (lf 8855392028460266979400) (lf 128107132035269) (lf 128107132035269)) (node (lf 7449960491) (lf 9076680866765797359628) (lf 7449960491) (lf 7449960491))) (node (node (lf 1006739467) (lf 123156241842200) (lf 1006739467) (lf 1006739467)) (node (lf 1482805) (lf 8855211860285916020764) (lf 1482805) (lf 1482805)) (node (lf 925777) (lf 1062934734143586324) (lf 925777) (lf 925777)) (node (lf 16175194345) (lf 7231952420594004721684) (lf 16175194345) (lf 16175194345))) (node (node (lf 83418980840614172431630340) (lf 1080958476085649452) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12953526455) (lf 6715425577628246376478) (lf 12953526455) (lf 12953526455)) (node (lf 14430150857) (lf 1130531063107223622) (lf 14430150857) (lf 14430150857)) (node (lf 1711436585663037532) (lf 9076870023447705403414) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 1302559) (lf 1008922877850550356) (lf 1302559) (lf 1302559)) (node (lf 864796144030826654) (lf 7084369475098456277038) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1876163) (lf 8707538817509052563464) (lf 1876163) (lf 1876163)) (node (lf 3391789) (lf 9076861034940148318264) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1409392645) (lf 3252619) (lf 1409392645) (lf 1409392645)) (node (lf 11611234445) (lf 918839882200645656) (lf 11611234445) (lf 11611234445)) (node (lf 59928820162629) (lf 698140414741495816) (lf 59928820162629) (lf 59928820162629)) (node (lf 139104396091627) (lf 6051198666989325418510) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 95118293049477) (lf 864776894858919964) (lf 95118293049477) (lf 95118293049477)) (node (lf 103915996881045) (lf 7379517370382741323804) (lf 103915996881045) (lf 103915996881045)) (node (lf 5839167571) (lf 1130504672546062372) (lf 5839167571) (lf 5839167571)) (node (lf 16577896691) (lf 8560226080294565445652) (lf 16577896691) (lf 16577896691))) (node (node (lf 47832447000599) (lf 1008905279020490804) (lf 47832447000599) (lf 47832447000599)) (node (lf 2056381) (lf 7822284265248361283614) (lf 2056381) (lf 2056381)) (node (lf 1810587) (lf 140754334384208) (lf 1810587) (lf 1810587)) (node (lf 210014640652350) (lf 9076689887159191650340) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 794655) (lf 711654505045000216) (lf 794655) (lf 794655)) (node (lf 1663171) (lf 8855446057362144362542) (lf 1663171) (lf 1663171)) (node (lf 7047258181) (lf 8707691939896383438856) (lf 7047258181) (lf 7047258181)) (node (lf 3408193) (lf 9076734940747651481668) (lf 3408193) (lf 3408193)))) (node (node (node (lf 7231862348606289805445) (lf 3408255) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11142328850567594852366) (lf 1135019264605519896) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 121510062301381) (lf 1062934733338279944) (lf 121510062301381) (lf 121510062301381)) (node (lf 9298240007367613317292) (lf 8781388847497343172622) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 96217938911367) (lf 774708756708950046) (lf 96217938911367) (lf 96217938911367)) (node (lf 93696104730989123407855654) (lf 8855337961075482624028) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12544308438262509764628) (lf 1130517866820010022) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 1135041812513980628) (lf 6789140491931134230550) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 963857191810515078) (lf 954868679756480547) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 4094074925) (lf 8265096195010743402526) (lf 4094074925) (lf 4094074925)) (node (lf 6241820701) (lf 140754334613612) (lf 6241820701) (lf 6241820701)) (node (lf 3449251) (lf 1153029267886997542) (lf 3449251) (lf 3449251))) (node (node (lf 10773348927598900822020) (lf 819741997224149016) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1630279) (lf 9298239976024551850036) (lf 1630279) (lf 1630279)) (node (lf 15369543845) (lf 8781541966586139164680) (lf 15369543845) (lf 15369543845)) (node (lf 3391821) (lf 1153035867104346182) (lf 3391821) (lf 3391821)))) (node (node (node (lf 10134610055) (lf 98960543219736) (lf 10134610055) (lf 10134610055)) (node (lf 1974447) (lf 7379409283991684235292) (lf 1974447) (lf 1974447)) (node (lf 7449698375) (lf 140747891376140) (lf 7449698375) (lf 7449698375)) (node (lf 131957436235950) (lf 9002947934765865107470) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 663561) (lf 1008913529518686238) (lf 663561) (lf 663561)) (node (lf 9076653869361651925158) (lf 7084324430306089467934) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1540295949585891398) (lf 1130538758749208632) (lf 1540295949585891398) (lf 1540295949585891398)) (node (lf 135805928259766) (lf 1153029266813255702) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 253979) (lf 954873077803057219) (lf 253979) (lf 253979)) (node (lf 1564735) (lf 8855247897879028072492) (lf 1564735) (lf 1564735)) (node (lf 14967038111) (lf 1152999579059339272) (lf 14967038111) (lf 14967038111)) (node (lf 3424537) (lf 9002893914660080746552) (lf 3424537) (lf 3424537))) (node (node (lf 8486322024707295297670) (lf 963864884028997656) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535120437257) (lf 8855337980866691924032) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040911015) (lf 9076861008551869251592) (lf 16040911015) (lf 16040911015)) (node (lf 3424599) (lf 9003074071839315427408) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1597575) (lf 3211625) (lf 9076897093423981297774) (lf 1597575)) (node (lf 7181033515) (lf 1008905279020367896) (lf 7181033515) (lf 7181033515)) (node (lf 128106595131529) (lf 8855401042256591503444) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040943819) (lf 1153030365653811212) (lf 16040943819) (lf 16040943819))) (node (node (lf 13624254603) (lf 131948912074776) (lf 13624254603) (lf 13624254603)) (node (lf 64325255864341) (lf 7895990175650529263644) (lf 64325255864341) (lf 64325255864341)) (node (lf 7583965261) (lf 140754333892628) (lf 7583965261) (lf 7583965261)) (node (lf 16175177961) (lf 9002839851673342902292) (lf 16175177961) (lf 16175177961))) (node (node (lf 99516339626117) (lf 819750794189783086) (lf 99516339626117) (lf 99516339626117)) (node (lf 499763) (lf 8264952079822667284510) (lf 499763) (lf 499763)) (node (lf 14363033800) (lf 1130537660177088582) (lf 14363033800) (lf 14363033800)) (node (lf 14020088509751603462204) (lf 7305658340891777351716) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 855771350710796430) (lf 1008923977362178134) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 17248559295) (lf 8855256906177794457646) (lf 17248559295) (lf 17248559295)) (node (lf 1892547) (lf 1153003977105915912) (lf 1892547) (lf 1892547)) (node (lf 3457327) (lf 1153055657374416952) (lf 3457327) (lf 3457327)))) (node (node (node (lf 4630683653) (lf 3449251) (lf 4630683653) (lf 4630683653)) (node (lf 130303739125901) (lf 1080969471201902616) (lf 130303739125901) (lf 130303739125901)) (node (lf 100344827939109294114947140) (lf 747682759421771784) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 139104396091621) (lf 6124994650483552600078) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 918820095354028164) (lf 918820090991370268) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 9002857885867424759956) (lf 8264961085922410414108) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16309215443) (lf 936838892849070116) (lf 16309215443) (lf 16309215443)) (node (lf 16577880243) (lf 1153035863748902932) (lf 16577880243) (lf 16577880243))) (node (node (lf 84023517438318590189256710) (lf 864791188510081078) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 2056383) (lf 9298023791147809767454) (lf 2056383) (lf 2056383)) (node (lf 1728715) (lf 1130537662458789992) (lf 1728715) (lf 1728715)) (node (lf 141303419248833) (lf 8781587017975575740452) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 794653) (lf 819740897712504856) (lf 794653) (lf 794653)) (node (lf 55531042054213) (lf 7379562419573154644020) (lf 55531042054213) (lf 55531042054213)) (node (lf 7852564549) (lf 1153022668803866632) (lf 7852564549) (lf 7852564549)) (node (lf 3195205) (lf 9076843027138708570180) (lf 3195205) (lf 3195205)))) (node (node (node (lf 2617319431) (lf 3539327) (lf 2617319431) (lf 2617319431)) (node (lf 16040452267) (lf 1135023662652096536) (lf 16040452267) (lf 16040452267)) (node (lf 130306155323533) (lf 1098963530357309448) (lf 130306155323533) (lf 130306155323533)) (node (lf 7584210991) (lf 9076545759876487626766) (lf 7584210991) (lf 7584210991))) (node (node (lf 95668115988618) (lf 878297595452440606) (lf 95668115988618) (lf 95668115988618)) (node (lf 101717107957911) (lf 8855355975473992138780) (lf 101717107957911) (lf 101717107957911)) (node (lf 117112149942421) (lf 1130537658029604902) (lf 117112149942421) (lf 117112149942421)) (node (lf 1135041811574325428) (lf 9076536757075279380502) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 1677910037) (lf 963875884313002048) (lf 1677910037) (lf 1677910037)) (node (lf 8389107757) (lf 8855401012569777553438) (lf 8389107757) (lf 8389107757)) (node (lf 15101305045) (lf 140754334629998) (lf 15101305045) (lf 15101305045)) (node (lf 3178761) (lf 8781587019075087368230) (lf 3178761) (lf 3178761))) (node (node (lf 8412526040113556504708) (lf 954849988058529816) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 963880284776317062) (lf 8265006136212335362102) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7047274567) (lf 8560226073697495678984) (lf 7047274567) (lf 7047274567)) (node (lf 3359055) (lf 1153049061244076102) (lf 3359055) (lf 3359055)))) (node (node (node (lf 13355901063) (lf 107215269134360) (lf 13355901063) (lf 13355901063)) (node (lf 16174817453) (lf 8264852999531353325596) (lf 16174817453) (lf 16174817453)) (node (lf 12322920481182422974478) (lf 1062934733740933134) (lf 12322920481182422974478) (lf 12322920481182422974478)) (node (lf 62129856946257) (lf 1153049057485979662) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 82814444134824463330082835) (lf 1134996726899245086) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 9076653868811560468630) (lf 7895981169550786134046) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12618104419007622332438) (lf 936856485035114564) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 1112522164304265398) (lf 9076689879462610255894) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1302683) (lf 1135017065582231619) (lf 1302683) (lf 1302683)) (node (lf 4228309039) (lf 7527136367765052981292) (lf 4228309039) (lf 4228309039)) (node (lf 17248821471) (lf 7305577260705321746440) (lf 17248821471) (lf 17248821471)) (node (lf 3178789) (lf 9076689898154307928120) (lf 3178789) (lf 3178789))) (node (node (lf 1368201) (lf 810743593928343576) (lf 1368201) (lf 1368201)) (node (lf 12101424440460528091144) (lf 8855355995265201438784) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 9076870068535266164902) (lf 9076897037348888281096) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3359067) (lf 9076870055333542608976) (lf 3359067) (lf 3359067)))))) (node (node (node (node (node (lf 155655) (lf 3539291) (lf 1153051262549065832) (lf 155655)) (node (lf 1351817) (lf 954858784151683096) (lf 1351817) (lf 1351817)) (node (lf 14027399367) (lf 8265105220901695832128) (lf 14027399367) (lf 14027399367)) (node (lf 13282160193960349040712) (lf 8707529812508821061644) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 4899020805) (lf 116559171977240) (lf 4899020805) (lf 4899020805)) (node (lf 3691405331) (lf 6715389547731715719196) (lf 3691405331) (lf 3691405331)) (node (lf 6510223437) (lf 698140415546802196) (lf 6510223437) (lf 6510223437)) (node (lf 1657386792527921232) (lf 1153055654555844622) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 14161207443) (lf 900814488306475052) (lf 14161207443) (lf 14161207443)) (node (lf 3825655833) (lf 7084333437505344225310) (lf 3825655833) (lf 3825655833)) (node (lf 14967038103) (lf 1130533261996294212) (lf 14967038103) (lf 14967038103)) (node (lf 206716105818168) (lf 9076734915458884042774) (lf 206716105818168) (lf 206716105818168))) (node (node (lf 85837127663780156267462668) (lf 1008918479804039244) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 516127) (lf 9298023798844391161900) (lf 516127) (lf 516127)) (node (lf 1153045214564942032) (lf 9002677715489687502856) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3326245) (lf 9002947957855609290808) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1597587) (lf 3375473) (lf 1597587) (lf 1597587)) (node (lf 8633859947400709554314) (lf 918834384642424856) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1663051) (lf 17181925403) (lf 1663051) (lf 1663051)) (node (lf 68726792478765) (lf 1153049057351761932) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 1155085) (lf 734173611149213724) (lf 1155085) (lf 1155085)) (node (lf 101716973740181) (lf 7379508363183486566428) (lf 101716973740181) (lf 101716973740181)) (node (lf 132506252353741) (lf 1130531059885998102) (lf 132506252353741) (lf 132506252353741)) (node (lf 16175145169) (lf 8560172037099036901396) (lf 16175145169) (lf 16175145169))) (node (node (lf 954848892909928580) (lf 1135002774548742190) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 516123) (lf 7822239229252087496734) (lf 516123) (lf 516123)) (node (lf 761883) (lf 1062963871671484496) (lf 761883) (lf 761883)) (node (lf 9445872513899808129212) (lf 7674728330355460833316) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 2080612377) (lf 1080987068958376032) (lf 2080612377) (lf 2080612377)) (node (lf 1597507) (lf 8855301942174068244526) (lf 1597507) (lf 1597507)) (node (lf 1990851) (lf 7674593206973476683784) (lf 1990851) (lf 1990851)) (node (lf 3424567) (lf 9002902928456405270596) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13221568645) (lf 3391869) (lf 13221568645) (lf 13221568645)) (node (lf 130304812884133) (lf 1008916274136809496) (lf 130304812884133) (lf 130304812884133)) (node (lf 100344827939109294114897932) (lf 1130511267736879112) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 139104127590605) (lf 1153003977508569102) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1171471) (lf 1008892084880957468) (lf 1171471) (lf 1171471)) (node (lf 31339772796967) (lf 7896071240443822080028) (lf 31339772796967) (lf 31339772796967)) (node (lf 46734814781461) (lf 1130534359360454692) (lf 46734814781461) (lf 46734814781461)) (node (lf 8389566517) (lf 1153049057888632852) (lf 8389566517) (lf 8389566517))) (node (node (lf 118208171532435) (lf 1135007172595253302) (lf 118208171532435) (lf 118208171532435)) (node (lf 2056363) (lf 8855337962174994251806) (lf 2056363) (lf 2056363)) (node (lf 9224371956932425629850) (lf 1130534364192292972) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 141303352131776) (lf 1153049058962374692) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 303139) (lf 963856087935844376) (lf 303139) (lf 303139)) (node (lf 125908377215173) (lf 8855301945472603127860) (lf 125908377215173) (lf 125908377215173)) (node (lf 15638241477) (lf 8781532959386884407304) (lf 15638241477) (lf 15638241477)) (node (lf 3260743) (lf 1153055658179723332) (lf 3260743) (lf 3260743)))) (node (node (node (lf 2617434119) (lf 86865915133976) (lf 2617434119) (lf 2617434119)) (node (lf 16040452239) (lf 1135030259721961496) (lf 16040452239) (lf 16040452239)) (node (lf 8117504253868195217548) (lf 140747891343368) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 909359) (lf 1153022669206519822) (lf 909359) (lf 909359))) (node (node (lf 5435940877) (lf 900806791725080606) (lf 5435940877) (lf 5435940877)) (node (lf 100617327796375) (lf 8855401011470265925660) (lf 100617327796375) (lf 100617327796375)) (node (lf 14295802005) (lf 1130512370469748792) (lf 14295802005) (lf 14295802005)) (node (lf 974935) (lf 8781478923887937257494) (lf 974935) (lf 974935))) (node (node (lf 31337759301641) (lf 1008913531800387648) (lf 31337759301641) (lf 31337759301641)) (node (lf 16980123837) (lf 6715398563727063498796) (lf 16980123837) (lf 16980123837)) (node (lf 16980353237) (lf 140753998405750) (lf 16980353237) (lf 16980353237)) (node (lf 3375377) (lf 1153049059096592422) (lf 3375377) (lf 3375377))) (node (node (lf 88859811120685952352403462) (lf 783720896249823256) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 44535120453701) (lf 8265060179407863906358) (lf 44535120453701) (lf 44535120453701)) (node (lf 6912794663) (lf 1153035862943596552) (lf 6912794663) (lf 6912794663)) (node (lf 3539279) (lf 1153055658313941062) (lf 3539279) (lf 3539279))))) (node (node (node (node (lf 1138821) (lf 3490145) (lf 1153055660595642472) (lf 1138821)) (node (lf 1515657) (lf 1135002771930857496) (lf 1515657) (lf 1515657)) (node (lf 13490512009) (lf 9298167925027583557696) (lf 13490512009) (lf 13490512009)) (node (lf 1080992019110461640) (lf 7674674273965792755724) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 13490004101) (lf 117653516083224) (lf 13490004101) (lf 13490004101)) (node (lf 12282388627) (lf 7822194192156302082076) (lf 12282388627) (lf 12282388627)) (node (lf 663625) (lf 936830091722448916) (lf 663625) (lf 663625)) (node (lf 16175194349) (lf 1153003977911222292) (lf 16175194349) (lf 16175194349))) (node (node (lf 46731190542357) (lf 1008900880973979692) (lf 46731190542357) (lf 46731190542357)) (node (lf 11511056563710617616408) (lf 8264925058224903012382) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 135804116066455) (lf 140754334285892) (lf 135804116066455) (lf 135804116066455)) (node (lf 2056435) (lf 1153049058022850582) (lf 2056435) (lf 2056435))) (node (node (lf 990895282651873428) (lf 1135019269370642508) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12819292335) (lf 8855446056262632734764) (lf 12819292335) (lf 12819292335)) (node (lf 1892581) (lf 7231799291609604079624) (lf 1892581) (lf 1892581)) (node (lf 3309863) (lf 9076843020541638803512) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1409359877) (lf 3482023) (lf 1409359877) (lf 1409359877)) (node (lf 59926403915789) (lf 1080963973643681816) (lf 59926403915789) (lf 59926403915789)) (node (lf 15772246155) (lf 1130481580922486792) (lf 15772246155) (lf 15772246155)) (node (lf 68726792233005) (lf 9076870017950147264524) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 42334217805837) (lf 774704902311346204) (lf 42334217805837) (lf 42334217805837)) (node (lf 103916265447573) (lf 8855247889082935050268) (lf 103916265447573) (lf 103916265447573)) (node (lf 131956429430984) (lf 140747554906134) (lf 131956429430984) (lf 131956429430984)) (node (lf 7986913395) (lf 8560181044298291658772) (lf 7986913395) (lf 7986913395))) (node (node (lf 1237015) (lf 900827139937992756) (lf 1237015) (lf 1237015)) (node (lf 1548467) (lf 9297978755151535980574) (lf 1548467) (lf 1548467)) (node (lf 1810643) (lf 1130537660848177232) (lf 1810643) (lf 1810643)) (node (lf 210014640652350) (lf 8707755005684329529380) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 4362330137) (lf 1135039058432458864) (lf 4362330137) (lf 4362330137)) (node (lf 680003) (lf 8855392014166615818286) (lf 680003) (lf 680003)) (node (lf 1876069) (lf 7305739390291907379208) (lf 1876069) (lf 1876069)) (node (lf 3522875) (lf 8707800059272789360708) (lf 3522875) (lf 3522875)))) (node (node (node (lf 11074183301) (lf 3539325) (lf 11074183301) (lf 11074183301)) (node (lf 61026049810471) (lf 963882476215304216) (lf 61026049810471) (lf 61026049810471)) (node (lf 130305886871749) (lf 1130517864806744072) (lf 130305886871749) (lf 130305886871749)) (node (lf 8855504637150434525356) (lf 7305649321597894688782) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 385039) (lf 1080971123422527516) (lf 385039) (lf 385039)) (node (lf 65424767508503) (lf 7822320292945868685340) (lf 65424767508503) (lf 65424767508503)) (node (lf 12544200348022960848916) (lf 1130504672680280102) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 139104664576213) (lf 1153052356423565332) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 118209782210711) (lf 900827140743299136) (lf 118209782210711) (lf 118209782210711)) (node (lf 4362575925) (lf 8265060166213724373022) (lf 4362575925) (lf 4362575925)) (node (lf 8389402717) (lf 1108015261108060268) (lf 8389402717) (lf 8389402717)) (node (lf 3293443) (lf 7674674288259443916838) (lf 3293443) (lf 3293443))) (node (node (lf 1400995) (lf 774706000279355416) (lf 1400995) (lf 1400995)) (node (lf 8412634141899923931268) (lf 9298113875234985246772) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15906676901) (lf 7674737322161552801800) (lf 15906676901) (lf 15906676901)) (node (lf 3424585) (lf 8781587036667273412678) (lf 3424585) (lf 3424585)))) (node (node (node (lf 10134560903) (lf 95668450738200) (lf 10134560903) (lf 10134560903)) (node (lf 12953444525) (lf 6641539521041959993372) (lf 12953444525) (lf 12953444525)) (node (lf 7449747527) (lf 1130531059214909452) (lf 7449747527) (lf 7449747527)) (node (lf 1080995317913796782) (lf 1153030365788028942) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 106505) (lf 963857187447791646) (lf 106505) (lf 106505)) (node (lf 135802505322663) (lf 9298239962830412316700) (lf 135802505322663) (lf 135802505322663)) (node (lf 9003002017000365523092) (lf 1130533261190987832) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7986667575) (lf 7674728322658879438870) (lf 7986667575) (lf 7986667575))) (node (node (lf 3825410057) (lf 1135012667535679552) (lf 3825410057) (lf 3825410057)) (node (lf 12684992669) (lf 7084360466799689891884) (lf 12684992669) (lf 12684992669)) (node (lf 16980353181) (lf 9076428662987640897544) (lf 16980353181) (lf 16980353181)) (node (lf 3277077) (lf 7305793459875714990136) (lf 3277077) (lf 3277077))) (node (node (lf 15503515783) (lf 900814488306286616) (lf 15503515783) (lf 15503515783)) (node (lf 44535120453641) (lf 7527172407557188288576) (lf 44535120453641) (lf 44535120453641)) (node (lf 15638257831) (lf 1153049057083326472) (lf 15638257831) (lf 15638257831)) (node (lf 3473749) (lf 9003056057440805912656) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 1138823) (lf 3309923) (lf 9076897092324469669996) (lf 1138823)) (node (lf 1044936279761125512) (lf 918833285130780696) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 114912455598217) (lf 8265105227498765598796) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040960235) (lf 1153029266142167052) (lf 16040960235) (lf 16040960235))) (node (node (lf 80396297311661228071944203) (lf 123151745310744) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 31339638579237) (lf 9297933718055750565916) (lf 31339638579237) (lf 31339638579237)) (node (lf 5436448841) (lf 1130537656821645332) (lf 5436448841) (lf 5436448841)) (node (lf 17248952559) (lf 7305739396888977145876) (lf 17248952559) (lf 17248952559))) (node (node (lf 99516339626131) (lf 1080971124496269356) (lf 99516339626131) (lf 99516339626131)) (node (lf 12953526453) (lf 7084360459103108497438) (lf 12953526453) (lf 12953526453)) (node (lf 15101255881) (lf 1062958374113345606) (lf 15101255881) (lf 15101255881)) (node (lf 1711436585663037500) (lf 1153052356557783062) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 2080563215) (lf 1135023662652096579) (lf 2080563215) (lf 2080563215)) (node (lf 1581121) (lf 7527091332868290822190) (lf 1581121) (lf 1581121)) (node (lf 1876131) (lf 8781325793804024987656) (lf 1876131) (lf 1876131)) (node (lf 3440941) (lf 1153051259327840312) (lf 3440941) (lf 3440941)))) (node (node (node (lf 2483134469) (lf 3375481) (lf 2483134469) (lf 2483134469)) (node (lf 15906218155) (lf 954868679756480536) (lf 15906218155) (lf 15906218155)) (node (lf 44535388872717) (lf 1130485978969063432) (lf 44535388872717) (lf 44535388872717)) (node (lf 132507057873101) (lf 8559955861018387841038) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 112710479093893) (lf 878307490923020316) (lf 112710479093893) (lf 112710479093893)) (node (lf 134702322458773) (lf 7527091322972686172188) (lf 134702322458773) (lf 134702322458773)) (node (lf 7718232147) (lf 882795697320525860) (lf 7718232147) (lf 7718232147)) (node (lf 16443662547) (lf 8707800032884510294036) (lf 16443662547) (lf 16443662547))) (node (node (lf 47830836371475) (lf 1008913530995081268) (lf 47830836371475) (lf 47830836371475)) (node (lf 1564851) (lf 7896071241543333707806) (lf 1564851) (lf 1564851)) (node (lf 1827019) (lf 1062977065811017832) (lf 1827019) (lf 1827019)) (node (lf 141304224686305) (lf 1153030367264423972) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 237593) (lf 774704900767711256) (lf 237593) (lf 237593)) (node (lf 1728707) (lf 9298167915131978907694) (lf 1728707) (lf 1728707)) (node (lf 7047258149) (lf 8781478916191355863048) (lf 7047258149) (lf 7047258149)) (node (lf 3522881) (lf 1153035866970128452) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1105927) (lf 3441023) (lf 1105927) (lf 1105927)) (node (lf 11142328850567594819598) (lf 963886874261880856) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 130306155323589) (lf 1130533257969762312) (lf 130306155323589) (lf 130306155323589)) (node (lf 1957999) (lf 9002749776382260445198) (lf 1957999) (lf 1957999))) (node (node (lf 783713206178758790) (lf 774706001822973982) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 93696104730989123407855638) (lf 9298059818845317169180) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14295916741) (lf 1130531060959739942) (lf 14295916741) (lf 14295916741)) (node (lf 1135041812513980596) (lf 7305649325995941199894) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 963870386419851410) (lf 954868685058244672) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 4094074909) (lf 8855392005370522796062) (lf 4094074909) (lf 4094074909)) (node (lf 8389369933) (lf 1130537662861443182) (lf 8389369933) (lf 8389369933)) (node (lf 3482023) (lf 7674737338654227218470) (lf 3482023) (lf 3482023))) (node (node (lf 88255274414894044026257412) (lf 864777994168942616) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 5839069255) (lf 7379562420672666271798) (lf 5839069255) (lf 5839069255)) (node (lf 9003074085041038983332) (lf 9002902895471056437256) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3440973) (lf 8707908146763358076998) (lf 3440973) (lf 3440973)))) (node (node (node (lf 11208351879) (lf 100066497314840) (lf 11208351879) (lf 11208351879)) (node (lf 16174817455) (lf 7526983236581629083676) (lf 16174817455) (lf 16174817455)) (node (lf 7449665551) (lf 140754333827084) (lf 7449665551) (lf 7449665551)) (node (lf 131407344877742) (lf 9076734911060837531662) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1225023080049508360) (lf 1080953531370700830) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 9076653869361651925142) (lf 7379472335485979164702) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1540278906820018198) (lf 140754334187576) (lf 1540278906820018198) (lf 1540278906820018198)) (node (lf 135805928128694) (lf 7674737329858134196246) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 221203) (lf 963880277192015939) (lf 221203) (lf 221203)) (node (lf 4362592311) (lf 9297969755648862617644) (lf 4362592311) (lf 4362592311)) (node (lf 1843297) (lf 5534689829625983565832) (lf 1843297) (lf 1843297)) (node (lf 3391773) (lf 1153029269094957112) (lf 3391773) (lf 3391773))) (node (node (lf 1368229) (lf 1008900880973791256) (lf 1368229) (lf 1368229)) (node (lf 57729259970569) (lf 9298059838636526469184) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577781959) (lf 1153051256106614792) (lf 16577781959) (lf 16577781959)) (node (lf 3473751) (lf 9076861048134287851600) (lf 3473751) (lf 3473751))))) (node (node (node (node (lf 1204363) (lf 3309929) (lf 1153055660998295662) (lf 1204363)) (node (lf 11745468587) (lf 1080962874132037656) (lf 11745468587) (lf 11745468587)) (node (lf 15638077641) (lf 9298239993616737894484) (lf 15638077641) (lf 15638077641)) (node (lf 15772246187) (lf 8707800028486463782924) (lf 15772246187) (lf 15772246187))) (node (node (lf 11476787339) (lf 131954482479128) (lf 11476787339) (lf 11476787339)) (node (lf 64324987297813) (lf 8264925057125391384604) (lf 64324987297813) (lf 64324987297813)) (node (lf 7583965257) (lf 1130494776001740822) (lf 7583965257) (lf 7583965257)) (node (lf 17248952557) (lf 9076626827968315326484) (lf 17248952557) (lf 17248952557))) (node (node (lf 117108525670533) (lf 864786796906020910) (lf 117108525670533) (lf 117108525670533)) (node (lf 499755) (lf 8855247890182446678046) (lf 499755) (lf 499755)) (node (lf 15034138824) (lf 1130538759688732742) (lf 15034138824) (lf 15034138824)) (node (lf 141304224719085) (lf 7674593222366639472676) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 999886538786652302) (lf 1080981565829988419) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12953559225) (lf 7379562416274619760686) (lf 12953559225) (lf 12953559225)) (node (lf 1892515) (lf 7674584199774221926408) (lf 1892515) (lf 1892515)) (node (lf 3522863) (lf 1153056756886061112) (lf 3522863) (lf 3522863)))) (node (node (node (lf 4630814725) (lf 3473785) (lf 4630814725) (lf 4630814725)) (node (lf 11611185293) (lf 1135012667535654936) (lf 11611185293) (lf 11611185293)) (node (lf 100344237589254090412032012) (lf 1130494775062216712) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 132507057823949) (lf 6789077437138304417806) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 918828891447050372) (lf 954848888547205148) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 9002839869819446395028) (lf 8855256896282189807644) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14430134419) (lf 1130517866685792292) (lf 14430134419) (lf 14430134419)) (node (lf 2007157) (lf 8707908119275567382548) (lf 2007157) (lf 2007157))) (node (node (lf 84023517546408279848181778) (lf 963870381587324982) (lf 84023517546408279848181778) (lf 84023517546408279848181778)) (node (lf 1466539) (lf 7527172388865490616350) (lf 1466539) (lf 1466539)) (node (lf 2056403) (lf 1130538761970434152) (lf 2056403) (lf 2056403)) (node (lf 141304157569248) (lf 9002947946860493013028) (lf 141304157569248) (lf 141304157569248))) (node (node (lf 532505) (lf 864776894657298456) (lf 532505) (lf 532505)) (node (lf 97926681079912863791333380) (lf 7527136372163099492404) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7852564517) (lf 7305793433487435923464) (lf 7852564517) (lf 7852564517)) (node (lf 3293509) (lf 1153049061109858372) (lf 3293509) (lf 3293509)))) (node (node (node (lf 4764803079) (lf 89620666875928) (lf 4764803079) (lf 4764803079)) (node (lf 12819226791) (lf 1008923970718318616) (lf 12819226791) (lf 12819226791)) (node (lf 130306960629957) (lf 1130537656016338952) (lf 130306960629957) (lf 130306960629957)) (node (lf 909419) (lf 1153012773601722382) (lf 909419) (lf 909419))) (node (node (lf 95668115988614) (lf 810734798842003486) (lf 95668115988614) (lf 95668115988614)) (node (lf 105015777091735) (lf 9298077833243826683932) (lf 105015777091735) (lf 105015777091735)) (node (lf 134704470319253) (lf 1130538757541249062) (lf 134704470319253) (lf 134704470319253)) (node (lf 2023543) (lf 1153011674626949142) (lf 2023543) (lf 2023543))) (node (node (lf 13745439023113) (lf 963875879145463872) (lf 13745439023113) (lf 13745439023113)) (node (lf 8389107741) (lf 9298122870339612098590) (lf 8389107741) (lf 8389107741)) (node (lf 15101305037) (lf 1130538762775740532) (lf 15101305037) (lf 15101305037)) (node (lf 3211529) (lf 9002947947960004640806) (lf 3211529) (lf 3211529))) (node (node (lf 1368103) (lf 963857187447488536) (lf 1368103) (lf 1368103)) (node (lf 1035937878814244998) (lf 8855301946572114755638) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7047274535) (lf 8707800026287440527368) (lf 7047274535) (lf 7047274535)) (node (lf 3408207) (lf 9076861042636729712710) (lf 3408207) (lf 3408207)))) (node (node (node (lf 13356032135) (lf 109955995164696) (lf 13356032135) (lf 13356032135)) (node (lf 1974465) (lf 8855148809891132719132) (lf 1974465) (lf 1974465)) (node (lf 1504262754050588686) (lf 1071941932995690510) (lf 1504262754050588686) (lf 1504262754050588686)) (node (lf 62129856913489) (lf 9076861011850404134926) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10134659219) (lf 1134993975838007326) (lf 10134659219) (lf 10134659219)) (node (lf 1515577) (lf 8264916051025648255006) (lf 1515577) (lf 1515577)) (node (lf 14430134471) (lf 1130517868833275972) (lf 14430134471) (lf 14430134471)) (node (lf 7986913385) (lf 1153030366324899862) (lf 7986913385) (lf 7986913385))) (node (node (lf 1269907) (lf 1135017070347386952) (lf 1269907) (lf 1269907)) (node (lf 4228309023) (lf 7822284272944942678060) (lf 4228309023) (lf 4228309023)) (node (lf 15101305041) (lf 7674512142180183867400) (lf 15101305041) (lf 15101305041)) (node (lf 3195173) (lf 1153030368606601272) (lf 3195173) (lf 3195173))) (node (node (lf 1908903) (lf 819750793317302296) (lf 1908903) (lf 1908903)) (node (lf 114912455614661) (lf 9298077853035035983936) (lf 114912455614661) (lf 114912455614661)) (node (lf 1908841) (lf 1153055654153191432) (lf 1908841) (lf 1908841)) (node (lf 3391835) (lf 1153052360450097232) (lf 3391835) (lf 3391835)))))) (node (node (node (node (node (lf 548871) (lf 3318163) (lf 9003083092232709718120) (lf 548871)) (node (lf 1908901) (lf 963865983540641816) (lf 1908901) (lf 1908901)) (node (lf 128107132035271) (lf 8855401031261475225664) (lf 128107132035271) (lf 128107132035271)) (node (lf 16175145189) (lf 8707538819708075819020) (lf 16175145189) (lf 16175145189))) (node (node (lf 4899151881) (lf 116553870237720) (lf 4899151881) (lf 4899151881)) (node (lf 12282405043) (lf 7084324429206577840156) (lf 12282405043) (lf 12282405043)) (node (lf 7583965261) (lf 1130494775867523092) (lf 7583965261) (lf 7583965261)) (node (lf 132507192107241) (lf 1153056754067488782) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 7748434236364146507923) (lf 918841537910636588) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4362543157) (lf 7379481342685233922078) (lf 4362543157) (lf 4362543157)) (node (lf 16577650887) (lf 1130538759554515012) (lf 16577650887) (lf 16577650887)) (node (lf 206716105719864) (lf 1153035863883120662) (lf 206716105719864) (lf 206716105719864))) (node (node (lf 103914386137229) (lf 1080976068271767619) (lf 103914386137229) (lf 103914386137229)) (node (lf 12953575607) (lf 8265060173910305767468) (lf 12953575607) (lf 12953575607)) (node (lf 843877) (lf 1153002877594271752) (lf 843877) (lf 843877)) (node (lf 3162407) (lf 9076734934150581715000) (lf 3162407) (lf 3162407)))) (node (node (node (lf 7158066364012550996100) (lf 3408241) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1417261) (lf 954863182198259736) (lf 1417261) (lf 1417261)) (node (lf 630859) (lf 698134917183275016) (lf 630859) (lf 630859)) (node (lf 68727060930637) (lf 9003074034455920082956) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 3020136461) (lf 711654507528044572) (lf 3020136461) (lf 3020136461)) (node (lf 134702591025331) (lf 7527082315773431414812) (lf 134702591025331) (lf 134702591025331)) (node (lf 132506252353737) (lf 1062934734277804054) (lf 132506252353737) (lf 132506252353737)) (node (lf 17248952529) (lf 8707745989688981749780) (lf 17248952529) (lf 17248952529))) (node (node (lf 954862087519248530) (lf 864790095440904244) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 417835) (lf 7896026205547059920926) (lf 417835) (lf 417835)) (node (lf 680011) (lf 1130533262801600592) (lf 680011) (lf 680011)) (node (lf 9335178535360133824700) (lf 1153029267752779812) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 253981) (lf 1135030262339436640) (lf 253981) (lf 253981)) (node (lf 565315) (lf 9298023799943902789678) (lf 565315) (lf 565315)) (node (lf 1990819) (lf 8707610875103090622472) (lf 1990819) (lf 1990819)) (node (lf 3277113) (lf 9076689904751377694788) (lf 3277113) (lf 3277113)))) (node (node (node (lf 10000375941) (lf 3416479) (lf 10000375941) (lf 10000375941)) (node (lf 130303739076749) (lf 1080973869248479256) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912724082885) (lf 891797947497889800) (lf 114912724082885) (lf 114912724082885)) (node (lf 139104127393965) (lf 6125057700878335901710) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 2080497675) (lf 1008913529384468508) (lf 2080497675) (lf 2080497675)) (node (lf 34638441930791) (lf 8265006121918684200988) (lf 34638441930791) (lf 34638441930791)) (node (lf 51132995510293) (lf 1130537657895387172) (lf 51132995510293) (lf 51132995510293)) (node (lf 7852564533) (lf 9003074038853966594068) (lf 7852564533) (lf 7852564533))) (node (node (lf 118209782145171) (lf 1135014320695902262) (lf 118209782145171) (lf 118209782145171)) (node (lf 2056347) (lf 9298059819944828796958) (lf 2056347) (lf 2056347)) (node (lf 1810525) (lf 1099008061853302892) (lf 1810525) (lf 1810525)) (node (lf 1157563658807279808) (lf 9076861023945032040484) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 319523) (lf 1008892084880637976) (lf 319523) (lf 319523)) (node (lf 125908377247941) (lf 9298023803242437673012) (lf 125908377247941) (lf 125908377247941)) (node (lf 15638241445) (lf 9002893888271801679880) (lf 15638241445) (lf 15638241445)) (node (lf 3293511) (lf 1153056757691367492) (lf 3293511) (lf 3293511)))) (node (node (node (lf 4764917767) (lf 107212987154456) (lf 4764917767) (lf 4764917767)) (node (lf 96218744414351) (lf 1135039055815114776) (lf 96218744414351) (lf 96218744414351)) (node (lf 8707800064226900869260) (lf 140754333794312) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 132507192090799) (lf 8707745986390446866446) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 122889) (lf 918821190502998046) (lf 122889) (lf 122889)) (node (lf 135801968418983) (lf 9298122869240100470812) (lf 135801968418983) (lf 135801968418983)) (node (lf 16443416725) (lf 1130517868027969592) (lf 16443416725) (lf 16443416725)) (node (lf 974903) (lf 9076626829067826954262) (lf 974903) (lf 974903))) (node (node (lf 1677893641) (lf 1080969474624847936) (lf 1677893641) (lf 1677893641)) (node (lf 12685058221) (lf 7379481350381815316524) (lf 12685058221) (lf 12685058221)) (node (lf 14832803997) (lf 140754334695542) (lf 14832803997) (lf 14832803997)) (node (lf 3457297) (lf 9076861025044543668262) (lf 3457297) (lf 3457297))) (node (node (lf 12282355879) (lf 810742494416699416) (lf 12282355879) (lf 12282355879)) (node (lf 57729259987013) (lf 8855401025763917086774) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040927463) (lf 8707908112678497615880) (lf 16040927463) (lf 16040927463)) (node (lf 3375445) (lf 1153056757825585222) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 1204357) (lf 3514795) (lf 1153056760107286632) (lf 1204357)) (node (lf 1908921) (lf 819754091852234776) (lf 1908921) (lf 1908921)) (node (lf 128106595147913) (lf 9298239982621621616704) (lf 128106595147913) (lf 128106595147913)) (node (lf 1925227) (lf 8707691942095406694412) (lf 1925227) (lf 1925227))) (node (node (lf 109960357789828) (lf 117660831105048) (lf 109960357789828) (lf 109960357789828)) (node (lf 16308953267) (lf 7895981168451274506268) (lf 16308953267) (lf 16308953267)) (node (lf 7584096337) (lf 1130517865612050452) (lf 7584096337) (lf 7584096337)) (node (lf 141303419363561) (lf 7305649324896429572116) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 46732801155093) (lf 1008913530458210348) (lf 46732801155093) (lf 46732801155093)) (node (lf 106115288719541) (lf 8855220868584682405918) (lf 106115288719541) (lf 106115288719541)) (node (lf 9076798001593970114710) (lf 1130517868967493702) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056427) (lf 9076861016248450646038) (lf 2056427) (lf 2056427))) (node (node (lf 990895282651873420) (lf 963886874261880899) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12819292319) (lf 9298167914032467279916) (lf 12819292319) (lf 12819292319)) (node (lf 1925349) (lf 7305586267904576503816) (lf 1925349) (lf 1925349)) (node (lf 3326247) (lf 1153049060304551992) (lf 3326247) (lf 3326247)))) (node (node (node (lf 2483101701) (lf 3506545) (lf 2483101701) (lf 2483101701)) (node (lf 11068532865973856059428) (lf 1135007169977434136) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 1053954476615417994) (lf 698139315229851656) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 110016382146554406048989228) (lf 1153052355886694412) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 95118293049483) (lf 783715955829489692) (lf 95118293049483) (lf 95118293049483)) (node (lf 101716973625493) (lf 9297969746852769595420) (lf 101716973625493) (lf 101716973625493)) (node (lf 1080987069898653896) (lf 140747891458070) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 7986896947) (lf 8707754996888236507156) (lf 7986896947) (lf 7986896947))) (node (node (lf 30238650343447) (lf 963869282075697204) (lf 30238650343447) (lf 30238650343447)) (node (lf 1548459) (lf 7379562407478526738462) (lf 1548459) (lf 1548459)) (node (lf 1810635) (lf 1130538760359821392) (lf 1810635) (lf 1810635)) (node (lf 25636552766) (lf 8781541981979301953572) (lf 25636552766) (lf 25636552766))) (node (node (lf 6509813785) (lf 1135039055815114819) (lf 6509813785) (lf 6509813785)) (node (lf 1614019) (lf 8265105211006091182126) (lf 1614019) (lf 1614019)) (node (lf 7315726437) (lf 7674674271766769500168) (lf 7315726437) (lf 7315726437)) (node (lf 3350935) (lf 8781587035567761784900) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221666949) (lf 3359103) (lf 13221666949) (lf 13221666949)) (node (lf 61026049777679) (lf 1008918473160097816) (lf 61026049777679) (lf 61026049777679)) (node (lf 112713566560397) (lf 1044920334828765192) (lf 112713566560397) (lf 112713566560397)) (node (lf 9298240007368015970476) (lf 7674584203072756809742) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 3154370575) (lf 1134996726765027356) (lf 3154370575) (lf 3154370575)) (node (lf 65425170161703) (lf 7896107269240841109532) (lf 65425170161703) (lf 65425170161703)) (node (lf 12544308438262509879316) (lf 1130511269750145062) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 139104664461525) (lf 1153055654958497812) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 118209782145159) (lf 918839888039215168) (lf 118209782145159) (lf 118209782145159)) (node (lf 4362575917) (lf 8855355976573503766558) (lf 4362575917) (lf 4362575917)) (node (lf 6241820749) (lf 1130538762238869612) (lf 6241820749) (lf 6241820749)) (node (lf 3350935) (lf 1153022670817132582) (lf 3350935) (lf 3350935))) (node (node (lf 1466531) (lf 783713199668314136) (lf 1466531) (lf 1466531)) (node (lf 8412670170696942895236) (lf 8855446060660679245876) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16443547845) (lf 8560181037701221892104) (lf 16443547845) (lf 16443547845)) (node (lf 3457353) (lf 9002947965552190685254) (lf 3457353) (lf 3457353)))) (node (node (node (lf 11208302727) (lf 107214061027352) (lf 11208302727) (lf 11208302727)) (node (lf 16174669997) (lf 6715326497336932417564) (lf 16174669997) (lf 16174669997)) (node (lf 5436399631) (lf 1062934733606715404) (lf 5436399631) (lf 5436399631)) (node (lf 1080995317913796782) (lf 8707800029585975410702) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 5435924489) (lf 1008895937332641822) (lf 5435924489) (lf 5435924489)) (node (lf 135801968320663) (lf 6420241643651337650206) (lf 135801968320663) (lf 135801968320663)) (node (lf 1761367) (lf 1130534360702631992) (lf 1761367) (lf 1761367)) (node (lf 135805189939383) (lf 8560172038198548529174) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 10330428896601853558792) (lf 1135014321366990912) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 16980091053) (lf 7527082324569524437036) (lf 16980091053) (lf 16980091053)) (node (lf 15101321431) (lf 8707502788712033533960) (lf 15101321431) (lf 15101321431)) (node (lf 3162391) (lf 7674728341350577111096) (lf 3162391) (lf 3162391))) (node (node (lf 100617059360903) (lf 918828887084204056) (lf 100617059360903) (lf 100617059360903)) (node (lf 57729259986953) (lf 7822320312737077985344) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577847527) (lf 8781713103371979554824) (lf 16577847527) (lf 16577847527)) (node (lf 3359063) (lf 9076843033735778336848) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1204359) (lf 3342691) (lf 1153055660864077932) (lf 1204359)) (node (lf 1400875) (lf 954862082686615576) (lf 1400875) (lf 1400875)) (node (lf 15638012101) (lf 8855446073854818779212) (lf 15638012101) (lf 15638012101)) (node (lf 15906726091) (lf 7674737324360576057356) (lf 15906726091) (lf 15906726091))) (node (node (lf 9597722763) (lf 123158389325848) (lf 9597722763) (lf 9597722763)) (node (lf 31339638464533) (lf 7084333436405832597532) (lf 31339638464533) (lf 31339638464533)) (node (lf 62128917192781) (lf 1130538756333289492) (lf 62128917192781) (lf 62128917192781)) (node (lf 16175194321) (lf 7674674278363839266836) (lf 16175194321) (lf 16175194321))) (node (node (lf 117108525670547) (lf 1135001675037114412) (lf 117108525670547) (lf 117108525670547)) (node (lf 105565532897460) (lf 7379508364282998194206) (lf 105565532897460) (lf 105565532897460)) (node (lf 15101239497) (lf 1130533262130511942) (lf 15101239497) (lf 15101239497)) (node (lf 1711436585662906428) (lf 1153055655092715542) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 10551816850382935736334) (lf 1135023667417153620) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1441187619047702584) (lf 7896026214343152943150) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1925351) (lf 9002686722688942260232) (lf 1925351) (lf 1925351)) (node (lf 3457325) (lf 9076870042139403075640) (lf 3457325) (lf 3457325)))) (node (node (node (lf 4630618117) (lf 3408249) (lf 4630618117) (lf 4630618117)) (node (lf 95119232770189) (lf 963875879145439256) (lf 95119232770189) (lf 95119232770189)) (node (lf 59928820162573) (lf 738675560167014408) (lf 59928820162573) (lf 59928820162573)) (node (lf 139104127639757) (lf 1153002877996924942) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 112711552966797) (lf 900805692213452828) (lf 112711552966797) (lf 112711552966797)) (node (lf 6936804533563976614036) (lf 7822239228152575868956) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14430150867) (lf 1130512369127571492) (lf 14430150867) (lf 14430150867)) (node (lf 16443662515) (lf 8781587009179482718228) (lf 16443662515) (lf 16443662515))) (node (node (lf 47832447049751) (lf 1080962877555081268) (lf 47832447049751) (lf 47832447049751)) (node (lf 1564843) (lf 8265006123018195828766) (lf 1564843) (lf 1564843)) (node (lf 2056415) (lf 1130533264412213352) (lf 2056415) (lf 2056415)) (node (lf 141304224686273) (lf 8560226089090658467876) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 6509797401) (lf 783712100156669976) (lf 6509797401) (lf 6509797401)) (node (lf 1613893) (lf 7084369478396991160372) (lf 1613893) (lf 1613893)) (node (lf 7315693637) (lf 9002839845076273135624) (lf 7315693637) (lf 7315693637)) (node (lf 3547567) (lf 8707908145663846449220) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1006706695) (lf 3473791) (lf 1006706695) (lf 1006706695)) (node (lf 11745452199) (lf 1008922871206674456) (lf 11745452199) (lf 11745452199)) (node (lf 114912724033677) (lf 1071941932593037320) (lf 114912724033677) (lf 114912724033677)) (node (lf 925807) (lf 9076536752677232869390) (lf 925807) (lf 925807))) (node (node (lf 86871016292486) (lf 783715955963707422) (lf 86871016292486) (lf 86871016292486)) (node (lf 93696104703966975552176150) (lf 7822338307344378200092) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 16443416787) (lf 1062940781927301158) (lf 16443416787) (lf 16443416787)) (node (lf 1135041812513849524) (lf 7674584207470803320854) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 963870385950048390) (lf 954868679756505152) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 8389107765) (lf 9298113863140357341214) (lf 8389107765) (lf 8389107765)) (node (lf 6241755165) (lf 1130538762373087342) (lf 6241755165) (lf 6241755165)) (node (lf 3547567) (lf 1153030367398641702) (lf 3547567) (lf 3547567))) (node (node (lf 12148121765) (lf 900806791724777496) (lf 12148121765) (lf 12148121765)) (node (lf 98531217821732469624815622) (lf 7822284278442500816950) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1892455) (lf 9076689871766028861448) (lf 1892455) (lf 1892455)) (node (lf 3457357) (lf 9003056051943247773766) (lf 3457357) (lf 3457357)))) (node (node (node (lf 13355835527) (lf 105564055535640) (lf 13355835527) (lf 13355835527)) (node (lf 1581229) (lf 7822131141761518780444) (lf 1581229) (lf 1581229)) (node (lf 1504262754050588742) (lf 1130504671069667342) (lf 1504262754050588742) (lf 1504262754050588742)) (node (lf 1974385) (lf 1153035863346249742) (lf 1974385) (lf 1974385))) (node (node (lf 1204243) (lf 1080950779504255006) (lf 1204243) (lf 1204243)) (node (lf 9076626847213796245654) (lf 7527046288075924013086) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1540295949585891350) (lf 891820488761327684) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 1112522164304265398) (lf 8560181045397803286550) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 221195) (lf 963880284506996808) (lf 221195) (lf 221195)) (node (lf 4362592303) (lf 8264961094718503436332) (lf 4362592303) (lf 4362592303)) (node (lf 193520556802128) (lf 6789068426640514777096) (lf 193520556802128) (lf 193520556802128)) (node (lf 3490079) (lf 7674737348549831868472) (lf 3490079) (lf 3490079))) (node (node (lf 11208532105) (lf 1080958476085461016) (lf 11208532105) (lf 11208532105)) (node (lf 57729796874249) (lf 7896125303430559924288) (lf 57729796874249) (lf 57729796874249)) (node (lf 16577781927) (lf 9076870015751124008968) (lf 16577781927) (lf 16577781927)) (node (lf 3490135) (lf 1153051260938453072) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1335435) (lf 3342697) (lf 1153056760509939822) (lf 1335435)) (node (lf 11611234443) (lf 1135006070465789976) (lf 11611234443) (lf 11611234443)) (node (lf 14027399305) (lf 8855446079352376918102) (lf 14027399305) (lf 14027399305)) (node (lf 9224444023324234301610) (lf 9076734909961325903884) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 13624270987) (lf 138549404860440) (lf 13624270987) (lf 13624270987)) (node (lf 93089501971846011145191444) (lf 8855220867485170778140) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 7584096337) (lf 1130504671606538262) (lf 7584096337) (lf 7584096337)) (node (lf 16175177937) (lf 1153022669609173012) (lf 16175177937) (lf 16175177937))) (node (node (lf 117110136348821) (lf 864786790463569966) (lf 117110136348821) (lf 117110136348821)) (node (lf 499739) (lf 9297969747952281223198) (lf 499739) (lf 499739)) (node (lf 15034122440) (lf 140750777180230) (lf 15034122440) (lf 15034122440)) (node (lf 141304224719069) (lf 7305739405685070168100) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 999903581552459926) (lf 1135024762163740739) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 17248559293) (lf 7822284274044454305838) (lf 17248559293) (lf 17248559293)) (node (lf 1990891) (lf 8707601867903835865096) (lf 1990891) (lf 1990891)) (node (lf 3391797) (lf 7674737355146901635140) (lf 3391797) (lf 3391797)))) (node (node (node (lf 9463472261) (lf 3187075) (lf 9463472261) (lf 9463472261)) (node (lf 15906218149) (lf 918844280247222296) (lf 15906218149) (lf 15906218149)) (node (lf 100344827885064449117683724) (lf 828747552714588168) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 139104396091597) (lf 7674521152677973508110) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 918828892453707914) (lf 954870333855924252) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 9002857884217955877012) (lf 7379562406379015110684) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 8929188018558074372242) (lf 1130531060825522212) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7852679221) (lf 8781695095570539806740) (lf 7852679221) (lf 7852679221))) (node (node (lf 84023517546404981246148614) (lf 963877534855512118) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1466523) (lf 7822320294045380313118) (lf 1466523) (lf 1466523)) (node (lf 1728667) (lf 140753058881640) (lf 1728667) (lf 1728667)) (node (lf 141304157569216) (lf 9076734923155465437220) (lf 141304157569216) (lf 141304157569216))) (node (node (lf 794649) (lf 900805692213133336) (lf 794649) (lf 794649)) (node (lf 97926681115941660810297348) (lf 7822284277342989189172) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6778560549) (lf 7674728314962298044424) (lf 6778560549) (lf 6778560549)) (node (lf 3342661) (lf 9076861041537218084932) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1543626759) (lf 85766403489816) (lf 1543626759) (lf 1543626759)) (node (lf 11745419407) (lf 1080981565829988376) (lf 11745419407) (lf 11745419407)) (node (lf 121509793800333) (lf 1107970729612066824) (lf 121509793800333) (lf 121509793800333)) (node (lf 7449960495) (lf 7674674275065304383502) (lf 7449960495) (lf 7449960495))) (node (node (lf 783713206178758790) (lf 864780749256523806) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 101717107859607) (lf 8855392004271011168284) (lf 101717107859607) (lf 101717107859607)) (node (lf 16443482325) (lf 140748629696550) (lf 16443482325) (lf 16443482325)) (node (lf 974963) (lf 7305658333195195957270) (lf 974963) (lf 974963))) (node (node (lf 31337759301653) (lf 963877535526600768) (lf 31337759301653) (lf 31337759301653)) (node (lf 12953559221) (lf 8855446048566051340318) (lf 12953559221) (lf 12953559221)) (node (lf 16980386013) (lf 140753864188020) (lf 16980386013) (lf 16980386013)) (node (lf 3293449) (lf 9076734924254977064998) (lf 3293449) (lf 3293449))) (node (node (lf 10847144912193109418018) (lf 1008893184392282136) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 8486466154191170060422) (lf 9298023804341949300790) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7449927719) (lf 8781587002582412951560) (lf 7449927719) (lf 7449927719)) (node (lf 3440975) (lf 1153051260267364422) (lf 3440975) (lf 3440975)))) (node (node (node (lf 1122313) (lf 109964249595928) (lf 1122313) (lf 1122313)) (node (lf 131954281660588) (lf 9297870667660967264284) (lf 131954281660588) (lf 131954281660588)) (node (lf 1504262754050555918) (lf 1130534357884059662) (lf 1504262754050555918) (lf 1504262754050555918)) (node (lf 62129722695761) (lf 1153051256509267982) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 12013707411) (lf 1135014319085289502) (lf 12013707411) (lf 12013707411)) (node (lf 31339772813337) (lf 8855211861385427648542) (lf 31339772813337) (lf 31339772813337)) (node (lf 16577650899) (lf 1044942876092203076) (lf 16577650899) (lf 16577650899)) (node (lf 7986913337) (lf 8560226081394077073430) (lf 7986913337) (lf 7986913337))) (node (node (lf 1269899) (lf 954875276826345539) (lf 1269899) (lf 1269899)) (node (lf 516151) (lf 7896071249239915102252) (lf 516151) (lf 516151)) (node (lf 17248821469) (lf 8559955857719852957704) (lf 17248821469) (lf 17248821469)) (node (lf 3227941) (lf 8560226100085774745656) (lf 3227941) (lf 3227941))) (node (node (lf 15637880999) (lf 864786790262095896) (lf 15637880999) (lf 15637880999)) (node (lf 13490512069) (lf 8265096213702441074752) (lf 13490512069) (lf 13490512069)) (node (lf 7584161895) (lf 1153056753664835592) (lf 7584161895) (lf 7584161895)) (node (lf 3440987) (lf 1153055658985029712) (lf 3440987) (lf 3440987)))))))
set_option maxRecDepth 524288 in
private def p31063 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x421a8d4c0970171469e35986d4a34b173c36a41a186620cac2b881a083e70e3c1c881f2a33f467c51d81b113c1468e314903ca343468443b81b110c546860d581bd11bd467e0d581bd167146761c682f0a33703f40a9518b8926462a8ccc493232f3dfc7c186791f01465640c883f23271e1c06681e0a3231f4c42387dca31f463c0d581bf1619463e504918d8366273a8c5c0cd0cb639c28c4c5db0bba3d520e8c1c5006a08b40e8518781fa04a28c2c09701b1460e04b80d4a303025c05e46f98e161d0237ac6f50b321be28b7c9f503562bf2835c17b20d6151208bc11722dd2d7e5af8a63036627825afc1ab037e2d7a8bfc5f703e5442688481b51392069c4f0421f81b2087c04b8248a2f745ec0e1917d837e21da8bdc961037a224a8b9d10722e51eb619487b70f5945e616a917790aa1e9641d87a4a2eb0ebc2e783d10ace13ac0c65173a2e2271c0d389dea2e306ac0da8a7aa2df159c0c6516d8b1a19b28b5d16922d6070c0d989d4a2d745a44ef81b1147145a60d581bf037a2cda0c7c179031d459e1c4866ca20b44148b2c1c3037e06ec4de5163a2c606f40d881b91365458e8b189bd034e27528b1c1ab036a29c28b0c1b91395457e04b80baa2bb05fc0bc80baa2b7025c06b5159839a087c01351578bce19aa8aac2cb03c5454e00c85aa9c3f03cc70f51518be219aa8a7c3a900d20f5a8a6c26501b9452e1438348a293013c09251478ce21d6a8a2c1050a0212fa3bec77d228721043ae51418ce22062427c84f10a21f9a89fc6c30dca357289ec017003a035a89dc3f707d6312289cc4cb226f21243f5c83b0fd544d61d78419008a0f3a899c5ab0e1a1ae42a251318752071c3c387c103c61ba41eb512f882e1832896c30506162f52895c377072d20e642487050ea71d4c41c5129874e0ef2893c77b224b20fc3e05123838a0742890c1b9036a28ea88fc06d011d3a260b3816102da3a22642cc851866056c6174c8582ce0584642511d86ae1c5288cc5e70c19445e38691168d131a242e4871d2232192a88dc3a70b660fc41de51198e7e09b406e51178d6a151288ac2970b6a00e40e951138da21c8a888c0fd0249030e0cf839101b902fe05f800d01850f062b183c108c9443e36786cd0b554436372872a888b0d6c3168718833f05ec0cf443f887e148c222510b8aaa189c81e5109939206ac53e5107837e06ec0d989b2a20b44144e381b9147144160da81bd158d1c962b48724a207123c32b8ffc82571c2c39187250d6617242d54127824e003c095474b809e0f2a3a4c0090e961d2230dc61b085d440604d844b017943fe81988088ee720ec3b950fd8b6a074286bc3b121ad43ee2738518a1f31a5c06e50f78a0e0f7a87ac28f069143ce14382f2a1e3013c09450ef85363cf2876c01d02a543ae07e81568f4f208c3d350db8762436a874c3af0392014401350e7896e1512872cc7f18fa1512871c5d300a20f323dec8070f794386420877ca1bf1acc37b50dd85260c5a86dc509080a0f6a203c40721b317ac86650d78a1210141ef50d581fe0d223c2c04d056a04a23a7c5070ded09763a78784814705fc051425784ba095c1a450d3813e035a868c3b107b543361d883dca09f0ec486647e1a09e1f82867c6150cd543362fc83dca197072c0f950278ac2409a864c11d022e009a863c59f0da943162fa83e187620f82861c3b10bf20f82856c179215943060e585f903e542ae2ae84a108c920ce0bc90aa8fb721443ed476d90461db2410c833104142fe2af856115b942f635986d2a177157423250b98abe42de1b590b58e161c92859c8410f751fbe42887ee8eab1d543f04793908e1e4a858c7ef10a2210a3fbc80f0fed42be3a987f2a14f05e485350ad8ad642ae1b1818ea1531ef44038782a05315ac81450a78ada4282852c7bb1082206a851c17b02fe035a850c371031d427e36283570e2d42760658750a13718543255099a1121a0284bc5e90c1942562c686f2a12716642cf866aa12316342c7866aa11f17bc379508d8cae41fc845c6832113213c4288824a10f195c84247598eb2213c3985085a0c218a4425868110571d54415506186b24182841c72f210340cc421507f8cae1caa837c35520dd41f617d907b867a09a283cc0b5031d41de0e681cf069141d62158544a0e71c2c1b786470e4d41c63ac87a305a941be2ac86c50e2d1dd64238774908b21141cb506d81a60682835c105033d1e7e423879ea0d30ecc1da8544a0cf12cc2675065896613da81dd03b0d09418e3148230a0c315643148718a05f0a1c10e83670691211681c87b28ea30d6c3148681104a209c3ac87510fb62114817505f86160c1c509505d8eb21fbc27b505b837a06e44df5059831e062c1b48128a0af156438b50558b8618323dac5cf079d19ce3bd8671907e1e1a06ec6710b2e19ca06dc0db002a03723abc7570f691e763ab879ca0a71964373872ca0a3195c373872aa09f20b442b504d8e62412e129904990ae1e6e416879aa08f195c39850458cb61cc2821c0fd004d41060bd81a0a07f076410a503d8d021c6481dc8272073211c422503780d6035a81ac8590eef203c3bb503390a2213a818c84f10ae1d643aa88430fc240be38c902d8a4611f2815c84f10a21ec2814c179016e409e1b6818e831b05e40c650258cb61a0a811c42908c5) (ReplayFast.packedGroup 6 0x1a4c2f387c90f1a0f5c8aa922109de3cfc161866f0b3e1bda8a3d21d1e42015476b9147249e3c728a3c1650112451c925524f80ea4622925c2c9244148a6020808e81033cdc04091d7842236728c9c3b10bd6103c1ee429b9d223c8479e82bd0536284a3b7c15b1d211aae1d783ce8b13159c0c54587a4563ce2200d1831c9d066641f876e81033cdc8c9924b2326066492a8f2103fe3c7487b8f3f010248a43554199841e3c840cc91932452493c0fe80891e3a1d7c403878d24ba455476b8f3f245217ac1d885890b0e14341ef84011e4a16ec79e86b30dee0b0c1778f1d00b6475c0f1525d8b12161c920c2c903c548b61d7804b2459464e8c981990b5a05b479080ed02c2059c7058ed71d2203f492d8047243204a479282b12481496e27284e724823c9292cc50b05c6055292bc2b1249b139c36c524984b20d228c9cf29243a464a156c2ad054a0d228c9c1990b0e493402e80890eb620fc8c98e4f2492025c8f95155838e455292ac1652495494e308862ea4a303e409f41998332493e02d924d83fa3c728f9c0ed1c151aae2f181c705a2078c3c3883f0eb602240b2820f1e4106660cc8f2924521aac79f81fd1e3a47cc925d2471dad47ce2f181c705a2078c3c3883f0eb647ca923c5eb0762491a914c5eb076200c491452478816477a91ac59b0b3a009a0ccc05d0d563cfc0fe8f1d24363b5c8fe86ab1e7e01740fe8f1d24363b5c0e385e1197a32ec07380ed1c9e382c04b9249011205b40b38f211d22011c0c380fd0332491c3e3419987520f5c91a84ef033203640ab825905b60d22924c1c70ebe491e403878d03c2491612580d8a46b0ea41eb84ef21da035a90dc3a905a247ac9109211a4221f1a8c4c0e71c9d1aae9229189041e3c840fe8f1d00b61aac90e805b24351aae3ae87610ebe21043d7880710221f243c686aaa45b11841e65189a312491222fc45f089e15128c4c1fd1e3a016c79c921d231202240b6816702c23c847488ed7246a48b290dc16d011146263af9189100e0b0c90d52459e5243de1d885e9081643da921c259046a027411252418b763cf2176c71d0e7d0b9e17382ed069148fe42088110b1548f627582b10db148ee3518f40a4730ac491bc1671d2148d617181611dad48ce0e3805b22ab178c8aa52318c2a1932917c3a700620efa90dc78d24411a1e34385e70cdd1aae2f281c703c2092c1d486aaa4330ebc90d46ab8bd248642cf86ab0b16198479d86870cdd48b628590eaa4571acc38e86d2a4533c9420083dca287450c3dd5227838e178c16881e2a44b3cf4911c6b30de1486e027921aa443071c2f281e2a42b0ea490a83d6a43f142c37a521d805200c40168e911e4a13941d785c52437105c1e751898bd217940e383a90eba1d843af918910821ebc403869310221f243c68f3b24321844355858aa4330ea40e385e503c60f5c16184ef0ded46262f281c707521d743b0875f10821ebc40388110f921e341eb81e109de092c37b859f0d5619bc2c586111e7504e609c91892432039c1f78e4f00ee3ca28c4c139231248666ce9217a3ee3cf43819212a3133ce402a80e71c9e01d403b80731e3a462479491d5107e206430286770cf2453479d51d58752071c76b87870f8247548f883d705863cfc90ac4ef0de9464e0e39192a3d3002c00d91958b9e138c1e7424189ca049209ccf3900aa3c9409c8d9d00620fd40738e4f00ea01dc0398f1d23123ca476b920d02c247a2119c24104660d2209cd19500aa01bc038918900da3b5c78e800300d6393c0ca81392427083479051cd8016005c27382b1025104e60e38163059204e48e681e2a32b3c940388f2900d6393c0378f1d00da3b5c8c48f3900aa4652908c8070f19483e29a8462a32b071c8ca920d838e0f9c1d386050cee19e479d920d0f121e3c42087af10221eec3e483bd07ae47ac31184ef1e7e162c2f786ab0de148360e381e323e207841618f3f0496482e2f7908f2413167c3365207848602f421884611e4a00c41de5205801600542d78f390b66090c79284610179480e2f786fb2403167c33a45058a0a47fe2808544a3fb00b474880fd00623c941d791ef005232f465d80e71c9e025c01381cf039a061c1a4819904c6460a0c3c241030e46a28fdc71d0c96167c36951f985261b62827c07d209d47de2e784e322691ed61d787b4a3eb016409f8003011147ce0b08088a3e30b448f051ef805e00ac70551ed87520f5c09d91cb0f8947ae2f084f107ad47a640e91e781124796403875e85f317d403883de85ef0bdc19a82f8a3c700fc8c05115838a44528f0c1c723a9477e28483dea3bb003c0058150a3b7002c0a951d9838e07848ebd147011147562ee806503c5474e1d883d8a3a3071c07c815f0592078c8e7c13f239b1e2c8e5c8230ee10b0603b83dc8243076409082bd85820cb415e51c98a0e0f628e3c4130b8a18320acc159178e0d6c5b6415986a20d341a78b7482ab056400b81548db703f409146d78db6164436b4653803a02c482c464f8ca6163c32751c5883e16128e1c55f094e1cd42c251c18942157423551bf8aaa02ac222862d046246f64258797905a1e5a8ddc6c50d92300a8dcc18b01fa41628dbc493091229428dac21904a546ce2e981da89b7136c2a251b18cae46be2498750a35b185433651ab893e15348d150878926)) (q (ReplayFast.packedGroup 6 0x21043d787bb0f920efa1ecc03b0752206c40c8841107e1eec3e083bf877a0efc1eb84c7098a109c29487f309ed0f3e0fd80028537000c8fb8419053509867488f211e52000c13081fb1e39098604085db0752000c90d87c50e063cfc3c4878f1e7a21043d791f70f76207c79285b3007648341df8f39098248ac7a041398ad6194a001cd9d0102000c1f183f507de3c9479483af0272015402d80591e3a3b5c2fc91de82733674040800307ea3c941d783ef1e520f8c09c84e5009e0f3c2c685cf1e7a0f64283926682733674040800307ea3c941f78f2907c604e428483af24dd04e66ce8e912142020400183ef1e520f8c76b80f902ba04e427785071e7e098409f877110461e2c8f0904f1e3904e60408d9d00060fbc79483f51e4a0f8c86f807723d2393c79e85b10271437e0408d9d00060fbc79483e307ea3c941d783da9c1717d48e44139827203842e5922d1c1542867908d9d00060f8c04083f51e4a0fbc8508f288fd3211c3f450a1875e020438187011e7a3cfc8f485070bea0f7a65dc6790c09204688b8545020a12fa3afc25f2309183e080854489d3482437844db89d2136a130c2d123b1000e0408d9d04c213bc00185071e7e142476b87011e4207e478e91f105a21e1c3c5883f10461d6c3b8816123e909866ce82610c1e016c8ec4623838e093c0f0460f8c1e47bc76b82611b3a020465d86231e7e1bf47a08f3d248e03f427382b10a3204a409386d70afe011c85046238c1e000c8f78ed700f609846ce85f505c64754898460f800647bc76b807b1b3a02043ae87610ebe47b442087af100e3c7440887bb103e1e340e385dd03c60b0c87581571d22003c01690df1e7e0ec404086e10dfa3d0479e860f1e4a0ffc8ca460f81020e9c2d983bd0b161814218860f0cee188c79c85c92439437e03d90eb1d2202042fa8f3721be0ffc79e8f250b6213248fdc3a7077d47be8fd8f3f1b3a09848f780810dfa3cf40b08089226200b42cc858d24ae3a428fdcd9d23de000c2fa8161226147be040875f100e1e348f68f1d23e2498c8f051ed83f209861308f20a263000c1d88d9d01020224018802d23de3c9474883ff09ca1d2c1ef8461240a04e265ec1c703c5098613080028f8b071c2ee924084c302043808f3f0bea4892001cd9d1e52017413080810bb60ea465e84ef07ae1f0441f875b0f8e201c3c687c310821eec001850b0f8a3cfc37e8f3d1e820e840fc8f1d038e078c1619239062d000e76b8d9d1e52017413080810bb60ea465e84ef07ae1f1c403878d03f23c740e381e102c2000a200c6192485000e12580810bb60ea46ce805d07ae1f0441f875b0f8621043dd80890052000c8f791ed24e6064c0648400997b3ca413091fb1dae32f479f8d9d00ba02042ed85fd0dfa3cf40fc8f1d226220fc3ad87b90f8a059c74882b101fa139c28d90f1084547ee65e8f3f1e5209846ce805d243647660fc8f1c997b3ca41308cbd05c61bd28ead0eb246d45fe1259184997b3ca413091d91e3a3b5c6ce81611dae45fc1308d9d00ba02042ed83a9197a02240148031005a47bc7928e9109ca48f428c8f3d0b623d041d0857f01ce393c8ea8187012e20fc3dc8819240e181439386770e7d45fe040875f100e1e3493091e08f8b367402e83a923fa0224005927323dd161e2f791ac84c33c846ce805d0102176c1d485fd042a497427783d70f8220fc3ad82611dae01e493b42618102176c1d48d9d00ba0f5c3e288230ee21f0441f875b0f8e201c40e87c310821eec0e58165011247d40148031005a47bc16182cd1e4a3a449398f3f09ca45fc139826b04c21c0c79d85871e7a3d0433c85cf23f63ce293bc16d23fb01748fe527185de49c293ac07903960bbc8bf525d810217f410a925d1e4149ce6ce8081002a48149038138a4e3020438186f70d663cf2912c0810e064892915c5c9245547f68fe8088a4df01ec1ed526d89ca146a935c7031e7949a629487f38fe620ec3ff52678dfa3cfa932c2e3243d498e9308f3ea47b1acc2e7923ca4c30b0c37a525f8e023cfa2c3c0810c0a1c0c2d685af1e7a161c7a0525d8e061c0479e8f3f0d66496e2fb86f0a48f3a44016923b82ce022290ec71d0c91450e8a18088a4331e3c2c587af102d47ce1f190cca3af01ec92351d189b2151279bc3b100f614341ef476b80ca47421eec3b107b902063b58f370bd602041f183b123ae0f7603883dca3af36743b5925b0ed602041f190d91e6d1dae3b58d9d04223cda3b5c76b1e5202041f18f3707d23c948f48f3d23e617a479f86ff23ae3c828f9cf2901020fa47928f370b8a0f8c306923b1e6d1dae3b591d7841e3cda8e7c05d02ba03e48c4c2d109e2473c910476b9e6e475c79480811e6e0fa479290ef0ed646228a3c4e30a3543be2e291468ed73ca490c8f1d1e6e02041f48f250b8a3c8490e806907c63a440b5925d0b3a17a479f91550f1221043b591f3075e012c04b83cf004e130427180f721de044a92ecf291e6e02041f48f250b8a0f8c3068273230a47ca90cc1fd1e6d451e27292188f5321443d48328810302048a380711b3a496e03b9188a4ab496c89a8f24a28f3cdc8a38080a49f02dc0925147841e451a8ecc2e10de9451e1088f291b3a3c8402a914700f201cc78e8e4f243a05b42f283a923b20224125824f0ec21d7c79d87af100e) (ReplayFast.packedGroup 6 0x42cc244911a89c313848e8420183f6080211dc34904763a3e30c8e509caf0a1c15b4e5589d60f42729c5970c91394604c82249c9b157c3904e4985b6055a71cc0650f8936762f883e08403084410080031b3a3944237840d1e5536761068201000639246ce8201000638e42068eda9c73083420c8e39081a3c7a71cc5dd00be0f8c3e28671103211bc2068f2320e61c0433e8f330e0638e47974d9d841a08040018d9d1ca23926724840d1c9a1c0472b8e530e0638cc72a4d9d8402000c6ce8ed5041a022c8628ed29b3b0834100808b07c6000c78d9063217e000c76d800322823c7c03080032142055c1618cbd0ce23a3c40c846f1e4641cc380867f1e661c0c79a8f2d1b3a3cc2850c061000603f47478cbd22aa0b0c001846f0dea3cca747c7890ce242cc40c846f1e463a3c2d9907300761c0433f91fb1e661c0c79a8f2d098248ac79850638832080278dc40d04013b6e2378f1a9c970b0c0ab420183f60802723c119020d10d601b84349c733cc4719c6b30f75080610882009c0316ec8fd42019db639447008201000638e472390631c9a1774032820d1c921f143388819226238cc020849320e6181472585ad20db1394355506385f2395c380820d1c9108060018edb20c6391c0378f3b040241b2831ce011db638e40019063218242848778e331c9a17941098e4907aa1daa831d06d1ca2418c17c91f71cae1bf472a519586560bea8c4c04522e317141e651458a6a16128a0c5dd0bca3caa898c5e500ce1f1438187890ce23954859881923ee392c01d9073090e446a897c363031944661c5819aa227026c05d50fd8512041a347c68f0c19438e2f492229db703ac0014ed98a76119276ac46f1da93b4e76c8ed30e023b6a86fc5710339436e27587b4a1af01c486850c180e2214285fc46f1e55028e21580a2a0fb0e3483e50a19c9a0f947254e018006447c01f8e00a0f342948394f1f88de3c7a839c5b30c0941b672883eb1c99418e72883f11c9541669088f36886b10d488d50578b960f32817d0912231409e84987ba9e830e3c79fc57120813cf62b0818a9c0303ac0788e009ca711bc2368e529e7717e41ef48518bd60f7a408d0691021211e0bc91b8907705e482c43bd874e0ef2274c5ef09d120c60349188905b0d6c8df46898c2a1a2240bc35b20c502061d78080902b01a490d4813875247aa407c069249520360e290fc900f06fc8b848058e16444a401c5c5225d20062b5907883ab07140ea41d3838a074a0c2c1710309065e0b9819683cb071c0f243d787520f5a0f0c1c703c1077e0e381de8f6f0e4483640fb8f6e03ea3bcc7b70ef11d8e40787628fc7203c40647d9901e1f8a3d7c80f0fb11d863d787608013201c00447c7900e1f1a04ac82d01291f5e41687d68f9f20b43e74767905a1d9a358c83b0d611f3641d87cc8f4320ec3d0474d908e1d32194c84706511f4e42387d28ed321443b447a390a21e8a358c8310d61162e40b858a8fff20542c547fd9026162a294c8050a511fee3ff85288f57200429447698ff614a23b1c8030a511d363fe852886531eac19440fb8ed203ea04ac763012900263a680089e73167c325458982f2162279bc06924410be61d882f885830ec416041f3839607ca794c1c9236507462dc81d09e4b0ed48a2461b8766186a392c70b0e491d2e1d7874a9e4301ec86d4f1d80f6435a76bc179204d3a462ae90be820f05f40834225839a0892217c3b3085d06260bc8188831705e40c5419182f206420edc1c903b50f2e1d783ca87a30ebc1e8461f8e1e187a391c70b0e451c86385872087bf0ec41ef4291839e0a4225fc3b5097d06760bd819c834705ec0d1419b82f6066a393c70b0e4d393e1ae9056879b0ebc1e643c9875e0f2265cc5f51e6d10060e68400898f01f486043cf875e438a0f1c56920e5020622b83cc8007000c79481e300d20f3c78e4003800602041edc06d0762103428483da810332e4001808100de3b5c03384c71e5132e6001808100de078c263c5f9081a4332040c4c70101207e1d884ef07b5020676b8f1d1e42020403281e300061dbc92f47f382461f0600e80b88f0f01c43b8c5f121991dbe20683b10a0e0be20f1c00301023ca43b781e307ce3c948fb8f3d0e061bf43b88f2083c7078c2638f2084c3185432441e38ede04b413080811e52176c0018cb90e061c041828f3d103e47dc79287871e3a078c91083bf1d211e1e3c380808edf098476b876f1e52000c04087f30f813676273922a9977172c916483f871a40ba40fc003010216c42d98f3d23ee3c92130cf290006020413087f387ce485c792426184c21f060018f29079e3c740f192128f1f1ebc3c741e38fe602042ed83a90e061c0479e8f3f1e82139c359922b1e72078c76b87c50f1e1ebc3e4881f07ae181427786790f763cea0f1c7f3000602042ed806d01fa142c0f187bb107e3cec40c8cba8f0f1c0479f85f70a1649c20f1c1c707521e1c3e081e307ae210616184ef02ad208e2158468877b00dc05583bc8fe7000c04085ad0b664952130c4c704c11eee2f786f08ee3499479f4653a2821812263c20d00050a6e04f80d884c33c840408f29000609841f38f2523ee49aa130cf211d22020479485db1972098476b829b1e4a16cc1e78f1d038e1c0479f83bf03c61316161921e877f00ec1d487890f1e))) (q (q (ReplayFast.packedGroup 6 0x1543af413b830e1f14801813b1e8e16d411b83d91fba40442ec83bd1be602243ae875b23ca42cc8708671103a20340e98605044e19dc33e8ff5203206647b381f91f260a5c8f68ec9202a011c86d8f1f0b063efc25784312251066680887c5200617642358cbd04960c0413f83a11f25061e1de8df323aa0f647ee83bd1be605847908f0e827708dc1de8df3030e3b2409d8e7d00ae0664044816b09d7080c7c94199827613ac73e413b830e3b2402481c9046e0f647ee83b10f8a400c1de8df3012e01dc01380f722b6064c79890c301121d6c33881990f9213bc0a2813b1e1d430e1de8df300b2016c7878f67028a430a798c3bd02ce37ca0c3c3d91fba3cc40c38e7c8f9301dc06c83e1049617e43e4418780920ec40e48077012e009c07f8d4f1a9a456c06c8391030e4922798c3bd01ce37ca275c3bd1be6015c3e2900320221d6c33881f51ece093c235423787b23f741de8df300623efc0178f470ba611647fa80010f8a400c80884711cfa025c03b80d9049608dc40c867108d6487211bc3bd1be600b476480311f7e00bc7a383d91fba174c22c8ff5202211c473e809700ee43a407f80d922b60e443e290030cfa00a42ec8d4f1a9a18142d8901509d60ad436b81db06de08dc1a4445987fa02021ecc3bd1be6017480887c5200617646a584590052012c02480471f7e3d1c76485b31e62181440e91e507b246e60ae80889e630ef46f9805d1e62479491d4f318f8a400c80c86770b661e343c19131101a3e4c11383a104fe07e412587c988d63d9a22cd01123720ef46f991d11fea485c80883bd1be601743e290030bb21f2423983d723a23fd40528d4b08b23b240b380890eba42cc87092091f7e115c8af9181044e0db4406818d1e8e159c2e983d088b340443e290030bb20ef46f9805d0f920f5c27791d11fea11642738f310a31436e20890daa41316cc904521d84be3d9a22cd011077a37cc02e87c5200617643e4847307ae47443e29003202a16c47fa80a51a96116440d90b324123efc22b8411243713943a544598f8a400c80a85b12022176430286770e0640647c981870b060e84255874708b21c9a3e4d1d11fea025c1de8df300ba1f243b0921b011205b40b08167037a06fc7c98f0f1d9201cc07e90190b060e844b08965004d486e1de8df3242f00bc0188f471f7e484e2e984110101484610191d91f25104e2e284130101483602790da8103012c0405209a3f644a42a784b3240f11043eb87aaa3db0a648f6520580f643628fec5bf225147be338866503c147b62de81d2a3d703b471447c58f8a478e8e48e28a3c30a1c17a51df877a37cc02d876d83fa3d9a089c76d02251f161078f9323b240440fe8f670bbe0ef46f9805b040e3d1c1078f930f8a078485f824b049e3c3c8ef8e7c8f8b0ef46f9802f0f1a479404483e30f8a47847ee47c5877a37cc3e283e900963efa8f0c3bd1be617ac16091bea3bf01cc8c251d9877a05b46f951d581e63fd28e8c46d202147261de80ed1be51f161de8df307c60fb41f487c4a37f039c73e51b988ea39f28d9c3bd02c237ca852d129214a18128c9c06b011d45063479018a26300ec14b81d2a17f01941648cbca0f31fac3fd5063a1c2206c3024f338f7e09740e947c59fea3efc2e280808d1f179c34743bd877a42fa3c0c9bf1e7a291228fc69520310ef61de8e7d0a3e103420f8f331fb9147e1068f930f0241e47648211040a400c7a385dd222a16d401c878321c21ef440d90630c0a3efc8fd91292032130428f849b0b063fd23c0c3bd1cfa018483c8ec922623fd41068f930f023efc01d82051e8e16fc14b81d30ef619c410890030bba1f141f381e11e1e3f741278f1d0be24042898c211041a400c7c983f120c63efa83cd0791fba01c42069228a18b438418081d2a0f301040fd8f6720f248a4106806d042208147c982f71e1e400c7a3880f0b6a1e2487090c507d60f9c7fa8fbf21b6139480a83cb0532115c0e980351c5143161648163144541e620f8ff5077a11bc73e4f3388de3fd2796d0e103a53c8e0389192877b01ac10881fb041a400c7b38f93218a1e047df9131077a0fc41f38ff51fba48a476490d11e4213bc3b58f0e877b44c43c08fbf040a3d1c10890031e5a38a401a85b5041a3e4c0fd90791e460ef40208ff50cee3cca898c7811f7e0f8c04690788f0308347c9821120c6400a3b6c76d0f0143162ee90bf83f63d9a83cc06b011e08440fd90031ece3cb483c8e29003a01ac20f840d1fea3f7421a8f1b0f7141e67968e29040a3d1c01a85b5041a3e4c83c8ff5086a1efc12e911503a63b241498299202a42862738128a0f33cb471481fb041a08147a383bd0cee00d47c9806b083e16d49148f339d9244543c187bd225210c42578f318b0640621dec0350b6a3d9c2ee9073103642cc87083bd22453cb67998ff51e5a07ec10682051ece3d1c2ee90791f7e0fc479850799f26418e8fb870320293cce035803f083e023a798c03d0b6a181440d90b321c244a48918431044e478a797c58309593cb6035867d20223cae13291849e47010c020803f1e8e3b2471484350f7e097488a820d1f253c7e1f183ff080a3efc7fa867d20e511ae2ee81e088cf119c297846a9c9719c478d8f37003a392a78dc5e500d219c492281e09db7009c0a180d49dab41e421a4ed39036) (ReplayFast.packedGroup 6 0xbf44eb81b714e6063408482b1250a2c5a0c2c77506ca1ce45a08a73015a155c0c289d70216043458b8805167d4a261d18389251208c25a0c365251e1ce435e87e90fa6429c0c680a502124a5459f854f099e153c29384b308822d042409286a52b06340848fbf13ae2c5c1849284a5270dc485a5291892618a492a44458aaa1112947c6210c5642d439a8b44a51b0d3c94287b3072e0c8c190823105461e843ca52858f261e7c942528b86420a8a944c219160d4a1e2b78584a50b08c419382a2a4631724918525586f24952941c5850ade4a06273851aa4ff1b7417d527d872e1ec481992408e27477c389527b8fd6133a0f7c1ef233949e6372927786f21cba939c49b0d011c4e3898277165d49c63cc84f6a4df12642bb471383561c4c0d88a30909f12cc37284cf109e1cba935c3852481420e1c286e521063fd290ec36f2439499e1c29046a4cb075c15b52638a6a11a2930c5cb0d55497e0f582f0a4bb0d4442287168fef154438287f70e2d495632b9098a49b14ec23451778dda0b548bb872ea4971ba4832523d86ae48f290ec55f243949262b0818ca48f195c7f55245851a12e4083521d8e6a4872921c84523f14906372872ea47b0a8c3d0923b90921c5a91cd0a70ada090c85a51eb893647aa91bc27b0e7948b63648704a45704240c6522590aa352a910c6e70e09487e213847c947f196484c44eb8b2213aa389c361035609ec523826d1402069c0d98381137e2914814840f0ac228fc1218659243e1ce43988a4910a6155431390390e25487e5238a3f093642d4524862709523fda389d09f0e26284c3618fbf1481487632090b4a42f1f8c2bb52118dce3c3c6a55209860a1b9c6a586c31e1d47e62a8909ea3e70ac436b51eb8c4e426684c8730a3c731740b08ca8a3bf06c40de89d6a3b30e0c1c28b06a3ab17d48e951c98fc211da8d9c427203145063328730a1831b948414fdd9fba11da836c5970c19410e81c909ea0331cc43f0847ca02b1b9c361837f0e5e420472750118aa21b0c38b5003884e11027fac6c31c9d3f763f087329f7f047c0c64f938cca2a7a7b3c62d15d93d1e84087169e1f1c1476fc75310a93b268408d4a9c531fac2654df38cca1cca26bc4d70a89368e2b0912e9b131bb43974d4f8dce04cc16a4d4b86fe1f96373872e8f3b1e743f247f78ea621223ccc7f710b11db642487530e111c7e21785448a3f013c82b44eb8b3e192221ac4e70dad103e2b0883287b315840c743bd80f64342163c2c7077a01a40338d88877b0b1c6d180651b1d0b1e02c805b00ba3b7a114c40f2181015e02b906d07b213ac8ea8fdd045217943b6422984523c3c02b906d09d647547ee83d903fa083c1de8f671f261d6c338880e8453147c6a7871f00ae41b427591d51fba10d41ec80c50caa352c03983bd0eba1d6c87086712246074c1a981fd041e3cac7b38f931c523cdc0f0829504520b1c3cc446b8f36094a1dec3bd0e3e0f64107846b1f25147e28f84eb00ae0f642f385ad0c190ef602b906d09d647547ee83d90bce0ef48088df29a9f3d1c02b84eb07b2171c8a0478580e6410a275c3d9082e13aa38fc3d9077a37cc01782071e8d140e2f281e089d70f64305860907c6015c2f3906d077a37cc7df803104ca083c1038f931e8e16fc337859f08d61d7485990e123f647b40e984c123f24052235c435077a37cc8ec8088886b477c1ecc057077a37cc1ec805500b2016c02e8f0f1ece3f742f9871e87b311ac7a3900320da015c1de8df323663f742f8807723aa47cc1ec8ec9005a13ac3ae90b30a063fd47958e29086a0ffc7df450380ae41b420291d489d70ef46f98089243a13aa1ecc46b1e8e013483691b31fba01dc02b85f107c247548018d4f1a9a478c7c98703203240541ff84050a06144c2e882b50f0a49341ec801d0b3e10bc8e48466852303fc14851e388d6080c7a351b3877a37cc8d98029006200b40158fbf1d9238a42358f470ba6478c27282af23921d7a8f1c46b1e8e174c8018f930e06405415a823d03b547260ed80b7024d46ce2358f47236607d47b351b3a0060ef46f983ef08d63d1c8d9875b239219c440784eaa3933c3c8368073077a37cc02b8f2b23d546ce1de8df324220222235d00320da031402b8655077a37cc6a5802f23923f7402e83ef23c601d47b3846b23660222235c5b5005e1d743ad90e10ce220340e9846b06a6086490b51b3a0da01cc8d98f0ea3c7478c8368f2b00ad4726836805700ee4724904521da0da01dc02b85f107c20ef46f981650a123c3a90bc5dd00b611ac65e828306f61e62904cf2b1c511e66194879904a5475603b87709c03132470043bf85860efc65e51d18eaa1eaa8dfc29303a5445e2cf86d8a1b71ea43c88230a1870a4c093451f8a3e015a836c3bd237e37ca0c3c5d3030d40461f683e91fea3efc798c691238d3c7e2b990409cfb0f8c30646b78d6e0a423e4c04b07951f161ff906c8ebf174c02883d08e3f14241f04459806202221ecc4e70dae1c7c2a2813b222e08de08084be8333167c2c786d8830f0144355405780ae478a09dc50309fa151202bc7c520060ef46f9805707c60fdc1f783f51fea3f747df804b08ae11641e783cb0b5a16342e78f470982139478e9015005e3b24787829d02ba03e4089c11303a5015e1de8df30276015c73e805b1ece)) (q (ReplayFast.packedGroup 6 0x31be2038543080a3492629cc930086314c02480ed18dd324e2a18d25080e324c653c41f18a5324e07692fd18dd31ee2a18d250822101e2a18d25080e002c66b8d0325a633ac63d807700d601cc68a8c53194e0fbc69a84130b8a43bc8f48c6f0d56324c6a382070056130407c815d1982044e2de829d022533ae66b8d030a8634948ae80e318dd335e0bd8185080e002c00d85431a4a0ce419f8cd718a60fd41f48d351a2a17ac982807b0d4a083c82a8ceb05e2351c37f860d1a9a16443a74cd7880e01c468a83e7042234d2203c40718de428c0718c7a8ee3173c9704407880e34d42a18d2502f645746818771007e314c1fa81848ee3101c69a85431a4a4bc468a87711a8617641d8915d1a0616cc0be817902fe48d405c9305004e0b041138cd7039231ec6608061049e00f497252f98ce6448a978c4071a6a05ec9788184a2bb012c8ae52f18a8634941f783e718a6340c01f915d88ae4572203c5431a4a05ec20382111a2a314c978821118a631bc85180e118f54bc62098d0307d206122a1d2ff18f64bec2a192f118de012c980840300e24be2980d2ff260231ea982c17d02fe072c03e80268a871204299854308c64bfc63d92f118de457401f930181d2314a97fd2ff26014b969729122a60305ec980930384ca036a980cd1508da350a97fd2f118de120497f817f02f601dc13580d4a5ff150c0bc853302fe02fc05c804b08c54bf60bc817f047a02e2978d2f101de314a97ac25f25e94bc607292f118f54bee2378d14a5f348d486652f78b5e181297ac17f02f601d406f52f382f205ec8b952f180d6428a977c55906ba1c62120c17d02f2090296dcc4707d64b8c96d8c4aa5db4b8c62752d98bca1daa20ac5cb008a105496c50638b6a418a343c6150d0d4bae44b88c7034a23ca974c16b052e284a970c41125c14b9e2f5860ca18f431c325506d8b8241b432651c78d32170422a864d0b2e471a972c67303c14b3602692cca5c7311c1f38c4299f74b8c1fa83f719f54b8e62583f118854b8627183c8a5bf01741eb52dd8b964b62170c2e10de54b6e2e5841125b311541e6523582fa05fc91a4713886213041498712a5af170434c841d0c194b560be817b02a54b4e0bd8184a57310e41fa91289e63179c7984cb5996a01440228c36996b310c0218cb4a4a301640ae9250900b15941b588048c7b070c95c46358c6a18f42d552d18ace027c04b85450666063a967d0a7008e4a720a5c1450296009a966c2b525594b2e1d783b308c54b262a590028c6718ec31985aaa583086406692c0a58f0e3c2b9814d033d4b162cc858d0db145d6853856d06e2063402383d122ea18ec39352c38eaa1fd2960c3830cca413295fc38f0292066a95ec5cf241a1aac95dc0b503214ae60dd81b314e13eae7d58ddb07d23f2295bc3e507e636b28efc3f307e237b22c3cfb51b960fdc7de4185a3be161c0c281ab14614ad630b842ea5671b1480b52b186e21c8a949c56d25254a762b6929ca51b0c1c94652af8ada0dc4391869d0e4d4ab62e881daa55712cc3b452a98c5249ba953c1e705ed4a9601385a3085d48b63978edf24594a8e31592a1890e4952916c30724594a7e3729064a53b0dc40c6529b86e2429c22d8724a0570e5c815872ea53307e413451799a961b9c8bc51d98abe4762825c66520961cca94bc69b21de118a416c2191059041e25e8106a52b1f8c2478576a4df0e14065849324dd4a3e1b290b4960f0e143768b06a5131b14382528599723cec179527ba4f62122941c3850e6149be32b9031208d445e313849721312d16067879d84a61e7423e4af58e721c8c85a85c90e27445c3264587830a1c4c57a858703562d128ecc739216937ce2aa8718968f1e4c11846b98d7212fa5a2cb45036629125a2c9ed06c619dc2b0840f031a2d1452487390e4642d4941845b09512d1620780a506c615841ad8629168a212c3cb877504e228025a2c71520221b145208fbf1425161e2c3818496870d7c1d14b178e0a3b7c3974b07826e1ccc81a819695eb1c4c0c28af513da291c13a8a01019e0e143328219209609d48a08a0095eb06ac0c245878356069c4df4185830a2d148ef827d165d11ae1b183a2830b477c59782710e262bd45838219030a2d1c31491d90cb21cc41acd09910ae03ac2354185a3be2cbc3898af506ca06141a98359162e29cc2b689d7062a09f41388b07037e2d0c39c90b5074619941c38b23060a1b9c7cc85871f3906168ef8b2f030a1ce45a181bf13ad2cfe2a48576967b17442e68726830b06148ef8b2f06ca1c942b487230d7a188459e871315ea2c1c332821923b2477c5978b3f07460e1c59186e70e5a214c42b87930f364a240718252967f477c59782fd06262c8c3738f0f0e592cf61388b2e830b477c59e818510a620dc59f8b43165e1ce41b2855f0e461af45a08b230dce0dfc93783a3071237cc583526f96822c8c37382fd0e092d061c3831307452cfe0c2880b0a9649ba0c2c71315ea2cfc8ef8b2f0fa6061439c873716862d142a5862b092e400a3bac219046106168ef8b2f06ca06143108775216906168ef8b2f06ca061439187758abe15b45a18a73036e275a0c2c9d7030a157c2b68b43036e29ca0c2c71315ea2cfc8ef8b2f06ca06143ba8b42967f029405690a714e51dd635e879323be2cbc3898af52512) (ReplayFast.packedGroup 6 0x19c4094c3787163cfa400c17910011ede0bd87b686630aac19842478b9e091a619c36523b130be2b692b09857106c8c44c2780fa3cea609c0511e512e6e0c792cf01791c4e0c6818f012e432235bc3850e5d1a6e0f3919c8d130f242b592bc8be715c439d85848a53109c2a785288a7f41040c2445d86a240421fec6470e490d0e226845d0a890b6603e83ff0a0e3cea16bc2d906420b5a0f9c1f3033d0cc607f86b6848f013c72a409380da43aa031c5830e79017e1f783f519ed00ce14e81d28053101c014869d18c900a6019853f189e101c02f800b25b600a42cb858d0bae018c2d8860118b6418c6534063806614fc627840700be002c96d8c470052166c03180931896353462b85ef18be1a24632406380aa175c3c487c310360f5c302834318ae11d432d8c2b03c201d461d405f8066311c014858d0a7e313c203817d06620cfc0bf923500be018c97183e721d2012c0278455196a309c61792e1048e316a031c02900be00cc62380630bae024c3c487c307ae0d0c8518c6e868717cc2f78c3b18be1ba479b40938052165c2c6853f189e101c85990e118a61a6c326405f989600cc02f8c4680c701a40318c931875017e0bf817b08da11bc62b8c2b04ca037a019c029006617c462b83390bea317c2fc8c3b06860cfc03b807b185609a461982fb049e0b4432b8b9a806739f401485f1067217d462f85f9067e30cc17d8033214630aa019cc3b05a2315c1a1833902f60314127826922a500a629f8c4f1a86315c01483e30066310c67d92ed074e0b046158f1d18661c4c61b81c5007a304c61f805f07be141c1fe8c5e80bf017c29f8c4f0bb2101c0bc817f001601f48e68c3b185e093c07c81e10f1243843a4869b0126309c22d80c0987f1c4c014853f00664bb461f807d042930fe61f8033005214fc9768c4f07c60f7c283870118bd304e29f8c4f18b6304c3818c3e9827316c0198c430e2630dc01e802907c614fc6278cfb25da0b046158f1d1866017c2d98d4318ae17640be817903f230ec12781e10f1243840e98293053a30bc091800b21991c4e10180290a7e00cc9768c4f19f63c7461983e3058230ac6a18c5706860ce419f817b187e07d461d826905e2093c8ae43fd8a7e313c3898406806700a41f1853f189e05f40bf80330b6a16c461b8c5b23d243a2019c02907c614fc627803318b60ff462583eb188e24468f490cc8e271c046328ceb187d0ff6203803318b6172c22a92e0806700a41f184071976309c1db853f189e0cc419f86bd006632d40278051185e091e15f829d0c0605e40c18aac80671af401483e3080e32ec61383af0a7e313c6a18c570bb20cc419f92db24c20ff4625867d09ca30bc0198247047e3ca4299c2030575091e617930518761af40be8331067e05fc61b82bf053a24dc0e980270ef6015403b8671182500a629f8c4f1a86315c2ec840702fa05e40bf8c7b189619f4831871318b616c4302881b21c200a462183af0b96091c61b8d4d2186009c29988c9122233043264d4d8cfa176430288190ce2002c02a846d188e4c1403b8c3b1827188c61542478a7e313c33e85d90c0a2064338817d02fe43a410181f5187e30ec23690bf188e01ec61940298a7e313c33e85d90b62181440d90b3080e353476a8c37184e00a412347138a7e313c62b85d9189619f48318c1318863b548398c27103642cc870911b0e2630da88dc17902fe4b340248c2f018200ec218911a8e2714fc62785b3080e172401e911b23f61c4c0e94c138a7e313c62b8c4b0cfa44c460950638a7e313c203823f0d36418c61b4c1389c605e49068ad3182630bc0868a46a263312c62b83ff08da311a660c461014e309a014c029009a3302861c029009e074c14e8c2e98a711546294c7b98f631926a6c03d1a9a30bc0bc90b321c247ec0e984c1218539f628492d49983380461746898dfa1a2462d46538ca60782629cc430862116c67f8037184d1a6e29f8c4f080e089c121823f184e30dc01a880c8a7f101c29f85e70d3646b41359131188e14fc203869b0bce46b41328c2b08de312c0fe8c3b00d2092c2818789040e30dc30a85c1238e310c73e8c528a7f315c29f9131188e479c66052d380e6037a8f3c4070bd24b5a29fd1e718ae07f461d9131188e101c34d853906720cfc29f817f02f6317c06b807318660bec28782d109e2195c5f351e798ae44c46238475185545761649153832a2c0a898c4070d36170420592e69aa301dc8514c53807a42cc87091fd1a8e10c41138c529a4b16fc69244c785ea131a123c17902fe091c05c4d25807a34926a6ce01053a3cca653cca70c95351e01e85bf2245350e86784069a6b006c8a94d25a25242a48914d159a0605ac688d1e70f05340e2df913099ff16cc89443fd87fa4b72675c71d19af0e8439f4cc188da312a653c71d18c9324e97a8c2a8483013c1204c7b8b064bca637cc2b08ea315a477cd1107d233fa461c8c3034e23ba629c69b0b8219322a1c17902f6458a299c17d02fe16842d18026880f101c2a18d25194e31bc68a805d18f6340c6298cc1007a101c1f1817902f614cc04488070a8634942c18d508a67314c66084070a86349420e8d3518de34542ed8c7b1a0616fc01e83e3066214cc3ae91e52166438440e91fb2252074c30284c108620a4c36486771a8e12ac36b85832169)))) (q (q (q (ReplayFast.packedGroup 6 0x954117936a84ab095414a8f94a73327d40da8a9085a70e8c13882fd06260b4c9cb4aeb94ca06d45755397953a06d450442d386ae2aec1698a911d924e32169c1b505a52aee55d81b5145541ae2b9906a984330849cb836316be396417e8313062a2fa45e786c524214e5e57481b514c54cee1bf933aa72b0294853538d8c524e3290cc1c72432077a9c9c24304fd4e462de9122a71f4d5496451338bea44ca831c53520c54e363628714a717107c91453898cca11f2900c59924014d1e0bb827ea0a71b9c829516d85fe0a8a84dc00d003a04a27dfd29d259e04a2747d293185e0dc4385817907163964853929d06260cc413882771d1d0ca681c8c92845f18a41ad9039045e149438c4295a13618548b6422f84320d6c3c98329052a08ba130cff72122098260ccfbf18322e3c3158c209f7f4d1c3138fbea68f4d1c5c643fd86de0ff29c3c36f06914ac641592b0a70b173c36c5383803e006406a53818dd21c129bfc01d002e0362227c5630a8a113c2764bb9a6fe2ee45e1537f860e0c045ed428f851e0bca150c28305414df6204808ea6f716742d1866aa47b007400780ba8283007405d413d8d961544087923c800b0504002813c88fb109c244847ca6f3199432b8bb286ab189c97d42d386aa05c4515828320de0b4c4215177826645da9bbc28d05e90b4e37382d2a6eb2ed45f592e718414dce2498476a6e3195413446c788b61c9a35fc6bf0d8e162a9b7c5eb0b552ee61818bb8a6130e3c984536d8d664b14379479d84321e72829cf0f20a54dae4298c4ea6d30e0c1bf8b98a6cf079c83e47f3808e1fca8bbc37f22ed431e2e490c69dab3b5442542558cb23e62128c25506460942860d0c120dd4d962c686d4a4ef1b7493b53638b861b529b0d31d0e894d7e1b592ff07454d765ed9341181514ce1bc9046857f14cc15f51fda6aa47f405e535b8b6a074a9acc00b02494d5e15d804d05714d5600a800b01794d4e37a8f9ca6a3008400980b88acb0dac36885650e4d4d3e373908ca69b03148d8534b8cae269284cc657092618a484c5235a46a4d2a621c3e3188548d68519234a697428c5ed53498dca37fa9a3c62d182d4d1629084f6a687081c15e534186fe4c62051c2210162028a115c22b0e2907be0a481eea67f3ca45fc46f78bee1bda99ec35b0c52205c8de8714a2b701ac8ad45cd8b9a192a99dc6ed0e654c6632b9318a13b124c84e53398b2e192a99bc1490286009a873c56321cd4cd600580d8a5ff4bfc61751318ad60da489853338d66425436953318f3213ca73ec4bd0a8907661b4811b03b1200665a836902f215ac40081391cfa19a2997c6290cb23512996c6ed188e12cc0999270a6574b045c0532990864042993c6e70fed4c9615b85d105754c8e03d81568f3b0e0c06686650912109c3ce51e7871e479a660c28719811c6e2aa86270e354c861ad90109d1f3a3c1a4531f8082049298ec5690c7e1c9a98dc65907064c662499098a61708641c18659209a196410c930b262f40cc627530b8c521e44412930a8eb30e0c3ac5141a0661e8e1c1914085a70dec81987a305a61ea298ac73707454c3e32c8383261d4c4e2198c42a6230e0c32c8252a61f094c3cd8857189d4c361c59040a617205c0728680a61315cc0a681a2a60f17d437953058bee1bca980c7e9099d4bfe158929ca5fb027c6c452fb893628fa97bc367253a0ac497652f58ada4a741588726a5e3016c65e52ed8ada429c1218726a5cf0dec82952e5821a419a971c59b0b4219aa72cc38b074538ee72c82cd1c754b861f38dcca5bb0a1c17852db833e01cc82052d786ce046c0598188a5ab210c8198c46a5a31b4c15c52c9807e023a95ec5e90de54aee0359184a563180c34152a5819204c47225297897e1512931c77710b21ada92fc383248147ae32c91ea85530aa41a4524f85120d2291cc06d02ad48d61828a3885af1e9416b51fd801e055a8f3c14924bd4766096819e99ef159c67b51cd82ae471e14480fd056d46b61a8871685a70b4c39647e586f21f920ecc1d9056d462631f87248d0b180c342515d8a56498a117c629043208ba8a9c48d07aa11e2169c327049a0b4a81dc0d320751fde36187f6a263046c95d511ba082025c6c450e98da60aea861c1150236009a76ac0a91da9428e1858303145541ae0a5819ea0c710ac6c45045808e493a81dc0d1004d243e0cf906b02ad242e485890f0b553efe3148b869e770a240134bff996a2ffa794c5550c5a02ac2228f1d90963b563eb85d4987715ac1b48c3b100206343db81391cfb04540134429885210ac1124e55831a063c724c0470179382e1b48e01831e063402391809be716442c686f69b13067c820807301b1353602583d09a8700740ab4cfb813a089267bc11f03211c4e2b387128bab122480143c5878a1752675c4930d0133061c78348996b0da461d4ca78c4e126c81d8c938c4e37ca334c3690319199e33386690b5531ee3529296947f0e0c51f4c6f8d3a33aa62fc5dd25ed316e0bc92d098af0ecc9524c5387e23b5209cc00d02711a262e78688989f0e0c82240338b7a00ca625c4852591017e02f92e282ef0dbc91c41758206392207dc17501f502560bb8094988f0dfc6c44c43807a47f2281c0690a0500ee01d8e00987f01b48cd4c3b8ace3efa3e2c04f0f89204e1d88e0a80cf) (ReplayFast.packedGroup 6 0x4e7437d93a109de30c4634c3ef07ea33e2618c20518623122163c2c70e1a31a43798c6098d332746458c68993b1c343798caa99170b240b28c8b101e38e46894c8b8e1a1e2c3c691cb23ca47d404484ef00621bec6834c698e1a4ec23adc205058e081c1a0833b05e2175c6458cd5187a32746688cdd07de31a43ad9125242931a60b283ef01da0224634802d047a321c9668cda991708141638207191617bc69e8c61195634741f78e3902ca1e348f28ca181da02243818c71005a357411e92cd192d322e10282c7040e0d0419d82f10bf6322c1648c35194a1bd465183ef0b1a175c386870b09de0f5c3e190b30e0632a436984e3098232842d9922e9917175c1038205197a1e2c3c691cb23ca1f1c37a84ef2796344c6518c490ed6059464591f507c60fd49e48cf8a79708141eb83e318620fbc652939d0ed6061c2728c9098630f8c1028c51186a0f9c3b58c4518624f262728186a78f34341f48c66a78b318468e83e91a0d4f0e61e8cd107d2333a49fc6e5127d20566668c9f19ca205467952bd8e1a4af29e0c4e70da54ef69de8cf3277f1c0c6ae53bd8e024e7a9ddc70119cd4ee63808ce294f7174c3e2463d8c7a29ea9dbccf50e02359a9dac50907794ece9d983eb07e233e29d9cd0f07ce33f29d8c6f319b94ebe3808d1ca75b17c433a53ab8b1a1bc29d4c5ef0ce94e9e387870d03920ebc2e985aaa74b17449d1c6ff1a75336e3818cdaa743176c2ee8cd0a73f1bf4678539d9a2634041f48c50a6eb0d949ba539b8afa04ea76cc3630311158e2b18ed909d9194e2ee8652a733067c0c253978ae20e2c0cf5389867e0ce4178514f8bca453a0eac03d03a902b652889f7015a27229acc01726b148c61af9231074541ae1c5906aa6eb1ce439151ad850645da41cc83923594dae1b2873723114da62f591d2a6bb0d34976c307168d49ee8fc86cb24f5065e1c2819696c31b9427c436f86de4bb209cc17902710df61be8b60a50b0d8c72c4033807200ca916c02f00052bd62af8af49c9701cc7254edb80e63b6a5c9c07b250922a61bc922c835f0dfc5c941a9835222a40db8866835306a40d78860a4fb142493e53458572483415b533d86b61c5a99ac01d0249030600a800b018147ae2e291eaa64b138c15d4d7181e603ac6b852d19bc6039c73a529780f2466a93ec07b07bd353600a800b0171187e2b6929d056a49d2230c4611a99088e111861e9f2b3e54276527586d61c9a918c33506560ae2915c01d001e02f2912c10102492f460e18bd09c8f15b439343c388460ebc1e185aa99ef0da467b44b98972391a660c17b1981482e861818ca3d7012c355516f8ada429c04b8b9aa2db170c2e382b8a2bf171435550e986d64bd284cc2b126390a2e3738ab885130a241a0828b252d414e2b58462a09307240e5821483e717dc93a81f29f2b0f3c15e4f3b815229a276fc3cd002216aa723c2891c8d137e02283cc89af137c26b4e0d8b960f226a6c5cb1a9935a605580a714e9358e2cc84be9ab301cc03a92dc9a870da40bc90771e760d2268ac5990b1a1b4a631c1c9039e169c2ca92d0984315d48b54beb85761acc99290e897cb00546a14bd1837e21ea5b0c137032d2d1e1bc927c96874d1484f4b37985e48c49494b1b8ba21b52563c0311a292aee2b3818e81ab4e0c06a85aa938f01cc0a947ad8f5a03c40798d688f5b38340768dae8f2b00fc8af4759801a4cd21cec00d0016035a06acd3500420352129c0cd271108be1ce8379037a094c117910514c60d64949439d845e0e740bb87588e4b464423e439d84a6302c1178b810eb20dc4392839d26b91dd61c29318873b08bc3ac929d185e094c1ce916a8eb3094c88247258c4218ac3928bf884a709dc12943598c424c62129c22f158e094c1388358873b4b1c87d4359a14e029494e81092526188461786bd06b24bfc747875922de271c1c1877506260e72129c271045e4e645638359272e0c4c18a86590706086455d82530dce4b9c141835310b61eb46ac920b1ac50d661b283a306e60e2c1c383890eb245cc1ce8659252605dc310916f04320d64973477584320a0c1a990db0eea05cc3ca89df0f4245b2563c22f16be298c0da8e8f15d12aae1c28627263129ee55581b9036229ea555cac7034e2cda117c22f155630340de8a6495d7195c8d94aab955608bc8828aeb20522c6c1358355174606f45044b1b97f206f45274aeb845e2c6c5c08aeb0c52195c24983230d021d4441380e316531e4c40b4b1b837a4a444fa4aeba1322e02555c22f181606f453147919dbe1c1a117c277045d0a568248250845f3084117916f052a1e424e3cb1b0356286a14ac35b052a09c43ac479194ca06ac5b04759961a06ac504439d965206ac51542d3968e209a117c38b184208bc12a8b7117a20d6c13882951721095618a8b4284a7286c0da8aaa845f308411783631cb209c410682fd06264da412a8b8f176a2fac9ba835304321964141885710b61eb43cd8c6301ce094a12ac36306ae09545cc8a09050604f4362922517561e842b3922b054509568f582550d8a414a14ac6590c521d643c888250eea03c4340425596ee2f9410c86c5215a029499e422f8716308457582d3045e2aec1ce8c2127322bac3148271272e196412a82ff0eb2271c4219060845f2bac61093990c520c4c13893970706)) (q (ReplayFast.packedGroup 6 0x17c434b866a868f1394992402d83ea00b2186c50b04071c3492d402d840600b2162c70d05890b1e3869306858b17d428386f0856b16cc1fa922e83af1bf402b416b87ea33f2048c70f275900b6103802d0b9a0b1c387870d039202440b583b10b56174469d81d70a1a1bc20ebc6ff1a7905ae103802d01224e9c66a85cd040a344c9ce80fb1a7a4e940b540fb8e1a1bc437984ef058603ea048c091005a081c163859b0b1a05ac2fa85ef194234e46898049047a076c0eb847518f1075e11e8049066614c40e48073012e482c8d4416b805a081c66a80910b9a0cec1a082f31a7a0b2c919878b0f4e05ac13e8d410d4e1be4691870d0e161bfc69d86d30a2e138c0eb83f31a0105ae386870b0dfe350469d873f16360ad41ca8293192205ac18641e18dca359a0ebd12d14460c0c51841838dca03ee82c914e812300b4102820718a1018e28586f0806f1c3c38683b126dd00b62e682c7040a13140168c3d006e311201dc049047a460201bc205006e312428488150e1a1daa01bc5dd040a0f9c3808c61006e41cc381875b18ba142c7198c58806f16cc1f380690e0231841d385dd038e308c096881b103220748598671224a078465e83d704960b0c16284ef2406316423a84730cc230b491f8073230a3c6c25a8c29012200dc00491fb2252153c29487fb01f600ec358402d898a1734163870d0e160724380870300c617443698b1b09820ad40c1802d03ae0fd491787b90f7e19c43b083470a161bd437882c30bae17d49788cd0868f337464b805b02d611620ebc70f0a820d1c29b85311a0e33e41d89132830716cc2d78d0d1a0a1a743a7402d87de017416384c50b9a1c0438180630e1a1c2c58d82b503ae0a4c2e886d30982060c6438ccf005a05ac8a1922e83070fbc02e85db07a61c042fe82050a6e0cec1df81830cee09f435386050df2108c40c85111c9614fa0c1c74f03050efe2ed812d276e343464d8c250a160efc37a41838a820ccc298870b0e7a1cfc2ba85830a22145c1ca818d08c602fc42082c3060a1bd43c08c97030631c2420cf370f161e9c0b6830c80c71c343858d5d1ac2142c3dd86f11aaa17d468d846d1a5a1a9c03144c5908213149d385d30b9a1c343858a7b0bde32a4199834118620afc6098279047e31dc2368c6a98ef1c0c6aa4c6b87de1c0c6968c951a9210440b58679148d30c62728187082230c43818d2c98631c0c2368d5494f7173438093bf0ba61c343858ca89083174c2e6870d0e1632a4102870318b913162e983af040a17343878541068e14dc29881c9098a312489988158e023182262c4c5102a345c3a7869d1a41205626285cd0ba60ebc3878541068e14dc29881c9226620543a7869d276d20563808056898b0b1c42085cd102a4e9c2eb82c719a2016c3808d1d14f6206433884c5197929ee62f83e30e06061c2718d1a902b4e9c33b874f102a345c33c8d190bde4eba40ad3a70ba60ebc3878541068e14dc29881c9226617c43808d570cf2015a2e6c2c7102a338c2e68ce5108301ec28483ff21a117362e6820719d1173640a8ce3274e175c1028c41199a016c16383ef108217346738a7b103219c40f0846f049631dc039918501de31aa53dcc5f19da1d3c34e8cf48b9b0fbc387870b14f6317c676823f0d3e173253dc05b103219c40f0824b21f233bc23a8c7700e646140768c6a908319dc3a78ced0cfe33d4673881f8e16018a40acccd040a3104163881519ca17941f4820719d229ec677847518ee207c03983e90bca016c40c8671224a3c6c79b83d7003a210253dc5b3040a31041f485e50062016c53d86050ca6206c12590b319fe122487c8ce694f71c2c33b874f19da19fc67a8ce70b061d0c13880dc902b0b1c10288151881207e83986770cf21d3c676481581e63c84673476b8bea1bc2163c2050e1a0cec1a082f1040e0b1c6208ccd19d2327c2ee876b19e6205453d8ce3103e30c49838ce4903f1c3483986770e9e423c40f8cec9863177402d8819103a19c489291e51e6e0f5c099845894f70814620870f0a820d1c29b853103920ebc2e993a7226617bc6728cef08da03b4673921318d520561fa83ef19c633942fa93a68ed708141638c41199a016c64f820719d20ccc1a091f10f1a47943b5881507c60fd41f78ce319ca29ec6099325030d205637e8cf1259a322401691b88ed7081c1638ce9199a327c8f88789216608146208279047e08f46768c6b0ed6338c40a83e3030e138c9cf48158b5e333464f91f10ce2206436e85dd102a1814645881f8cf233ba3b5c02b0b5e4ae2163c207040a0b1c6188c9d19aa329402d85e3246605943c691e519b63404018808907c64e741f98d2322a20a4c3b58ca3255a4e8a3b5c00b009a324440f876aa2a348cc3c587a705961c2c18683951a821a9c39f4cdb840e1c3438585d30dfe34ec654c4e30da5328e103823d194303b46364c9d8e020b1a3a7c70f0e161d3a645c70f22a130c610382050e0231423adc70f0e1619dc33c8c550e9f08fc2e642c7840e0d0419d82f1040a1c34163874f260e31823a7c70d0e9e4c1c66e474f80b61d3c2fa8d3d195638e40b2878d23ca11646838ca107c6061c27193be88b30fd422c474f87621c3c38681c90b5617443ad874f277d1d6e386874f1a790b1e103834106760bc4102870d0eb64e9c16393c52786) (ReplayFast.packedGroup 6 0x23e433290e50af2333c7388489131116a600d802101b230dc32b85a9019a032c46d45a98cea3a0a2c3c38904da11ac05e9257130a31c21e1c27b0785037e463801b0042037c33a83b1203e3f9c23a8e86878705e444b90690af2103c0098021017a15c42b785e106c606342cd83b30b4a31ec1e18399070e1bec4bb89788787004c2078021017a16a42d0859b076216941d7846b041a0f0c2c34897881e004c010853704f6161425280bc8ceb16842cd92e30cea26340db893f0ac2251c44b871112fa25dc033497d8d2a4b8a4a3c98d036e15c4671898d036e15c447148ff8aa212cc087927a912f26340db899b135625bc451897d06f2145c28a899713421b949208855215e419444b812d026623fc4a3857113630e3c0cf49ab931a06dc49f92e30e6a1a34949499b931a06dc49f856125c60f8c4cd81e506e21cd42b7818d25021c8a4cdc96f037a228a454c6e5115126162bc806780ce33ba2c3c587030924fe9718985116b266c49f88b4934b49a4832499b837a06e4430498d931a2f424c9d3c1056d263697189858b42166c33ac2750ce924666e589191bb125e64bc8985201e1bfc7c749858dfa1c0c7ce49799f364084380900c92330f9c6f64907920e26c448c862b1319259661784e72539250602f8d3e927f06d443d48c78dce24fa2c3c8c723be161a49ac319192517362e6939c926316842c983b3075e4d4423284670ad2192a485c1b3037e219a463c3b1075e231c7d583e711e70fbc6df48eb819639aa463c3b1075e3e7c6348fc8912f06b445147a18aee410c40547158c7e4a4a363c0cd08f9198618783a28bc3198485341b78d8e26ac0db89930d86225c2a885e1035623cc38a8843109240cc3f5906713364b1c6a589408e2b23ac4b286c7135606dc4c986c30aa224c42d0859b0b26169499e827b121506de0db88c70d8e24c44d5889707660ebc65a89350d8a0c241ab87a11092427c38a85550c4248444c290531282128c4bc851c8f431b1c4d581b7118e32d449a8357112e0c2436285e10f421d4c151870505061b944a0899b12f34b1c0d588f292ef164c2d286d5196a1b4a498c6c70e7a24c2363c931112e23ac4b281b7118e0d8c2cd85a50ada079494e90a70e6e26940d588f30ae64d2c971899b0de2124c3728ffb21f61b1c255493191d6259413e822e925b1b5495948eb837a225a320c56d06e24a4c8c48641173522fe24390028fff1cdc3dfc641251d1ee684f9141108517860db88c7112e04242f0856b0f7206f44b247b9802600841b1818904ee02f2330c01300424dac39b80bd0c824a4a2f0c897021206f40c6836312c916ee3738dfa83230dc40c841e186be0782264cc930c4e212c3eb843e874b1b0c92e42df8e8a08ba14ec3572485079638581790ada41a20f0c287061e0aea0e0c287061e0e1c17841a9838206a443041c1837606de0da8896835306fc463406780ce41a41d78d0b0762347c0bc817b0036004c0d481b70a2e06141f4808f18c906de1d78d0b02f205ec0128013024a326426488eb117e069444440678e16166c2d28067036e1bc46b386c30dca26820dbc067036e1454199802d068213040128013075e34342648c9b02520ae4385859b0b4a1b0c4d588a303c21bcc18781c112dd07863858333005a0d0415c8d670dce0c444a341b78e1633cc361897c80cf0ebc68685bb00ce0a740db83e319e506de1d78d0d005a332c01e81e080cf0ebc686802d199600f42dd833306820ed4276806705260ae408f81b707c6078679987be836f166c2d281e5036e144437881e112ed07961d88d21075e34341f393c7042635020dbc87f117206dc4bc406780ce07942898cf3125907962cd85a50de207844984067805a332c0e283af1a1a16ec1d88d210b42166c1d280250036169414c8cf519fe0f8c28987bf0de21ee43de8d670ce244942f086ad00ce1ffc658815705be0b0c670806903ca092c33086751ab533fe3858cf30d8a25f2679c3b11a420ebc00d8013011e4f1a14ec02d199600940098293053a04a464d4cef87660ed46af8d610a8933b6819907e99cb43fc2bb4c878abe1c2c1d983b5190d238e0d581bd11c5338e43381b110f5337607180e71ad5336e6b780ed1c0533466fc80e71d05333e2d0859318e23336814864a9947124c7384ca186a2324c4218c9fa06614ca643c17b190d327623a8e7e91f323e40648922922b38ac0718e7e919b23e40d388cc920f241c4c4862d1229241e3138629120d32562138657070a032c80c4c8b87163c7a644c70b0e7d321e2b88544835306a49754c778bbe42fa638c55d259531ae372805698d30fd49704c31850e0d9c9324c258722067a609c485091e262258dc58d0b2e1932420c059108129ee2da8604908300bc0b280888e330d6c314854d0e31207e1b18712902b01143da47bf807a47ea3d3c55f26e90246132809088b3317437e84588f031c2c3538cd68ed734b437e82c51a5d1d86259907920cd11ce23987688eb71f6c129474f8cca140a2fbc6a7103d0b8638685f705c11bae375923e8d43350434bc6fd1ac118be31783ed07d233f2317cc4d07ca31122e8c5830e161a8439e45cd98d231241f38c448a5344ec62683ef1a1d14366898d0107ca348a262c6110cf218ba25ac701188111661628c6087af071c35682d10b161e3c0f243bf8e1e))) (q (q (ReplayFast.packedGroup 6 0x332c2da8055193607b43bf8821058a359c1df8d5b05de115c1668c7485df17f43b886a0859b00b466585b5086211546a9822d098901560168ccb0b6a02442a085310f8a13942e5874b1aa610c402a8c7508d208b40e8877f104213141df8d5a80ab0244272874b0f8a163409a84571a660fdc02a41358a6e0cec09a939883db00b466580390e1a1c2c0e98033052646946b0413581220b146b38509228e1a5a048c135012207b47908cb083db14dc19d812d2731024669981dd18ce07b463a81dd18ce04d40168ccb1a1a16fc01e82c51ace00240fc820f19c235042f182cd086203a48528c830cfa02446ad42cd858a359c00481f919c2178c1078d41026a3434387870b059a10cc6a982430ca2172435042cd805a332c2df803d0e16349460890a5044e19dc314864f1aa507b60778d3283bb083400441359a1a00240638d4107ea083463340c7841e002202ac3dd18cd00260048cf500aa4af46b386ff10f6358202accf5005a1c34199870b0682350438193b71ac21bcc999858d10dd002602a80c71a42309c0048d410a0e4eda004c055018e34842fc800906760d0487b927d05e9031e02a80c703fa3502063ccf5005a332c0ee8c67005e0fbc2da80c7196221043ae90e110d6074a063c05505de4eda02ac2c319ea00b466581dd18ce00bc19d834119c20bcc1788cb91a423cdc3c490e123da3584435850b03a6438c2da8d40801333d40168ccb03ba319c017833b068200241618055018e3384178814f00f6348479b878921c247b46b090e310d64d6c6a040c783d6002202ac33b06820bcc03c82f4801333d40ee8c670e1e1c3429b853d001201f403c8d21196201546b3850f059a13c45f081ed278e0fbc69a85c51a8101563869304801300246b38055058e348202ac0091ace338467a870f0bca01543c68503217e092c65880731906093c9d48d5a80ab33842f280091ace33d40168ccb03ba319c017870d0f7a01546b091ed0ef619c428190bf196201cc2858c830df6093c2f78d5a80ab1c2c99991e9257a130468682b51a81002601681dd0e1e0024039807b1906348423a846f1ab634cc10a869122ad002667a802d19960774633802f19c201548aa878921c247b46b0878d23ca1e2c8e582cb196221040b280c71a4201dc641800909de032c00240c7a3d24f1a004ccb119c201540168ccb005e07141a28537067601dc64181a301d234cc1df8d5b04d2093c48d8b03172e04d4063800880c71c3419d834105e60bc42f4806290f700b438683330e160d042e1899326c521be8d384e7056d21ae0168ccb0e160a4c14c82971ac210d464d41dd90d608446a081fb19c2077467a802d19960cec1a09229193644543bd86711c7232c488f800f008a34341f38d210ede1424179815690d708446a081fb19c2077467a802d19960ccc1a08017001601c40368d2119620f9c4078d0d0f1247a487082b9222a326c33ac4e50251077633a81dd04223502433c041223d07760168ccb19ea1c34199870b0682077464d82b7222a1dec3388e390e0632c46b093b70a164eac8d341dd83ba33d429b833b06820104914911f00d632c41788c8303460b240658b228ceb07ec67045a582f615848ff819e8b37193c2e5846488e73a246bb815b1b150ece00791da876340cc93c43af8d86405a0dbc7eb0fa90086372801b896615242bb880920661fbc397872b09e60c942394013876206dc1d9856102f200842cd85a50cea21ec4718571190e41a44b780130a2e14544bb89590de244fc4af4013876206dc010801b0026023c1d7894c8ceb0ec40db83b30ac205e4010801b002606f46718571190e0de483488a3066606340848675011e21fc1d7c3af0b0633ca33ac3b1036e145c28a8889111e18be3618551109d0ece01088b4876300845e843af87620ebc1d943c3a53a4a0461741e58a6214dc2c241a98d86213a06fc52b1b1100860d483c3004206dc48581bf205200840db862f1826227433a859b0b4a12ac32b91030e7a07942b986f101be223a2c9c3870b25218618790f28c5f09ec1e145e199ca352a0d4c021035116a62bb90ff2219168632b910c8b270c3c8f0458782ea0d221e1c021036e09c40df886b258221ba1dad0ff167d0ce62a687a081bf1b947fd40679c3a03b46ee4029870619940669018804b14dc19d853e804319d42d085930762008439d87390afe15ec2c182770c9631c4483840720d2345c6a2846d1a4d008633a83b1004a15f42b0855d0abe006c010827d005209dc138890701b23f7c64e9012804b00940338c3301be00a202fc3eb07ee36f2014c5a10b2609f413b89310c9900960338c330c421e9c1b28c870e16037c2c985a50af241a419c83a324ae009400d80290a2a107c0a983b5190a2182014c20f0036004c0c2808f07620ebc014805f11dd019e13e8066876b06d40d38866876718bc6878c4907e633e2033c0df0b36164c00d80130b4a0ecc2bc80670da6145c82a808f076a22e40da887e876b0ec41d785cd128241a21d9c0df0b0a15c446686750cae124c7fe40df8b42164c1b1818d07860ecc06f8ccd0c91037e1da81e50ade321c2c985a50f4e495c23583870b361bec06f43b58b42164c2d2838904da11ac32592570f4d0ece1b1818d081e164c00985a50042161c61983c30cea006c1d983b50042036461b85a91246) (ReplayFast.packedGroup 6 0x4be465e4239847209141a445ab812e011c009459ba0820cac0c7453f8abe15c41b8818d07b24b3c79f819f012e004a29ec5ef216a1854095452980ee4342286cd7125a113c6025846107a2173c39344c78c2e026c217401380261e1225ac013103d11a6009906a88b3004c76f44338026482a1edc0131a850efe00990c2868b004c99b430d80262002177c01318750b86009903a85b3004c38942cf8026199a0a5c01302950b360098632858f004c31a4297802643220ffc01322b10776009910e8257004c09540fb802616aa013c013004d018e2ee805b005e018c65e80fb060a022207dc5b5218a1d72031c05b0b6a00bc3c4878d21c247940e98309011100968668597085d002639e822e800f17942498ed314f500060048001000e009403185f701f64ed407d833b06820bc416381ff03ba0a5c69783f11a0d0a5e14b83f127750a5e0ee93b883ff03ec19d834105e20b1c9de40fb868214a42fe80fb23ee011419d911f05e24ef438681ff0de61bd42c68511226907fe385873d04fa1be2031c025000e17f4000802d066614dc19d8531030a14fc9cc92db042a018c88f818f001a07cc13880d883e7416c51881b5157d018e01f9192804b07ec000829703fe0094004800703e6018c18693bc83e7413c2fb81dd005a14dc19d818525b607cc1668cb30e023322166c2cd19ce31346878cfd191e017456342cd81e612d4630429783fe0094000802d066614dc19d870b06820a5c15c84e71a2a0b3403a853e859b432c0c282c5a58e146a14bc001000e00940ff870b086a14dc19d818525b607cc9de41ff8012001c82781fb0bee14a2012c009000e413c12f85f703f614a401241ed8966077e2a8927a830701141e540c79c9e420435b40638a6e0cec9cc4007800e0844031407980f2031c5b7862716e5031e3168629179101e65e58b750c562f4a031c007000201e4620887b03fa317403192bd0dfe318203cc007001200040fe85d100c621ec95e807901e634b203cc07901e634ba03cc6ff01e6339a003c02d000200240c182150a6e0cec03c939918a201e406380071a020fcc2fb8d22800f0cec1a080071a4603a463c82d904be131a03cc0790a12309a03cc079039633a40638c5103da077a063c5f7018d07b60168333068207fc0f6920d05720936027867483db00b465f8ce906660d0415b81ec83ff00b465f8ce90666471c07e81eda5d232420efc01318a2344c02e802d197e14dc19d8d010b9a2b1c64880fd01da31b40238027012e14fa0c1c001030607ec0168cbf19d2335488f800f008201146488d011a061dec33881df2472142c69e915500d20f6c68941df99aa0cec1a082c305e63cdc65c8d12830700b465f800119d20ccc19d8341194a060c14982b9056e483468081fb0b7e00f41788cd500ca074c3bd867122aa203c69e82c71a25060e0168cbf000233a40c18299052e34ec6488041011e010400b90a0830700040fd8ca519d20cec1a082f119aa0b240b18a0e82d72cac3148b2c800f039c0768c7918da001c160413588ae4602003c58d010100060048781001200b40f680010b6a16bc09a8c6f19850006000800903f205ac0f68183049a0b0c01681df000e206c40c90e1224a0e8416281ff19910b1601682c70dea13bc8a78cb703ff00bc86e81d2800f177438580070c09077e3738183800207b40b5800903f2060c016870b03be331466c83a10bba016c65e86710e7e206433b8a7a83bf00040f6816b001200b438585d903fe016c65e81df0ce2000c40c83a10cfa317c39f869d198509360798cd283ff07e466980f30001077e2ec8cbd0ce220643858a7b000f19dc66b4001802608340f6816b001207e40c182fd005a313461e8c591872308c1d081c70bba19f42da8a7b08da206c40c8c492166438433881ff185a01dc16280a5012e0b34003800100ca074c4068c3506a6089c65c8c61059e077c12682e10496460c13f814d0d3a0f7c62a859d26263b6c0258c4485c32f54394865f072e48fc3d886af0f510b3e1a98007038e0b3c14186eb0c26184486d42cd805a30e42ee8a7b1036438416280770b6a45fc32942c5805a30e438785410a621c2c614803503a2203462a82270d3a166c32541ff849e018432941ed841e07b20b5c20f02d607b6691820d01e631420b5c20d03da07740b583f707e231120b5c16b189907b6294845907ee1daa0eec70d0e16173c654418387421a546444135805a16d42d88cc681f74ecc28640c78a52348c62883ed1a2502460658aee80ab199432b8bb0801300240638d40801300240ee8c668013002404882e119c2015469085db005a332c29b833b005e0fbc07d858d0bde356c09a92df09de1bd41719398826b00b4665870f0e161f0c3e390e1103a203453d82270cee19e43258d528123015469081dd18ce0fbc6b3809119c204d41618182826b015469083ef005a332c01785db0b6a04d40c186e903da4b7c893912283db089c2fe86a107de00b4665802f0bb616d41d481c50e161ba437092df0f861f1c870923f103a074c3128a7b0526354c33b90c6826b1c2c3738be2812307e4004405580260b146b380090e1e1c3419d8341012201546a085eb23ae17148778cb103fe16ac64d821319c20bec63382d102ba21d202ac091058a359c2fe813500aa34cc1fb8c6723ee1a8202ac091005a)) (q (ReplayFast.packedGroup 6 0x8c00f84a518ad035606a80d7112e259a06bc0d501ae23240da889881af035437d817906c6207c44c838b20ee035c65a831518c5035e2ca85a7126e1b54437830919e20e846b040d581ae1bec06a81c992d606f444f40d58df6035c06a89a7037e227a06ac0d70df6168c2ca82770c96072406a838b11f606ac44f41c982f6238a06ac6fb01ae09c44928277122e086449285a30b3a16542d386590cda072406a88fb0192069c63f8697119d07261c186590396073c61b80c526221e6c42b92e70e5a251436e831305e5035e37d80d70e7e07220eac7d3104e1a020e4c0d70f861bec06b839f044e168c2ca81cd03920db48148649049216542d18649075e0d4405281cb03921b841498cb518c6083440086270936329c2648f491ed237d401e81d5037a016c1fa8d108dc30ebc370862710011b862ca85a70daa405c0de86e0875f16542d3894f0c4e0ebc65a885c875f16542d389550da60eba1cfc0d70df609fc1cf86f90f0a240c31485950b46192c2d38d530f1a217649689268f1b00440e68019003e231c1ed47858f0a18a40de88688f0b16542d1864b0b4e354c0d881bd0f0a1b5437090168f0b00440e68019003e0f6c1c888628df3035c436439f81ae1bec2ca85a30c96004400f80b9073e1d1c42e8903116218a405384930b0638721cfc85d0b2a168c3258903116218a40538e2a81af1bec06b839f0df209c41b083630b2a168c3258011003e02e400c80d9034208bc48a81bb0f091be637d80d706c20d8c1cf82710b2a168c3258011003e02e42ce85a701aa1e3448a40d78df6168c2ce859510d6035c13886f920ee19b413b864b1146235c99788d2914714dc45146f98df6168c2ca86f9080e09dc32546f982f6035c314827711a5035e457886b0326006400f80d70396073437c48e382f21e3420348af832621ac2d1859d0b2a169c06a88e30b46167433680c9034e240483b8179115e31f2480c65918fd21ae2d385950b460e2c2ce838901aa21ac1cd86fb04ee192c48088d711a6196431490129203250c480894786b64aa24a1c0c90cb23a0a4a0c30724b91c9e1c888a48ad315a439347918dca1e4492042eb85d60b941a4493f846602f2083c28d020d130e213854f09862692498c58d0799248e07c811291bf0c24362876d11bd24761b88e4692370f34355890f88a6111c26a85449217003c0058156847300b411c44c58b5e1312483c3f118d11bae17f91ac8a7f1bac29f4861870e21820eac5bf03a91e1e3098abc898f1144263440988121e1a47cd2db121d23d61b28af491df2f948fe443386d210ca144c33f0511237e1a9938c919b0c146a748c38706412a452c70b270d223e2b08517031a14544aa81090352256a436c6fb0e7d21ae2d1859d22cd1efe32c901e8e2718843a292928df71c4c3df86fb22fa25823dfc6fb111d1c4e37d801f10d621b43df871311851efe39b936b06ca15b43df8e5490db1bec435886d0dd622940d981bf10c522961cd822e90db21ac37d88c310d61c4e0dd81b311491bee00f855f0df60dc4389921d0e6a46245cd47138e261bec375886d072a231e1c891a090db1c4c4368897837a2262436c6fb11be429c2d383710b3a1bac1c786f30e2622ac2d1866d072a231c43688970cb23e5c9c992f5062d231e0de87138e261ce439a86fb0dd6168c2ce85a710ee46841c7839112721bcc33688cd0dce0c147cb831725ee09fa389c6fb06e2231c38990a6918f1bec46386eb11be0e449a348dfa342231e37d83710dd6103c435838907321c4c46388df11ae238e0d5886c91bf168c2ce866d2706462c40fc81f1131231e2ce85950022006446384a10c1a023c82448db86d63302466c9670cb22472463c5a30b2a30cc13b864c8df71bec3e147818d3e161237dc27d26f6006400f88c701ae072c0e6878104d20e2437d4781918e1bec61986210f021dd498d88d6918f1f0c435c17b0e1621aa45cc603269d1c4e39a8712915f22bc32c88c8916b0bf417948ab86160c0c43a485d83722172451c01f1b11199e1888666913b15c40cf48978dce21d242ec85d072a1f1a41cc5510d8620e2449c37524b9223e0de888e827b0a0c09e488f8386224a0c8c56d032122262a6933c910319940678b0690ff135422f487b86b64c9a438c3f1214921be49b86c5135921ae1c5836520ed21060b48d74903f06ac47a481d8ae2006400f90df033e0e4406c481986da02f2400c94f037a22023e1c7c70f8621da3e3c1bd036a22c23e1c1b910b91bee37d88df037222923c6c785034e23ec31488d28f0b233c31488aa8f0323d40d388c88ed7337466d475d8b3a006425390cc8e531ca43ae8eab07e63a823aec3e907da3a8a394cd7b1af20f946be47138022007c90e918901791bee0d881a711611be69bd82688dd705e4385837120ed1b8643886c5113d1abe19582f08d2f0d8c83b4691871a09a233ac487243d199e0f390f28177005400580ba8b0f0e2c2b892db272e30dc0bd870b06ca30cc39c83a30802161a329c3911e7d11fe24683d508fd1946814827e8c6b0e442d846138c262f740de8a2c8c670d3c5a34613945a184c0d58b2a8c27250c309862586c615841ec85e50319184e3098be885b3410496d82d88c2706fc51645f7892215da2f2d3970b5630da2e8c5710f6d16c62b88f3f0026067a122c02f00b6) (q (ReplayFast.packedGroup 6 0xeac42e8f3f018a11e43ee87df10ee1fa43ae487789160c7c2b0853f12da154443b485d87520eac1b98391123e1b9c3328fdc903f122c0d5887890330fec432474d8fae029421e448b8916223a336c3ad075219b2245c85d091620643a681bd110e0de428888011119206640f889310321cd40de88a0903312942b085850ade1c5440c899e903f15840bc881f063e0e9c1d4898713160de440087350e16429c94e92931302131c28f856f0a8a13f47d4485d863e06f443e448b89162172442c0010a8921761d483ab10b90f368e990d10b1a002c1e6459586da3b5c057818d0166165243ac3a7075a47e4365913887f70e9c1d4808707f5207e4428511103e06f4443481f903e10c418f83a7075a0eac2a7888f112606f443e874d092a228439a90a722ea4a4c68480a510e9224e0de889a911f06e40de885e91170c7c28d4885837a20ba43bc3a7075a0ea43e687eb099a042408781670cd20fec49545cf879238342e7872090eb1884903482f9032223221dc04500e2023a0dbc43b036e132a1fcc60307f1207e1bc83a90756121c40f90468f5f1ebc417486f8ac20db476b8011031920661bc8800863f0c7c1bc8515100206f44464801875a0ea4372933124811e36181912a8dc3121c80c466d8cda1fc427a447b8ab20e9c1d686c309950c7e40c847b0dc20c7c3c688fd08b223443b4c1b511410c7e18f817106ba20043b4481d8ab20e9c1d68ff50d8644e23b4c5170ec706d4443431f8f1a0c7c2a887630a2e23a23b1c45910e90c7e1d683ab063e1da43b1866d108621643ee887710de0c641ad888508b2232c13d88ac863f0c9418f8877108640cc3ed886f110a116461b88cb018a17cc40e855d117522163c68515248223b243bc78d10ee229c84f901111ba32d4474487788b2145c80888bc8dc320641d683a912da145428b895d12ae1b9437085510d8613cc18f90b10e2d21be1d483ab0cae4dca436c5710ac2161240cc81907520eac43689690cae124c23b875510ae41fc372851512b921b63c688e10ae2470a40cc78d10d6206490e936b11aa239c3ce827511b12066435878d11ee124c435878d11ee30cc31083a90756195c23b87db104a1a0223dc78d09021284253847b0abe21bc619862110d62064473486b8a2a161a40cc86b02e22062435c78d10d60e9c1d483ab119621d432b854f10d921ae1d383a90756116441988f7014a195c435843e90eb145c45e486f8f1a0ea41d5895112d2238432b84770fba1d5442b886f0aae22cc29f8373208d21be3e983a7075619b421e8171014a429c459447b874e0ea41d5847b12da2544437896888f70eb41d483ab08f6239c4c5898708b2195c45d847702e215648e8447b874e0ea41d58875186e11ec0628557015210f43e887db08f121d61d383a9075623f447b886f8aaa189c32b886d887621ae8c8847688f7116423d8657119511ee1d383a90756116461b88d1119603142aa862708f6464421d44fb875a0ea437284fa90d3195c249901890c7195c80c485d8a66207e32b91c8903b0ea41d5848908f120661d683ab0aae02a49034801875a0eac2a887ab8ed24ca20b9c173075a0eac3d587550ff70ea41d580cb08f11f1e31392ee8f8705cc370474d874e0eb436185512272117237cc6f90c6d1b661d683a907561d3436c478d8a2a06ac3c2888c8dc315443704785875a0ea437286f909e51d764598553021a133237dc3a70f4e1af426881091b4622ec9b588ca8df342bc42a926a8de71b0c2a884ca8dc30e9c1d683ab0d8638a43fd46d98fe218d236ac35f22951346268852109a51a5e06680cb161d1a5634a8fbd07d23f6a34ac3f507de3ea2307c4470c1e43c2336c3ab075a1d3231bc5210c6b1b9427946258c6e03ea2f2c68321124a0a0a0c303060a0c045084125808e050409245cd8ae20d140cf45bb88aa38322d8c34f072d16ae1b8916e8247009c0918129015e2aea2d3c36d031d168e19a907a8b3b411c249908a802300442d5453d802214f22cac0110c6912d600885b088d300442f242d980220b6222cc0110c49004e00880128867004425a43db802211a201bc011006d0efe0088432873f00441df434580220d12186c01106190bbe00882ee85c3004417042cf80220b3a0a5c01102950b3600882cc858f0044163429780220a5a0eec01103b904ae008812a81f7004407d40278022009a0e7c065244d07362139152839714ac0cf41c98072248a06ac3832099008e10c86e71185007e1b586d880331a541344011802209f406a4011a2f61bec0e4801106a2468400f81cd00320e3c445859d0396169c0e786f1116a2d1a00cc0190046055c40e41cd8a224b1c44288ab10ea035e2a886c31125007e0de8011a34219b42b080d50df615c406b85850d4621dc2ce85950022073400c85a7003e0e7c28b85150da625544ad86f10aa21b0c47f86e5124e35741b483db06e6223a1cfc8770b3a165400880190b4e023c4a48087073e144496386d312aa24e437986c30b750e7e4a4859d0032169c4ad83df0de21b946f18deb07d6375a06bc5710ac205e406a85a30b3a165400880190046169c25286a50eba129c06b881d073e116404789490b9a151428284e1097d19b63e388768c9711741d8c3b1108513267a3926a875f0c04908439f8ac2004400f818d10323cf206bc0110032) (ReplayFast.packedGroup 6 0x116432985710722067c437934d16fd1e161d58459174211643c292c116fd1f0e22c830506122f645e087b986d213ea3c2c4590ed340a41298bf687570eac3b4877194ba06f4602476987561d8e0df81c3146d1d3605a83d087571d3400482750e9a2ebc3ae876320523054129c3ab04a51d8e9608b8a8ebb29740da8ae28e9b1d743a681bf04ea297c32b826d13e60d6c8d5475d8e9a06fc503838303762714248876314be196451f91170c521d723b1c54d0ec61ee450c4763996a29543618b3f101640e4444827b13e51d76526902913e51d360df8a608df71bcc5ac81ab14b91bce0d981bf13b91b663738b268cdb1b9c181902a8c6b031409691188be71b144a045678b264a5c43043c38ae21cd48e183c289f715841ec818d008e13c61c785cd012e3cfa266d29d0022429a23dc665090a46ca23ccec9202111de2ae84a50be50c7e39c935e82e70c7c0dd817288c308841a2417382e60c7c0da889488870e2c2b984f11915068e2b9814b03450eb61b884770d1211840c843a9816202d401343a78136052a192c21901a90c7e18f8479074e0eb422181bf064a06cc43243258a9a15cc0e188790716322c16c92db018a221c1928873061a220c24c857710121f6c1d44443837e22321d6c31f08860eb44464443874e11e4221847b09e606cc0df886488f70e9c0df88a088870e9c0e1844288ef013c90692611239110e43c83ad837e0e9e23c831f02e626641d3889487571d5442b87a2874f05cc1d383ab09f626a40de896306c611ec48681ab11e215cc645838b05b2067c4c88551075a063476c856b014a11dc4c143ad8aa205cc1d383ab021200441d690ad0fda260c3eb862d0156110a23dc173037a258c27d89a9099a05cc2b98c8b07160b640cf8991028a40a423d817313060eac43a893325ae0b844908489005113ee0b984fb037a258a27dc17309e613360d588f0896f12dc2b385130da2159408f8cf7197613b21d6c3a7075a1544266446188c22472279c57319160e2c853929d09e300440cf448b897a051408a90fc88f305cc46281bf10bd0ea61d483ab08f111ee0b9854d0aaa260a23bc62d08861f543f586f287f70e44170819a864b154443a431f864a05cc44a831f0a96220c2a688a109de20bc43c936b11361244372865707f50c960df8324887f1b9423d43d1852e1622192c3ad07520c9442a90af0c690c9637281730e5e0de41c18963124209d483f89a285b30d8c1c582d8848f0dc42b684f10322013c12383d10b962472049c3450125072e1c581cb225d0c7e36c8325100105ce18f84c102e6222a1fdc3ad07520eac23b92c309e50c7e0b9831f087e0fec1b1848b12ea263c65a888d125e0c242a3899f0d8a484449e8b410e76267413b860311be2422245c43f07f6122c27d878511d113ee65a84fb075a0ea4372880109e60e143f7886511ba20d4184928889f713ec2a3c73912c913ee3c288fc87f7122c1fd817311821e14453448b87f610fc0b98c37272e1164062812d118213ec3fa875502e6230418f88b70756454a21fc3fb02e6122c1d683a912ae257445986e509e61fbc41a881f11c232d4494843f06e614fc4b686c510f211ee1848704887f122c0b9880112b90fee1fd848b036a21e21fdc3fb087e11ec0b883a90db2151c37c88e68a8f10fc1fd86fb0cda151a37dc1710ab21b62336c3fb087e4dac37283ad075213cc857885520fe23dc0d2889a8a8f10fc0b883a911fa1be436c43fb887e05c40b9831f272e04b433684fb0a8e15643fa87cf0b0e25ec45083fb090212742f989ae887f05cc21f447b82e2155c23d817309161b644ae4685890610f223dc55702e205cc23d86d911da0694446447b8aae05c40b99397025a19b421fc1b5111906de39c83fc82e71d7428883a702e61bec3a681b712fe220c1fd87cb0fd21bcc4c586851d221e9c45d912f0d7a042426841b78e9a1bec3ae8511074e0eac0db888707f61f2c3e9847b117a103c052843d087e15543108c33132911ee1d383ab0152155c21e41b78df61d741d383ad036e153c3b187ed099a04246d1876908f61a123b4c6f311a11d8e3a686fb0eba0e9c1d587cf0fae0fec21e80a50152103c42f474d8df605cc3ae8511063e0e9c1d5897110fa25cc2a781b712f606d437988b70fda1d3420741b78a9e1d741d383ad075630cc3d386210d7a06da37dc31f02e61234244897082e714440b988870eba1d8c45e8459035623a21fcc56f0e7612942c2417382e620740b986850ed21fb43e781730eba0c7c9b581b5074e0ea443e889b093a0fe2342c5530eba0e9c1d684cd0996043435e87a7114105ce0b984310eba0c7c42f88b70ee20fec3e587cd0fd220a437988d118661bec31086848de70e9c1d686f28ee30c7c0b9848d116d05ce2ae875d0ade0c7c0b987710902161439c873b12f612744d7477182e61d742ae912f021211641d3877109a21af43d388fd035622823b8c75d063e1f9c3f687db0f9e1dc439c897b07f622823b8c75d08b215742b7858525361fec47e41738eba15748978109205211641d383ad0aa213343f687eb0f9e21243b881730f8620620b9c551063e05cc47247718eba15bc18f84810b0a1cec9908913093a24123aec48b063e252c246875c8b7716ec3b887208ebb122c40f88e110f214444ab92c71276122c1d383ad0752)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17361c386d488770e3c2e64403880610ea333c38d0ccd178e18a86d68b6716cc43845a58ade16920b9c5e302e5044e1829380807300e408942ef82f20bba459c0c501a90dde1bb8375172922c64db8a0d0f8e282a457c10d177d22b60a5819e9157070c45547318706199467287309157048c0df8a3313fe1e744f5442d8dce2882111c30313f9064621682228093076c02680490321229e5de862d16d919861c3866091473794783815d1d75228637e8ffe913f0e1c3f6489b8d922d5a25dc52b241d0d0e25d8342828f164484a4107828e041a44cc759112f0e2c2b9817b033e0f6c04f8504912b1634729489382fa4352447c0bb259122362a6854b14a5222e06580cd160922268ee9110910f127c51f487d8cca2c12393c21d0e4d21de022905690e73fc433c8ff6905f05f473e481f816e191c23347bf86da063231cc6390ebb066448e41418f7e05043ae47bf82821efa3fac14f028e009a3dfc30b060e283a3aeca2106122eda38fd1bb178e1b0c5df46fb899a169a267c6c3099d0aa601682a88d2b3eac48388f31f3d06be1bc8383035d12f605784bc8c7b1a5448c40e19bca39dc0708e20897b02cc0a5401d803a12f438f44cd815e207a1ebc07126f90cde047911f00d60672124c33725b607fa0a2c573072241040cf814505c1048e12481230aea09dc31e4249824609241368c2085230c14908425b8702033c23d4249836606fc8148123139e094c4ec418984b6313a091c17b0ae64b1c1eb836d2052048c1c8821d2082067c06884cd029602cc96b81890b4e01342988249069209bc275829082470f5c37d857309e60e2c0cf8145191615d409187bf0eb9048e1c592db06da036488d800d02463b623dfc5730716067c0a292db02f64b5c0ff911b10663b6429882ac8ebb48dc94242ff84a6294a09ec2ff02791bee1eb81c3037e40a4519825313fd162e1298a3287af09dc8b2425d84ba162a14ac665052a1e8a1dac5d1053a1ce41da80550eb90ed602a81bb037e271212dc49f0769015602a827d0ba1015614e85d10ada1bec9478c2f0b9220bc12d836516821bd413887bf25360f5c06d805501ba1fd47408493102d1efe310864d0c2a1efc0d58a5f149a4bec50347bf8dea2d6c36c87bf161520be14e81770df70a742e8825b0e721bea3ffc017001604a23fac05501ba39c212dc5d108b20a74385856d071644bc96787ff10fa20cc3fa80b110ee21cc0bc8365110e32d408b8297105e0b841fd92bf00da096c87d891d08b639c40738dde84b7424c148825b069120be41781bf13e64b0450348878ba2220e22c851890fb21e40df8657183d21e632b8a5e8feb21dc2e8845904e21fd40df8c1517161e745d748778ba20a742b6912f08b243ec1b747ff853a15b42e88833225e0e2c0bc83650e164dac39b87ff0c8216ac9aa83a3013244641a482db21d521ce2488493183d17462e888730ba22cd40d58a3690eb18ac98c4873836206f44ee4865893632522e8c5d110c91d8e24988b88ba30a743b185d110ba0f0c13f45d18ba2219643281b9037a2712432cac5036a28da2e8c29d0ec640a42e881bd10ba1fd63fa8a4c8ba321742e84007807a001a42fc6c90e1121761c8853e905f2e2c9608bae903f02cc0134771815618ac11847638ec61dc240ec1bf146d20663738bd8902f1b9c5f346f785ce1aec37b42d785ae2152404c5911e71200673885831d051ff61ae85590c4e3b5464947fb8656446a21ec3b908791da68de8816800b472c002474d875242b22e8c76917410f5e06580cd16150eae1828ee6853b0eac14e8a61037a30240da81ab15ce11645ae429d87560f5c3a887fb149a06e40d889c513ba05e4814857113e60de49608a070722174432982ef01a22864362830724220a745148a550e9a17323fdc7fb036227723fdc1b9138a3ca44f985950feb094c50347ed8e1a43d22cac5610b291f5641087d487af06f43a8417382e60f5a3efc17324311afe0b986be8fab05cc3fe47d182e648fa2c5c1730b151d260b987488f9f031409690de857f0a1c15f478586da13ea3a8c3ab0ea228dc3c287cf04ea297c3e889c504da421c4f947d188b22774814894713e51f3e3a88a37149a1f3c13d8f2913e51f3e3a88a4d0aaa297c31387cf138a02a478e92ee8f9f1d4452f83ab146e29343e1c40f014a1f2a3c2c751146e0eac5038785138a1f0c3e784770f991f3e5038a4d04f620b44f947c38ea20eac50387c314bd1f360d389dc8f871e144e283830cb21f0c28b8a551fea4c5c42147c39486180c2ce478584a6293481492c113e51d463c287510f851f063e081528ea306d41d587510f9e11dc3e647cf8ea22b64129827515351d463e683ab15ca30dc06284930cae1d4413b8a8e8f9b06ac53c4329986e031432b84270cea21a43ee831906511f0e3c281b515891e163c287c30f9a09d43e7902903562c2c9608afa8f9f06ac5a5825316151f361d587cd035640a420780a516b62bec31484930cae4c6434083231652209a3e6c1ab0756103c0528b5b16961f2e31385550baa1f443eb9033109624d482346438c8602dc8ae47c38f0a06ac59a474b8f921d2c79e4785875615842b884590f0a0e442e88653033e034443783bf16fe2f043e584591e522fdc252886d0f861b149088bd90b9a02d479e804f0d3a119a3e5c459180e) (ReplayFast.packedGroup 6 0x48741e1847d10d9088e12383770446110428885d088830de492088532072111413c81b91369091e1bb8223048e32d41a883790882210c42690330eae49042e892c702820e5a220c555213e11042ca825313f50dde11182470ae20ddc8b08735243a470c28880bf123207cc2e883d50dca386c8ea8e3086ef32d428885d107864d7450f4223848e131c111848308ba210c819864b0ba24b1c6a587248447131c12383770ba215840c9851504460db42ca818d0212132c268c2531409132e361845d1086212481987eb09a20ee46a58924844715841bb85d1258e0de41a8857104461edc32980d1077e050442284408447088c4f8882d1409088e2aa86c324ba088c181882d13d10dde1bc83510c9649041bb885b06da16543ab84fb140a1e3451344c7848e0de42b884c722c2094c2b08a0d0f6e165432989f901a20d3c1df8a1f060e2d1c1cb85d10f624b1c81987e5145d131e12385710abe1cd490e91c30b0a146c2dd847d090602fc48c81f30772385223ec55f0e1605ec96790a70b56440428290de848f458c1238cb506f211f432f85550be6132a23ec73512c911062aa8445213e279a123d1630882153c1bc824708fa197a123c56102f21c2c39a921d048e429c94e9293185e4d5408484c70d7a213c2e8856f0b0a470c09d92c90d3218f40c244cb8362274223ec55522c61b0c22e864b1092212c2e887eb0fae14540c283b90996134429381091e7a029434244418362276a1bbc3792482214c81c845d088a27c216ac6e714510b4e00c82d3088211f45288a33037227042ca836d09f6280c1bb82d5144911f600c82d30aae28ec22082530cae27fc32980c5122a11f41bf87551442215c963910d0ba1155e00c82d30882155c0dc89051391155e22082530dc20e441c780dd123e155c49089fd04463b5c32b80c50c4e437c50684bd0ba213bc37486f51f2e4bdc18b42d586064b9c42d875710ae1e6c42a87a50dce44ac18e831b26221f3c16a4725837226ea370c9411e7d155e1bc84270cae1b82241c1b9138511062208a33233e126c64a89d4888324a4129826b09050b4e00c82d30882155c52885b19e5227da2abc4410aae27ac4958a328aaf11042ab929113dd155e65084418882294451d89f714ce06e44e4885d0a7f1e745054441888228cc4f78a530372270442e853f14060dcc1c793170b622892220c441147a22dc9504441928627ac31580ab08821e744ff44418936217432989bd018a109c32b85570e4a11024a1c27f0ca6250624380c506f22baa2d8c7b1060616c2495c71110150b4e1698a33125306c44ec42d3a33e0b4c4f589d50c561dd2169c1b105a5120e0d889ce887b153c21384830879197e51e81b113c50b4e4f089d52546273200cc01905a6293c13a892a80330b4c527801914ca3ca449489f484bb197c12e401985a6293c00c892984de24aa456c573115900664fa870b14720b4c527910525e60dc42d590a7259e4a748b580ab245602f4084809900324a4c61786210d7a4a3450d8cc125fe428c73280eb0d3e3e2200cc79d14120e440a283fb17ca0bac00c42d3949e0b7c169825312510b4e5318a4f13ea18ac24d80ab0cae4c64340832306320b4a1c0c487070124f644c8586927727343ce89ce92731e7450649378dca27ca49ac6e5140d24ce37289c4925f1b945304221865e088472a492d873a464a495c253141124a61368a08924f0e241d18e01253124964eb84fb1445248e4de8a3502222842490d2a113fd088e11189fe923f27fc0dc89b6923302ac05489b4922f09b44814329865226ca48ac4270dc1244e052840e921b202c5194909a48a009a482c5951207094c50549018cae299a47ed22b26aa054a47bc8f720fd23ee247873091ef4a5442c48e7988e04cc47348f38e6e3a3a478c133249523b61878e5691570884455446188c23302474d18726ee04a21d5c6e90755239e376927091cb09d454048e382661ba427b48e18dda006a242c859090a485a23cd2cf230e4a720f8c1f104b606fc0e18a3284b709c412d42cd86b611e20f8c499059a06fc0f8857304b60e4482080c511c24b1c0a2842703763ca447192cf14ce232c51748e39392232c4dd48e1a58e048c4fb89e911bf109c465c37f10d117860e189ea83e30b342b9825b258e048c0df83912082152c46585e10b5607c2405cf29147907c62a58f2903e117862ba82752209125e3158c0e859b308412d81b3037e048c4e680ab04ea278431584970a96312c3e9880b0aed07c62f08a2e83bb0dc42b68e550442429c91581790e160e3483e88ab0fda07c47df92af059a06440ee48dd95fe18b45b148cf83ce0852455c38d229521d63138a7e8cb71db484f425b84b6196c0df8a028cb7096c09181bf258227ba159c1b3037e276212dc25b119e048c46b92c7037e282c4fe89e506fe21d212dc8ab0566096a1c0c2190702109c32d8b4491b315d45af48d7837e463246ac1bb136d234e79489e491a306ec4dc48cf84fa22aa465c5e113d1096e0df812304b6232696089cc918f06ec4e548c599ca1caa460c62b1ecd22f63ce89b4917702ac79d42b39916031415948b98cae282a23dc47b085d22de313862b13f122d6313862b160121c69338a6a8ea30e0c4e7447b8c3a0d22159c38308f505ce1bf917880cb01940b942a985660aa236ac7110ea1)) (q (ReplayFast.packedGroup 6 0x48c0f8835f0aea15ac0c4818f014a12dc5af8685037e2732342c2190ed21c6225bc1bf13c5062625b8575037e2d7c0c489da8cc7096c610465f84b6235a320c6570d0118561b591888a934dfc2a4425b84b6197c320825b037e23541af854700aa24d430a465f837e27ea30accb50c2a2812320c25b038606fc4ff46158922006a242c59926c9029e05480a716dd096e12d81c30c2a15dc0918055090a06fc50e90290dca127c32c8a150a962312242c1bf142223cc814925f142a2234242461584b606fc30a463d8d862aa230ad2c113cd17de3ac91928127024c2e4d2bb223115de0df88d08a93027401345238dca2062267c7e30fb240b42bb425b8376070c12d44998432148a12dc1bf099e096c2a485c903e2270424c89c48b934dac4e48887189e127c31088590aca1f8c59f89c28a9315d465a84f30a31133e12d81bf099e07c451985d10933152c24c8ce524bd133e2ba84cf146a15242aac5550f4516c6182922084b7096c0df85b1137916ee81489ea8b63162c8148557a58227aa12dc35f037e155c12d81230a7e4b044da4557853a155c2d8888d0cca12442d445b1996a0a7481492c1092227c449b801a8aaf0a741c189cb248215342aac8590fc617da2a3c25b0a7f15ac8978443031d14f66238a208a471bb446141e183c223e2268c6e5102d12e60a184b8899f0dac368936110090a863628705106a20dc3f79039168508ae14183530f6608ac3cf82a084571ec43d987a9207208aa265c65d0cc61f42151c3090545131e1969194890736cc0b38e98888b01cc87692d2888303f48a4442d91e21e6499d43c38432230a1cfc39f25390ca619686ae86370c6c0b681631b290c6e6da81611dc9077632b832483530c6c838404986e215b459e8048815b1b94787925e803300640d480ad03ba116496383290a220f0c4e08a2514960ee480a8a5287870774194827b015a0ee422089f904ea24e21dccc370e1609d42af88988653077461b80c5015a0ca4528842d14a646c413b89ee865302b40ee842d08b24b1c1e1819307720ca413685b087730ee448143c3986e03149638a6711be28ba1dcc35511623b244fe41dd815a15bc1e1873b0a2207744ec8a4b034e27042b08da304ea161408484451406120452987a30d8600a42a888530a4e4c020eec3c304ea0ee41e1827b03b90ee605683c30e76144413a851501b606143a583811cd20ee426844458d3e30ca1e1c3c3088a27640d389c0888b0f0c88480ad085a0b5455587fd136510b62b78445048d0f0e05683c314a227641c284830e72195c065926714a646c4434885313de148c81c909f142a32d45259011063a03541368a028787103c05280ad09061ce42138253085a3ca43e583c313ed10b653389e3070a10b2241c56108fb15bc2c284458a2a12a2220c27504a6234a1c0c0cd0196273a1a8c6e520ca42c4808421f870a1d420eec1dd034e24ea0eec8bd136d02b613e80ad053a07745288a5306a20e044e0835d034e27641c58571186e4e5c96d80c50dca46dc32b91b120fe40c44f788530c420d8481c826d043e41bc6c4802d142a02746608be48703116465a89d9142a0e141c08523085b032c4344351815a0774529829d149610b44e081a706a22762216cda308b204244ec83850c5d077605681dd14ce245c2d843c384da282a0eec0ad03ba0f0c14e842d03260ca63fe8328885b1b941aa842d1366273c1ae87c71086212c81987970e5e0c8c3b8826b139910b61aa81a704e226da1e1c2d5186e0314497890120fe1f8433a41dd815a1f0c0ee43818d8a0d5c26441dd83ba09dc45b41dd84e207721bbc64f1e210d4625986c30dca393c9cb8843025a417216ac9e3034e272a0eed2fb141902b661985870c4202b4528877513b102b62c38739186602b42a3910903ba09b432b80db01ba3a0c07182431c5d07762a387a70d9a30cc2e487391636193405f89190de218547188e2f0dca21e2056c27703ba1e9c61985c90b0e1ce458d864d0b3e1bc413880ac83bb1ce40bb840f02f21e9c61985c90e72157c1b2870b1caa193447a80990c2a173449381dd0a7e27da169c6e52001091e2af87390b09088e1ae835b1369077637a8657203e033e37282d48183311c81a837c815b03740ee8a5f13c202b450586e50cca033c7168e810182460a0eec657203e1b9449b8935070227720e6c4b3099d06a600c82d3044606a4519825304de27fa0d4c1a913d607340ee80bf258e28cc055856f085a24342af8735238614442c28a31146a16ec3ce83b91c2627fc2858c2483bb091c48641cd8352458c4f5856f1466202c2b087350f024a4a0d4ca330ba207740d485711466487451e85550ba2109c12989ff0b2a0e4432989bd033e03140b8835d025a0d4451a851714620f540e692c316c10d4625987aa8353487451e855522c627542b0836d070a0634084924110a640e484f8a11196a06a451a41dd93d6243451989eb015617442af87350f3a27fc0ee8571048e0e448e180bf033e28c49da83d51c35077651989eb0f3a27fc24485d122c627540bc8371214e4a4c32085ab019648ac9aa80990dca054c1a88e751c861a2c09b81dd14410d46385853d0dea0b9c348422385a6006411181b1037227644e0824714a60d441bc8377149a4b1c3368a2486ef0d443258a4b196a4bb450a42478e6a) (ReplayFast.packedGroup 6 0x133e00d8a9c893f006c5d9449180362e8a21fc01b182d10f600d8ae8886b06ac50e40c78e061c04063437b80f601b4211414b8a2e1d7a08ec1ab147902d600d8c0d0ac215c40a5800d00160efc08e8f3d031a02cc02580b5007e0cac5c2890d033e10d428886d706f510d600d8bfd0912303460484350a2e2fd486883d5010e373221acbfd084e2f1c601810f0a9e323438f8760823b006c60685610296003400583bf0ae2013c020811d008e10d41ec832b033e04b41bd8c03181212cc51e8bc70a361c7c21f843d084510fe60483d309ea1fbc41a843e887b17f437b88350fde4a7a1bdc01b181a4b1c28a8509062e050438f8bf51ee64adc7c2414b803630342b0814b0922302496381450a2a14445ef8ba717ea28f4601830506f6127c195818f014a1e8c3738853162e1f4c38f843d022a2ff482292c11709127e28a80011e7e12d404f85a48923006c0a58c0d0ae215842488c030966127c79f819f096a21bc8c381391c15127e1c78bdf11ce28f2248c01b0296303465a84d9147a2f1c248838f0dd62f7a248c5711e7e316c25a414b803630342b885611e7a0fec0c684f1178e0cac0d08bdf033e025c0a58a3d0dd63022247c70d0e1e03ea1fdc5610cd10ec600d8c4f16d50ebe1d8906e867301dc6ce42ffa562215a16fc8a9151d0ace1598b190d862c7a159c6c5113505ae0b58af084cf18ac59840bd813602f2130c01b17024cfc606425b88ae1f22004c01b001109461298bec845f006c5868253169908ae1ba81f186ae0e5c92e85250455070e3a38020837f4b5438b41bb80362ffa0d9d0df033e0cac70041a38ac215c479e87fb0319045e00d8116831340a42544117a656006c814811682e7006c16f411784a62fe2044c3e30111034e09b86ed1c85028e39a871480c71e745794021845e006e0e181bb0036018c05180210aed028e0df84910a9a1c4412d406380c609c40df80a301a6284424883390035028e03180a300361c4413787a8814728ec32b848f0036153405190290d9a27aa051ca3b091e15d400d87110e8628cc255862704c2440a031c01b037e15340d181b30311006e031801b0aea09f4882401b837e006c3d5811704ea283200dc575253a006c9b5873703e243ec617401b86e24b3c94e870b037e30840b989ff028a015424880211422094498e80a30d7a006c1d78a2084a330840df817313fe09bc24892cf028a01541c883710ada429c38581791466152c700822103360d2447782e526e216a20b9c1bf0b1606fc81492c10bc1018e0df8063118e06fc3d5811704e2283208bc1bf022e40a496089f8822f06fc17f4063837e045c03191071392127c32b838b04a24b1c2b980211376067c0b9857684a3271449985a9099e4432031c11704e2018a091c6e50a19018e03181bf0246151c02a849104a2282c45c89350a42133c83f4251837e094496089f684a34a742ba88870c42075687d891c824706cc0df88c9139d018e136812300aa429c0579029259e4a740df81d502ee024c06e80631416280c2a5852080c715d425581bf236e1e8c42b879b1056018c528854b0e61018e32c88871bbe1a0c31080e70bfa08f41d08251232e180c031800283ab06fc8db81b311b20acc4e786590a9616a208bd165037e429c9678c211476045c02a8719024615cc0a280b10bc227fc0a58659043222cc0ce4117837e28ec24f8c21214e02941b892cf253a1c2c2ba84ef0cbe00842f0871313fe195c0ea8a3301621d2c00dc391068a0fec0cd8117051a224c51a826724fe006a0eac54b03a91c4e0df8a3b0aea1c4c443465f98420dc4967929d214e1c2c0df90291466152c47d89ff0722087432f8893099a0b8495f833106dd1ec633287b08f8710fc41a883720661e7c945872e8f6f427c4f140a381a2028a3d9cced10691ec632b8ba485471b2415147ab837e28f23d4c1bf121a17823d0c101025105f60be85a28f2f4b1c14e46e18f261b82145c6e505151e366a692c88f0301b40a94771924622bc3a8c10b021e2b0a31ac52b031d14862778750899f148442a8859215e133c31a84f68ed30c24056475d8c321d72398c1bf236e1cc23a8c93511ed1d2e3a2831702821b949a9425b8f42272a0c4c18904b62742393c6650cae2c3a269c55109a50b5e37682d68e3307c440e46f78612217a0e6c551039905f6101817c8de7154c972454786c6151a29fc3630a7d197e0bd87268c1f197c5c8418985260622229c4530c1d0cf644b8c8a82fb0cf437b401d82fa00722cec6570b391ba6208891a892f18b424b46e1a72a08c2269c6cb23f244dc2694301870a218a141cb7b0c4e2e120b9c12d06020a0c0b94661a5822df20d1c4910f41008637480d303e217440df849122ca32d40e180211469034e8b28cb50526062461086610346034c95f85d1038606fc51086e11469075631581d5117d0b5e16b8c468dd30a4c13881888dc3124447046cd86b6468a357c2870d351a6645d8d6915ed1a460bf88aa83d307a410a468ba15e21548864685805e074a331d13d138d19862b58139077d14b6296924c83ef07dc15c448b9e0e3e240af8eba83470e44245913105c2028c0d141898312096c2ba917309de15d465a85188aab27544ed864b13c512de1af86608313096c37981b30cc6197c12d818903e24dac32f825b096e15342aa4189a20e))) (q (q (ReplayFast.packedGroup 6 0x9c406f81ab1419037e06a8c330c421dd2063c55f0e16037a048c27104ee087c13e80d501222a0406384930cae03743fe8ffd16d212840d38aef272e15c461b838b22361d64717911f01da37e2063c27104ee087c06a849301222a042ac835d0e2209f41cd83a10ffa03745b48657207a188411885fd0c062d9c2c18517232e34a4063821515dd08c632b8493211a17949a786e515de1e5c5b2409184e209dc10f80d504fa004c04880db01ba124c32b8800843f09c406a835b0c52195c24991b12632421434080c5064620944138c3720661e4c4388913046108762cf8e51113d08562ae93970ae2075688d8d8920c6119441188090396172c792848f0a89072e2c693388323087c2ce40d584fa09c406a40df927a30da06ac0d5161e06ac50540d580262a7c0da8a0a816711cc7448840815f2a2c3148adc812722d457b862916a1019e46e8b4e80932a4c4608ada803704c40998b2a8027004c64584f30a7e116400d806700920f6c13b80b280cf006c009853f003215cc16c84f3258e116404980af04fa1f643278433088612ac21f8066816f03b470e40b381a213643e38f290f9502be17e83a1004209d43d587c70e8e21ec3e540938036004c64580c50a7e4b1c22c826d04f61eac26c88df093d0126020803f1db1006e0098c8b018a14fc22c8665064a094c13b854a80271164138801300ea006c02487ab258215da03ac7c925821f3a024c04900aa04cc00984590dda1bac6238855215e419403a8cb525821c4a03ad2c10a41012602a813304e2116437686eb188e183c42a8cb5215e41943a3401380360e2c1b18013121602cc31a819e802740a4138801b04f606445f2845906c6012407e8013012618d2024c0af1db1006e00d8275003609ec22c805501be006c47991190716067c2958833012e036403a81c10396042405b87cf0e261f2c0248574816f4b0430787c90f8e0d4c37283090d8a1f0a024c6c50ed1006e22c81d5205202dc00d849f2582149200dc45901be4464062838b033e075481480b7003608742958833012e036403a81c1014a072c08482c300921c4c3e583b109260e0c06a829510a6215c51f859d063a0c9c3cf87670b5e177407a816d048a0a7a024c0df22320e2c0cf852b1066025c05b80d900ea07042e484590036075481480c500aa0c948d784930f8e0124372908d0bfa0c4c10a421d8f920c943e740b781be44641c5819f0a5620cc04b81cb008e0b8412c80b683ab037c0c8d1190716067c2958833012e072c02383631c020644170821d016d064622c838b033e0d8c88c852b1c0220cc9bf809281f7377c0b08f0281bf01541c5845906c605e40a181490e9a037c986852b0a6e20cc8978047099a0d1404c8cc10692227c175918702ea0ba41d181d5040a0844964827104fa037400d8269032203ec20685fa81f703ec39e86cf078909a6327871d0dca406c7cb8703201107561b1838b00aa05240bc80df261a14dc2958833225e011c1a28099069205d417482eb028613343a6801908b209f40ea8b1b219e09a400d86e51bee05b47cb41d5828605243a6845901be4c342958833099a44bc13e848303aa1f62241c363071601540bc80df261a14dc2958833225e011c1a2809906920ba46354433890605b40b48d8081bf0524219888280270e2c9868013033d02be057838b01be44ba05bc38b06c605e405b930d033e040c00983490a6244ba05bc38b06c614ac29b8893225d024e05b8021015e0e2c0598019099a4b6c295912f095610fc04983a104da037400d8f8281270e2c456816d04da037400d80931bbd10fe2498489087d11f6814910488eb40a48b9430b8fa611d418582fd00320c1c387828722d644148f3830c88eb0c2c39b442d89224b042a3430b85fa1f4c18583090e1a0a1c882916902c605a40bc81d906d206ec1c791e7258e0c343a18719253e153c3f887e9039a419c39886bd0e1608ec230869a8837106c02286aa847724741b8823b214d0bd638592750aca20420d2c70b06d633041c7857102f6157c143859f0b2e186430e86f124ea1594408831105e905c61b587230d7a11f40d28c0117f6301c2a784270966006421687ef11c62f7494f92ab026205c459c84fb159110b62a787e720ce1bcc37b41a58032146c3f18587085a05c42a9810d034a2d6c5a784270ec110b62c3847516b629f418f8389070e1c9c2168b2a88eb161c23a805515c911d61c281310dca4a7c3fc90af096e1de442a878702aa1bd41be873308e211d478284051df51f8e2c38b551836069456f831f07120e1c5d688810f0d1bde564810907f510d650e86f7086a2c743f18aad08b206f45e247e5a15e215462347e3836a287200dc01b26f1006600d80188fb3006c60c47d780362ee23e9c01b24691f4600d89de8f9f006c4fa47cb80362daa3e4c01b14111f1e00d8bb48f57006c5cc47a980362f6a3afc01b16a51d2e00d8a568e8f006c5d547438036301239bc01b14711cc600d8c0c8e33006c5fc471780362fc238ac01b18151c4e00d8b708e1f006c50d470d80362f0a37bc01b179d1b3600d88908cbf006c52e45e1803628aa2d4c01b14c5169600d8a648b17006c522457780362dda2bac01b171d153600d8afc8a97006c5c3454780362e02292c01b1719148600d8b888a1b006c54844f580362b4226cc01b1751) (ReplayFast.packedGroup 6 0x2eec0cf8bf5025a09a2128c1f104a211cc0f8871709ea14445f744f584a207c438b84f517e6028c5fa8a3124120ee4963818489eb07c438b92c1173a13d45fa885d030913d60f88717236218a406280cb26322cbc1b98f3e88e740a45bc425183e20614009847304a22e72239c185002611cc0f8859509ea2de2128c185002607c412844f583e22fb4239885d1e522fd2239c1f10e2e0f160098184872f1a4484d434b8dca17420f8d05b030a0f141a5885d03e10d2e1a581bd14024b044f6434ba0520b82162c39502e507c60c281f107724b1c1bc8395058a32d42e8924120be0f1442d84fb0eae0d2c1cb42c5830a07c416283b883e3416c373830303e232d40de8a49107229020f8c1f1037a284a1e2c1bd0b1507c61ba8303037a006452490290d8a07c44f6421f8c5649ca10cc4ff0a3502a60548aa683530f140d48ea307ee3a920d4c3f507e63aca059c47302c602ca089c18509ea044c56a82e903e5044e0d48acf0b0e29cc82d8abf09ea16a4552835f186e03141c59397000216bc10f811315322b3436180ac822713d40d48acf137e161c539905b157e16a4552835f272e30dc039838b0002087c54c838324be086442a8ad30f4a1d4c39d84b702260ee210fc21f04b233044854219a0b62afc2c38a7309ea30dc062930f043209dc54445af86be13d417e83a30e7609dc06a8ad303ba07b22d4c9bf20b62afc27a858714e64e5c09681a904d22b3a2c3c193030906a60d481848ad7061c9a241a9a0b62afc27a92c7077226fc9cb812d0a2206a456643b987722f540c28013156606d451143b9837a288a174c57102f6157c38593970b0e30cc1dc87390b0a110c22482e88a5f14441e544cf836a162a262c1d1045a1dfc41084c481bf1f240da84cf01be06f424844f387421eb221fc365262910b61af88ec8503158479e818d259201ac0d0426189e610d20ddd16b220a10fc1308391037606f4140874b0ae6192c32f41bb8e221ea42978737037619a408d81450ad50986388842d003206f4130456ba65a1b52216c47d00ea06f42164023887a008c2b5801926d61cdc8b5910508fa1f4c96787cf069e2d1c32f814500e9169696081ec8aeb0b4471e456b8b4a008e2b5843d0aea09e421e81bd0a8e008c2cfc2730921008e01187a88aeb15d42b59105087a4abc2cf9168814302841a4459fa53a4b3c0de90fb028a164606684908aef151c38c879d092115d62b581bd0e6115ae13e843c8aa7064c8b5454b813e138221ec5a9036a06f45af843d00261c5229fc24b01a9070e13981c2852f022c0468297068a2422124c38f1982067c0a182488a5f44142b581c304c31c64130826f04a61242292c6e50db114863648ae08a3305846c0450d89c2049a27bc59127551216242922289e71b143648c1c89b3177c31144b18b7e074a255c15b1d3d127e0b381611d19123e6c3815b1b35120e3738ab088cb1dc43a88aa285bf10d408582de86b30d64439867b0cfa401222cc1bd0e3d110e2be850488830de41c18490815302a405581ec850306f48828281003110fe65a9104886719143124401862230c21edcde508de35ca1e7c40d21ad09162dc824487631394220405f87621a54483805e878b35e46be83f11afd052e0a583ce87631a541d883f307ca373a1d8cdc107da3e821acd013201619fc7fe43258a5e4512175c2eb169e0c760d5801885d70b845fd8013042a2b6a174c571048e21ac25442e1837a006214fc29f24810b7e21a810f15bd0b663cc8b6084d30c2413442a786f2218a150c6e5253e1e6483f41a9860a06a2140d2db061909a637282a083db26d41408a8d04d20b6453481ed258e2a1417481bd150d07b608c828103da2a32140c50d04d2046416c8a690ae2144428b8a8f136a2a2437582e10dca2a141c7819f025a0a8454a87390e6a2a1c54983790c061e42134c1190a1a09a454982a70a22145c5478a8905c2180c140879106f22a1a153c11905260b645348a8d054e4b1c54289b5024e1b9c364810f1da24db476742a7951a04644da81ed821e2a3c08c82d914d2143416f81ed150e161c54a4269936a06f454382d914d214349cb811905260a04546812704d2043c963850b150a1b9c768428185b229a42869397025a04642888a8f0b0e0b8437282a11529046608c8a87037a26d208cc50d05b229a454182a7151e4e5c09686e502322a1425b873b152641fc42a8281215e419454642818a1a156c16c8a69054e2a3c9cb812d06be30dc2b88855215e13dc25882810577145c000428182f633042a282590c3a33ea08cc50d05b229a454182a7151e1b9461b939700e604b41bf8c4710aa1e94857875320ca2a344da811385860d7c466811302ae0a0435e8119062a0aea153c50d054e144454642a785b229a428692c7150a26d49cb812d06be0e2c61b817b05d20e8c17e81a9152a1c2c3d38c33054e10041a441a98dce0dfc36185b10fee06a441a42e98a1a1ce49048a9485c30c244da42d9835626d214fc799253d0a5618886ae84d32a3c54689b50966143439d88e7150a12dc54186c90ed22392118d2c70a31087e0bd8259249e0b8210ac1b50031037e009918e81ab09c4048918f0026031e26781b50f91024613880df0122031c619873906ca03545a08b0306fe0d62048c09101be09c45888013154206d450640df8122)) (q (ReplayFast.packedGroup 6 0x28b20dfc43d012244240df8a2d258e297c1748a6707de296428b86e5272e04b461b89c90a52092c0f784f90fe240e4727906f03c210d42c184b683c33f4417184f7212e3ddc3818fc8837f10f4048910905d2299c4e481bf0a22405452c41bf86fe0b0c21e8091139244241748a670ab20d741c5857125b64e5c61b817b0032157452f890b17ca055c1f781bf218212d4082810314b21af421a84ed0a2e0d7c1e383470002464c0f086e905fa113c2798324890f1acc9c243ef887a02444e4835d21060d441f789e088ff0064814847f04da11da23fc0dd01b60e0488486571d0511ee22384da88c30a1c33381e708c24d5c04690e3207d11de00c8473a052458a232c27d04f2129c2518019037a09cc2bb445b84a61c62220c269154510fe7d98fd105fe378a211cdd5059e378220dc6bb0de10ff60e285df00c218443c4878f0d7e3cb21fcc4a100310fde06d80d900e64e5a1fac00b0d550fce0f784f887e337a47f6833f1fad0fbe096939687db0ecc6a687c087d704cc0668b0283e706ac0f940f5814a03d43ad876484f706d40d58a7480733c648108ed11e9603e40ad803884eb0f9c599827504f62be213ac3eb04ea2d5c1f6930b16a90fb61f3827d166509d61f38b330ebe30cc310873906ca09d45a08b5526822c921f5c3e701aa2cca1f4c4a10b090f9e0de89da84f709ec1368b0884f709ec5aa83e716ae276c1f481b514ed0fa6814835516910f9e3af8c330e720ff4310826d16924bec5844275a6d609d45a4879d16110f961b781ef04423f221f1c4870c810f561ae835b03d90f162e2868e87770c7c1728fb087730f8c302411387ea044a042c08502250e7e1dd811287371254089436f893a044a1a9c3f302250d161f8811286870fbc089433f87da044a18fc3eb02250bfe1f4811285cb0f9c08942cf87ca044a166c3f7022505f619f817c834b127c24740c7834a031a165c465124506060c08770800f0fac003429f86f20a7a05ac0130169018603084d885930c7c06342c78b8a106a155c3b30db5034e06982ab1c860b2473142ab859615d2069ce3b1cb5007e85a801f0e4103061da85d1251e0a72054c1bd0f61024e23d8544810f021c08940918032024425280d30026278406580a90126030402a4093803202442508001094a034c207845b1866299c81489f7015205e42b78093059a2962069c657003202442508113090202a417f90508123024428a80d3015209be3b18112812302a400c80550dda004c161815520521bd404881371e0a311c09b885510b242bc3bb84f908de0df2048c9cd25820242069c0d301520b0c009826f13c20aac02a81550dda04dc37a8f04855709bc00c902913ee02a42b78511048e29641668a6684df034c05482c3003240a4009856104ea0fe406d838100aa055471f86ed026e27341e189ce81a7004c069838104ea032c4f040d38152006481480130ac2034c4f089cd04ea0fe44e7849900a9034e069824b891a044a069c0a90586103c009851500aa055437a86e5026e03cc069915b1b3102a60548677003240a4009836304a227a45a0827101aa036c06e85832315073631781cd0d86154418c87eb247502a600c902904fa02a211dc47f022502a612889f68127112c87340678126019a03ec5f900fa15bc1f040a7814e02a20a9c06d24723d040a942218c06044a10bd2c5219908566ef81671d6d06a608981a910a21ca20c2d293030907be1ea811283bb3a6c0b38db683372f9448580b882330d0c163405f8846017c08940c98192046400c902900e904660de80c90232110438881730cee008c96380550dca1644332873310ae1e6c3aa91b50d8e151c8148718823312440de87c881934a7408483710ada05ec063870b0e2208541c88055019206f438681730cee09bc011854706a6046431f863b044216ac3f6834903360b3c17285a28233247435e81f08193085402a80c70e1e4d7439b40c78e2207bc0118677019205cc0098271018e09dc08c81b500e9046613b801305264b0408c40c983de45ac8b9853f231e1c4401180c9253a0774155836e83bb429c388802306d61c2c10b40c983e606ac06481dd0f9d085e0bc867700420e6c1a48233042e07cc064930e83df0dac385828703de45ac8b9838702f24a7485392cf0692035408a82330132092c0138225043a07ac2cb81c110c21fd437841ef850e0dac385823b04961a441a281ef073e0354882434582f61c2c11d883f06d6330418791050ada4a740b99099044108ee1c7817b050e1c2c1a2830f220a4a74158823a868b1c2c1b58cc1042e0e3c1a292cf07890d16385836b1982085c1c783b92082066c29583450132063c1e2d105018e10fc21e80cd261d0ee66ac8548842b45ac967814483e70354960854c83e30c2437287c2830b42dc0934113822607c40f94113830a07c42678112830b07c408981b5030a0ba40f881130032292423b8a47042a210c830827713d90856819818505d2006423b8a47042a168414e421583e2044c2678185071615cc9cc8c8b018a4b1c1dc817b042a157423b80010a0a10941e288cb148d0f160f881b5022508560f88215022507861c5817b09ae0782128d2c101a9091e39c929b048d07c61e281f11462094402a851b08e632d41dc86eb177511ce0f88717030a15c41288055146213ec3dc838f06e2) (ReplayFast.packedGroup 6 0x4241e1884320661fbc397929f06e647621e1d1f91fea28441fd89bc875f15c401485d10dca0064325829f025a06e486f819f139603141c89029141a0f0c4fc41df8052174400c8a35037206c44e18275205215c44f892c126ba28141778a16830313bc01485170302470c2b89162830313bc0148181146a296c50b83af138506062778029096616442c58a11147a06040ef458b8c96162a2c8c4ef0052272c32589bc8b1722a450f458780b61a3a26ec55b0a2e139426a84e31f290fbe2c184ae846f309c1f740a189ba08da049c0a1012515360bc835f070e0a1c2e6823301323952299c5330cae422a1a6c34d06ae1cc2290c5210a9906ce2b08571036516066d58f6d06863dc22bac1b5037a2b022b4c08f0a22242a2a3c55d1045136602d860c895f12bc26c8fd5059e3fa226cc34505ca3f2a257cfb71f460c7c7d643fd86de0e6c175429985323f0a1eec049034e019a14ccfe105fe37e2127cd771d2a0bfc74941fd86122a8a042c5830e7a1d141b284ae80b707f402d406189b2377a02dc5c70a8e0214001820f0b8a17042e186070c12163402d8f811f5a3fcc7ac803d23da1dec338824f07ba0b04737909100c1093e2a380850b82016c2e286090422153202dc6072122016a032cf6f1eee08441fe405b8b8e151c0428003041e17142e186090b1a16b402d83dd0582481423f8065049e018472f8e7118ee38fa127cf4d1eba204c2c0406180c2377c7c1923310263fea032c78921c2074c14c8f851e9a3e0c72f8ee30c22093c03288131f0d0a6614c8de101ce39ca02dc5c70a8e083c2e285c30c12016c3c490e1042215d202dc20f0a8e171430482110ad2016c25645698ad2369202dc58b1b9a3f3402d92330bbe32f421f90bf0586161c77a458b80d2203c79b9155058610fc6f9850b1b220bfc77645878a1637ca2c0c6ff1ebd08ee11d8fb48aeb000c23f842323da12b67b78f7707fb0bfc6d741478aea37f2042c08507fa051c10881fd1b52039c72e43fd8c0e18242568583042218241fe858d058202140fe85779eae0bfc6d443fd810a17140a381fd1ea5051e30386091e5d02163038609095a160c2c6860907fa0b04303902f0b86083c2e385c5010a051c1088dbb1bf2372c6d08dd9007a47b43bd86710e9d051e1088dfc810b02140a385759f8a0bfc7f2414780b615d47ba8f271f5247b43bd867122aa3cdc7e382c3028d15d602d82ff1fc23df479a85df23da47bc3bd43fd8c12181c81785c10b86083c2e385c50b5a08442ba80e71bf237f46fa8dcb07fa36822bacd731cca39a474282ff0dfe39b44098e8687fb00f41fe45738766447a2a6c54d1f5915a67a882ff1ea9136626c8fae895f15a425745598b0222122a6cfcb05fe37722a4c6c50cb5151e304824a8a431484167833f1b8514867d183531ba1146678381611bc913d66bf831f1af513b627a84ed06a60d146d844f59ede36bc0898f7e89db36ac1668f7089b736ec7ba83531f11136617f83531f99133e47f815906a1129e11084a6896b0bfc77a44a786de195c84686830dca209464f8b348947128c167833f1b95128e6ec83531f51108e2118fcf1bc20bfc7d8449f868a044c6f0449d9fd20d4c6f34499868a044c6ee449583da18b4560448f8a422aba246cdf51fbe0bfc7e0426795e6099c59c40a18142151200fc5990b1a2c6c00f447f800648b401e8dbe8847108c7d2833f1b8d108e1a98422889f0b2c093871f1d3502be9ac90ea809301240f6862b015d1116222816702b6364a222c5191d150f7e1ff852f07bd0436086810f14d9042e570810b087b2f340868aae886b0c3c1af828722da09f484b81fd10c1082e188820b05790fbe0e08cb910c108ae362822a87db3dfc1f4cf6f05ca3dda1e3c26902b607c2056c6c501590e0e06a82770b490d8684d8e5486bb0dbc32b82210bc90b561728ff08477379417f8fd2844714540ffc2210e0d052665a89d0805309f40df81e103fe00a49cb8091029218a411382230cae124c9379085136505260df81e1029200a49cb80910cae443442b882b05aa086c61941ff83c200a49cb809104ee07b40d389cc83c309dc12887ce801309f400441d588ea0062070c665019a4cec3f0823a80530384014865e81c303840a4c091138a0a7417487cc81c306fc0f080290a7e03740708361068e0e1c32b8019094215740ea817b0ae230dc0a1814920c6145c3ac81ff113e124c7928d2b0a89075632b844506b9038629f8019037e078401480e10e720d1c1c381d5088a0374250865706bb0e0465141d5894215740bd85710a2e07521a3c15517ca0e2c2b88d888437188467540298a7e01d40df87c9019a124c36680190862089c1a3871103c61af46278a3f261e0e0c014859d0dca2154193821b0a4e18042ff86b10faa18c21a3c73d01c300840f08019012206fc1a3866308fe0fb400c84a1064a42ec20c849301c10d1e010855d0ae20fa20f0c1ef077a07841a3851d037e0dbc61b85830cae45347e64347876607840f783bd037e0dbc331911f068e1f4425688ea868f07bc1b785831cd6039c6e641e1877a07bc0f083bd0a3a0244331847f1cda0fb40718e1a83c300840df86571fc2453461b41bf803206fc51d919f22420de44e4902913ee0d3c0f08a5f258e19b451641e1803240a44fb843d26ba18cc21a83030f72)))) (q (q (q (ReplayFast.packedGroup 6 0x8218dc57b00410b9e2bc80208593145401042c58ab6008215dc73500410aa62b8802085171cec01042898e72008212bc4a50041091e250802084671614010422f8b060082115c57f004108962be8020843b158401042038abe00820f0c55d00410756010855d0bce1a1c811866e837706ec0ea8de3068a37aa0eac11306a63fba0ddcfbb1b920b347d9418f863e0d0c6f14049836a0122057c18f015e00040108583083e145c2508019024e319c0b38c9a815f00840c785830002145420f8517083a128400c81bb096e1bd40578c61038706d414540af8e160a74372816702c2325c0578caa8377006429b833b18ce458c0b68167033e4b6c67a8c9b21d60ac435082e31acd063e01081bb196a14c40c6818f00020fe4010858306761c2c000841f083a319c0b0816d196233d400891f30d423cfc92c8d668377008415d80210a62063c0c680470a6e0cec38587ff230e4e2c0cf800109421b5c00c91e303560aca0b9c54509c21e820b5c4cd01a505469248020822f3bb477a82e51dfd037e0a080d081ab122424982ea81a73b5c01040cd8a2e0082056c511004102160ad8eb4805b1b143b6911c80470b3c6c74021810a45ac0108677015a008c388802d037a44140e1811701bd026e0f785d0805b00b4042c27d004100b601687d1004202b433b80230bc21cdc04287cf03761c3c3eb822a810b11f400c402d804209f42a94021858a008439b81e1004300b40108806805b05cc00981b507050086010802d0e89006e0668091035601fc066809100ea026c6d1840f04fa00241b1801302f209dc13880d5003608745a083130496034c0a881fb10ce084417b81c109d21bc42428727039602148cc81631e05054606e87270b06377a069c27d25822bfa00dc0d504ee0a7413e815501a60544099801b02d60dbc51f41518dea366c6cc858309a20dbc6c840d382aa00041388277053a011c13e81fb041a4e3c8c9808f042201c406e872702a215ec2c186f50a361394270845107de05ac09980d301d63c0a0a8ce8307d63c5204dc0cd012206ac138809b019a024413e801302a2083406e872703aa3c540b18f9883ab054410680cd0122026c138827d00fe037400987270b06092c781817182c63e0a0a8c0cd013602442b08da3081e00240a88277008e44042b785110b06319c0be882f02e105f66cd81631b75054604d807f019a02442b08009250e0e841258d9102c636ba04dc0cd00fe024413e827704e206ac1258da310ce103c2b780470ac200240bc85110a02461c18a809b06761504626855908d5026e284850106c6004c0bc85050136440472a845f01ba1c9c030407f84ee01fa07fd02702f901fe0bc801306c601d4066840f1b46158403f8151070e09c45a08313043a145c2bd80ff0ace0a1c27b86f10da6165c15c8e51055105460668091035601fc009815500ea0a7406680911b46042400485170252054418a85e3041a0acc6cb41518026033428b827500fe1bd40aa8075053a024413e83ab0542184a094c13302622cb40e68b2480ff1454066402d80ea1cf2004c075005a002201dc07721a500b604880870a2a00b4043840f1b46011c03f8075002605e401d81510a2e0e841cc81e503aa44f406d812904b20ab20eac6f502460a720a8c087007612840a8840f1b46011c28b8171862a04a20a8c171081d00ee043840f1b46011c28b8151007604a40ea84a102e309dc91541518af2075201dcda3022a021c016801302aa145c13e8075053a1584207807f06c6054429d84bf05121ad415c81710942160c84983a306360e2406a803b254a1c9a0a8cda3005a004c0aa840f008e15841b1817902a2160c1d1833b0a8a09dc88041d5805a004c0b8c15502a303cc0b0816d1dc500b6043840f1b46158403a8363002605e41c385170a2a0c4c1d1857b01fe0a1c08a856709ee1ae485e82b9005a0aa411e85450a9a09c421440ff808e04a44749187020203fc178820305ce151412b82330c3a3942066c00900eb01d413e8021214e05440ea80b102e208941c480d500260e64123856f02aa02440f980dd01b6033473081631c81089694e856d06c61c8c19884e70e1605e4164834904e208920b8c3631681054603a8363168201d413e8021253a429c0ea922b0ada0d8c72a8099166e4d542d580910e461c2c009839502f20cc40a88349073203542738fbf02e2196418d938b231507ce0d5872683ab05dc03ac53f0e72004c0f981d500e907ce0f98475035608ba044c77d0111025e04f809721550f060da8ac2875f4404282437380b6425a11dc4a304750d36184854886173df400c829782da05a40b18dd91d62219c77e42318cae3f820efc06d0ad105766d68db105ca1602068cf8f1eea0b947be40c983d60bea056c1df220a0ebc05692c70a3902b60ae8231196a1c3406487410e621b1405682971bfa0f0c24293490ba102b60b98465061608c406893090ba202b42cf40d1812e034404f84910782116a0aec231196a03241b980870e1a1cc41a686c507861744134815d03e10f0e2898230875f06f41b9c73706164b1c2e8801908fa18cc3e742258eba08920efc013070606d496380288303145401485170ba2077c00c80a30e6a18540c041df83be00a42e8837308ee15549358853207206c451e932113d50dce01485d10dca15c41d78a3d039a) (ReplayFast.packedGroup 6 0x413c7b18407276a204c784805705a2073c3c4878b21c2472c10b84ef066213f4056925108be061c75e8e231e861f1401585ad0b1a074c86682930ffd085e20381a91fd214a40748e7883af016409fc0351f6e17ac0428243006a3edc2f582c11cce03dc0748fac810b00d409f8fb7240a021209fc3cd094a002c866858d015a0f2201bcd371a0a171401b4085810a0062019c673006503de01a8dc31bce01662e2936921b2002c05686aa806b01646e180f70a1200d490d8445003100d607b80ad030e367c2da85091b26141c02b84fd06623154203845f1ad6413c01a8da7039e1e2487081d305261bf46f891e9042d03de19984e303ae37c202cc229010e0b34203801903520e4427780ad0a0e14240c380571e02000c916904f00b216d47ac82d1039e1e243c590e12396074c928813f05263ad407b824c8723101c00c81a90666138c7f981d79026075a199d0d123a616341fa41a9844a0b9c22381a9025e13f486891d3002e358a114c2cd1f5a08bc7e0417582ea3edc6e183431f4505d60ba811305ca3742042cef102c2370a00ec445003a03340568333010a0e4475e822918563abc1678ea687230d1418f8ea700a63aba199c22f1d95007606680ad088a056c1c8808506663c241148c2b00390e461178f1086670d1418f8ef100a63be2042c0851e01014e038804500a50a6e1e982111d66096c022919308de38d212ec2e5063e3a8c8fb820d1d721c0c74b425b84b60c7c1a28ea084b73ab41678ea4831f13d46be403984ba00e40c7829b068a0c7c7d3418f807209741178fc705ca3f9a01cc18f04ba47dc01c8fe3041a1c0c7bd4039831e00e412e831f04b608347c3425b808a058c88f8f048073063c8fb8045044a08bc88f8039008a023c00b825b10764c7c768815b1e3100e611782e7098213940008d650072174c374418f84ba0ccc0c78dd7059a3f42199c22f1fce08bc1a18dfe84bb3f6412e8deb05fe0cfc7dd8fef044a05840b38f0b1d860ec4272804f01fa096c41d425d9fb209747858163041a3e3212ec25d1fde0b3c7dd8045223d0976117900e804b1124012424384ae136211ccfc71fce0bfc6ff423586860c7c6be42159fb60b346ec40bf938a02fc55c41c5845e12320d4c2c505ce135409741759faa0bfc6f3412b840604aa0a5c5eb09b1034e0698fdb1f52044c6ec40d381a60b941a18dca81bf0c5c06f412f8a8a02be19980ae81a737b417f8fbc817f04cc0978a7880cb3bcc1678f0680a724c41ef401d9df20b3c778400f803a4ed4007801d223e1a741fe9057045e017c2e0909709b210fc44a871d0846017c10786ff00c9003e34e800f051209dc327400f8776006434e801d045e0ff4007851f009a011c00181c5276a017c2e090970b0e41b426c843f00c2089c06985d7112a1c74211826b0b7a1ab41c8825d0a29003e1dd801900161a7400e831b045608bc000821500a6003c05f805f09da14240b481a8817f0004115831b0a86003470684d509e1014e94e87bf0c9d003e2a1800b22c602fc00780531c1a172c26a80ad0a8a242c0ba8617071e193432482351149003e005800f0296017c93e850926462c6c0ba838f047102fe12180be842b1a741dd80190b0e41b434e83fd045e085413580a887a305a46be43bb842200749da804110ee006434e822f041a0ff41dd83e902d2144a1ddceb302d23dfa00ec69d003905c60b883bb068a0b3c7eb43bb9f4a0c7c7dc42638a263aca0ddc31f1ddd067e1b1854b07a105c67f683bb1f9d007600e831b045608bc00083fd02e2067c0dd85c1212e41b426c88950e3a098c21f84230dfe083c256439188fe4e440014263a0ae09ac3ac41bb837600620cfc171063617dc131819f12590a6e7e88fef05ca3eca0b8c01907fa08bc14d858720da13641358895051202a407d8f03042605c214dc31b033a0074115822f000206ec14d83910486034a1c8c27722c50a6e327938f0512429c8b141bb80be486c7069057190a135400684f0803b204c117801d076a0f3486b93690dca06ea00ec00104560c6c03b80ad0032007400a8071256a04ec0bc93591909007618d822b000243342cb88951636007414486fb22c501de0bd8383033e01dc2948391053604ea28ac1b5037a2a5a289ceab05ca3a8a0dbc29d0ba201540db878c8a0716e40e8822d0ef61dfc33888210a061964929451184421a5a08ec11d167513ee2498b3882ff07840bf907489e34ad42a24097855221f2010c097004113a62a3802087bf0f7c01041b38366008226ed0b900411346726802083bf077c01044cd89ba00820c0c1810041088e1118020868f0d1c01043f787ee00820dbc1b7004112fe3c2802080fb01f40104091812200820a9c153004112ce85d80208887110c01044a58a5e0082140c28100410ba617480208297052c01044a3a50e0082250c7b900410c9619280208923227401043fb87f60082051c0a30041068e0d18020890b1654010447d90ba008223ac4f1004111ae27d802088d321b4010443b8876008222dc86f0041114623480208853194c01041e583ca0082207cda300410fe69cb802087df1e9c01043eba73600821eccc3700410f0e619802087570f6401043a3881e00821cccf3f00410e2647a80208707437c01043639e7a00820d0c1a100410d268e080208677471401043318ade)) (q (ReplayFast.packedGroup 6 0xcc410e81b7016602b4117873f075a11f402f85870462008c0308019103e09fa030c0a902c2018415b8dd28463429c967821d02f20e9c28241b78a1201da06fc17908ae0eac1b1836908f6114a05ec0df0a36000401f84e509aa17448b180bd063607bc1258fd2817b16240bc845f0179037e28d8001007e458c17384e509aa05e448780bc807f037c01f802904e204fe117801101a60834068829702d2058c0db938b10ce01ac1fc8e450a223c3206fc03f045e1744069820d03f6037c09f41b79d520b94762413fa2c608bc00882fb022e08c40df411783de0a5a06fc03f045e034c05782e70a3605e40598cb50ae6037c12183290756054422584e0807f017c09f806d022e08d40db83b5007e0f940df413f8a36017c96481b7245200fc09f80190052119c1768562827f017c199813e807f017c01f81b70516026c02f8019001e12bc16a80b3111e15d41d78439086e3e7a16ac01900be15cc08b823582c604fe106813e836f06dc04d8336836f03d41fe833705aa3ed207ac05f066e0c9425981ef036d00fe1e2803f01ea0f14964806b00220f1c04d824b1cd609cc11a43c5802212cc29a83c4878f004404d828b066d0ebe70b8e19068a38421a4c5d107de0a7212cc1ef04b1026e13e809a806700cc79b4111821e04444d943358dca0d440e6815f0fed0c7608483fa85c347ac29642b7859e3712140c35f07f20f6403991cc84b317449b5829c81ff0bdc8ce832901fd095e0109036847f08fc11e834883a70eac8b14175859205d20d1c1b5026902269ac922880bb16d4342402f805e0174044880c8343134426e8486831f0aa4612418b9fd63e0c3818ff88313193c1ee8056830b027412c83f682bb1b9407841538566069c09ac48f0d8a18f208fc6c506ae0f1a027c01b00220624027407d81a60dcc6ff404f845e00448cf8037037e06f404382e7170612a494d92c1174a30949da80d300222e0c1b984d9205e08e42eb85ed039637e46e586df0aee00ac32e92c10dce16dc3ef4037843a05e401b804f02a21efc0c581350341018e254801188ca095c00c808700c601f400882730345004608f801104e61d62008c11f00c601f405782a902f6095c00882790365004610e80730022067c423411f88ca018c03e80b30026087415484290706166c1cc81a3071e011c11781530a36047c18b81411b75054e057821d02f612f41d740b3850201044339193070501f6232869f04fa1a9c059820d040a09cc2fb80630552095c00c8465044a06741cc81a110ce0cd41c790b5056e077c03e40b384e6089405784650d3e00ac353827d00c60aa40bd8257003202cc28d827903a642d4268832b03424bf426b40b388ca1a7c015827d04ae0064059827903a502ce03192c7015a0894353827d0d3e1a9412b801908ca134426e81850b9e4b1418b815d24fa02ca07ac2a92326023c0ce801702a5018e139827d04ae0c741708b051662018c232825700320c741708b051662222c043818f043a120407a85a685c3095c170431d84ae0c720c1c0ad03050f362378e4285f70374132842880fb1b5c0da81bd00f907f690087ba835b1c7c0d682b280fb07f4227407b80fa0f8403d82fa81e303c470f8d6c878b0784233869d04650eee211915f07e20eec1a1831f1bc10eee6ea82cd1f9d03c607880ed1bc50ec637a85ef0de20e3490043a39fce400419f8dfe8723087414584a2866f3f4c7ed83451f51085e08b815b042d09061208036852f0a5c7be423183de08c2185c7ff2451093e78383451e1906ee15489b0822f045c12781bb1dd5090e00c80d10616058c77982e51e190576121816702d20572199c169042d098e022833684b710ec23a84e8809f012c02783628047008c77684b51b21008e011833f06a63baa032c0651df9093e1a282cf1ded09360d581b5221221d453a424381664ed4127816d1afe35e41728d7a821710f4149810f021506ee0dd8116846b222c0de83808453195c7c9417582ea08a47bb82cd1ef108a61a1833f1efd063e13e91628183063c1148ead067e3aca05dc0bb018108a60c78235059a3aaa10bc25b04c5008e0118d8c842b0a1c6138b9325b902f616281790b121efc2a2804b0179075e26a82c50a8a21fc88941d3837a06d424a8aca838b074c10a81c5067e37b20e9cff11fa60d0c6f241c5863e08520bacdaf1b5a0c7c6d8413f87da04fc16783451ef104fe7b8831f1ed903de36b82611b0903061e88dae8177059c0b68e96816f07740b48d8480570214060802b0a4202ec8af804b01ee092c05b40bb827e0b1405680ba827f03dc015808501e63f2a07bc02b010a14840608dd11bba37d41e2846d1bdd0306042802b018237446ee831f1bcd030606082cd067e3f52060cfe906863f2a042c02b010a03040ba80f7003203dc12b8457037e04fc1a180ed1c4504fe1108fd4806f0894173803681ef0894173840702ce03dc01bd21b09ca115c2238037025d03de75e83431d5d030601581c5010a03b4209822f1c5502ee0f780c0810b08bc6fa4037809e040441d9224806b12a488484570746467a015c02b006a00dc1178df5022608bc8024037806a00ac24c849c806b17ac01a86a309b100d69b483310bd60b0486c84070ed600d427e823309b200d4005812f04f2440201ac21d03c202ea015c085006a00dc07b813f03ae) (ReplayFast.packedGroup 6 0x940184033841a0012018c01100610096002820d003a005c0058005000e009402083d702c60342012c00702c612aa00ec2110009005e0058005002e00640f084a3079e084407a4017800a002c003815b02c60074109802500e248a400b4025842e00fc05684a3043a022200ece9f1eea3e2491482cf00e20a5a00bcea91d760d14762400b800a08340028045011e01bc201800b000e009400b84ef015a0b1c3da801d00660a6c7b292d91f1d00ce0028007063e09747c492d91ec1005e0128005008a023c03791930806005c0058007040247dc28d8349098200d4245813300663ac418f829a8067057c7be8f9b00663d3a01ac24b1d7607247ff4025a436002c0f084a324d900767be8fdb0e063f9200bc2050009002e00284150022011400391f705ce100c12084d104c6002c0c1801922e20f2c1a480bd003a04c413b806680170014022808f00de0b9c1319193080647dc20a8001000e115c108800b002e31cc0718c80802f111c11282e7121e0864097400b80020b9c120801100161ba42c6858f0cd6004401a8657006e402c37e901c8017347c64c8cdf1aca03e40ad8830800b001c00280110016163400b8241010206940df803b004a3cc40a583730bda195c7668f6b1fc2407c8e78df8804b00440df80251bd900ee0028011002e09040d28031844206fa00bc005044a0b9c0008017006217f40698077009a14a46a8803b07d500c60028017002206fc005803101a617c4021c657201500c60028017002206fc0a58060802f002c2c68599000a004400381a5002e013c0a58373205e17b411c829902c2372c0be8da90412495c0e381cf1b42051c3c485bf0d5a132a00bc1a5001616342cc80070bfa0584069817d0bea495c0188dfe8017001411280110002001c26c804301a60b0402681a502c2319425491d3219a02b41f5801700164d64225883a809f05846f6404d802206fc1108ded01ce39ea021c0050022136412081a5003206fc22b8025044237b2012c22101da3892002c0050bfa0714012804d1bca0d146e585fd038a010c28d85071bfe43348f48030809b044c1668fb51026400437e89111ffd010e05691d2804b00142fe81c5000217d40218113059a3ed46989001004a2282021c5fd038a17d40008de518ca37fc1a28dcb004a00c637e8dfc804b16342cc84e3258a1b4c28d83c904061374226813a800b00141258de4800b0004003824b1a623fc400290ef1d76228c00c80591fa6009480080310bda473c7b0403180b2200c04d8331015a0464170850e804b0004698801900b23f4c2e285e906e6026c19880ad023213fc22f81871fee06847108279000608b485e89f913e21b0c7ff4005800e08ec2f5904f26d2204c1608f6109de400473b82d1004a073c3c580cb0009009611d881320024da4056904f1ec243647da8031000e059445181cf09b61ffc3c48209052643842588002801300a42e84007800e3c1c0088009048e0094786804302963bf2021c0251e1a001c7838009048e10c40088caf1962010c6cd82ff00b63bcc17384131006115481786e91c1217b40428f1500a23b842818edc808700941088f0c804b001c7838009048e32bc65882e7004a3bf417283431de6366c8fb804508aa037c374890f04c63c5c26891630ba6054c18a9230804b001c7838009048e10c46578cb100ae102403883d721ae3c54964800d00860fac7048edd004a13147884009800e3c1c03280531e1a00446578cb1019a0b9c112841f0032366c0d2816d1dd2002476e82af009a426c0b9842f256a186c0cc8f1109a23c5478b867904c1002605c8019000e3c1c032841f034a013c77980cd0022017484d80091a8e089c7248e09214e07441bb40098032001c7838065083e0694066805d2136366c0298f0d059202e402a8167009e3bcc65687830f7a0ad4621842701da06f4004854f0ec2382438f81771c91017603280071e0e107c6cd80531e1a0b2405c8055003205b477481a5009e3bcc65682930562017478b87830dfa1ef415a84c3188502e600c80071e0e019420f8d9b034a0334092823080cb001c0318f0680a7001c7838011083a12a2003c0071de6013c02980071de6019405c85c501b23bf419f8d9b226a47dc0568f1704b2084c1b98ee90dfe3c6206cc0b900ca001c02c8ef2817301940038ef31e1a0b3418f8d9b1dfa47dc3b78f170dfa3c62032c007009e3bca003c0b9000e0edc240835300ca3c8c6cd40b9800e102c77e846d1e2a02e41db848108de3914349826503a902e60d480070842014e02981a8800f06a4240824f081a001c7868efd0bb6035433b80e918a63822003c481049e3c341db80b91c1212cc07780e50856366c7228205081a01ac06c8edd1dfa097c0038ee08173124c0744047808e4cd405c40e98902093c78683b7046a10c416482431b36017c01880e91c8a0ce478a85d90b65090e240824f081a3bf4236846f1e2a39140358f2a846b120412781a9081a3bf42378e450f2a11a48ad41a981e6366a029c4810352014c7798211049d06a62408efd00ca0c7c6158f0c809f1064208804e80af366c657840502263bcc02b81a9034a0062118c0ed1c11015e202824102263bca027cd9b01e63c1a01bc057201e19e480f4023866208740598001036e008c234804f006e034c030d02f0cae0a62011c0130002))) (q (q (ReplayFast.packedGroup 6 0xb6493c401784fa01740de805d06060dd402c86e700c202b400b81b9138620e44e54017815a0b0c00c830306ea01648148017069e19b2030c0590032060414e851b0c6606e458b8061205232d44fc86c513cd018613c81ec80bb002c161805900ba00640c086e700c20a7412c853d10aa42bc27c812d026e275461280e113fd018602c805d147a00640568a351a96214c81c8ff5264216ec4de405d860a016433b86e700ba018414e813300ca0334601895300a2311c1bf826910aa215c58b8bbf22ee239c3c882d70ee642bc360836907f60c9c14285270bba13e41d58109077201a4052816f1036039c04180950e91019602c8061053a04cc373809b0fca13e2030c1ab00ba0c1402c80ad00a209d4908871f07f6046c0a28b9f04f2198202ec059002206d49048acb00b702d408e40598016004410182bb0465009632b886504a619d45388025152d015e32b849b0c4e4c6418c910a80931f743aa903910ae195c82380490632324c56540498e161f6c412821f03da1d5442b87dd0f3e10c483f904724ce094c886848306320c845388a970ba202b40bd8019158620fc55182cb054500d614981270dae012408581b515ba04d401a8aec809306d40248ad7052604d41ab8adf0e3621243a9862706121b5c02b85b1156d015e18982770c9e3e42024c1ab036a0124365810f05261b5c09388ff053a4b1c13d9109049a0d547638a6b04d6193a024c6cb021e0a4c36b8127036a04f455a8787006b126c767822f1d7100ce32780491c09005606e8d83036a08a2005c00b0036002c1988277005206d412881ec8017002c13980150066002c00a83310ba206ac93588590eee065c096831b03020012005c00b006a0162005c00b006b032c00a4033855206ac1c0400b802a01949318033002a002c0cb81ab025a00d40f3833101fd00ce15480db04be00cc19882a90cc6031400a800b0ba20bdc0d580cf0d6e21643bb837d00ad016600a83310ba20aa48cf81ab0cae2c1c02bc1b1144100ce19882a90cc60e7406d800b0dea13dc1c68033233a0ca496e841b0bd209ac0ed88cf22b6074a019c2a904be036a00ac2a922c6005401981bd0032028c19885d100660aa42aa935d029100ce15489d5002a004419885d100ae092c2448b310c86028c5798b3b06b60cd401940578662174415480110016015c13980db1116025c73840578dca004402c86550d16015a02cc31b2001015e372833105521bd43dd83b124021aec0f382f1025a4a7c1f98033819a09d200ac3310ba21b941548015167213ec32b831b05ce40048138ffc802b00541bc82a9066217448cf81bd0b3a15540668220802b0de4154800b06621744295919f037a429c24992550b3a006401a935d0c4217f411082470162274425d861f077e10640f4400b8552458c19880330a36002c00a869d002a002c00881810c160cc42e882a90d1a083413980db00b2015c0758e8280b30aa4198851902aa0b8c169405786620aa423684711ae639b40b3816107fe38dc003837b23350056005801506360b9c02d81cb219e00cc19885d10552467c02c85550cae015a02cc05d00b23ff202ec2a90cae467a02dc3310ba240a406a84eb112a1bc416940158636002c019833105524bfc61790a7062e11e47df92c5227a433c91193672725002e00582a906620554188803300160054030831b0a560cc415483b3108e055416e86630ba2461c0a887bf065e0174123827f2532195402d8555037e015e0d8805680b71b5c154805a80c30c6c019800b002a0cc415481550cc6004418881810dae016e0d68fff01d63a1200ad0e908f1002e18d8015048e14ac29a846305524a4c1ff841900b609cc0c080db000e0584005405b8a5614d412384630832105c1ff803306621744154800700b60694098810923e604a418882b302c237f202dc033066217441548555037e06541ac9303001603cc73b401585ce0054188801900660cc4295820f03f2016c139827906361aa490087bb098e0d840c6405b841a035418d8518802b006415485390a6e14ac18b83fb06d20a94874811b075600541df8099055a0e4c106827301aa1cfc28c4015855200549aa826b0726016a019c06106620aa418d80cd0ae600ca030c06106360334019406586620d2a030c2a90662055416e82db05c6018403285d1019a0c6c17386e50745019619885eb00f5018618d82e7019a4ed40e2405d86620aa447e405b8a7214dc49f4059855206f40d584fa80af0aa451e89d5213a27aa01ac019055200d2029c35f07b206146604051837a0f02027c155000e00140668275026204dc513404d809a00a40ad804f026604c40da8a6f00ea04a45968cb5023e2c4a027c055036a02fa026c15500521bd413e804f009a09b406a8f05095201fc0c48289000d01360268006809f03740f98f12809b00a41d08ee702da08bc6cc8f0504220f3c77d80390832095c1e64043801e00aa020c5d1258e0a44558403d960a094c9608b3120522bca01dc2a901bd00d63289162806302340458026804b031421440238592008a00ecebf02d23e2a00bc9f113d2035c4fc400b87b63762002c033003a002c002800700623ef47c7820503f63d147b285bf007a005c01f8fdb09de02b496c880f1d8a1e2418590e1237d005e00b8005003a00940188011037e10240214031802e) (ReplayFast.packedGroup 6 0x48a042c04900f611f404b407b802e06f405f8065166209d42a7807b15e6041c05583e30f5e175203dc017037a019403d826b160901ee00b8253166101be949847d01ca429a024c065004b06d40de8ac1016a012401240418082458c03281790e16080c853929d1f7e426c91581010c7210bc05e4041808211f423c8fbf26fe0e0a020c1bd036a0102032c1b500f601bc03281bd00832b0c55180850d92010204ec1bd010b06d45618aa305961b9418486c903e20c6458b406f80f6458a032c36b014a01bc1c781bb258e01941888287073215ac04e80850cce0382037c0a500f606d40de806f04de02d2052c07b059201842e881bd00a30144996806e80c30b240bd836b0e16080c1c781bb00ca01841cc906301da031c3238cfa80f706f403d80a188fa40a404b407b802e09d40508055014a1af403d8291164101ee05c8017017e195c085807b0d0502e600b80a50d7a02fc32b8825105240cc3a9872b189e1b7458282c9259e04e411087f50e120bf495340a5802e02fc32b891d03c618845798ceb2632209c19183190dc1028600b80bf0cae0a8488688571056028435e821b1239028600b80bf0cae443442a87530dca058c382406180c20a52036c1e100d902460f080a2802f069c048835d036206ac00b89bd059200a2048c1ab01fd005e0bc821d0196064c0d581b1012203fc23b849306020e1432b80a1084a1794385929d263202f411086210592005c48e406d848e028a01ac06d014a039c05c400f801e00d200ac00f002901f6007807c8017002c0bf41138016075a07bc00f01ed043e007902e8217003c27d40d5801e0352084c00f09b1007e007801e820f003c13340ff801e06fa049c00b012502a600780a881f3002c28640f580160922079c00f05bd03be005890e80cf003c03340ed80160bd2075c00f045103a6007872681cf003c24b40e5801e4e4a03cc00f00f1038e00592da81c3002c6c440df801e0e2206ec00b09c10366007919e81af002c19d40c3801e002c06140d1801e4422067c00f0c9d03260078786817f003c59c40bd8016151205cc00f170502d60078ac88163003c06e40a5801e0baa051c00b046501b6315828280d7002c035806d0339028600781bf147a46c44f54057801e2cec59c80571661023e005808e8137003c8134099815a00fa04bc00f04fd02560078372811f14a41de819c8047003c011408b848e146a042c00f06e632e401f408384e217da040c50b000901fe125886280bf08bc02f407b8592088203bc00f0e7d01c68548c4280cb1c2c46d406186221182019c00f006501761bf866c803f080c00f405b801e0bea02cc0af088500f602a8a78802f1ad40504011815e0792007c27d001600f402c829d00ba005c0088061043a08cc02d8065003201c403b80cd196a003c059802b00f612fc0dd812d04d2229a03dc11f176d01de03b8bd7023e073418e8bb680ef12fc25081bb025a133c08f8bbe80e3019400c81ab0022016402e806100b600f414e811f04f201c2032c01100b20174030805b007a0a7400b902900ca28840c089eb0002026c28d835b196a2844362807513aa1be42644075801605e403a40658022016402e8061007a0a7400b81ab2052016c08f807100ee0334000806480ef40a403b8bbf02b20cd203bc00b05de0fec25081af021218bc5eb407195e62c541ad8cb5066a09d2032c00b196a05e458a8075176d0186032801700ba01bc8b181bb025a00f402c829d002201840c08a3d137a026c28d8b610fe240e48378e4f25de284435e86210622048412d4061802e01740379163037604b401e8059053a06d4565844100c22b0c066809b16c242bc42a925f04e62a5a032c01700ba01bc8b181bb025a0e3c01e8059053a004400c85750dca06d456584410622018456180cd099a021c1cd809b042a3f446e6803f10ce438c1054061839a0d44084840107a900f6056805d00b20b2401e86d700c209f4963811d0e3e458c0328019146a275423b8a1113d647e442190330d6e4a0c36e86df0dc601c4084810702a20d8c1d4832d0656053c064407184fa0174008801709a60e7c12592c10cba27fc3ef81e71eb90196008805d00b21c7c08e86d703562ccc58a855100c9018602c8011015a00f436b82c900ba005c030839117be2edc5eb8a210e3e050418b810f09a615447c283450699018602e801700e100f602e8017007a0184038c27d00df28840da8ab080c3002c01e801105920004056805d002e016410e839106d20fec1198bdf17ae288408d86c303562c840db80b307761a24351805e807b0b2400080ad00ba09f49638311050e458c0ec836907f601bc03081ab0079018602e84770aae27fa02ec059072a01840d881bd00320de402e80ad258e458c1f389e30aa21174361884324ba17cc81982fd13a20c340a781eb24ee0bda02ec1bd0302018402c81b1053a026c28d8071196a017203ac38f25b606ec1cc81430752067a02ec05d24f204b44298855037640e485789d10c6e1eda038c39522c6017409681ba80df0a1c18881e7072e1fd48ce4069801608cc162851a80c3018400b81bd0e4901861ca8069015a32d40a081bd019e0de4030406980160e5400b8059037a00645178a2706f211742a8884320660e940d8814113a60bbc3d189fc80cb043c1a684d3068a127c1858eb880bb)) (q (ReplayFast.packedGroup 6 0xf43648e9b00661b9474e4013802e001c002840f02190046003800506be0c3c21682870022006c003400d800e0bf4006801300370a2425b4013850e001c1af80051cae00465f581f510c1003600b8309000e00142078036800b00440068007002600140568031046e10d4272803e800b005c0098087003600440068005003a001c13a822f01a2007c1b78221086a376a00fc017003600340038005051206d453f920914dd004e16480cd000e001400680110062159c27b8287061e006c1af828926b242f48cd82b903ea0702008c00704ee006c3f98017001a001400e8007045e06d4279830914d90036006800707f20f640098011019a1d64888401184e2001a006c00707f2004c0089111001a00b2008c0110002001c1fc80fd07b201cc056805302ad0046003838b000a0004009812708a205ec144801d045e037413b84f304e20c24831807900850016003801f003600140bd83d90716004407c809f04e20382002c01f0036049c066801f0036008415580048043007c00d80ad024d006e00d8006803f001c00d8021004a0334010801f000e0c3c9ac90eb07f200c200fc021004a033401a800706be39640109359233600ec0238041004e007c01892230acd0106010806d004900ee13b8006806b001c1af8e59004200941f78277019a4d64023919b00da009e00b801d0d32019c0678e071ad605947074025800e0d7c28d84e509ce0c541a48e59004a02542b38030804b001c1af83151cb2146c2608099046e013a010c00706be00841588e5905924834056801d000a2224284843501a5008616480ad000e0d7c0108e59004a025408485ed10c222240024025810225e2010c315000d007600e82c9002e00840138275000e00941f78349003600d401d81b514da23fc53f403b86be0afc0184035800e008400d8027004a30fc106812706be00c414381f70381009600e82c9003a033400380250dea1acc019803524b6070201ac007004a00cc37a8021187e08142164033a58a00d2012c021000e0094018838700661e04146831303f60bca019c027000e00840128031003a164c36b82030512035a013c0cd00390096164801d8042001c1388277041a07ec108801d070e009487982f7051e15cc0568033004e1b5c96283c30866037a013c017000e0fbc1598509027e05c2012c017003a0814003801b0042009c05686ef011210b401a83ef004a00de0da8a6c806b1b5c0cc8365051204aa013c007004209c4108857303fa13dc17c803f008a137c35591f7002e0084125800704e203a410681fb003a0e1c178834127120844077818a803b005c003802104e200c405680e90162001c00d8089042208340138221003900ce00b8007003602b4044802104e20844102820d102a0fbc15e80e90162009c1598221200d00c602680170a49009e01080d0804b005c044802104ea0a4c18481110d921b5c74d82131d8208840684021804e001c012802105920fe41388346804b001c009802505d203340074025800e0f64041800707f2009401082c917ca00b61ec827107ed008600383f907b2050c013803108320082012c007004a00b418a8205006602b4140403387f210b40668866805b0094066800705d200941ec80130f2a0fe443381df04ee0c4c0678079014e00cc0b48e0e804b0094013c00701060f62012c00700260e2c07183f9011a4444012835f062a08148e38e570592055a012c00707b2004c3ca82770047001c17486d70026033c03c80a70346389a003c0250046009c1258087005a001c059803500ee018c2344035996a0dc42358141062e36bc1178964804b0094011c023004f03340034023805a001c0438001004e06f401a80b3004611a4047803b00ea148c03e4035837a009c0168007036a02b42e8803505fa0c241828aa315620e3c10a8116804f06f403b8001005a001c0da80a1016a0dbc01a82fd06120c145518ab106d6159436882870972479c3109357004e28fc3488a96806b001c0da80b5015a174437287b303fd00b600b8007037a02fc06680ad094d001e00b802d000e01040de8056805b001c8b18017006a001c13a8041037a036408e9029162a2bcc47f8629061200dc0164035800e11cc0039163008201dc01a403784420b2402a403586d244c40488179048e08bc28d80050756440402c40078082001c01b803500ee008c234851b048e01aa01ac065000e01040288049037a00d45fe4051806e001c020807700a2008c234808b019d019601b80070092008c032806b83660da425088ef0755019601b80230ba2001c02481b3025a0104067805104d201e2028c0410dae01dc22c9016809300dc02480230a35012601b8041048e01dc2344037837a06d4003803700822b0c24981b503da2b2c3149321109620ac3204037836a06f405a4007837a00dc0f08007008201242e88051013a01941238077014501961c7839906ce05ec000883f0eb203d2024c007036a2b0c0208acb0d8602d416492c706de088455883050e1220f4135882b204a145201bc025000f010410e8485097e008c28d8077016211a406b841d000e02a4668400781620db41d586f50ba2010403b81b508b6001c09980c901ca1b9401b404180ca01041b5804900f611ac23e806f07f60454042816b00d6008c11780a508b6030c06a80a901f5029637a85d100d6) (q (ReplayFast.packedGroup 5 0x3fc1108481258e001c00280ff0a664d3c51040038016001c00280090592000c37a838f013607842e880cd01fe028c24884930cae01dc09682e3054201847c18a35060e285a001c00d0006001c005800501fe124c04b842904ca003a001c005044e03fc00484310926004c7d98015047e000a00ac0711a8d004e0028227001210641ff841701e2378c7e88fef047a00bc001401182f6002a006c00700120b241a5400b800a005c003800b00120b2406685d104ea11dc4ea88a9053e27344e8812d069e01744e982950019002e00280190902091c00280ff0442002a006c0db00190026002800901fe0dbc1108011000a03fc02d92468023001407f822106de002a004c005000e002408485ed0bae043c04a801901fe0dbc32b8ffb1eb63ff404b820704221b9c03b82270c8e000c6ef82450055002600280ff04420dbc004800b800e001400b80ff0a662752004c005021e025407f836f031e10a4062800b00121b94007c6571ff5002e002817b0032078407f836f00020534282842500160dfc03f400b800e001407f82a71441001e0028007003200a4164800107f21404005400d800a005c07f80b12316273a003c00501fe00a4164822104e20642002c015000e00441fc800d0716038c00982c902ae040c0828be5019a0ba40bd8005081e02bc1128247001e48f4070809304da0d7c011401580260b24003801107f20034002840f002a09dc0cd4015800e0044174801305920a74006801d0dea0572009c00700220fe41ec817b001a0014207801d0002004c28d890b0a52005400d8099022605a400f84f300d1007e000817b01de018a00dc00700260034002840f0386025400a8087003a05a41078db8802b001c00882e900260a74002801d07b214a404381ef1af5004e043800700220fe41748005003a02b42848013002a361c07b822f0036030200ac013000e00441fc85090a1602b41c58005081e0074079801b007200543808255062a08bc0ba401b800e0044174800502120c5468a9342802b001c00883f90a120004043801d1bda05a4117822b00be13cc025833c8027001c00883f90a020004009800b801600b2009c01d010e08841b7800500c602ec1078dda8023005c0068007000a103c0da80d114de0c14008837f0dce088c41a90330cae1cb2008c00d0062001a006c00d000e03341898271000e021c002840f003a06d400a80eb016205a46da400d800e003417480110dae001400e80130036007c0b680b6803f001c002840f0345006e36b8007000a103c00e81a303b9004e1898006801b00340038011062606d400b8275000a004c00e8d77010e0b24003840f14da) (ReplayFast.packedGroup 1 0x1000a0062000c00b0022001c0018247000208bc00485d10a36023c0778099012a1b9410882388013002c0028003048e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31063 : (runProg 6 (evenMask 217) (s31063,get4 s31063 0) p31063).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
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
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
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
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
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
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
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
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [63] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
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
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 63] [12] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6201 := (m.poolC false [9, 39] [12] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6289 := (m.poolC false [10, 63] [12] 0 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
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
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6697 := (m.poolC false [54, 63] [12] 0 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6709 := (m.poolC false [58, 63] [12] 0 0 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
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
  intro h8 h16 h39 h60 h63 h64 h72 h76 h80 h84 h88 h103 h108 h124 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u39 Z2396 39) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s31063 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3738,(R Z7817 u64 64),(R u1 Z3 1)⟩,⟨(R u84 Z1025 84),(R Z4969 u76 76),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1847,Z5734,Z1847,Z1847⟩,⟨(R u60 Z2639 60),Z6887,(R u60 Z2639 60),(R u60 Z2639 60)⟩⟩,⟨⟨(R u8 Z146 8),(R Z4086 u76 76),(R u8 Z146 8),(R u8 Z146 8)⟩,⟨Z1254,Z5088,Z1254,Z1254⟩,⟨Z2030,(R Z6166 u64 64),Z2030,Z2030⟩,⟨(R (R Z2864 u24 24) u64 64),Z7168,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R u65 Z441 65),Z4314,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u60 Z1417 60),Z5220,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u108 Z2219 108),Z6548,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u60 Z3061 60),Z7372,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z671,Z4599,Z671,Z671⟩,⟨(R u29 Z1567 29),Z5459,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2475,Z6759,Z2475,Z2475⟩,⟨Z3493,Z7707,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3813,(R Z7852 u64 64),(R u65 Z30 65)⟩,⟨(R u93 Z1082 93),(R Z4991 u76 76),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u108 Z1864 108),Z5864,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨Z2734,(R Z7015 u64 64),Z2734,Z2734⟩⟩,⟨⟨(R u65 Z239 65),(R Z4115 u76 76),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1329,Z5113,Z1329,Z1329⟩,⟨Z2067,Z6256,Z2067,Z2067⟩,⟨Z2883,Z7248,Z2883,Z2883⟩⟩,⟨⟨Z505,Z4403,Z505,Z505⟩,⟨(R u29 Z1473 29),Z5247,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2298 45),(R Z6600 u64 64),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3205,Z7514,Z3205,Z3205⟩⟩,⟨⟨(R Z774 u80 80),Z4688,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u88 Z1650 88),Z5536,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2516 113),(R Z6805 u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3566,Z7735,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3868,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u88 Z1135 88),(R Z5014 u76 76),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1948,Z5988,Z1948,Z1948⟩,⟨Z2775,Z7064,Z2775,Z2775⟩⟩,⟨⟨Z298,Z4167,Z298,Z298⟩,⟨Z1359,Z5139,Z1359,Z1359⟩,⟨Z2136,Z6382,Z2136,Z2136⟩,⟨(R u60 Z2957 60),Z7280,(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨Z537,Z4496,Z537,Z537⟩,⟨(R u93 Z1495 93),Z5271,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2325 109),(R Z6672 u64 64),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R (R Z3313 u124 124) u127 127),(R Z7545 u64 64),(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨(R u16 Z796 16),(R Z4912 u76 76),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1749,Z5602,Z1749,Z1749⟩,⟨(R u113 Z2549 113),Z6842,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3642,(R Z7762 u64 64),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4052 u76 76),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u88 Z1181 88),(R Z5045 u76 76),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1969,Z6024,Z1969,Z1969⟩,⟨(R u39 Z2803 39),Z7124,(R u39 Z2803 39),(R u39 Z2803 39)⟩⟩,⟨⟨(R u8 Z354 8),Z4211,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1395,Z5176,Z1395,Z1395⟩,⟨(R u108 Z2175 108),(R Z6448 u64 64),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u60 Z3003 60),(R Z7331 u64 64),(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨(R u16 Z570 16),Z4534,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u93 Z1528 93),Z5305,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2359 109),(R Z6708 u64 64),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3359,(R Z7611 u64 64),Z3359,Z3359⟩⟩,⟨⟨(R Z959 u20 20),(R Z4933 u76 76),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R Z1817 u103 103),Z5666,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2589 49),Z6860,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3684,(R Z7793 u64 64),Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3758,Z7838,(R u1 Z18 1)⟩,⟨(R u84 Z1030 84),(R Z4974 u76 76),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1851,Z5741,Z1851,Z1851⟩,⟨(R u84 Z2670 84),(R Z6931 u64 64),(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨(R Z165 u20 20),(R Z4096 u76 76),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u93 Z1286 93),Z5092,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u39 (R u8 Z2034 8) 39),Z6192,(R u39 (R u8 Z2034 8) 39),(R u39 (R u8 Z2034 8) 39)⟩,⟨Z2868,Z7177,Z2868,Z2868⟩⟩,⟨⟨Z459,Z4347,Z459,Z459⟩,⟨(R u60 Z1429 60),Z5228,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u108 Z2224 108),(R Z6565 u64 64),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R (R u60 (R Z3078 u44 44) 60) u64 64),Z7383,(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩⟩,⟨⟨(R Z718 u80 80),Z4608,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1581 93),Z5489,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2494 49),Z6766,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3500,(R Z7711 u64 64),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z35,Z3828,Z35,Z35⟩,⟨Z1101,(R Z4996 u76 76),Z1101,Z1101⟩,⟨(R u109 Z1905 109),Z5956,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2749,Z7029,Z2749,Z2749⟩⟩,⟨⟨(R u8 Z262 8),Z4124,(R u8 Z262 8),(R u8 Z262 8)⟩,⟨Z1341,Z5120,Z1341,Z1341⟩,⟨(R (R Z2079 u72 72) u103 103),Z6284,(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨Z2887,(R Z7256 u64 64),Z2887,Z2887⟩⟩,⟨⟨(R Z509 u76 76),Z4427,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R (R u29 Z1483 29) u61 61),Z5253,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R (R (R u45 Z2312 45) u47 47) u61 61),Z6614,(R (R (R u45 Z2312 45) u47 47) u61 61),(R (R (R u45 Z2312 45) u47 47) u61 61)⟩,⟨(R u63 Z3229 63),Z7531,(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨(R u16 Z781 16),Z4703,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5554,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2520 113),(R Z6817 u64 64),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3589,(R Z7740 u64 64),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3876,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1146,(R Z5019 u76 76),Z1146,Z1146⟩,⟨Z1953,Z5996,Z1953,Z1953⟩,⟨Z2781,Z7084,Z2781,Z2781⟩⟩,⟨⟨(R u8 Z308 8),Z4174,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1368,Z5144,Z1368,Z1368⟩,⟨Z2156,Z6396,Z2156,Z2156⟩,⟨(R u60 Z2962 60),Z7285,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z555,Z4514,Z555,Z555⟩,⟨(R u93 Z1499 93),Z5278,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2330 45),Z6680,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3319,(R Z7560 u64 64),Z3319,Z3319⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4917 u76 76),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1759,Z5621,Z1759,Z1759⟩,⟨(R u113 Z2553 113),Z6846,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3651,Z7770,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4062 u76 76),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1200,Z5058,Z1200,Z1200⟩,⟨Z1974,Z6052,Z1974,Z1974⟩,⟨Z2820,(R Z7136 u64 64),Z2820,Z2820⟩⟩,⟨⟨(R u8 Z360 8),Z4227,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1402,Z5183,Z1402,Z1402⟩,⟨Z2180,Z6512,Z2180,Z2180⟩,⟨(R u60 Z3009 60),(R Z7352 u64 64),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R u16 Z577 16),Z4539,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u93 Z1532 93),Z5422,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2363 109),Z6720,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3410,(R Z7626 u64 64),Z3410,Z3410⟩⟩,⟨⟨(R u84 Z968 84),(R Z4954 u76 76),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1822,Z5698,Z1822,Z1822⟩,⟨(R u113 Z2603 113),Z6871,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3708,Z7803,Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3767,Z7844,(R u65 Z22 65)⟩,⟨(R u88 (R u84 Z1034 84) 88),(R Z4980 u76 76),(R u88 (R u84 Z1034 84) 88),(R u88 (R u84 Z1034 84) 88)⟩,⟨(R u108 Z1855 108),Z5759,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u49 Z2682 49),Z6992,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z194,(R Z4101 u76 76),Z194,Z194⟩,⟨Z1304,Z5097,Z1304,Z1304⟩,⟨(R u39 (R u8 Z2039 8) 39),Z6212,(R u39 (R u8 Z2039 8) 39),(R u39 (R u8 Z2039 8) 39)⟩,⟨Z2872,Z7207,Z2872,Z2872⟩⟩,⟨⟨Z478,Z4354,Z478,Z478⟩,⟨(R u84 Z1441 84),Z5233,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u108 Z2269 108),Z6578,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3158,(R Z7391 u64 64),Z3158,Z3158⟩⟩,⟨⟨Z722,Z4655,Z722,Z722⟩,⟨(R u93 Z1593 93),Z5516,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2508 113),Z6771,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3527,Z7724,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3837,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1119 u24 24),(R Z5002 u76 76),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1924,Z5964,Z1924,Z1924⟩,⟨Z2759,(R Z7036 u64 64),Z2759,Z2759⟩⟩,⟨⟨Z282,Z4146,Z282,Z282⟩,⟨Z1349,Z5127,Z1349,Z1349⟩,⟨Z2083,(R Z6292 u64 64),Z2083,Z2083⟩,⟨(R Z2916 u61 61),(R Z7264 u64 64),(R Z2916 u61 61),(R Z2916 u61 61)⟩⟩,⟨⟨Z519,Z4448,Z519,Z519⟩,⟨(R u93 Z1487 93),Z5259,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2316 109),(R Z6626 u64 64),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),Z7536,(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u16 (R u8 Z785 8) 16),Z4716,(R u16 (R u8 Z785 8) 16),(R u16 (R u8 Z785 8) 16)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5573,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2524 49),Z6833,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3614,Z7745,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3881,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1171 u24 24),(R Z5025 u76 76),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1960,Z6008,Z1960,Z1960⟩,⟨Z2785,Z7089,Z2785,Z2785⟩⟩,⟨⟨Z340,Z4183,Z340,Z340⟩,⟨Z1380,Z5152,Z1380,Z1380⟩,⟨(R Z2160 u44 44),Z6416,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨Z2991,(R Z7292 u64 64),Z2991,Z2991⟩⟩,⟨⟨(R Z559 u76 76),Z4519,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u29 Z1504 29),Z5283,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2335 45),(R Z6686 u64 64),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3331,Z7589,Z3331,Z3331⟩⟩,⟨⟨(R Z906 u20 20),(R Z4924 u76 76),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1763,Z5645,Z1763,Z1763⟩,⟨(R u113 Z2557 113),Z6851,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3671,Z7774,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4070 u76 76),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u88 (R u84 Z1232 84) 88),Z5062,(R u88 (R u84 Z1232 84) 88),(R u88 (R u84 Z1232 84) 88)⟩,⟨(R u39 Z1987 39),Z6096,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R (R Z2837 u103 103) u127 127),Z7148,(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨(R u16 (R u8 Z368 8) 16),Z4235,(R u16 (R u8 Z368 8) 16),(R u16 (R u8 Z368 8) 16)⟩,⟨Z1407,Z5210,Z1407,Z1407⟩,⟨Z2209,Z6524,Z2209,Z2209⟩,⟨(R (R Z3046 u124 124) u127 127),Z7357,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4555,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1536 93),Z5438,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2412 109),Z6746,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3427,Z7691,Z3427,Z3427⟩⟩,⟨⟨Z980,(R Z4959 u76 76),Z980,Z980⟩,⟨Z1830,Z5712,Z1830,Z1830⟩,⟨(R u113 Z2613 113),Z6875,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3718,(R Z7807 u64 64),Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3793,(R Z7848 u64 64),(R u65 Z26 65)⟩,⟨(R u29 Z1044 29),(R Z4985 u76 76),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u108 Z1859 108),Z5809,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u113 Z2714 113),Z7003,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4106 u76 76),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1322,Z5105,Z1322,Z1322⟩,⟨(R u8 Z2045 8),(R Z6230 u64 64),(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨Z2878,Z7243,Z2878,Z2878⟩⟩,⟨⟨Z495,Z4364,Z495,Z495⟩,⟨(R u29 Z1468 29),Z5240,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R (R u108 (R Z2291 u76 76) 108) u124 124),Z6588,(R (R u108 (R Z2291 u76 76) 108) u124 124),(R (R u108 (R Z2291 u76 76) 108) u124 124)⟩,⟨(R (R Z3182 u61 61) u64 64),(R Z7397 u64 64),(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨Z767,Z4675,Z767,Z767⟩,⟨(R u88 Z1637 88),Z5527,(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨(R u113 Z2512 113),Z6777,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3538,(R Z7729 u64 64),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3860,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1128,(R Z5007 u76 76),Z1128,Z1128⟩,⟨Z1943,Z5976,Z1943,Z1943⟩,⟨Z2769,Z7054,Z2769,Z2769⟩⟩,⟨⟨(R Z294 u72 72),Z4152,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1355,Z5132,Z1355,Z1355⟩,⟨(R u109 Z2116 109),Z6369,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u113 Z2933 113),Z7269,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z533,Z4470,Z533,Z533⟩,⟨(R u93 Z1491 93),Z5264,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2321 109),Z6660,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3306,Z7541,Z3306,Z3306⟩⟩,⟨⟨(R u16 (R u8 Z791 8) 16),(R Z4908 u76 76),(R u16 (R u8 Z791 8) 16),(R u16 (R u8 Z791 8) 16)⟩,⟨Z1723,Z5593,Z1723,Z1723⟩,⟨(R u49 Z2529 49),Z6837,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3632,Z7756,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3885,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u88 Z1177 88),(R Z5038 u76 76),(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z1965,Z6016,Z1965,Z1965⟩,⟨(R u63 Z2796 63),Z7096,(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4199,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1385,Z5159,Z1385,Z1385⟩,⟨(R u108 Z2166 108),Z6436,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R Z2996 u124 124),Z7314,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R Z563 u76 76),Z4528,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u29 Z1508 29),Z5298,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2339 45),(R Z6697 u64 64),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3341,Z7607,Z3341,Z3341⟩⟩,⟨⟨(R u84 Z923 84),(R Z4928 u76 76),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R Z1812 u103 103),Z5657,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2576 49),(R Z6855 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3677,Z7785,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4079 u76 76),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u88 (R u84 Z1240 84) 88),Z5067,(R u88 (R u84 Z1240 84) 88),(R u88 (R u84 Z1240 84) 88)⟩,⟨(R (R u39 Z1999 39) u47 47),Z6148,(R (R u39 Z1999 39) u47 47),(R (R u39 Z1999 39) u47 47)⟩,⟨Z2841,Z7158,Z2841,Z2841⟩⟩,⟨⟨(R u1 Z408 1),Z4240,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1411,Z5215,Z1411,Z1411⟩,⟨(R (R Z2214 u44 44) u47 47),Z6536,(R (R Z2214 u44 44) u47 47),(R (R Z2214 u44 44) u47 47)⟩,⟨(R (R Z3050 u124 124) u127 127),Z7365,(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4572,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5454,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u108 Z2466 108),Z6754,(R u108 Z2466 108),(R u108 Z2466 108)⟩,⟨Z3467,Z7699,Z3467,Z3467⟩⟩,⟨⟨(R u88 (R u84 Z1020 84) 88),(R Z4964 u76 76),(R u88 (R u84 Z1020 84) 88),(R u88 (R u84 Z1020 84) 88)⟩,⟨(R Z1839 u44 44),Z5720,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u113 Z2617 113),(R Z6880 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3724,Z7812,Z3724,Z3724⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3739,Z7835,(R u1 Z5 1)⟩,⟨(R u88 (R u84 Z1026 84) 88),(R Z4970 u76 76),(R u88 (R u84 Z1026 84) 88),(R u88 (R u84 Z1026 84) 88)⟩,⟨Z1848,Z5736,Z1848,Z1848⟩,⟨(R u60 Z2645 60),Z6896,(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨(R u8 Z152 8),(R Z4087 u76 76),(R u8 Z152 8),(R u8 Z152 8)⟩,⟨(R u29 Z1255 29),Z5089,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u39 Z2031 39),(R Z6168 u64 64),(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R (R Z2865 u24 24) u64 64),(R Z7169 u64 64),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R u65 Z446 65),Z4326,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u60 Z1420 60),Z5223,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u108 Z2220 108),Z6550,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨(R u60 Z3067 60),Z7373,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R u16 Z682 16),Z4603,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5460,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u108 Z2478 108),Z6760,(R u108 Z2478 108),(R u108 Z2478 108)⟩,⟨Z3495,Z7708,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3823,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u93 Z1088 93),(R Z4992 u76 76),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1867,Z5874,Z1867,Z1867⟩,⟨Z2737,Z7022,Z2737,Z2737⟩⟩,⟨⟨Z244,(R Z4116 u76 76),Z244,Z244⟩,⟨Z1330,Z5116,Z1330,Z1330⟩,⟨Z2068,Z6260,Z2068,Z2068⟩,⟨(R u88 Z2884 88),Z7249,(R u88 Z2884 88),(R u88 Z2884 88)⟩⟩,⟨⟨(R Z506 u76 76),Z4408,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u29 Z1474 29),Z5248,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2299 45),Z6608,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3207,Z7522,Z3207,Z3207⟩⟩,⟨⟨Z776,Z4695,Z776,Z776⟩,⟨(R Z1655 u80 80),Z5537,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2517 113),Z6809,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3572,Z7736,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3873,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u88 Z1137 88),(R Z5015 u76 76),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1949,Z5990,Z1949,Z1949⟩,⟨Z2776,Z7066,Z2776,Z2776⟩⟩,⟨⟨(R Z299 u72 72),Z4170,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1360,Z5141,Z1360,Z1360⟩,⟨Z2144,Z6384,Z2144,Z2144⟩,⟨(R u60 Z2958 60),Z7281,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z550,Z4498,Z550,Z550⟩,⟨(R u93 Z1496 93),Z5272,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2326 109),Z6674,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3314 u127 127),Z7552,(R Z3314 u127 127),(R Z3314 u127 127)⟩⟩,⟨⟨(R u16 (R u8 Z797 8) 16),(R Z4914 u76 76),(R u16 (R u8 Z797 8) 16),(R u16 (R u8 Z797 8) 16)⟩,⟨Z1750,Z5603,Z1750,Z1750⟩,⟨(R u113 Z2550 113),Z6843,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3644,(R Z7765 u64 64),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4054 u76 76),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u88 Z1182 88),(R Z5047 u76 76),(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨Z1971,(R Z6025 u64 64),Z1971,Z1971⟩,⟨(R u63 (R u39 Z2804 39) 63),Z7126,(R u63 (R u39 Z2804 39) 63),(R u63 (R u39 Z2804 39) 63)⟩⟩,⟨⟨(R u16 (R u8 Z355 8) 16),Z4212,(R u16 (R u8 Z355 8) 16),(R u16 (R u8 Z355 8) 16)⟩,⟨Z1396,Z5178,Z1396,Z1396⟩,⟨(R u108 Z2176 108),Z6496,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u63 (R u60 Z3004 60) 63),Z7345,(R u63 (R u60 Z3004 60) 63),(R u63 (R u60 Z3004 60) 63)⟩⟩,⟨⟨(R u16 Z571 16),Z4535,(R u16 Z571 16),(R u16 Z571 16)⟩,⟨(R u93 Z1529 93),Z5308,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2360 109),(R Z6709 u64 64),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3366,Z7618,Z3366,Z3366⟩⟩,⟨⟨(R Z960 u20 20),(R Z4935 u76 76),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1818,Z5670,Z1818,Z1818⟩,⟨(R u49 Z2590 49),Z6861,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3686,Z7794,Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3759,(R Z7839 u64 64),(R u65 Z19 65)⟩,⟨(R u84 Z1031 84),(R Z4975 u76 76),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R u108 Z1852 108),Z5743,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u84 Z2673 84),Z6951,(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨(R u84 Z177 84),(R Z4098 u76 76),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u93 Z1287 93),Z5093,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u39 Z2036 39),Z6200,(R u39 Z2036 39),(R u39 Z2036 39)⟩,⟨Z2869,Z7183,Z2869,Z2869⟩⟩,⟨⟨Z471,Z4350,Z471,Z471⟩,⟨(R u60 Z1432 60),Z5229,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u108 Z2225 108),(R Z6566 u64 64),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7386,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R Z719 u80 80),Z4615,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1582 93),Z5494,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2505 49),Z6768,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3503,Z7719,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3829,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1102,(R Z4997 u76 76),Z1102,Z1102⟩,⟨(R u109 Z1906 109),Z5958,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2750,(R Z7030 u64 64),Z2750,Z2750⟩⟩,⟨⟨(R u8 Z263 8),Z4130,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1343,Z5122,Z1343,Z1343⟩,⟨(R (R Z2080 u72 72) u103 103),Z6288,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨Z2893,Z7257,Z2893,Z2893⟩⟩,⟨⟨(R Z511 u76 76),Z4431,(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R u93 Z1484 93),Z5254,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2313 109),Z6616,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),Z7533,(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u16 (R u8 Z782 8) 16),Z4704,(R u16 (R u8 Z782 8) 16),(R u16 (R u8 Z782 8) 16)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5567,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2521 113),Z6829,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3591,Z7742,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3877,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1148,(R Z5022 u76 76),Z1148,Z1148⟩,⟨Z1954,Z5998,Z1954,Z1954⟩,⟨Z2782,Z7085,Z2782,Z2782⟩⟩,⟨⟨(R u39 (R u8 Z309 8) 39),Z4175,(R u39 (R u8 Z309 8) 39),(R u39 (R u8 Z309 8) 39)⟩,⟨Z1369,Z5146,Z1369,Z1369⟩,⟨(R Z2157 u44 44),(R Z6400 u64 64),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z2965,(R Z7286 u64 64),Z2965,Z2965⟩⟩,⟨⟨Z556,Z4515,Z556,Z556⟩,⟨Z1500,Z5279,Z1500,Z1500⟩,⟨(R u45 Z2331 45),Z6681,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3320,(R Z7566 u64 64),Z3320,Z3320⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4919 u76 76),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1760,Z5623,Z1760,Z1760⟩,⟨(R u113 Z2554 113),(R Z6847 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3653,Z7771,Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4064 u76 76),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u88 (R u84 Z1228 84) 88),Z5059,(R u88 (R u84 Z1228 84) 88),(R u88 (R u84 Z1228 84) 88)⟩,⟨Z1976,Z6060,Z1976,Z1976⟩,⟨(R (R Z2834 u103 103) u127 127),Z7137,(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨(R u16 (R u8 Z362 8) 16),Z4228,(R u16 (R u8 Z362 8) 16),(R u16 (R u8 Z362 8) 16)⟩,⟨Z1403,Z5185,Z1403,Z1403⟩,⟨Z2182,Z6514,Z2182,Z2182⟩,⟨(R u63 Z3012 63),Z7353,(R u63 Z3012 63),(R u63 Z3012 63)⟩⟩,⟨⟨Z579,Z4546,Z579,Z579⟩,⟨(R u93 Z1533 93),Z5426,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2364 109),Z6726,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3413,(R Z7629 u64 64),Z3413,Z3413⟩⟩,⟨⟨(R u84 Z970 84),(R Z4955 u76 76),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1824,Z5700,Z1824,Z1824⟩,⟨(R u113 Z2604 113),Z6872,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3710,Z7804,Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3769,(R Z7845 u64 64),(R u65 Z23 65)⟩,⟨(R u84 Z1035 84),(R Z4981 u76 76),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1856,Z5770,Z1856,Z1856⟩,⟨(R u49 Z2694 49),Z6999,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4102 u76 76),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1307,Z5098,Z1307,Z1307⟩,⟨(R u39 (R u8 Z2040 8) 39),Z6214,(R u39 (R u8 Z2040 8) 39),(R u39 (R u8 Z2040 8) 39)⟩,⟨(R u88 Z2873 88),Z7238,(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨Z483,Z4355,Z483,Z483⟩,⟨(R u84 Z1444 84),Z5235,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u108 Z2270 108),Z6580,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R (R Z3179 u61 61) u64 64),Z7393,(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩,⟨⟨Z724,Z4656,Z724,Z724⟩,⟨(R Z1604 u127 127),Z5521,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u113 Z2509 113),Z6774,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3528,Z7725,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3854,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u88 Z1124 88),(R Z5003 u76 76),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1936,Z5966,Z1936,Z1936⟩,⟨Z2762,Z7039,Z2762,Z2762⟩⟩,⟨⟨Z290,Z4147,Z290,Z290⟩,⟨Z1350,Z5128,Z1350,Z1350⟩,⟨(R u45 Z2084 45),Z6360,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u113 Z2921 113),Z7266,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z522,Z4451,Z522,Z522⟩,⟨(R u93 Z1488 93),Z5261,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2317 109),(R Z6628 u64 64),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u63 (R (R Z3237 u47 47) u61 61) 63),Z7537,(R u63 (R (R Z3237 u47 47) u61 61) 63),(R u63 (R (R Z3237 u47 47) u61 61) 63)⟩⟩,⟨⟨(R u16 (R u8 Z786 8) 16),(R Z4904 u76 76),(R u16 (R u8 Z786 8) 16),(R u16 (R u8 Z786 8) 16)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5577,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2525 49),Z6834,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3615,Z7746,Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z87,Z3882,Z87,Z87⟩,⟨(R Z1172 u24 24),(R Z5027 u76 76),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1961,Z6010,Z1961,Z1961⟩,⟨Z2786,Z7091,Z2786,Z2786⟩⟩,⟨⟨Z343,Z4194,Z343,Z343⟩,⟨Z1382,Z5153,Z1382,Z1382⟩,⟨(R Z2162 u44 44),Z6420,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R Z2993 u124 124),Z7309,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R Z560 u76 76),Z4525,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u29 Z1505 29),Z5293,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2336 45),(R Z6688 u64 64),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3333,(R Z7596 u64 64),Z3333,Z3333⟩⟩,⟨⟨(R Z907 u20 20),(R Z4925 u76 76),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1765,Z5648,Z1765,Z1765⟩,⟨(R u113 Z2558 113),Z6852,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3672,(R Z7775 u64 64),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4071 u76 76),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u88 (R u84 Z1234 84) 88),Z5063,(R u88 (R u84 Z1234 84) 88),(R u88 (R u84 Z1234 84) 88)⟩,⟨(R u39 Z1989 39),(R Z6098 u64 64),(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R (R Z2838 u103 103) u127 127),Z7149,(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨(R u16 (R u8 Z371 8) 16),Z4236,(R u16 (R u8 Z371 8) 16),(R u16 (R u8 Z371 8) 16)⟩,⟨Z1408,Z5211,Z1408,Z1408⟩,⟨(R (R Z2210 u44 44) u47 47),Z6528,(R (R Z2210 u44 44) u47 47),(R (R Z2210 u44 44) u47 47)⟩,⟨(R (R Z3047 u124 124) u127 127),(R Z7361 u64 64),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4563,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1553,Z5439,Z1553,Z1553⟩,⟨(R u109 Z2421 109),(R Z6747 u64 64),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3434,Z7694,Z3434,Z3434⟩⟩,⟨⟨Z988,(R Z4960 u76 76),Z988,Z988⟩,⟨Z1831,Z5713,Z1831,Z1831⟩,⟨(R u113 Z2614 113),Z6876,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3719,Z7809,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3794,Z7849,(R u65 Z27 65)⟩,⟨(R u29 Z1057 29),(R Z4986 u76 76),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1860,Z5839,Z1860,Z1860⟩,⟨(R u113 Z2719 113),(R Z7008 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4107 u76 76),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1323,Z5109,Z1323,Z1323⟩,⟨(R u8 Z2046 8),(R Z6232 u64 64),(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨(R u88 Z2879 88),Z7245,(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨Z502,Z4375,Z502,Z502⟩,⟨(R u29 Z1469 29),Z5242,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R (R u108 (R Z2292 u76 76) 108) u124 124),Z6592,(R (R u108 (R Z2292 u76 76) 108) u124 124),(R (R u108 (R Z2292 u76 76) 108) u124 124)⟩,⟨(R Z3183 u61 61),Z7492,(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨(R Z771 u80 80),Z4676,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u88 Z1641 88),Z5528,(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨(R u113 Z2513 113),(R Z6778 u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3540,(R Z7731 u64 64),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3861,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1131,(R Z5008 u76 76),Z1131,Z1131⟩,⟨Z1945,Z5978,Z1945,Z1945⟩,⟨Z2771,Z7055,Z2771,Z2771⟩⟩,⟨⟨(R Z295 u72 72),Z4155,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1356,Z5133,Z1356,Z1356⟩,⟨(R u109 Z2121 109),Z6370,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u113 Z2934 113),(R Z7271 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z534,Z4471,Z534,Z534⟩,⟨(R u93 Z1492 93),Z5266,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2322 109),Z6664,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3310,Z7542,Z3310,Z3310⟩⟩,⟨⟨(R u16 (R u8 Z792 8) 16),(R Z4909 u76 76),(R u16 (R u8 Z792 8) 16),(R u16 (R u8 Z792 8) 16)⟩,⟨Z1726,Z5598,Z1726,Z1726⟩,⟨(R u49 Z2530 49),(R Z6838 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3633,Z7757,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3886,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u88 Z1178 88),(R Z5040 u76 76),(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨Z1966,Z6018,Z1966,Z1966⟩,⟨(R u39 Z2797 39),Z7105,(R u39 Z2797 39),(R u39 Z2797 39)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z4200,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1389,Z5161,Z1389,Z1389⟩,⟨Z2171,Z6440,Z2171,Z2171⟩,⟨(R Z2998 u124 124),Z7318,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u16 Z566 16),Z4530,(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R u29 Z1509 29),Z5299,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2356 109),(R Z6700 u64 64),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3351,Z7608,Z3351,Z3351⟩⟩,⟨⟨Z934,(R Z4930 u76 76),Z934,Z934⟩,⟨(R Z1813 u103 103),Z5658,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2578 49),Z6857,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3680,(R Z7786 u64 64),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4080 u76 76),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u88 Z1242 88),Z5068,(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨(R u39 Z2000 39),Z6150,(R u39 Z2000 39),(R u39 Z2000 39)⟩,⟨Z2843,(R Z7162 u64 64),Z2843,Z2843⟩⟩,⟨⟨Z429,Z4246,Z429,Z429⟩,⟨Z1412,Z5216,Z1412,Z1412⟩,⟨(R Z2215 u47 47),Z6538,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R Z3051 u127 127),Z7368,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4583,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1564 29),Z5455,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u108 Z2467 108),Z6755,(R u108 Z2467 108),(R u108 Z2467 108)⟩,⟨Z3488,Z7703,Z3488,Z3488⟩⟩,⟨⟨(R u88 (R u84 Z1021 84) 88),(R Z4966 u76 76),(R u88 (R u84 Z1021 84) 88),(R u88 (R u84 Z1021 84) 88)⟩,⟨(R Z1840 u44 44),Z5721,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨Z2626,Z6881,Z2626,Z2626⟩,⟨Z3733,Z7813,Z3733,Z3733⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3741,(R Z7836 u64 64),(R u1 Z9 1)⟩,⟨(R u88 (R u84 Z1027 84) 88),(R Z4972 u76 76),(R u88 (R u84 Z1027 84) 88),(R u88 (R u84 Z1027 84) 88)⟩,⟨(R u108 Z1849 108),Z5738,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R Z2651 u20 20),Z6912,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨(R u8 Z154 8),(R Z4094 u76 76),(R u8 Z154 8),(R u8 Z154 8)⟩,⟨(R u29 Z1266 29),Z5090,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u39 Z2032 39),Z6170,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R (R Z2866 u24 24) u64 64),(R Z7171 u64 64),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R u65 Z447 65),Z4331,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u60 Z1423 60),Z5224,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u108 Z2222 108),Z6552,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨(R (R u60 (R Z3075 u44 44) 60) u64 64),Z7375,(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩⟩,⟨⟨Z696,Z4604,Z696,Z696⟩,⟨(R u63 (R u29 Z1569 29) 63),Z5462,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R Z2485 u80 80),Z6761,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3496,Z7709,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3826,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1091,(R Z4993 u76 76),Z1091,Z1091⟩,⟨Z1871,(R Z5950 u64 64),Z1871,Z1871⟩,⟨Z2743,(R Z7026 u64 64),Z2743,Z2743⟩⟩,⟨⟨Z247,Z4122,Z247,Z247⟩,⟨Z1336,Z5117,Z1336,Z1336⟩,⟨Z2070,Z6272,Z2070,Z2070⟩,⟨(R u88 Z2885 88),Z7251,(R u88 Z2885 88),(R u88 Z2885 88)⟩⟩,⟨⟨(R Z507 u76 76),Z4414,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u29 Z1475 29),Z5251,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2301 45),Z6610,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3208,Z7523,Z3208,Z3208⟩⟩,⟨⟨(R u16 Z778 16),Z4696,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1659,Z5538,Z1659,Z1659⟩,⟨(R u113 Z2518 113),Z6810,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3575,Z7738,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3874,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1139,(R Z5016 u76 76),Z1139,Z1139⟩,⟨Z1950,Z5992,Z1950,Z1950⟩,⟨Z2777,(R Z7067 u64 64),Z2777,Z2777⟩⟩,⟨⟨Z300,Z4171,Z300,Z300⟩,⟨Z1362,Z5142,Z1362,Z1362⟩,⟨Z2145,Z6388,Z2145,Z2145⟩,⟨(R u60 Z2959 60),(R Z7282 u64 64),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z551,Z4506,Z551,Z551⟩,⟨(R u93 Z1497 93),Z5273,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2328 109),Z6676,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R (R Z3315 u124 124) u127 127),(R Z7556 u64 64),(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4915 u76 76),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1752,Z5604,Z1752,Z1752⟩,⟨(R u113 Z2551 113),Z6844,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3647,(R Z7767 u64 64),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4055 u76 76),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u88 Z1184 88),(R Z5049 u76 76),(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z1972,(R Z6026 u64 64),Z1972,Z1972⟩,⟨(R u63 (R u39 Z2807 39) 63),(R Z7127 u64 64),(R u63 (R u39 Z2807 39) 63),(R u63 (R u39 Z2807 39) 63)⟩⟩,⟨⟨(R u8 Z357 8),Z4215,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1400,Z5179,Z1400,Z1400⟩,⟨(R u108 Z2177 108),Z6500,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u63 (R u60 Z3005 60) 63),Z7349,(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨Z573,Z4536,Z573,Z573⟩,⟨(R u93 Z1530 93),Z5419,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2361 109),(R Z6710 u64 64),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3392,(R Z7622 u64 64),Z3392,Z3392⟩⟩,⟨⟨Z962,(R Z4952 u76 76),Z962,Z962⟩,⟨Z1819,Z5675,Z1819,Z1819⟩,⟨(R u49 Z2591 49),(R Z6862 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3688,(R Z7795 u64 64),Z3688,Z3688⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3762,(R Z7841 u64 64),(R u65 Z20 65)⟩,⟨(R u88 (R u84 Z1032 84) 88),(R Z4977 u76 76),(R u88 (R u84 Z1032 84) 88),(R u88 (R u84 Z1032 84) 88)⟩,⟨(R u108 Z1853 108),Z5745,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R Z2675 u124 124),Z6984,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u84 Z183 84),(R Z4099 u76 76),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u93 Z1292 93),Z5095,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u39 (R u8 Z2037 8) 39),Z6201,(R u39 (R u8 Z2037 8) 39),(R u39 (R u8 Z2037 8) 39)⟩,⟨(R u88 Z2870 88),(R Z7187 u64 64),(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨Z472,Z4351,Z472,Z472⟩,⟨(R Z1434 u20 20),Z5230,(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨Z2235,(R Z6568 u64 64),Z2235,Z2235⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7387 u64 64),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z720 u80 80),Z4616,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1590 93),Z5499,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2506 113),Z6769,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3505,Z7721,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3830,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1114,(R Z4998 u76 76),Z1114,Z1114⟩,⟨(R u109 Z1917 109),Z5960,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2754,Z7032,Z2754,Z2754⟩⟩,⟨⟨Z267,Z4131,Z267,Z267⟩,⟨Z1345,Z5123,Z1345,Z1345⟩,⟨(R (R Z2081 u72 72) u103 103),(R Z6289 u64 64),(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨(R u49 Z2895 49),Z7259,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z512,Z4432,Z512,Z512⟩,⟨(R u93 Z1485 93),Z5256,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2314 109),Z6620,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7534,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u16 Z783 16),Z4714,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5568,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2522,Z6830,Z2522,Z2522⟩,⟨Z3596,Z7743,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3879,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1161,(R Z5023 u76 76),Z1161,Z1161⟩,⟨Z1956,Z6000,Z1956,Z1956⟩,⟨Z2783,Z7086,Z2783,Z2783⟩⟩,⟨⟨(R u39 (R u8 Z310 8) 39),Z4176,(R u39 (R u8 Z310 8) 39),(R u39 (R u8 Z310 8) 39)⟩,⟨Z1370,Z5150,Z1370,Z1370⟩,⟨(R Z2158 u44 44),Z6408,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z2978,(R Z7289 u64 64),Z2978,Z2978⟩⟩,⟨⟨Z557,Z4516,Z557,Z557⟩,⟨(R u29 Z1501 29),Z5280,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2332 45),Z6682,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3325,Z7580,Z3325,Z3325⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4922 u76 76),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1761,Z5636,Z1761,Z1761⟩,⟨(R u113 Z2555 113),Z6848,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3654,Z7772,Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4066 u76 76),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u88 Z1229 88),Z5060,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨(R u39 Z1983 39),Z6080,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R Z2835 u127 127),(R Z7144 u64 64),(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R u16 (R u8 Z364 8) 16),Z4231,(R u16 (R u8 Z364 8) 16),(R u16 (R u8 Z364 8) 16)⟩,⟨Z1404,Z5188,Z1404,Z1404⟩,⟨Z2187,Z6516,Z2187,Z2187⟩,⟨(R u63 Z3018 63),Z7354,(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨(R u16 Z582 16),Z4547,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u93 Z1534 93),Z5432,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2365 109),Z6729,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3417,Z7688,Z3417,Z3417⟩⟩,⟨⟨(R u84 Z972 84),(R Z4956 u76 76),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1825,Z5708,Z1825,Z1825⟩,⟨(R u113 Z2605 113),(R Z6873 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3712,Z7805,Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3773,Z7846,(R u65 Z24 65)⟩,⟨(R u84 Z1039 84),(R Z4982 u76 76),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1857,Z5802,Z1857,Z1857⟩,⟨(R u113 Z2708 113),(R Z7000 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z218,(R Z4103 u76 76),Z218,Z218⟩,⟨Z1309,Z5100,Z1309,Z1309⟩,⟨(R u8 Z2043 8),Z6224,(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨(R u88 Z2875 88),Z7239,(R u88 Z2875 88),(R u88 Z2875 88)⟩⟩,⟨⟨Z491,Z4356,Z491,Z491⟩,⟨(R u84 Z1450 84),Z5236,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u108 Z2273 108),Z6582,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R (R Z3180 u61 61) u64 64),(R Z7394 u64 64),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨(R u16 Z729 16),Z4667,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1606,Z5523,Z1606,Z1606⟩,⟨(R u113 Z2510 113),Z6775,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3530,(R Z7726 u64 64),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3858,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u88 Z1125 88),(R Z5005 u76 76),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1937,Z5968,Z1937,Z1937⟩,⟨Z2763,Z7047,Z2763,Z2763⟩⟩,⟨⟨Z291,Z4148,Z291,Z291⟩,⟨Z1353,Z5129,Z1353,Z1353⟩,⟨(R u45 Z2095 45),Z6362,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R u113 Z2927 113),Z7267,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z525,Z4452,Z525,Z525⟩,⟨(R u93 Z1489 93),Z5262,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2319 109),Z6654,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3304,(R Z7538 u64 64),Z3304,Z3304⟩⟩,⟨⟨(R u16 (R u8 Z788 8) 16),(R Z4906 u76 76),(R u16 (R u8 Z788 8) 16),(R u16 (R u8 Z788 8) 16)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5579,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2526 49),Z6835,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3619,(R Z7747 u64 64),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z88,Z3883,Z88,Z88⟩,⟨(R Z1173 u24 24),(R Z5036 u76 76),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1962,Z6012,Z1962,Z1962⟩,⟨Z2787,Z7092,Z2787,Z2787⟩⟩,⟨⟨(R Z347 u72 72),Z4195,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1383,Z5155,Z1383,Z1383⟩,⟨(R u108 Z2164 108),Z6428,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R Z2994 u124 124),Z7311,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R Z561 u76 76),Z4526,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u29 Z1506 29),Z5294,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2337 45),Z6692,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3335,Z7597,Z3335,Z3335⟩⟩,⟨⟨Z908,(R Z4926 u76 76),Z908,Z908⟩,⟨(R u39 Z1770 39),Z5653,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨Z2574,Z6853,Z2574,Z2574⟩,⟨Z3674,Z7782,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4074 u76 76),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u88 Z1236 88),Z5064,(R u88 Z1236 88),(R u88 Z1236 88)⟩,⟨(R u39 Z1996 39),(R Z6100 u64 64),(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R (R Z2839 u103 103) u127 127),Z7150,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R (R u8 Z376 8) u24 24),Z4238,(R (R u8 Z376 8) u24 24),(R (R u8 Z376 8) u24 24)⟩,⟨Z1409,Z5212,Z1409,Z1409⟩,⟨(R (R Z2211 u44 44) u47 47),(R Z6532 u64 64),(R (R Z2211 u44 44) u47 47),(R (R Z2211 u44 44) u47 47)⟩,⟨(R (R Z3048 u124 124) u127 127),Z7362,(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4567,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1554 29),Z5441,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2435,Z6748,Z2435,Z2435⟩,⟨Z3452,(R Z7696 u64 64),Z3452,Z3452⟩⟩,⟨⟨(R u88 (R u84 Z1016 84) 88),(R Z4961 u76 76),(R u88 (R u84 Z1016 84) 88),(R u88 (R u84 Z1016 84) 88)⟩,⟨Z1834,Z5715,Z1834,Z1834⟩,⟨(R u113 Z2615 113),(R Z6877 u64 64),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3721,Z7810,Z3721,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3799,(R Z7850 u64 64),(R u65 Z28 65)⟩,⟨(R u93 Z1070 93),(R Z4987 u76 76),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u108 Z1861 108),Z5848,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R u113 Z2726 113),Z7011,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4108 u76 76),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1327,Z5110,Z1327,Z1327⟩,⟨(R u8 Z2049 8),Z6244,(R u8 Z2049 8),(R u8 Z2049 8)⟩,⟨(R u88 Z2881 88),Z7246,(R u88 Z2881 88),(R u88 Z2881 88)⟩⟩,⟨⟨Z503,Z4378,Z503,Z503⟩,⟨(R u29 Z1470 29),Z5243,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R (R u108 (R Z2293 u76 76) 108) u124 124),Z6596,(R (R u108 (R Z2293 u76 76) 108) u124 124),(R (R u108 (R Z2293 u76 76) 108) u124 124)⟩,⟨Z3195,Z7493,Z3195,Z3195⟩⟩,⟨⟨(R Z772 u80 80),Z4679,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u88 Z1643 88),Z5532,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u113 Z2514 113),Z6798,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3543,(R Z7732 u64 64),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3862,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u88 Z1133 88),(R Z5010 u76 76),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1946,Z5980,Z1946,Z1946⟩,⟨Z2772,Z7057,Z2772,Z2772⟩⟩,⟨⟨(R Z296 u72 72),Z4163,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1357,Z5134,Z1357,Z1357⟩,⟨(R u109 Z2122 109),Z6372,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2946,Z7278,Z2946,Z2946⟩⟩,⟨⟨Z535,Z4491,Z535,Z535⟩,⟨(R u93 Z1493 93),Z5268,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2323 109),Z6668,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R (R Z3311 u124 124) u127 127),Z7543,(R (R Z3311 u124 124) u127 127),(R (R Z3311 u124 124) u127 127)⟩⟩,⟨⟨(R u16 (R u8 Z794 8) 16),(R Z4910 u76 76),(R u16 (R u8 Z794 8) 16),(R u16 (R u8 Z794 8) 16)⟩,⟨Z1735,Z5599,Z1735,Z1735⟩,⟨(R u49 Z2531 49),Z6839,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3639,(R Z7758 u64 64),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4050 u76 76),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u88 Z1179 88),(R Z5042 u76 76),(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z1967,Z6020,Z1967,Z1967⟩,⟨(R u63 (R u39 Z2801 39) 63),(R Z7106 u64 64),(R u63 (R u39 Z2801 39) 63),(R u63 (R u39 Z2801 39) 63)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z4203,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1392,Z5163,Z1392,Z1392⟩,⟨Z2172,Z6444,Z2172,Z2172⟩,⟨Z2999,(R Z7319 u64 64),Z2999,Z2999⟩⟩,⟨⟨Z567,Z4531,Z567,Z567⟩,⟨(R u29 Z1510 29),Z5301,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2357 109),Z6704,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3352,Z7609,Z3352,Z3352⟩⟩,⟨⟨Z936,(R Z4931 u76 76),Z936,Z936⟩,⟨(R Z1814 u103 103),Z5659,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2579 49),Z6858,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3682,Z7789,Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4083 u76 76),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u88 (R u84 Z1245 84) 88),Z5069,(R u88 (R u84 Z1245 84) 88),(R u88 (R u84 Z1245 84) 88)⟩,⟨(R (R u39 Z2001 39) u47 47),Z6154,(R (R u39 Z2001 39) u47 47),(R (R u39 Z2001 39) u47 47)⟩,⟨Z2846,Z7165,Z2846,Z2846⟩⟩,⟨⟨(R u65 Z434 65),Z4247,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1413,Z5217,Z1413,Z1413⟩,⟨(R u108 Z2217 108),Z6540,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u60 Z3054 60),(R Z7369 u64 64),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4584,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1565 29),Z5457,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u108 Z2472 108),Z6756,(R u108 Z2472 108),(R u108 Z2472 108)⟩,⟨Z3489,(R Z7704 u64 64),Z3489,Z3489⟩⟩,⟨⟨(R u88 (R u84 Z1022 84) 88),(R Z4967 u76 76),(R u88 (R u84 Z1022 84) 88),(R u88 (R u84 Z1022 84) 88)⟩,⟨Z1845,Z5723,Z1845,Z1845⟩,⟨Z2628,(R Z6882 u64 64),Z2628,Z2628⟩,⟨Z3735,(R Z7814 u64 64),Z3735,Z3735⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3756,Z7837,(R u1 Z11 1)⟩,⟨(R u88 (R u84 Z1028 84) 88),(R Z4973 u76 76),(R u88 (R u84 Z1028 84) 88),(R u88 (R u84 Z1028 84) 88)⟩,⟨Z1850,Z5739,Z1850,Z1850⟩,⟨(R u84 Z2667 84),Z6927,(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨(R u8 Z159 8),(R Z4095 u76 76),(R u8 Z159 8),(R u8 Z159 8)⟩,⟨(R u93 Z1281 93),Z5091,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u39 Z2033 39),Z6184,(R u39 Z2033 39),(R u39 Z2033 39)⟩,⟨Z2867,(R Z7172 u64 64),Z2867,Z2867⟩⟩,⟨⟨Z455,Z4336,Z455,Z455⟩,⟨(R u60 Z1426 60),Z5225,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u108 Z2223 108),Z6564,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R (R u60 (R Z3077 u44 44) 60) u64 64),(R Z7376 u64 64),(R (R u60 (R Z3077 u44 44) 60) u64 64),(R (R u60 (R Z3077 u44 44) 60) u64 64)⟩⟩,⟨⟨Z714,Z4607,Z714,Z714⟩,⟨(R u93 Z1580 93),Z5476,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2490 49),(R Z6763 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3498,Z7710,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3827,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1095,(R Z4995 u76 76),Z1095,Z1095⟩,⟨(R u45 (R u39 Z1873 39) 45),Z5954,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨Z2748,Z7028,Z2748,Z2748⟩⟩,⟨⟨(R u8 Z261 8),Z4123,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1337,Z5118,Z1337,Z1337⟩,⟨Z2073,Z6274,Z2073,Z2073⟩,⟨(R u88 Z2886 88),Z7252,(R u88 Z2886 88),(R u88 Z2886 88)⟩⟩,⟨⟨(R Z508 u76 76),Z4426,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R u29 Z1477 29),Z5252,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2306 45),Z6612,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3209,(R Z7530 u64 64),Z3209,Z3209⟩⟩,⟨⟨(R u16 (R u8 Z779 8) 16),Z4702,(R u16 (R u8 Z779 8) 16),(R u16 (R u8 Z779 8) 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5540,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2519 113),Z6813,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3585,Z7739,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3875,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1140,(R Z5017 u76 76),Z1140,Z1140⟩,⟨Z1951,Z5994,Z1951,Z1951⟩,⟨Z2780,Z7082,Z2780,Z2780⟩⟩,⟨⟨(R u8 Z302 8),Z4172,(R u8 Z302 8),(R u8 Z302 8)⟩,⟨Z1365,Z5143,Z1365,Z1365⟩,⟨Z2154,Z6392,Z2154,Z2154⟩,⟨(R u60 Z2961 60),Z7284,(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨Z554,Z4508,Z554,Z554⟩,⟨(R u93 Z1498 93),Z5275,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨Z2329,Z6678,Z2329,Z2329⟩,⟨(R Z3316 u124 124),Z7559,(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4916 u76 76),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1755,Z5606,Z1755,Z1755⟩,⟨(R u113 Z2552 113),Z6845,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3649,(R Z7768 u64 64),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4056 u76 76),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1186,(R Z5052 u76 76),Z1186,Z1186⟩,⟨Z1973,(R Z6028 u64 64),Z1973,Z1973⟩,⟨Z2817,Z7132,Z2817,Z2817⟩⟩,⟨⟨(R u16 (R u8 Z358 8) 16),Z4219,(R u16 (R u8 Z358 8) 16),(R u16 (R u8 Z358 8) 16)⟩,⟨Z1401,Z5181,Z1401,Z1401⟩,⟨(R u108 Z2178 108),Z6504,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u63 (R u60 Z3006 60) 63),Z7351,(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨(R u16 Z576 16),Z4538,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u93 Z1531 93),Z5421,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2362 109),(R Z6712 u64 64),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3395,Z7625,Z3395,Z3395⟩⟩,⟨⟨(R u84 Z967 84),(R Z4953 u76 76),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1821,Z5694,Z1821,Z1821⟩,⟨(R u113 Z2602 113),Z6869,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3707,(R Z7796 u64 64),Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3763,(R Z7842 u64 64),(R u65 Z21 65)⟩,⟨(R u88 (R u84 Z1033 84) 88),(R Z4979 u76 76),(R u88 (R u84 Z1033 84) 88),(R u88 (R u84 Z1033 84) 88)⟩,⟨Z1854,Z5748,Z1854,Z1854⟩,⟨Z2681,Z6987,Z2681,Z2681⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),(R Z4100 u76 76),(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨(R u93 Z1293 93),Z5096,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u39 Z2038 39),Z6204,(R u39 Z2038 39),(R u39 Z2038 39)⟩,⟨Z2871,Z7206,Z2871,Z2871⟩⟩,⟨⟨Z475,Z4352,Z475,Z475⟩,⟨Z1440,Z5231,Z1440,Z1440⟩,⟨Z2241,Z6572,Z2241,Z2241⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7390,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z721 u80 80),Z4651,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1591 93),Z5501,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2507 113),Z6770,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3506,(R Z7722 u64 64),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3831,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1117 u24 24),(R Z5000 u76 76),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R Z1920 u103 103),Z5962,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2757,(R Z7033 u64 64),Z2757,Z2757⟩⟩,⟨⟨Z281,Z4134,Z281,Z281⟩,⟨Z1347,Z5125,Z1347,Z1347⟩,⟨(R Z2082 u72 72),(R Z6290 u64 64),(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨(R u49 Z2908 49),Z7260,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z518,Z4447,Z518,Z518⟩,⟨(R u93 Z1486 93),Z5258,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2315 109),Z6624,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),Z7535,(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u16 Z784 16),Z4715,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5572,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2523 49),Z6831,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3613,Z7744,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3880,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1167,(R Z5024 u76 76),Z1167,Z1167⟩,⟨Z1957,Z6006,Z1957,Z1957⟩,⟨Z2784,Z7087,Z2784,Z2784⟩⟩,⟨⟨(R u39 Z320 39),Z4182,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1378,Z5151,Z1378,Z1378⟩,⟨(R Z2159 u44 44),Z6412,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z2989,(R Z7291 u64 64),Z2989,Z2989⟩⟩,⟨⟨Z558,Z4518,Z558,Z558⟩,⟨(R u29 Z1502 29),Z5281,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2334 45),Z6684,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3328,(R Z7587 u64 64),Z3328,Z3328⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4923 u76 76),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1762,Z5643,Z1762,Z1762⟩,⟨(R u113 Z2556 113),Z6850,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3656,Z7773,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4068 u76 76),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u88 Z1231 88),Z5061,(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨(R u39 Z1984 39),Z6082,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R Z2836 u103 103),Z7147,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u8 Z366 8),Z4234,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1406,Z5208,Z1406,Z1406⟩,⟨Z2189,Z6520,Z2189,Z2189⟩,⟨Z3045,Z7356,Z3045,Z3045⟩⟩,⟨⟨(R Z589 u44 44),Z4548,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u93 Z1535 93),Z5434,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2409 109),Z6743,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3422,Z7689,Z3422,Z3422⟩⟩,⟨⟨Z979,(R Z4957 u76 76),Z979,Z979⟩,⟨Z1828,Z5710,Z1828,Z1828⟩,⟨(R u113 Z2612 113),Z6874,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3716,Z7806,Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3774,(R Z7847 u64 64),(R u65 Z25 65)⟩,⟨Z1042,(R Z4984 u76 76),Z1042,Z1042⟩,⟨(R u108 Z1858 108),Z5807,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u113 Z2713 113),Z7001,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4104 u76 76),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1321,Z5104,Z1321,Z1321⟩,⟨Z2044,Z6228,Z2044,Z2044⟩,⟨(R u88 Z2876 88),Z7240,(R u88 Z2876 88),(R u88 Z2876 88)⟩⟩,⟨⟨Z492,Z4362,Z492,Z492⟩,⟨(R (R Z1462 u76 76) u124 124),Z5237,(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u108 Z2279 108),Z6584,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨(R (R Z3181 u61 61) u64 64),(R Z7396 u64 64),(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨(R Z750 u47 47),Z4668,(R Z750 u47 47),(R Z750 u47 47)⟩,⟨(R (R Z1628 u24 24) u64 64),Z5526,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u113 Z2511 113),Z6776,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3531,Z7728,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3859,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1127,(R Z5006 u76 76),Z1127,Z1127⟩,⟨Z1940,Z5974,Z1940,Z1940⟩,⟨Z2768,(R Z7052 u64 64),Z2768,Z2768⟩⟩,⟨⟨Z293,Z4151,Z293,Z293⟩,⟨Z1354,Z5131,Z1354,Z1354⟩,⟨(R u109 Z2110 109),Z6368,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u113 Z2928 113),Z7268,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z531,Z4454,Z531,Z531⟩,⟨(R u93 Z1490 93),Z5263,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2320 109),Z6656,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3305,Z7540,Z3305,Z3305⟩⟩,⟨⟨(R u16 Z790 16),(R Z4907 u76 76),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨Z1712,Z5587,Z1712,Z1712⟩,⟨(R u49 Z2528 49),Z6836,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3620,Z7754,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3884,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u88 Z1175 88),(R Z5037 u76 76),(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1963,Z6014,Z1963,Z1963⟩,⟨(R u63 (R u39 Z2795 39) 63),Z7093,(R u63 (R u39 Z2795 39) 63),(R u63 (R u39 Z2795 39) 63)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z4198,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1384,Z5158,Z1384,Z1384⟩,⟨(R u108 Z2165 108),Z6430,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R Z2995 u124 124),Z7312,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R Z562 u76 76),Z4527,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1507 29),Z5296,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2338 45),Z6696,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3339,(R Z7604 u64 64),Z3339,Z3339⟩⟩,⟨⟨(R u84 Z920 84),(R Z4927 u76 76),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1789,Z5656,Z1789,Z1789⟩,⟨Z2575,Z6854,Z2575,Z2575⟩,⟨Z3675,Z7784,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4078 u76 76),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u88 (R u84 Z1238 84) 88),Z5066,(R u88 (R u84 Z1238 84) 88),(R u88 (R u84 Z1238 84) 88)⟩,⟨(R (R u39 Z1998 39) u47 47),Z6128,(R (R u39 Z1998 39) u47 47),(R (R u39 Z1998 39) u47 47)⟩,⟨Z2840,(R Z7151 u64 64),Z2840,Z2840⟩⟩,⟨⟨Z406,Z4239,Z406,Z406⟩,⟨Z1410,Z5213,Z1410,Z1410⟩,⟨(R (R Z2212 u44 44) u47 47),Z6534,(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,⟨(R Z3049 u124 124),Z7364,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4568,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u29 Z1555 29),Z5449,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R (R (R Z2456 u44 44) u47 47) u64 64),Z6753,(R (R (R Z2456 u44 44) u47 47) u64 64),(R (R (R Z2456 u44 44) u47 47) u64 64)⟩,⟨Z3465,Z7697,Z3465,Z3465⟩⟩,⟨⟨(R u84 Z1018 84),(R Z4962 u76 76),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1837,Z5719,Z1837,Z1837⟩,⟨(R u113 Z2616 113),Z6879,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3722,(R Z7811 u64 64),Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3800,(R Z7851 u64 64),(R u65 Z29 65)⟩,⟨(R u93 Z1076 93),(R Z4989 u76 76),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u108 Z1862 108),Z5853,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2731,Z7014,Z2731,Z2731⟩⟩,⟨⟨(R u65 Z233 65),(R Z4114 u76 76),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1328,Z5111,Z1328,Z1328⟩,⟨(R u8 Z2050 8),Z6252,(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨(R u88 Z2882 88),(R Z7247 u64 64),(R u88 Z2882 88),(R u88 Z2882 88)⟩⟩,⟨⟨Z504,Z4379,Z504,Z504⟩,⟨(R u29 Z1471 29),Z5245,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R (R u108 (R Z2294 u76 76) 108) u124 124),(R Z6598 u64 64),(R (R u108 (R Z2294 u76 76) 108) u124 124),(R (R u108 (R Z2294 u76 76) 108) u124 124)⟩,⟨Z3196,Z7513,Z3196,Z3196⟩⟩,⟨⟨(R Z773 u80 80),Z4687,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u88 Z1647 88),Z5535,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u113 Z2515 113),Z6801,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3564,Z7733,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3866,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u88 Z1134 88),(R Z5012 u76 76),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1947,Z5986,Z1947,Z1947⟩,⟨Z2774,Z7060,Z2774,Z2774⟩⟩,⟨⟨(R Z297 u72 72),Z4164,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1358,Z5138,Z1358,Z1358⟩,⟨Z2133,Z6380,Z2133,Z2133⟩,⟨(R u60 Z2950 60),Z7279,(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨Z536,Z4492,Z536,Z536⟩,⟨(R u93 Z1494 93),Z5270,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2324 109),(R Z6670 u64 64),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R (R Z3312 u124 124) u127 127),Z7544,(R (R Z3312 u124 124) u127 127),(R (R Z3312 u124 124) u127 127)⟩⟩,⟨⟨(R u16 (R u8 Z795 8) 16),(R Z4911 u76 76),(R u16 (R u8 Z795 8) 16),(R u16 (R u8 Z795 8) 16)⟩,⟨Z1736,Z5601,Z1736,Z1736⟩,⟨(R u49 Z2532 49),Z6840,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3641,Z7761,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4051 u76 76),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u88 Z1180 88),(R Z5043 u76 76),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1968,Z6022,Z1968,Z1968⟩,⟨(R u63 Z2802 63),Z7120,(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨(R Z352 u103 103),Z4210,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1394,Z5174,Z1394,Z1394⟩,⟨(R u108 Z2174 108),(R Z6446 u64 64),(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R u63 (R u60 Z3000 60) 63),Z7323,(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨Z568,Z4532,Z568,Z568⟩,⟨(R u93 Z1527 93),Z5303,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2358 109),(R Z6706 u64 64),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3357,Z7610,Z3357,Z3357⟩⟩,⟨⟨(R Z958 u20 20),(R Z4932 u76 76),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1815,Z5661,Z1815,Z1815⟩,⟨(R u49 Z2588 49),Z6859,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3683,(R Z7790 u64 64),Z3683,Z3683⟩⟩⟩,⟨⟨⟨Z141,(R Z4084 u76 76),Z141,Z141⟩,⟨(R u88 (R Z1251 u72 72) 88),Z5071,(R u88 (R Z1251 u72 72) 88),(R u88 (R Z1251 u72 72) 88)⟩,⟨(R (R u39 Z2002 39) u47 47),Z6156,(R (R u39 Z2002 39) u47 47),(R (R u39 Z2002 39) u47 47)⟩,⟨Z2852,(R Z7166 u64 64),Z2852,Z2852⟩⟩,⟨⟨(R u65 Z440 65),Z4248,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1416,Z5218,Z1416,Z1416⟩,⟨(R u108 Z2218 108),Z6546,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u60 Z3056 60),Z7371,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4595,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u63 (R u29 Z1566 29) 63),Z5458,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u108 Z2473 108),Z6758,(R u108 Z2473 108),(R u108 Z2473 108)⟩,⟨Z3491,Z7706,Z3491,Z3491⟩⟩,⟨⟨(R u84 Z1024 84),(R Z4968 u76 76),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R u108 Z1846 108),Z5733,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u60 Z2633 60),(R Z6883 u64 64),(R u60 Z2633 60),(R u60 Z2633 60)⟩,⟨Z3737,(R Z7816 u64 64),Z3737,Z3737⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31063 ok31063)
