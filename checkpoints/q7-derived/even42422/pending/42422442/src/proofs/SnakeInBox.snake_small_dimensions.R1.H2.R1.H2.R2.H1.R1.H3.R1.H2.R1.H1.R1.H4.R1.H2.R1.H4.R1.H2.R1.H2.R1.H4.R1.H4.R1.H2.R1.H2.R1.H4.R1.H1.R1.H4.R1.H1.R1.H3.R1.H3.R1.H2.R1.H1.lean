import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s32579 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506487) (lf 57349) (lf 57349)) (node (lf 128105521160357) (lf 900815587817930768) (lf 128105521160357) (lf 128105521160357)) (node (lf 57730333810761) (lf 1130494776941264932) (lf 57730333810761) (lf 57730333810761)) (node (lf 1049465172316979368) (lf 7969930269934786052116) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 7305658333200028598407) (lf 3252619) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11678351528) (lf 7896026211044618059816) (lf 11678351528) (lf 11678351528)) (node (lf 1761491) (lf 1130534363923857512) (lf 1761491) (lf 1761491)) (node (lf 1974385) (lf 1153030367264423972) (lf 1974385) (lf 1974385))) (node (node (lf 1225023080250851336) (lf 1008913530189774888) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 100617327796375) (lf 139649654702126) (lf 100617327796375) (lf 100617327796375)) (node (lf 761931) (lf 8707754990291166740488) (lf 761931) (lf 761931)) (node (lf 7986667575) (lf 7969885260326791331908) (lf 7986667575) (lf 7986667575))) (node (node (lf 417827) (lf 138549404860480) (lf 417827) (lf 417827)) (node (lf 1564855) (lf 131955757547606) (lf 1564855) (lf 1564855)) (node (lf 1876069) (lf 8560262104693537964044) (lf 1876069) (lf 1876069)) (node (lf 141304157569248) (lf 1153056760375722092) (lf 141304157569248) (lf 141304157569248)))) (node (node (node (lf 1335435) (lf 3293509) (lf 1335435) (lf 1335435)) (node (lf 11745452171) (lf 123151745286160) (lf 11745452171) (lf 11745452171)) (node (lf 128107132035269) (lf 1130531060959739942) (lf 128107132035269) (lf 128107132035269)) (node (lf 68726792478765) (lf 9002749780780306956310) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 900812293645844612) (lf 3408255) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 16308953267) (lf 139649252048936) (lf 16308953267) (lf 16308953267)) (node (lf 16443449493) (lf 7969624018563054534664) (lf 16443449493) (lf 16443449493)) (node (lf 17248952559) (lf 1153055656032239652) (lf 17248952559) (lf 17248952559))) (node (node (lf 99516339626131) (lf 95668450885678) (lf 99516339626131) (lf 99516339626131)) (node (lf 516157) (lf 8265105214304626065460) (lf 516157) (lf 516157)) (node (lf 2056395) (lf 9003056017858387312648) (lf 2056395) (lf 2056395)) (node (lf 7986913385) (lf 1153051260133146692) (lf 7986913385) (lf 7986913385))) (node (node (lf 125905424130181) (lf 15033172035) (lf 125905424130181) (lf 125905424130181)) (node (lf 1614019) (lf 1130480481410842632) (lf 1614019) (lf 1614019)) (node (lf 15906676933) (lf 7969732108252646506510) (lf 15906676933) (lf 15906676933)) (lf 3293449))) (node (node (node (lf 9463472261) (lf 3391835) (lf 9463472261) (lf 9463472261)) (node (lf 12684992677) (lf 7379454319987958022172) (lf 12684992677) (lf 12684992677)) (node (lf 1663115) (lf 17181376539) (lf 1663115) (lf 1663115)) (node (lf 1080994218402152620) (lf 7305658340891777351716) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 15944059559941) (lf 1597456) (lf 15944059559941) (lf 15944059559941)) (node (lf 103916265447573) (lf 1135001672419377196) (lf 103916265447573) (lf 103916265447573)) (node (lf 103367511432038939215151126) (lf 7969669054559328321544) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577896691) (lf 891820490707484740) (lf 16577896691) (lf 16577896691))) (node (node (lf 12282159239) (lf 12080144436) (lf 12282159239) (lf 12282159239)) (node (lf 1564843) (lf 131953610063926) (lf 1564843) (lf 1564843)) (node (lf 1585320401457348696) (lf 6125057699778824273932) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 2072701) (lf 1153056757825585222) (lf 2072701) (lf 2072701))) (node (node (lf 88859811120685952352403462) (lf 1135024764781297750) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 56630687899719) (lf 140746615382024) (lf 56630687899719) (lf 56630687899719)) (node (lf 6912794663) (lf 8560226076996030562318) (lf 6912794663) (lf 6912794663)) (lf 3375385))) (node (node (node (lf 1543626759) (lf 3309929) (lf 1543626759) (lf 1543626759)) (node (lf 11142328850567594852366) (lf 9298059818845317169180) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 130855441318030) (lf 1130537660177088582) (lf 130855441318030) (lf 130855441318030)) (node (lf 16175194347) (lf 1107986674409717796) (lf 16175194347) (lf 16175194347))) (node (node (lf 1215980696489771014) (lf 10940022812) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 65424633258023) (lf 8264952088618760306734) (lf 65424633258023) (lf 65424633258023)) (node (lf 1777753) (lf 891813890416492552) (lf 1777753) (lf 1777753)) (node (lf 16980549875) (lf 1044953873154637912) (lf 16980549875) (lf 16980549875))) (node (node (lf 10478164998020038606868) (lf 1080963973643788342) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 8389107741) (lf 1008923970718318656) (lf 8389107741) (lf 8389107741)) (node (lf 106994141370981130044981282) (lf 936849886958714892) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 115457101795695841518534718) (lf 8781695132953935151192) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 57727112224777) (lf 1144052856904466556) (lf 57727112224777) (lf 57727112224777)) (node (lf 44535120453701) (lf 1130531059349127182) (lf 44535120453701) (lf 44535120453701)) (node (lf 7047258185) (lf 7305649324896429572116) (lf 7047258185) (lf 7047258185)) (lf 3227943)))) (node (node (node (node (lf 155659) (lf 3440955) (lf 155659) (lf 155659)) (node (lf 15637749897) (lf 98960341893136) (lf 15637749897) (lf 15637749897)) (node (lf 99135164195684672269221896) (lf 1130517866685792292) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7449976939) (lf 8707908119275567382548) (lf 7449976939) (lf 7449976939))) (node (node (lf 1140924421) (lf 3449251) (lf 1140924421) (lf 1140924421)) (node (lf 16107536552) (lf 11274813480) (lf 16107536552) (lf 16107536552)) (node (lf 14430134419) (lf 1130537662727225452) (lf 14430134419) (lf 14430134419)) (node (lf 62129722695761) (lf 8781587017975575740452) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 82814444134824463330082835) (lf 1144021519011135528) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 7010591510958326464662) (lf 100067638165556) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 778315) (lf 7969930263337716285448) (lf 778315) (lf 778315)) (node (lf 140204310421687) (lf 8560226106682844512324) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1466531) (lf 139646432993344) (lf 1466531) (lf 1466531)) (node (lf 2089151) (lf 138553498501216) (lf 2089151) (lf 2089151)) (node (lf 7047258149) (lf 1153040261258608652) (lf 7047258149) (lf 7047258149)) (lf 3219847))) (node (node (node (lf 7158066364012550996100) (lf 3227975) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1417261) (lf 13422362640) (lf 1417261) (lf 1417261)) (node (lf 128106595131529) (lf 1130538757541249062) (lf 128106595131529) (lf 128106595131529)) (node (lf 13429788193594314408036) (lf 972878684648833046) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 2885804043) (lf 3539327) (lf 2885804043) (lf 2885804043)) (node (lf 64324987412517) (lf 9371954888128416448552) (lf 64324987412517) (lf 64324987412517)) (node (lf 1098999269854691524) (lf 828740405888663560) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 141303419347153) (lf 1062950678270148646) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 10537312389) (lf 13087653934) (lf 10537312389) (lf 10537312389)) (node (lf 1007677) (lf 9372080995515052818484) (lf 1007677) (lf 1007677)) (node (lf 6510321693) (lf 9076861008551869251592) (lf 6510321693) (lf 6510321693)) (node (lf 206716105818200) (lf 8707800060372300988486) (lf 206716105818200) (lf 206716105818200))) (node (node (lf 6641602578041397330052) (lf 16107724912) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1613893) (lf 1130493675550572552) (lf 1613893) (lf 1613893)) (node (lf 15369543845) (lf 9076536752677232869390) (lf 15369543845) (lf 15369543845)) (lf 3195149))) (node (node (node (lf 10000375941) (lf 3440993) (lf 10000375941) (lf 10000375941)) (node (lf 15906349229) (lf 94568469331996) (lf 15906349229) (lf 15906349229)) (node (lf 14027415695) (lf 1130522266879852612) (lf 14027415695) (lf 14027415695)) (node (lf 1957999) (lf 8707610890496253411364) (lf 1957999) (lf 1957999))) (node (node (lf 9887580933094851559428) (lf 123156241842192) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 134702591025301) (lf 9371846803936382615596) (lf 134702591025301) (lf 134702591025301)) (node (lf 135804250415303) (lf 7674584199774221926408) (lf 135804250415303) (lf 135804250415303)) (node (lf 16577880243) (lf 140750643200068) (lf 16577880243) (lf 16577880243))) (node (node (lf 1543675913) (lf 1008905283517022260) (lf 1543675913) (lf 1543675913)) (node (lf 2056363) (lf 8855446061760190873654) (lf 2056363) (lf 2056363)) (node (lf 15101305049) (lf 7674584201973245181964) (lf 15101305049) (lf 15101305049)) (node (lf 141304224719085) (lf 9002983999846767853648) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 127005875314855) (lf 1144031966183538774) (lf 127005875314855) (lf 127005875314855)) (node (lf 98531217821732469624815622) (lf 1130493675819008012) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638257831) (lf 8707836058382994440206) (lf 15638257831) (lf 15638257831)) (lf 3391773))) (node (node (node (lf 4764917767) (lf 3244397) (lf 4764917767) (lf 4764917767)) (node (lf 16040452267) (lf 138548935098396) (lf 16040452267) (lf 16040452267)) (node (lf 62127843385361) (lf 1130531063778312272) (lf 62127843385361) (lf 62127843385361)) (node (lf 132507192058031) (lf 7969876235535350530084) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 11745222795) (lf 1008892084880957468) (lf 11745222795) (lf 11745222795)) (node (lf 11437512784544503578646) (lf 9371765740242601426990) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 729175) (lf 1098979473275912200) (lf 729175) (lf 729175)) (node (lf 139104664461493) (lf 140751985377368) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 12684861581) (lf 109955995164736) (lf 12684861581) (lf 12684861581)) (node (lf 12684992669) (lf 1144037459110920256) (lf 12684992669) (lf 12684992669)) (node (lf 1876163) (lf 140749837533196) (lf 1876163) (lf 1876163)) (node (lf 1153061709118619838) (lf 8781713147352444665944) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 11342766245) (lf 900812289282998288) (lf 11342766245) (lf 11342766245)) (node (lf 48933703852103) (lf 138001058529300) (lf 48933703852103) (lf 48933703852103)) (node (lf 7047028777) (lf 8781388850795878055956) (lf 7047028777) (lf 7047028777)) (lf 3457321)))) (node (node (node (node (lf 1204357) (lf 3440961) (lf 1204357) (lf 1204357)) (node (lf 3154485291) (lf 1144013269854748688) (lf 3154485291) (lf 3154485291)) (node (lf 110514274869385) (lf 1130537657895387172) (lf 110514274869385) (lf 110514274869385)) (node (lf 15906726091) (lf 1153055654958497812) (lf 15906726091) (lf 15906726091))) (node (node (lf 40134926016521) (lf 3219847) (lf 40134926016521) (lf 40134926016521)) (node (lf 7717953587) (lf 8265042157312772997160) (lf 7717953587) (lf 7717953587)) (node (lf 14564352149) (lf 1130538762373087342) (lf 14564352149) (lf 14564352149)) (node (lf 1657386792527921232) (lf 8560262117887677497380) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 14161436819) (lf 11543273516) (lf 14161436819) (lf 14161436819)) (node (lf 9076653869361651826838) (lf 1144013269854847028) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1007699) (lf 9076734907762302648328) (lf 1007699) (lf 1007699)) (node (lf 140204310192311) (lf 8560262135479863541828) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 88255274414894044227608610) (lf 1008916274136809539) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 175926223028284) (lf 139654889193596) (lf 175926223028284) (lf 175926223028284)) (node (lf 7852564549) (lf 6051198666989325418510) (lf 7852564549) (lf 7852564549)) (lf 3350935))) (node (node (node (lf 2483101701) (lf 3457353) (lf 2483101701) (lf 2483101701)) (node (lf 11068532865973856059428) (lf 16107044880) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 128107668906121) (lf 138002669437008) (lf 128107668906121) (lf 128107668906121)) (node (lf 132507057873069) (lf 7969930271034297679894) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 13624254603) (lf 92369915805712) (lf 13624254603) (lf 13624254603)) (node (lf 11363716799950764785684) (lf 8264952087519248678956) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 1098999269451923604) (lf 828743704423596040) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 17248952553) (lf 7674737338654227218470) (lf 17248952553) (lf 17248952553))) (node (node (lf 1237015) (lf 1008901980485607470) (lf 1237015) (lf 1237015)) (node (lf 1007679) (lf 1008906378532094006) (lf 1007679) (lf 1007679)) (node (lf 15101304989) (lf 1153056753664835592) (lf 15101304989) (lf 15101304989)) (node (lf 1024123) (lf 8560262136579375169606) (lf 1024123) (lf 1024123))) (node (node (lf 8412526040113556504708) (lf 16913031292) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 11953940559313576148996) (lf 1130512367248523272) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7986815079) (lf 1044936278150021134) (lf 7986815079) (lf 7986815079)) (lf 3244303))) (node (node (node (lf 13221666949) (lf 3539297) (lf 13221666949) (lf 13221666949)) (node (lf 8707709974640019669132) (lf 7896017197248293535772) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 16040681671) (lf 1130537660042870852) (lf 16040681671) (lf 16040681671)) (node (lf 69826572574767) (lf 882806693040783396) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 774704907278172292) (lf 138551552344080) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 6936804533563976614036) (lf 138550008840236) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 118211661586583) (lf 1153011673687425032) (lf 118211661586583) (lf 118211661586583)) (node (lf 8389566579) (lf 140750777417798) (lf 8389566579) (lf 8389566579))) (node (node (lf 153937533648916) (lf 1135006070465912884) (lf 153937533648916) (lf 153937533648916)) (node (lf 4362575917) (lf 13422362688) (lf 4362575917) (lf 4362575917)) (node (lf 15101272273) (lf 9002749775282748817420) (lf 15101272273) (lf 15101272273)) (node (lf 9445872513899808129212) (lf 9003056057440805912656) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 8486322024707362447522) (lf 1135030259721961539) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 13490512007) (lf 1130512367516958732) (lf 13490512007) (lf 13490512007)) (node (lf 16577781959) (lf 9076861011850404134926) (lf 16577781959) (lf 16577781959)) (lf 3522845))) (node (node (node (lf 11208302727) (lf 3309935) (lf 11208302727) (lf 11208302727)) (node (lf 16040452239) (lf 774711499179786280) (lf 16040452239) (lf 16040452239)) (node (lf 1513271052884049936) (lf 1130538760359821392) (lf 1513271052884049936) (lf 1513271052884049936)) (node (lf 17114718443) (lf 9076680879959936892964) (lf 17114718443) (lf 17114718443))) (node (node (lf 1171591) (lf 92369916002344) (lf 1171591) (lf 1171591)) (node (lf 101717107957911) (lf 109962840309806) (lf 101717107957911) (lf 101717107957911)) (node (lf 729161) (lf 7674728314962298044424) (lf 729161) (lf 729161)) (node (lf 2023543) (lf 1108015263054217324) (lf 2023543) (lf 2023543))) (node (node (lf 1564823) (lf 548928) (lf 1564823) (lf 1564823)) (node (lf 1564735) (lf 131954818023496) (lf 1564735) (lf 1564735)) (node (lf 1892547) (lf 7674737324360576057356) (lf 1892547) (lf 1892547)) (node (lf 141304359002337) (lf 1153055659521900632) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 15637749927) (lf 1134999473395925008) (lf 15637749927) (lf 15637749927)) (node (lf 48933166964745) (lf 1130522263658627092) (lf 48933166964745) (lf 48933166964745)) (node (lf 128108608430249) (lf 936849887495585812) (lf 128108608430249) (lf 128108608430249)) (lf 3506477)))) (node (node (node (node (lf 1204359) (lf 3547567) (lf 1204359) (lf 1204359)) (node (lf 7181033515) (lf 1008906378532012048) (lf 7181033515) (lf 7181033515)) (node (lf 128107668906183) (lf 1130511269750145062) (lf 128107668906183) (lf 128107668906183)) (node (lf 15772246187) (lf 7305649325995941199894) (lf 15772246187) (lf 15772246187))) (node (node (lf 110512261111941) (lf 3506557) (lf 110512261111941) (lf 110512261111941)) (node (lf 12282405043) (lf 117659019165736) (lf 12282405043) (lf 12282405043)) (node (lf 16443482329) (lf 140754334695542) (lf 16443482329) (lf 16443482329)) (node (lf 141303419363561) (lf 8707908128071660404772) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 3556941843) (lf 1008900880973979692) (lf 3556941843) (lf 3556941843)) (node (lf 12416630964) (lf 123157382692916) (lf 12416630964) (lf 12416630964)) (node (lf 1810635) (lf 8781623031379431981064) (lf 1810635) (lf 1810635)) (node (lf 1144050111280234678) (lf 8707908145663846449220) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 99517413531813) (lf 14362632278) (lf 99517413531813) (lf 99517413531813)) (node (lf 565315) (lf 9372026976508780085344) (lf 565315) (lf 565315)) (node (lf 16443580645) (lf 828752500919402510) (lf 16443580645) (lf 16443580645)) (lf 3547567))) (node (node (node (lf 4630618117) (lf 3359063) (lf 4630618117) (lf 4630618117)) (node (lf 15906218155) (lf 1135030259721961488) (lf 15906218155) (lf 15906218155)) (node (lf 8560262138234951729288) (lf 138004682702958) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 139104396091565) (lf 9076770944255903072278) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1155085) (lf 4496818192) (lf 1155085) (lf 1155085)) (node (lf 134702591025331) (lf 11543248940) (lf 134702591025331) (lf 134702591025331)) (node (lf 48934106488855) (lf 8559955857719852957704) (lf 48934106488855) (lf 48934106488855)) (node (lf 1990771) (lf 1153040263003439142) (lf 1990771) (lf 1990771))) (node (node (lf 5838921751) (lf 819754092724666420) (lf 5838921751) (lf 5838921751)) (node (lf 1548467) (lf 9298059833138968330294) (lf 1548467) (lf 1548467)) (node (lf 6510338135) (lf 9076437672385918910476) (lf 6510338135) (lf 6510338135)) (node (lf 2072827) (lf 9003056051943247773766) (lf 2072827) (lf 2072827))) (node (node (lf 56628540203047) (lf 17047249022) (lf 56628540203047) (lf 56628540203047)) (node (lf 125907571875973) (lf 1130533257969762312) (lf 125907571875973) (lf 125907571875973)) (node (lf 7449927751) (lf 7674737325460087685134) (lf 7449927751) (lf 7449927751)) (lf 3522833))) (node (node (node (lf 1006706695) (lf 3309923) (lf 1006706695) (lf 1006706695)) (node (lf 61026049777679) (lf 9371765730346996776988) (lf 61026049777679) (lf 61026049777679)) (node (lf 130855844004038) (lf 1130522267014070342) (lf 130855844004038) (lf 130855844004038)) (node (lf 13503521126143666995246) (lf 1044936279626416164) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 94568470126724) (lf 810733699330375708) (lf 94568470126724) (lf 94568470126724)) (node (lf 9002857884217955877012) (lf 9298167914032467279916) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 972895731106496662) (lf 8560036922513145774088) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 8389566517) (lf 1071971072872398928) (lf 8389566517) (lf 8389566517))) (node (node (lf 221203) (lf 12214362166) (lf 221203) (lf 221203)) (node (lf 4094074909) (lf 15033172032) (lf 4094074909) (lf 4094074909)) (node (lf 843877) (lf 7969741114352389636108) (lf 843877) (lf 843877)) (node (lf 14093884496544902529118) (lf 9076861048134287851600) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1384489) (lf 1135039055815114819) (lf 1384489) (lf 1384489)) (node (lf 14430036103) (lf 140754333827084) (lf 14430036103) (lf 14430036103)) (node (lf 1908841) (lf 7674521155976508391444) (lf 1908841) (lf 1908841)) (lf 3309861))) (node (node (node (lf 13355835527) (lf 3457393) (lf 13355835527) (lf 13355835527)) (node (lf 11745468585) (lf 95668786282536) (lf 11745468585) (lf 11745468585)) (node (lf 132506252353737) (lf 1130537661385048152) (lf 132506252353737) (lf 132506252353737)) (node (lf 140203773452463) (lf 8560181053094384680996) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 44531361898505) (lf 11275624488) (lf 44531361898505) (lf 44531361898505)) (node (lf 135802505339063) (lf 117659421818926) (lf 135802505339063) (lf 135802505339063)) (node (lf 15101272265) (lf 1153029265873731592) (lf 15101272265) (lf 15101272265)) (node (lf 8523800679) (lf 1108019661100728436) (lf 8523800679) (lf 8523800679))) (node (node (lf 1835164) (lf 123151745310784) (lf 1835164) (lf 1835164)) (node (lf 4228309039) (lf 9371954905720602493000) (lf 4228309039) (lf 4228309039)) (node (lf 1925283) (lf 7969930265536739541004) (lf 1925283) (lf 1925283)) (node (lf 141304291885296) (lf 9076861061328427384936) (lf 141304291885296) (lf 141304291885296))) (node (node (lf 12416524453) (lf 963864884028997648) (lf 12416524453) (lf 12416524453)) (node (lf 44535120437257) (lf 140754333892628) (lf 44535120437257) (lf 44535120437257)) (node (lf 132506789159081) (lf 8781532965983954173972) (lf 132506789159081) (lf 132506789159081)) (lf 3391797))))) (node (node (node (node (node (lf 90117) (lf 3522871) (lf 90117) (lf 90117)) (node (lf 128104447385737) (lf 11677319184) (lf 128104447385737) (lf 128104447385737)) (node (lf 48933703852041) (lf 138001058660388) (lf 48933703852041) (lf 48933703852041)) (node (lf 1080992019110232232) (lf 8560226080294565445652) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 1122313) (lf 3375481) (lf 1122313) (lf 1122313)) (node (lf 131953073684648) (lf 8264961092519480180776) (lf 131953073684648) (lf 131953073684648)) (node (lf 1990867) (lf 1130537662458789992) (lf 1990867) (lf 1990867)) (node (lf 62129856946281) (lf 7969930278730879074340) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1225023080250834952) (lf 1080956280485314600) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 135801968418967) (lf 8265105211006091182126) (lf 135801968418967) (lf 135801968418967)) (node (lf 1007709) (lf 9002902895471056437256) (lf 1007709) (lf 1007709)) (node (lf 69826975260727) (lf 8560181070686570725444) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 1351843) (lf 138546787147840) (lf 1351843) (lf 1351843)) (node (lf 17114325175) (lf 138552827412566) (lf 17114325175) (lf 17114325175)) (node (lf 7315726437) (lf 8707836057283482812428) (lf 7315726437) (lf 7315726437)) (node (lf 3162371) (lf 1153056760509939822) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1597579) (lf 3342661) (lf 1597579) (lf 1597579)) (node (lf 15772016811) (lf 131948912050192) (lf 15772016811) (lf 15772016811)) (node (lf 114912455598217) (lf 1130533259983028262) (lf 114912455598217) (lf 114912455598217)) (node (lf 68727060930661) (lf 9076536757075279380502) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 109962438189190) (lf 3441023) (lf 109962438189190) (lf 109962438189190)) (node (lf 8929043885775664726162) (lf 8265105207707556298792) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16443482309) (lf 8559919828922833928200) (lf 16443482309) (lf 16443482309)) (node (lf 16175194321) (lf 936849888703545382) (lf 16175194321) (lf 16175194321))) (node (node (lf 10537312403) (lf 900827139535339566) (lf 10537312403) (lf 10537312403)) (node (lf 499763) (lf 8855446060660679245876) (lf 499763) (lf 499763)) (node (lf 137453719142602) (lf 9076842994153359736840) (lf 137453719142602) (lf 137453719142602)) (node (lf 7986913369) (lf 1153055658179723332) (lf 7986913369) (lf 7986913369))) (node (node (lf 99517413499013) (lf 15033983072) (lf 99517413499013) (lf 99517413499013)) (node (lf 1630403) (lf 1130481580922486792) (lf 1630403) (lf 1630403)) (node (lf 15906676901) (lf 8560027918612425900046) (lf 15906676901) (lf 15906676901)) (lf 3326217))) (node (node (node (lf 10000343173) (lf 3318163) (lf 10000343173) (lf 10000343173)) (node (lf 11611185293) (lf 92369446043676) (lf 11611185293) (lf 11611185293)) (node (lf 15772246155) (lf 17181925560) (lf 15772246155) (lf 15772246155)) (node (lf 1135039063399415980) (lf 7674593222366639472676) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 24740957921293) (lf 117658683621392) (lf 24740957921293) (lf 24740957921293)) (node (lf 134702859493557) (lf 1144008871808335916) (lf 134702859493557) (lf 134702859493557)) (node (lf 103367511405016791359471638) (lf 8559964864919107715080) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 16443662547) (lf 936856486981271620) (lf 16443662547) (lf 16443662547))) (node (node (lf 14429642887) (lf 13087703092) (lf 14429642887) (lf 14429642887)) (node (lf 2056383) (lf 138550679928886) (lf 2056383) (lf 2056383)) (node (lf 1585320401457348688) (lf 828752500785184780) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 14020088513050675347516) (lf 8560262142076933308496) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 100617059377319) (lf 1135024762163740739) (lf 100617059377319) (lf 100617059377319)) (node (lf 47833655336967) (lf 140754333794312) (lf 47833655336967) (lf 47833655336967)) (node (lf 16040927463) (lf 8707800029585975410702) (lf 16040927463) (lf 16040927463)) (lf 3408153))) (node (node (node (lf 2617368583) (lf 3342697) (lf 2617368583) (lf 2617368583)) (node (lf 11142328850567594819598) (lf 117658213859356) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1712209) (lf 1130538759688732742) (lf 1712209) (lf 1712209)) (node (lf 132507192090799) (lf 140749837729828) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 9961448974183116652550) (lf 10469531676) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 65425170161703) (lf 819750793988456494) (lf 65425170161703) (lf 65425170161703)) (node (lf 6510288983) (lf 936849886690279432) (lf 6510288983) (lf 6510288983)) (node (lf 139104664576181) (lf 1062968271664152664) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10478164998020038606860) (lf 1135007172595253302) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12685058221) (lf 1144031961552699456) (lf 12685058221) (lf 12685058221)) (node (lf 1892581) (lf 972878683977744396) (lf 1892581) (lf 1892581)) (node (lf 141304358953199) (lf 9003056061838852423768) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 1333088032240467976) (lf 756690501989793808) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 48933166964805) (lf 140754333843470) (lf 48933166964805) (lf 48933166964805)) (node (lf 7047258153) (lf 7674584206371291693076) (lf 7047258153) (lf 7047258153)) (lf 3309863)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3350935) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 128105521160329) (lf 900818886352863248) (lf 128105521160329) (lf 128105521160329)) (node (lf 114912455614661) (lf 1130531060825522212) (lf 114912455614661) (lf 114912455614661)) (node (lf 7449960491) (lf 1153049057888632852) (lf 7449960491) (lf 7449960491))) (node (node (lf 2751537157) (lf 3506553) (lf 2751537157) (lf 2751537157)) (node (lf 1466419) (lf 1008898681950699560) (lf 1466419) (lf 1466419)) (node (lf 16309182611) (lf 1130538762238869612) (lf 16309182611) (lf 16309182611)) (node (lf 1657386792662171752) (lf 9002947946860493013028) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 10134659219) (lf 810742501865848876) (lf 10134659219) (lf 10134659219)) (node (lf 9076653869361651925158) (lf 8264961099116549947444) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1007711) (lf 8560226073697495678984) (lf 1007711) (lf 1007711)) (node (lf 135805995245751) (lf 8707800059272789360708) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1351717) (lf 13422362659) (lf 1351717) (lf 1351717)) (node (lf 175926223028284) (lf 139653010145376) (lf 175926223028284) (lf 175926223028284)) (node (lf 7852630117) (lf 9076842996352382992396) (lf 7852630117) (lf 7852630117)) (lf 3293443))) (node (node (node (lf 1089541) (lf 3293511) (lf 1089541) (lf 1089541)) (node (lf 59926403964965) (lf 963880277192015888) (lf 59926403964965) (lf 59926403964965)) (node (lf 128107668971721) (lf 140754334040102) (lf 128107668971721) (lf 128107668971721)) (node (lf 110016824881924623630630956) (lf 140749837615126) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 80396297311661228071944203) (lf 1597475) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 64324987412501) (lf 7379481350381815316524) (lf 64324987412501) (lf 64324987412501)) (node (lf 990910679371776148) (lf 7969633025762309292040) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 17248952557) (lf 1071957877524906022) (lf 17248952557) (lf 17248952557))) (node (node (lf 12147990677) (lf 963865988708352046) (lf 12147990677) (lf 12147990677)) (node (lf 516147) (lf 900819985864589366) (lf 516147) (lf 516147)) (node (lf 8389369885) (lf 1153051256106614792) (lf 8389369885) (lf 8389369885)) (node (lf 206716105719896) (lf 9002947965552190685254) (lf 206716105719896) (lf 206716105719896))) (node (node (lf 8412526040113757855906) (lf 16912449571) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1459221259681833026) (lf 1130494775062216712) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 9003074085041038983332) (lf 1153011674090078222) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3244301))) (node (node (node (lf 11074117765) (lf 3473761) (lf 11074117765) (lf 11074117765)) (node (lf 15906218125) (lf 783712101364776988) (lf 15906218125) (lf 15906218125)) (node (lf 16040730823) (lf 1130531062973005892) (lf 16040730823) (lf 16040730823)) (node (lf 69826572574827) (lf 9002758795676143108132) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 9887652997285959254020) (lf 123151745310736) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 103915996881045) (lf 117659287601196) (lf 103915996881045) (lf 103915996881045)) (node (lf 119311441649815) (lf 7969732104954111623176) (lf 119311441649815) (lf 119311441649815)) (node (lf 16309182643) (lf 936857586492899398) (lf 16309182643) (lf 16309182643))) (node (node (lf 5972877333) (lf 1008905279020490804) (lf 5972877333) (lf 5972877333)) (node (lf 1126004373065187498) (lf 9298167919530025418806) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 15101305041) (lf 7969732107153134878732) (lf 15101305041) (lf 15101305041)) (node (lf 139104664527037) (lf 9076770976141740277840) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 100617059360903) (lf 1080987063388209187) (lf 100617059360903) (lf 100617059360903)) (node (lf 12027736550504384708614) (lf 1130494775330652172) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16577847527) (lf 9076770939857856561166) (lf 16577847527) (lf 16577847527)) (lf 3440925))) (node (node (node (lf 4765048839) (lf 3162479) (lf 4765048839) (lf 4765048839)) (node (lf 12819226791) (lf 139648446742556) (lf 12819226791) (lf 12819226791)) (node (lf 62128917192721) (lf 1130533262801600592) (lf 62128917192721) (lf 62128917192721)) (node (lf 17114734831) (lf 8560172045895129923620) (lf 17114734831) (lf 17114734831))) (node (node (lf 1171595) (lf 1080953531236483100) (lf 1171595) (lf 1171595)) (node (lf 11437512780695877238806) (lf 11677466670) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 6510288969) (lf 1107986672530669576) (lf 6510288969) (lf 6510288969)) (node (lf 16980549813) (lf 1099005864776204392) (lf 16980549813) (lf 16980549813))) (node (node (lf 14832345229) (lf 109964249595968) (lf 14832345229) (lf 14832345229)) (node (lf 16980091053) (lf 1144052852273938496) (lf 16980091053) (lf 16980091053)) (node (lf 1876131) (lf 7674728317161321299980) (lf 1876131) (lf 1876131)) (node (lf 1153061709118554302) (lf 9076861052532334362712) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 101716168335525) (lf 11274616848) (lf 101716168335525) (lf 101716168335525)) (node (lf 57729796874311) (lf 1130511268542185492) (lf 57729796874311) (lf 57729796874311)) (node (lf 108807456308923179341512744) (lf 9076536755975767752724) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3375405)))) (node (node (node (node (lf 1335429) (lf 3473729) (lf 1335429) (lf 1335429)) (node (lf 3020251147) (lf 100059853537296) (lf 3020251147) (lf 3020251147)) (node (lf 119311039013063) (lf 1130538757407031332) (lf 119311039013063) (lf 119311039013063)) (node (lf 15906726059) (lf 6125057705276382412822) (lf 15906726059) (lf 15906726059))) (node (node (lf 4899282953) (lf 3391869) (lf 4899282953) (lf 4899282953)) (node (lf 3691405331) (lf 8855337967672552390696) (lf 3691405331) (lf 3691405331)) (node (lf 16443400389) (lf 140754334629998) (lf 16443400389) (lf 16443400389)) (node (lf 132507192107241) (lf 8707836070477622345764) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 945853788350218387) (lf 13087637548) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 9076653868811560468630) (lf 109963242962996) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 679963) (lf 1153035862943596552) (lf 679963) (lf 679963)) (node (lf 135805189939383) (lf 8707836088069808390212) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 88255274378863047984037892) (lf 1135017065582231619) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 21475369022) (lf 9298167937122211463254) (lf 21475369022) (lf 21475369022)) (node (lf 7852564517) (lf 1153002877996924942) (lf 7852564517) (lf 7852564517)) (lf 3449251))) (node (node (node (lf 4630585349) (lf 3178833) (lf 4630585349) (lf 4630585349)) (node (lf 11068532865973856059404) (lf 16912449552) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 8560262142083443769540) (lf 138003206307928) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 139104127639725) (lf 8560226081394077073430) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 11476787339) (lf 94568939094032) (lf 11476787339) (lf 11476787339)) (node (lf 11363716799950764670996) (lf 9297969755648862617644) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 1098999269854576788) (lf 7305577260705321746440) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 16175145169) (lf 7969930279830390702118) (lf 16175145169) (lf 16175145169))) (node (node (lf 5838659603) (lf 1135002774548742190) (lf 5838659603) (lf 5838659603)) (node (lf 417835) (lf 1144014369366474806) (lf 417835) (lf 417835)) (node (lf 2072797) (lf 6051171644292049518604) (lf 2072797) (lf 2072797)) (node (lf 1040507) (lf 8707836089169320017990) (lf 1040507) (lf 1040507))) (node (node (lf 1368103) (lf 17046683683) (lf 1368103) (lf 1368103)) (node (lf 1459221259480481796) (lf 1130517864806744072) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7047274567) (lf 1098979473678565390) (lf 7047274567) (lf 7047274567)) (lf 3408145))) (node (node (node (lf 13221798021) (lf 3162467) (lf 13221798021) (lf 13221798021)) (node (lf 1433647) (lf 819740898383806492) (lf 1433647) (lf 1433647)) (node (lf 13624729743) (lf 1130538759554515012) (lf 13624729743) (lf 13624729743)) (node (lf 69826438324271) (lf 891813892295540772) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 85771370446980) (lf 139648916504592) (lf 85771370446980) (lf 85771370446980)) (node (lf 9002857885867424759972) (lf 139649520484396) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 135804116164759) (lf 828753600028393480) (lf 135804116164759) (lf 135804116164759)) (node (lf 7852679221) (lf 972891881070067792) (lf 7852679221) (lf 7852679221))) (node (node (lf 153937533648904) (lf 1144013272338382900) (lf 153937533648904) (lf 153937533648904)) (node (lf 4362575901) (lf 1008916274136809536) (lf 4362575901) (lf 4362575901)) (node (lf 17248821465) (lf 9076536751577721241612) (lf 17248821465) (lf 17248821465)) (node (lf 9335178535360133824700) (lf 1153049061915164752) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 8486285992611741450374) (lf 1135030264486920288) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 127008023060679) (lf 1130517865075179532) (lf 127008023060679) (lf 127008023060679)) (node (lf 16577781927) (lf 1153052356020912142) (lf 16577781927) (lf 16577781927)) (lf 3178789))) (node (node (node (lf 13355786375) (lf 3342703) (lf 13355786375) (lf 13355786375)) (node (lf 131403384971407) (lf 94569274638376) (lf 131403384971407) (lf 131403384971407)) (node (lf 15101206729) (lf 140754334384208) (lf 15101206729) (lf 15101206729)) (node (lf 140203773485231) (lf 1153029267752779812) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1433743) (lf 900812295390167080) (lf 1433743) (lf 1433743)) (node (lf 135802102669491) (lf 8265042160611307880494) (lf 135802102669491) (lf 135802102669491)) (node (lf 15101272279) (lf 7969876220142187741192) (lf 15101272279) (lf 15101272279)) (node (lf 8523800691) (lf 140753327554668) (lf 8523800691) (lf 8523800691))) (node (node (lf 1564815) (lf 1597504) (lf 1564815) (lf 1564815)) (node (lf 4362592311) (lf 138551887888456) (lf 4362592311) (lf 4362592311)) (node (lf 1892515) (lf 7969885229540465754124) (lf 1892515) (lf 1892515)) (node (lf 141304358904033) (lf 1153056759033544792) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 101716168335497) (lf 1144006672784883728) (lf 101716168335497) (lf 101716168335497)) (node (lf 57729259986953) (lf 1130531059751780372) (lf 57729259986953) (lf 57729259986953)) (node (lf 132506789388489) (lf 972878684514615316) (lf 132506789388489) (lf 132506789388489)) (lf 3359023)))) (node (node (node (node (lf 1335431) (lf 3178821) (lf 1335431) (lf 1335431)) (node (lf 11745468587) (lf 1135007169977434128) (lf 11745468587) (lf 11745468587)) (node (lf 119310502125705) (lf 1130512369261789222) (lf 119310502125705) (lf 119310502125705)) (node (lf 9224444023324234301610) (lf 7674584207470803320854) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 92368171745412) (lf 3539325) (lf 92368171745412) (lf 92368171745412)) (node (lf 12148170899) (lf 123156577386536) (lf 12148170899) (lf 12148170899)) (node (lf 14832836757) (lf 5239505895649074839560) (lf 14832836757) (lf 14832836757)) (node (lf 132507192074449) (lf 1153049058962374692) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1946329093) (lf 1135001675037114412) (lf 1946329093) (lf 1946329093)) (node (lf 101717040857256) (lf 131953475846196) (lf 101717040857256) (lf 101717040857256)) (node (lf 2056413) (lf 9076770936559321677832) (lf 2056413) (lf 2056413)) (node (lf 1112522164304265398) (lf 9003056050843736145988) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 125905692598437) (lf 14362001475) (lf 125905692598437) (lf 125905692598437)) (node (lf 581699) (lf 9372081019704308629600) (lf 581699) (lf 581699)) (node (lf 15638241477) (lf 7231862345302922264590) (lf 15638241477) (lf 15638241477)) (lf 3383707))) (node (node (node (lf 2483200005) (lf 3424599) (lf 2483200005) (lf 2483200005)) (node (lf 95119232770189) (lf 1144037459110920208) (lf 95119232770189) (lf 95119232770189)) (node (lf 8560262142083443769480) (lf 138005085356148) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 139104127590573) (lf 9076861016248450646038) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 15944059559947) (lf 286736) (lf 15944059559947) (lf 15944059559947)) (node (lf 99517816152213) (lf 963864884029161516) (lf 99517816152213) (lf 99517816152213)) (node (lf 65426915254295) (lf 828744803935240200) (lf 65426915254295) (lf 65426915254295)) (node (lf 7986913395) (lf 8707908129171172032550) (lf 7986913395) (lf 7986913395))) (node (node (lf 12282159251) (lf 98966985769012) (lf 12282159251) (lf 12282159251)) (node (lf 1548459) (lf 9371846809433940754486) (lf 1548459) (lf 1548459)) (node (lf 8523620447) (lf 6051198665889813790732) (lf 8523620447) (lf 8523620447)) (node (lf 2089211) (lf 1153049061244076102) (lf 2089211) (lf 2089211))) (node (node (lf 88859811120685952419553314) (lf 1008923970718318659) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 15369543813) (lf 1130534357481406472) (lf 15369543813) (lf 15369543813)) (node (lf 7449927719) (lf 7969885230639977381902) (lf 7449927719) (lf 7449927719)) (lf 3391763))) (node (node (node (lf 1543577607) (lf 3342691) (lf 1543577607) (lf 1543577607)) (node (lf 11142112669538808283150) (lf 10469507100) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 114362766901390) (lf 1130531063107223622) (lf 114362766901390) (lf 114362766901390)) (node (lf 13503584177088541540398) (lf 1062950678135930916) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 1171471) (lf 819740898585133084) (lf 1171471) (lf 1171471)) (node (lf 9002857885867424645268) (lf 9371954890327439704108) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1108004270019068054) (lf 8707610875103090622472) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 7852564533) (lf 1098992670636671056) (lf 7852564533) (lf 7852564533))) (node (node (lf 221195) (lf 1008906383028650038) (lf 221195) (lf 221195)) (node (lf 8389107765) (lf 16107044928) (lf 8389107765) (lf 8389107765)) (node (lf 876645) (lf 1153012773467504652) (lf 876645) (lf 876645)) (node (lf 14093884496544902529086) (lf 1153051260938453072) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 22542605918217) (lf 1144046257687216240) (lf 22542605918217) (lf 22542605918217)) (node (lf 15503777927) (lf 1130493675953225742) (lf 15503777927) (lf 15503777927)) (node (lf 7584161895) (lf 6125057704176870785044) (lf 7584161895) (lf 7584161895)) (lf 3326245))) (node (node (node (lf 11208417415) (lf 3482023) (lf 11208417415) (lf 11208417415)) (node (lf 16174669997) (lf 8264925063722461151272) (lf 16174669997) (lf 16174669997)) (node (lf 131956429430984) (lf 1130538760896692312) (lf 131956429430984) (lf 131956429430984)) (node (lf 16040911023) (lf 8781541981979301953572) (lf 16040911023) (lf 16040911023))) (node (node (lf 44531361882121) (lf 13087604776) (lf 44531361882121) (lf 44531361882121)) (node (lf 101717107859607) (lf 123156980039726) (lf 101717107859607) (lf 101717107859607)) (node (lf 123159866687688) (lf 7674737322161552801800) (lf 123159866687688) (lf 123159866687688)) (node (lf 8523800663) (lf 140753864425588) (lf 8523800663) (lf 8523800663))) (node (node (lf 1335331) (lf 123158389325888) (lf 1335331) (lf 1335331)) (node (lf 8523341879) (lf 9372026963314640552008) (lf 8523341879) (lf 8523341879)) (node (lf 1990851) (lf 8560226075896518934540) (lf 1990851) (lf 1990851)) (node (lf 141304291885280) (lf 1153056760107286632) (lf 141304291885280) (lf 141304291885280))) (node (node (lf 11342749833) (lf 1008900880973791248) (lf 11342749833) (lf 11342749833)) (node (lf 57730333745221) (lf 138001058545686) (lf 57730333745221) (lf 57730333745221)) (node (lf 1080992019110461640) (lf 7674737328758622568468) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3359031))))) (node (node (node (node (node (lf 155653) (lf 3359035) (lf 155653) (lf 155653)) (node (lf 12416524425) (lf 1135002771930857488) (lf 12416524425) (lf 12416524425)) (node (lf 57729796874249) (lf 1130511269615927332) (lf 57729796874249) (lf 57729796874249)) (node (lf 1080992018976014504) (lf 8707800032884510294036) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 1140924423) (lf 3408249) (lf 1140924423) (lf 1140924423)) (node (lf 16107552940) (lf 9371765736944066543656) (lf 16107552940) (lf 16107552940)) (node (lf 1728659) (lf 1130538761970434152) (lf 1728659) (lf 1728659)) (node (lf 62129856946257) (lf 8560226089090658467876) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1543675923) (lf 1134999476013858856) (lf 1543675923) (lf 1543675923)) (node (lf 105015642742935) (lf 8855446057362144362542) (lf 105015642742935) (lf 105015642742935)) (node (lf 761883) (lf 9076689871766028861448) (lf 761883) (lf 761883)) (node (lf 69826975031351) (lf 1153030369411907652) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1368227) (lf 138551552344128) (lf 1368227) (lf 1368227)) (node (lf 1564847) (lf 139652339056726) (lf 1564847) (lf 1564847)) (node (lf 7852597349) (lf 8781623033578455236620) (lf 7852597349) (lf 7852597349)) (lf 3187075))) (node (node (node (lf 1335443) (lf 3162439) (lf 1335443) (lf 1335443)) (node (lf 15771984011) (lf 138546787123216) (lf 15771984011) (lf 15771984011)) (node (lf 128107668906181) (lf 1130534359494672422) (lf 128107668906181) (lf 128107668906181)) (node (lf 68727060930605) (lf 1153011674626949142) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 109962438189188) (lf 3473791) (lf 109962438189188) (lf 109962438189188)) (node (lf 1482805) (lf 9371909852132142661672) (lf 1482805) (lf 1482805)) (node (lf 14832672917) (lf 9076428662987640897544) (lf 14832672917) (lf 14832672917)) (node (lf 141303419347177) (lf 972878685722574886) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 12147925139) (lf 11678277678) (lf 12147925139) (lf 12147925139)) (node (lf 499755) (lf 9298167918430513791028) (lf 499755) (lf 499755)) (node (lf 1810525) (lf 1153049057083326472) (lf 1810525) (lf 1810525)) (node (lf 7986815065) (lf 7969930297422576746566) (lf 7986815065) (lf 7986815065))) (node (node (lf 125906229502117) (lf 16107462768) (lf 125906229502117) (lf 125906229502117)) (node (lf 1663171) (lf 1130484879457419272) (lf 1663171) (lf 1663171)) (node (lf 16443547845) (lf 8781388847497343172622) (lf 16443547845) (lf 16443547845)) (lf 3490059))) (node (node (node (lf 11074084997) (lf 3375457) (lf 11074084997) (lf 11074084997)) (node (lf 15906218149) (lf 9297915703657241051164) (lf 15906218149) (lf 15906218149)) (node (lf 14027415751) (lf 1130512371275055172) (lf 14027415751) (lf 14027415751)) (node (lf 1135037413930598572) (lf 7969741127546529169444) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 24740957888517) (lf 117653516083216) (lf 24740957888517) (lf 24740957888517)) (node (lf 101716973625493) (lf 109962706092076) (lf 101716973625493) (lf 101716973625493)) (node (lf 103367511432038939215052822) (lf 1153003977105915912) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16443662515) (lf 972885284000301124) (lf 16443662515) (lf 16443662515))) (node (node (lf 14429905047) (lf 963869287243235380) (lf 14429905047) (lf 14429905047)) (node (lf 1466539) (lf 139650191573046) (lf 1466539) (lf 1466539)) (node (lf 1585320401457315920) (lf 7231862344203410636812) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 14020088513050675216444) (lf 8707836094666878156880) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 127005338443943) (lf 1144031964036055126) (lf 127005338443943) (lf 127005338443943)) (node (lf 12027664485213765386246) (lf 1130481581190922252) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 16577798375) (lf 9076734911060837531662) (lf 16577798375) (lf 16577798375)) (lf 3424537))) (node (node (node (lf 4764852231) (lf 3539307) (lf 4764852231) (lf 4764852231)) (node (lf 11745452199) (lf 123155772080156) (lf 11745452199) (lf 11745452199)) (node (lf 62128917192777) (lf 140754334302278) (lf 62128917192777) (lf 62128917192777)) (node (lf 140203907735783) (lf 7305793448880598712356) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1215997189231337478) (lf 13087506460) (lf 1215997189231337478) (lf 1215997189231337478)) (node (lf 65424633159703) (lf 100067235512366) (lf 65424633159703) (lf 65424633159703)) (node (lf 6510288983) (lf 972878683709308936) (lf 6510288983) (lf 6510288983)) (node (lf 16443662517) (lf 1098997068683182168) (lf 16443662517) (lf 16443662517))) (node (node (lf 10537312397) (lf 1135007169977540662) (lf 10537312397) (lf 10537312397)) (node (lf 12685058205) (lf 1080987063388209216) (lf 12685058205) (lf 12685058205)) (node (lf 1925349) (lf 1044936278015803404) (lf 1925349) (lf 1925349)) (node (lf 141304358953151) (lf 9076843038133824847960) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 1333122667058085896) (lf 10469212176) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 57729259987013) (lf 1130493676355878932) (lf 57729259987013) (lf 57729259987013)) (node (lf 7584161865) (lf 7969732111551181389844) (lf 7584161865) (lf 7584161865)) (lf 3326247)))) (node (node (node (node (lf 1106053) (lf 3375425) (lf 1106053) (lf 1106053)) (node (lf 8560118005452542083208) (lf 12080021520) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 119310502125765) (lf 1130533259848810532) (lf 119310502125765) (lf 119310502125765)) (node (lf 109412288176133265261412394) (lf 9076861015148939018260) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 2751602697) (lf 3539321) (lf 2751602697) (lf 2751602697)) (node (lf 3691421747) (lf 109962437656616) (lf 3691421747) (lf 3691421747)) (node (lf 14564352197) (lf 140754334613612) (lf 14564352197) (lf 14564352197)) (node (lf 1657386792662171728) (lf 9076734923155465437220) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 12013707411) (lf 94568939257900) (lf 12013707411) (lf 12013707411)) (node (lf 9076653869361651925142) (lf 12080119860) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 778267) (lf 8707800026287440527368) (lf 778267) (lf 778267)) (node (lf 140204310323415) (lf 9002947964452679057476) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 29140078370853) (lf 13422362691) (lf 29140078370853) (lf 29140078370853)) (node (lf 175926223028284) (lf 138554572243056) (lf 175926223028284) (lf 175926223028284)) (node (lf 7315693637) (lf 9076861010750892507148) (lf 7315693637) (lf 7315693637)) (lf 3318163))) (node (node (node (lf 872488965) (lf 3342663) (lf 872488965) (lf 872488965)) (node (lf 59926403915789) (lf 14362001424) (lf 59926403915789) (lf 59926403915789)) (node (lf 119311039013001) (lf 138001864130628) (lf 119311039013001) (lf 119311039013001)) (node (lf 13429734148749317144620) (lf 7674737329858134196246) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 9597722763) (lf 1335363) (lf 9597722763) (lf 9597722763)) (node (lf 64324987297813) (lf 8264925065921484406828) (lf 64324987297813) (lf 64324987297813)) (node (lf 1098999269854691476) (lf 9076437670186895654920) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 16175177937) (lf 1107986674543935526) (lf 16175177937) (lf 16175177937))) (node (node (lf 12147925125) (lf 963865983540813870) (lf 12147925125) (lf 12147925125)) (node (lf 516139) (lf 12214337590) (lf 516139) (lf 516139)) (node (lf 1843421) (lf 1153052355618258952) (lf 1843421) (lf 1843421)) (node (lf 206715971502168) (lf 9076734941847163109446) (lf 206715971502168) (lf 206715971502168))) (node (node (lf 8412490009117514285188) (lf 16912769148) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1459205866317692932) (lf 138001058430984) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 1892455) (lf 936849887092932622) (lf 1892455) (lf 1892455)) (lf 3162383))) (node (node (node (lf 13221601413) (lf 3490145) (lf 13221601413) (lf 13221601413)) (node (lf 103915460010125) (lf 9371729701549977747484) (lf 103915460010125) (lf 103915460010125)) (node (lf 14027382927) (lf 1130533261996294212) (lf 14027382927) (lf 14027382927)) (node (lf 62129856929839) (lf 9076545771971115532324) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 95118293049483) (lf 123158389325840) (lf 95118293049483) (lf 95118293049483)) (node (lf 134702859460757) (lf 123156845821996) (lf 134702859460757) (lf 134702859460757)) (node (lf 135804250415255) (lf 8560027915313891016712) (lf 135804250415255) (lf 135804250415255)) (node (lf 9224480056519836713138) (lf 1044943977549987910) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5972877321) (lf 1008913530995081268) (lf 5972877321) (lf 5972877321)) (node (lf 1548349) (lf 9371954895824997842998) (lf 1548349) (lf 1548349)) (node (lf 17248821469) (lf 8560027917512914272268) (lf 17248821469) (lf 17248821469)) (node (lf 9445872513900345131228) (lf 1153040265822011472) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 127005875298439) (lf 1080987063388209219) (lf 127005875298439) (lf 127005875298439)) (node (lf 14430052551) (lf 101164465217548) (lf 14430052551) (lf 14430052551)) (node (lf 16040911047) (lf 1153040261392826382) (lf 16040911047) (lf 16040911047)) (lf 3473693))) (node (node (node (lf 9597689991) (lf 3211631) (lf 9597689991) (lf 9597689991)) (node (lf 11745419407) (lf 9371909845535072895004) (lf 11745419407) (lf 11745419407)) (node (lf 1513271053890756680) (lf 1130534362313244752) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 140203907735727) (lf 8781532974780047196196) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 11745222795) (lf 1144003926019784732) (lf 11745222795) (lf 11745222795)) (node (lf 11437512784544503480342) (lf 1008901980485582894) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 6510288969) (lf 140749837500424) (lf 6510288969) (lf 6510288969)) (node (lf 16443547829) (lf 1108013064030961768) (lf 16443547829) (lf 16443547829))) (node (node (lf 990895282651824268) (lf 524323) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 16980091037) (lf 117661166649416) (lf 16980091037) (lf 16980091037)) (node (lf 1925351) (lf 7969876222341210996748) (lf 1925351) (lf 1925351)) (node (lf 1148555360443678910) (lf 1153051261475323992) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 12416524455) (lf 963862685005709328) (lf 12416524455) (lf 12416524455)) (node (lf 44535120453641) (lf 1130512368053829652) (lf 44535120453641) (lf 44535120453641)) (node (lf 132506789404873) (lf 1153011674492731412) (lf 132506789404873) (lf 132506789404873)) (lf 3391789)))) (node (node (node (node (lf 1597573) (lf 3506497) (lf 1597573) (lf 1597573)) (node (lf 7181017131) (lf 900819985864507408) (lf 7181017131) (lf 7181017131)) (node (lf 128107132035271) (lf 140754334023716) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040943819) (lf 828752501456273430) (lf 16040943819) (lf 16040943819))) (node (node (lf 79791760605864921497911300) (lf 3416479) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 7717969971) (lf 9298059825442386935848) (lf 7717969971) (lf 7717969971)) (node (lf 14161584277) (lf 1130538762775740532) (lf 14161584277) (lf 14161584277)) (node (lf 141303419363565) (lf 8781623046772594769956) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1220629) (lf 963864889196724268) (lf 1220629) (lf 1220629)) (node (lf 101717107974313) (lf 8265042163909842763828) (lf 101717107974313) (lf 101717107974313)) (node (lf 104576584825608356753915930) (lf 8560262102494514708488) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1144050111280365782) (lf 9002983993249698086980) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 88255274414891845003001860) (lf 1135017070347386952) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 21475369020) (lf 9371954913417183887446) (lf 21475369020) (lf 21475369020)) (node (lf 6778560549) (lf 6051207674188580175886) (lf 6778560549) (lf 6778560549)) (lf 3482023))) (node (node (node (lf 1409392645) (lf 3211601) (lf 1409392645) (lf 1409392645)) (node (lf 11611234469) (lf 17046683664) (lf 11611234469) (lf 11611234469)) (node (lf 7969930299079227113608) (lf 138004280049768) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 139104396091621) (lf 8707800033984021921814) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 13624270987) (lf 100060054863888) (lf 13624270987) (lf 13624270987)) (node (lf 101716973740197) (lf 100067101294636) (lf 101716973740197) (lf 101716973740197)) (node (lf 1761367) (lf 7674512142180183867400) (lf 1761367) (lf 1761367)) (node (lf 17248952529) (lf 8707800042780114944038) (lf 17248952529) (lf 17248952529))) (node (node (lf 3691175943) (lf 1144009973803499566) (lf 3691175943) (lf 3691175943)) (node (lf 94905178124558540946620442) (lf 109963377180726) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1810589) (lf 828740406157099020) (lf 1810589) (lf 1810589)) (node (lf 1007731) (lf 9076770970644182138950) (lf 1007731) (lf 1007731))) (node (node (lf 30239724216359) (lf 17046986878) (lf 30239724216359) (lf 30239724216359)) (node (lf 15369576645) (lf 1130522262853320712) (lf 15369576645) (lf 15369576645)) (node (lf 7047274535) (lf 1107986672933322766) (lf 7047274535) (lf 7047274535)) (lf 3457297))) (node (node (node (lf 7231862348606289805445) (lf 3195235) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 61026049810471) (lf 100066027552796) (lf 61026049810471) (lf 61026049810471)) (node (lf 16040681615) (lf 140754334285892) (lf 16040681615) (lf 16040681615)) (node (lf 13503584177088541573222) (lf 936849888569327652) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 94567463469188) (lf 774708756574732316) (lf 94567463469188) (lf 94567463469188)) (node (lf 9002857885867424759956) (lf 8265105209906579554348) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 135804116066455) (lf 7674593206973476683784) (lf 135804116066455) (lf 135804116066455)) (node (lf 68727329415221) (lf 1044949475108126800) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 153937533632520) (lf 100066497396790) (lf 153937533632520) (lf 153937533632520)) (node (lf 8389140541) (lf 1144024264971190336) (lf 8389140541) (lf 8389140541)) (node (lf 17248821457) (lf 1153011673955860492) (lf 17248821457) (lf 17248821457)) (node (lf 2089087) (lf 8781713142954398154832) (lf 2089087) (lf 2089087))) (node (node (lf 8486322021408760414342) (lf 1144037461594194016) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 118210990497927) (lf 1130531059214909452) (lf 118210990497927) (lf 118210990497927)) (node (lf 15503777959) (lf 6051207677487115059220) (lf 15503777959) (lf 15503777959)) (lf 3195173))) (node (node (node (lf 10134610055) (lf 3375473) (lf 10134610055) (lf 10134610055)) (node (lf 131403384938639) (lf 6715398561528040243240) (lf 131403384938639) (lf 131403384938639)) (node (lf 16174948553) (lf 1130531064315183192) (lf 16174948553) (lf 16174948553)) (node (lf 16040943791) (lf 7674737337554715590692) (lf 16040943791) (lf 16040943791))) (node (node (lf 9346855575561) (lf 900827139132686376) (lf 9346855575561) (lf 9346855575561)) (node (lf 105015777091751) (lf 9298059828740921819182) (lf 105015777091751) (lf 105015777091751)) (node (lf 14564384969) (lf 8560172030501967134728) (lf 14564384969) (lf 14564384969)) (node (lf 7986896983) (lf 1108016362565845102) (lf 7986896983) (lf 7986896983))) (node (node (lf 12751913102) (lf 117653516083264) (lf 12751913102) (lf 12751913102)) (node (lf 4362592303) (lf 139651399532616) (lf 4362592303) (lf 4362592303)) (node (lf 1990891) (lf 8560181039900245147660) (lf 1990891) (lf 1990891)) (node (lf 141304224686305) (lf 8781713156148537688168) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 128105521160359) (lf 94562295316496) (lf 128105521160359) (lf 128105521160359)) (node (lf 48933703852101) (lf 1130533258775068692) (lf 48933703852101) (lf 48933703852101)) (node (lf 132506789388457) (lf 140749837598740) (lf 132506789388457) (lf 132506789388457)) (lf 3457327)))) (node (node (node (node (lf 1597575) (lf 3195205) (lf 1597575) (lf 1597575)) (node (lf 11611234443) (lf 524304) (lf 11611234443) (lf 11611234443)) (node (lf 128106595147913) (lf 1130517866820010022) (lf 128106595147913) (lf 128106595147913)) (node (lf 1941613) (lf 8560027923010472411158) (lf 1941613) (lf 1941613))) (node (node (lf 109960357789828) (lf 3359103) (lf 109960357789828) (lf 109960357789828)) (node (lf 16308936883) (lf 131952670539816) (lf 16308936883) (lf 16308936883)) (node (lf 16443449541) (lf 828739306377019400) (lf 16443449541) (lf 16443449541)) (node (lf 16175194345) (lf 9076861023945032040484) (lf 16175194345) (lf 16175194345))) (node (node (lf 3557007381) (lf 1144008874291871788) (lf 3557007381) (lf 3557007381)) (node (lf 12416630952) (lf 138550545711156) (lf 12416630952) (lf 12416630952)) (node (lf 1728715) (lf 1153040260990173192) (lf 1728715) (lf 1728715)) (node (lf 1144050110474928310) (lf 1153049061109858372) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 99517145063557) (lf 14362894422) (lf 99517145063557) (lf 99517145063557)) (node (lf 614467) (lf 137997836312584) (lf 614467) (lf 614467)) (node (lf 15638241445) (lf 7305649321597894688782) (lf 15638241445) (lf 15638241445)) (lf 3178761))) (node (node (node (lf 4630683653) (lf 3490135) (lf 4630683653) (lf 4630683653)) (node (lf 130303739125925) (lf 1144052852273938448) (lf 130303739125925) (lf 130303739125925)) (node (lf 8560262142083443753096) (lf 135252279214107) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1135039063399416036) (lf 828753601907441700) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 24740152582155) (lf 1335312) (lf 24740152582155) (lf 24740152582155)) (node (lf 134702322573461) (lf 1008900880973955116) (lf 134702322573461) (lf 134702322573461)) (node (lf 65426780905495) (lf 7305586267904576503816) (lf 65426780905495) (lf 65426780905495)) (node (lf 7986896947) (lf 1153049059096592422) (lf 7986896947) (lf 7986896947))) (node (node (lf 14429642899) (lf 98960543318068) (lf 14429642899) (lf 14429642899)) (node (lf 2056381) (lf 117659958689846) (lf 2056381) (lf 2056381)) (node (lf 8523604055) (lf 6051207673089068548108) (lf 8523604055) (lf 8523604055)) (node (lf 2056435) (lf 9076861042636729712710) (lf 2056435) (lf 2056435))) (node (node (lf 88859811084653856798556166) (lf 1080981565829988419) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1026930679425286276) (lf 1130537656016338952) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7986798663) (lf 8560181040999756775438) (lf 7986798663) (lf 7986798663)) (lf 3178773))) (node (node (node (lf 2617319431) (lf 3178857) (lf 2617319431) (lf 2617319431)) (node (lf 11142328850567594852390) (lf 1144000075715313692) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 130855844003982) (lf 1130533262130511942) (lf 130855844003982) (lf 130855844003982)) (node (lf 13503584176538450182190) (lf 1071957877390688292) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 25839664226315) (lf 89620667170844) (lf 25839664226315) (lf 25839664226315)) (node (lf 1499191) (lf 7379508373079091216430) (lf 1499191) (lf 1499191)) (node (lf 1108004270018969750) (lf 1153012773199069192) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 68727329300533) (lf 1107999869891428432) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 1286173) (lf 1008906378532118582) (lf 1286173) (lf 1286173)) (node (lf 4094009373) (lf 16912449600) (lf 4094009373) (lf 4094009373)) (node (lf 827459) (lf 882806691430170636) (lf 827459) (lf 827459)) (node (lf 14093884496544902398014) (lf 1153056758496673872) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 57727112241189) (lf 1144052854756982908) (lf 57727112241189) (lf 57727112241189)) (node (lf 8486466154191170060422) (lf 1130494775464869902) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7047274537) (lf 828752501322055700) (lf 7047274537) (lf 7047274537)) (lf 3162407))) (node (node (node (lf 13355901063) (lf 3391859) (lf 13355901063) (lf 13355901063)) (node (lf 16174669993) (lf 7379508369780556333096) (lf 16174669993) (lf 16174669993)) (node (lf 1728595) (lf 140754334449752) (lf 1728595) (lf 1728595)) (node (lf 17114718383) (lf 9002902910864219226148) (lf 17114718383) (lf 17114718383))) (node (node (lf 1224988445433233416) (lf 963877533915988008) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 135802102669479) (lf 131953073193006) (lf 135802102669479) (lf 135802102669479)) (node (lf 778333) (lf 7969885227341442498568) (lf 778333) (lf 778333)) (node (lf 8523800631) (lf 140753998643318) (lf 8523800631) (lf 8523800631))) (node (node (lf 303139) (lf 131952334995520) (lf 303139) (lf 303139)) (node (lf 8523341871) (lf 9372081006510169096264) (lf 8523341871) (lf 8523341871)) (node (lf 1990819) (lf 9076734909961325903884) (lf 1990819) (lf 1990819)) (node (lf 1157564759124345056) (lf 9076870070726705397868) (lf 1157564759124345056) (lf 1157564759124345056))) (node (node (lf 15637749925) (lf 1135001672419213328) (lf 15637749925) (lf 15637749925)) (node (lf 48933166948361) (lf 1130531059885998102) (lf 48933166948361) (lf 48933166948361)) (node (lf 1080992019110461608) (lf 8560181044298291658772) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3408183))))) (node (node (node (node (node (lf 548871) (lf 3391803) (lf 548871) (lf 548871)) (node (lf 15637881001) (lf 1144009971319816208) (lf 15637881001) (lf 15637881001)) (node (lf 57730333745161) (lf 1130512369127571492) (lf 57730333745161) (lf 57730333745161)) (node (lf 1925227) (lf 1153040261795479572) (lf 1925227) (lf 1925227))) (node (node (lf 2751537159) (lf 3424633) (lf 2751537159) (lf 2751537159)) (node (lf 16107552936) (lf 900812289283194920) (lf 16107552936) (lf 16107552936)) (node (lf 16309215443) (lf 140754334580840) (lf 16309215443) (lf 16309215443)) (node (lf 62129856913489) (lf 8707800041680603316260) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 3422724115) (lf 1144006675268616232) (lf 3422724115) (lf 3422724115)) (node (lf 135801968320663) (lf 9298167915131978907694) (lf 135801968320663) (lf 135801968320663)) (node (lf 778323) (lf 1153030365385375752) (lf 778323) (lf 778323)) (node (lf 140204310421719) (lf 7969930296323065118788) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 1400995) (lf 139648916504640) (lf 1400995) (lf 1400995)) (node (lf 17114325167) (lf 131956428636256) (lf 17114325167) (lf 17114325167)) (node (lf 7047258181) (lf 9076770938758344933388) (lf 7047258181) (lf 7047258181)) (lf 3195139))) (node (node (node (lf 1597587) (lf 3211591) (lf 1597587) (lf 1597587)) (node (lf 8633859947400709554314) (lf 139646432968720) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 119310502109321) (lf 1130537658029604902) (lf 119310502109321) (lf 119310502109321)) (node (lf 68726792429613) (lf 936849887629803542) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 1006739467) (lf 3506559) (lf 1006739467) (lf 1006739467)) (node (lf 29140480991253) (lf 9298167911833444024360) (lf 29140480991253) (lf 29140480991253)) (node (lf 16443285653) (lf 1152998479547695112) (lf 16443285653) (lf 16443285653)) (node (lf 16175177961) (lf 1044936279760633894) (lf 16175177961) (lf 16175177961))) (node (node (lf 99516339626117) (lf 11677491246) (lf 99516339626117) (lf 99516339626117)) (node (lf 499739) (lf 9371954894725486215220) (lf 499739) (lf 499739)) (node (lf 8389402717) (lf 9003074032256896827400) (lf 8389402717) (lf 8389402717)) (node (lf 7852597337) (lf 8560226107782356140102) (lf 7852597337) (lf 7852597337))) (node (node (lf 125906229436549) (lf 16107044931) (lf 125906229436549) (lf 125906229436549)) (node (lf 1728707) (lf 1130485978969063432) (lf 1728707) (lf 1728707)) (node (lf 16443547813) (lf 9002749776382260445198) (lf 16443547813) (lf 16443547813)) (lf 3522827))) (node (node (node (lf 13221568645) (lf 3408225) (lf 13221568645) (lf 13221568645)) (node (lf 12684992653) (lf 9371702679952213475356) (lf 12684992653) (lf 12684992653)) (node (lf 16040730827) (lf 1130517868833275972) (lf 16040730827) (lf 16040730827)) (node (lf 1135039063399366828) (lf 8560036937906308562980) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 80999653353768227677749252) (lf 117660831105040) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 134702591025317) (lf 8265042159511796252716) (lf 134702591025317) (lf 134702591025317)) (node (lf 119311441748167) (lf 828752500516749320) (lf 119311441748167) (lf 119311441748167)) (node (lf 16577880275) (lf 1044942878038360132) (lf 16577880275) (lf 16577880275))) (node (node (lf 963870385950048390) (lf 963869282075697204) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 2056371) (lf 8265105215404137693238) (lf 2056371) (lf 2056371)) (node (lf 1585320401323098192) (lf 7305649320498383061004) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 14020088513050138345532) (lf 8781623070961850581072) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 100616656707719) (lf 1144031961552699459) (lf 100616656707719) (lf 100616656707719)) (node (lf 12027736542807803314182) (lf 1130484879725854732) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15638257863) (lf 8560262105793049591822) (lf 15638257863) (lf 15638257863)) (lf 3490073))) (node (node (node (lf 2617434119) (lf 3178861) (lf 2617434119) (lf 2617434119)) (node (lf 11745452175) (lf 131951865233436) (lf 11745452175) (lf 11745452175)) (node (lf 53331750363153) (lf 1130522267685158992) (lf 53331750363153) (lf 53331750363153)) (node (lf 16175194343) (lf 7674728330355460833316) (lf 16175194343) (lf 16175194343))) (node (node (lf 1215997189164187654) (lf 963856087936163868) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 11437512784544503578662) (lf 8264961095818015064110) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 5973401673) (lf 1044936277747367944) (lf 5973401673) (lf 5973401673)) (node (lf 16980549861) (lf 1108004267937939544) (lf 16980549861) (lf 16980549861))) (node (node (lf 12684861589) (lf 1144014371850010678) (lf 12684861589) (lf 12684861589)) (node (lf 16980091061) (lf 1135030259721961536) (lf 16980091061) (lf 16980091061)) (node (lf 1990885) (lf 1098979473544347660) (lf 1990885) (lf 1990885)) (node (lf 140204310388927) (lf 1153049062452035672) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1333122667058069512) (lf 92363272028176) (lf 1333122667058069512) (lf 1333122667058069512)) (node (lf 40136939708425) (lf 1130494775867523092) (lf 40136939708425) (lf 40136939708425)) (node (lf 7584161833) (lf 8560027921910960783380) (lf 7584161833) (lf 7584161833)) (lf 3424553)))) (node (node (node (node (lf 1138821) (lf 3408193) (lf 1138821) (lf 1138821)) (node (lf 1400875) (lf 1008905279020367888) (lf 1400875) (lf 1400875)) (node (lf 128106595147973) (lf 1130534359360454692) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040960235) (lf 1153052356423565332) (lf 16040960235) (lf 16040960235))) (node (node (lf 4899086345) (lf 3187075) (lf 4899086345) (lf 4899086345)) (node (lf 3557187603) (lf 7896107275837910876200) (lf 3557187603) (lf 3557187603)) (node (lf 16443449555) (lf 1130537662861443182) (lf 16443449555) (lf 16443449555)) (node (lf 1657386792662138960) (lf 1153035864822644772) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 12013723795) (lf 11544059948) (lf 12013723795) (lf 12013723795)) (node (lf 9076626847213796245654) (lf 1008905279020466228) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 680011) (lf 9002947931467330224136) (lf 680011) (lf 680011)) (node (lf 140204310323383) (lf 1153035866970128452) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 88253503491431971867082756) (lf 13423370312) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 175926223028284) (lf 139654083887216) (lf 175926223028284) (lf 175926223028284)) (node (lf 7315693605) (lf 1153052355886694412) (lf 7315693605) (lf 7315693605)) (lf 3326211))) (node (node (node (lf 1409359877) (lf 3424585) (lf 1409359877) (lf 1409359877)) (node (lf 11068316684945203691532) (lf 15033171984) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 128107132035209) (lf 138001998348358) (lf 128107132035209) (lf 128107132035209)) (node (lf 139104396091627) (lf 8560181045397803286550) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 11476770955) (lf 107212852920336) (lf 11476770955) (lf 11476770955)) (node (lf 11363716799950764785700) (lf 98967589650476) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 1098997070428668052) (lf 1152999579059339272) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 141303419314385) (lf 140749837746214) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 810733704834072708) (lf 1008901984982138926) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 516123) (lf 963870381587300406) (lf 516123) (lf 516123)) (node (lf 16980386013) (lf 1153055654153191432) (lf 16980386013) (lf 16980386013)) (node (lf 2056315) (lf 1153035867104346182) (lf 2056315) (lf 2056315))) (node (node (lf 8412526037914533249156) (lf 16912449603) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 11953940559313576148996) (lf 1130511267736879112) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7449944167) (lf 972878684111962126) (lf 7449944167) (lf 7449944167)) (lf 3211535))) (node (node (node (lf 11074183301) (lf 3514795) (lf 11074183301) (lf 11074183301)) (node (lf 130303739076749) (lf 98966515908636) (lf 130303739076749) (lf 130303739076749)) (node (lf 16040730767) (lf 1130534361507938372) (lf 16040730767) (lf 16040730767)) (node (lf 69826572574823) (lf 1153012775078117412) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 95118293049477) (lf 138546787147792) (lf 95118293049477) (lf 95118293049477)) (node (lf 134702322458773) (lf 131952938975276) (lf 134702322458773) (lf 134702322458773)) (node (lf 135804116164807) (lf 8707601867903835865096) (lf 135804116164807) (lf 135804116164807)) (node (lf 2007157) (lf 1107994372333289542) (lf 2007157) (lf 2007157))) (node (node (lf 5972860937) (lf 1135006073083625524) (lf 5972860937) (lf 5972860937)) (node (lf 4362575925) (lf 9372080996614564446262) (lf 4362575925) (lf 4362575925)) (node (lf 141302345441489) (lf 8781388846397831544844) (lf 141302345441489) (lf 141302345441489)) (node (lf 9445872513900345000124) (lf 8707908152260916215888) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 6715398561535624495238) (lf 1135030262339436640) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 15503794375) (lf 138001058463756) (lf 15503794375) (lf 15503794375)) (node (lf 16040911015) (lf 8707908115977032499214) (lf 16040911015) (lf 16040911015)) (lf 3490077))) (node (node (node (lf 10134560903) (lf 3244399) (lf 10134560903) (lf 10134560903)) (node (lf 16040452263) (lf 9372080982320913285148) (lf 16040452263) (lf 16040452263)) (node (lf 1513262256791027728) (lf 1130537660848177232) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 16175194287) (lf 9002893903664964468772) (lf 16175194287) (lf 16175194287))) (node (node (lf 11745222791) (lf 1144021518205829148) (lf 11745222791) (lf 11745222791)) (node (lf 101717107957927) (lf 1144009971319963694) (lf 101717107957927) (lf 101717107957927)) (node (lf 794713) (lf 7305793433487435923464) (lf 794713) (lf 794713)) (node (lf 1135041812513980596) (lf 140753059119208) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1237135) (lf 1335360) (lf 1237135) (lf 1237135)) (node (lf 1135011022027194524) (lf 123158724870216) (lf 1135011022027194524) (lf 1135011022027194524)) (node (lf 1990887) (lf 8560172032700990390284) (lf 1990887) (lf 1990887)) (node (lf 141304359002353) (lf 1153052360986968152) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 11342766217) (lf 1008898681950502928) (lf 11342766217) (lf 11342766217)) (node (lf 57730333745223) (lf 1130517865612050452) (lf 57730333745223) (lf 57730333745223)) (node (lf 132506789404841) (lf 1153012774004375572) (lf 132506789404841) (lf 132506789404841)) (lf 3457325)))) (node (node (node (node (lf 1138823) (lf 3522881) (lf 1138823) (lf 1138823)) (node (lf 3154468875) (lf 12214255632) (lf 3154468875) (lf 3154468875)) (node (lf 114912455614601) (lf 138001058676774) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040943787) (lf 7231862349700968775702) (lf 16040943787) (lf 16040943787))) (node (node (lf 110512261111943) (lf 3441021) (lf 110512261111943) (lf 110512261111943)) (node (lf 92487031301390908245950482) (lf 9371846801737359360040) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 14832836805) (lf 140754334679156) (lf 14832836805) (lf 14832836805)) (node (lf 16175194349) (lf 1153040262869221412) (lf 16175194349) (lf 16175194349))) (node (node (lf 1946329107) (lf 963864884029186092) (lf 1946329107) (lf 1946329107)) (node (lf 101717040857256) (lf 117659824472116) (lf 101717040857256) (lf 101717040857256)) (node (lf 1810643) (lf 8707836055084459556872) (lf 1810643) (lf 1810643)) (node (lf 1144050111280365750) (lf 1153040265016705092) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 88255274414894044026257412) (lf 1144024264971190339) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1597507) (lf 9298240000213807661152) (lf 1597507) (lf 1597507)) (node (lf 15906709733) (lf 6125057700878335901710) (lf 15906709733) (lf 15906709733)) (lf 3514795))) (node (node (node (lf 2483134469) (lf 3244369) (lf 2483134469) (lf 2483134469)) (node (lf 11611234445) (lf 1135024762163740688) (lf 11611234445) (lf 11611234445)) (node (lf 8560226109437932765320) (lf 138004548485228) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 132507057823917) (lf 9076734915458884042774) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 909820592747806859) (lf 10939269136) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 101716973740181) (lf 8264961094718503436332) (lf 101716973740181) (lf 101716973740181)) (node (lf 65426915254343) (lf 7969660047360073564168) (lf 65426915254343) (lf 65426915254343)) (node (lf 9445818464107210014928) (lf 1153035864956862502) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 5838659591) (lf 819754099167117364) (lf 5838659591) (lf 5838659591)) (node (lf 1564861) (lf 8265042165009354391606) (lf 1564861) (lf 1564861)) (node (lf 16980353181) (lf 7969633027961332547596) (lf 16980353181) (lf 16980353181)) (node (lf 1007723) (lf 1153040265150922822) (lf 1007723) (lf 1007723))) (node (node (lf 30239724199943) (lf 17046683715) (lf 30239724199943) (lf 30239724199943)) (node (lf 13490495621) (lf 1130531058946473992) (lf 13490495621) (lf 13490495621)) (node (lf 7986864231) (lf 140749837549582) (lf 7986864231) (lf 7986864231)) (lf 3490065))) (node (node (node (lf 1105927) (lf 3228003) (lf 1105927) (lf 1105927)) (node (lf 34637770711055) (lf 7896026204447548293148) (lf 34637770711055) (lf 34637770711055)) (node (lf 16040648847) (lf 1130517868967493702) (lf 16040648847) (lf 16040648847)) (node (lf 110621361578709332567834670) (lf 972878685588357156) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 94568470126730) (lf 783715955829489692) (lf 94568470126730) (lf 94568470126730)) (node (lf 9002839869819446395028) (lf 8855446056262632734764) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1108004270019068102) (lf 7969741112153366380552) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 8389566565) (lf 1062963873617641552) (lf 8389566565) (lf 8389566565))) (node (node (lf 237595) (lf 12215148598) (lf 237595) (lf 237595)) (node (lf 4094074925) (lf 14362001472) (lf 4094074925) (lf 4094074925)) (node (lf 1153045214430691536) (lf 828753600296828940) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 69826975227967) (lf 9003074071839315427408) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 8486322024707295297670) (lf 1144037459110920259) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15503909063) (lf 1130533258238197772) (lf 15503909063) (lf 15503909063)) (node (lf 9076870068535266164902) (lf 828744804740546580) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3227941))) (node (node (node (lf 11208351879) (lf 3441009) (lf 11208351879) (lf 11208351879)) (node (lf 8781505959233624260750) (lf 7379481348182792060968) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16175079633) (lf 1130533263338471512) (lf 16175079633) (lf 16175079633)) (node (lf 17114718439) (lf 7969885242734605287460) (lf 17114718439) (lf 17114718439))) (node (node (lf 44531361898509) (lf 11274616867) (lf 44531361898509) (lf 44531361898509)) (node (lf 105015777091735) (lf 9371846805035894243374) (lf 105015777091735) (lf 105015777091735)) (node (lf 123709622509769) (lf 8707745983091911983112) (lf 123709622509769) (lf 123709622509769)) (node (lf 7986896951) (lf 140753461772398) (lf 7986896951) (lf 7986896951))) (node (node (lf 1843357) (lf 123156241842240) (lf 1843357) (lf 1843357)) (node (lf 8523358271) (lf 9298167929425630068808) (lf 8523358271) (lf 8523358271)) (node (lf 1925315) (lf 1153030365653811212) (lf 1925315) (lf 1925315)) (node (lf 1157564759124345056) (lf 9003074085033454960744) (lf 1157564759124345056) (lf 1157564759124345056))) (node (node (lf 128104447402121) (lf 11543085072) (lf 128104447402121) (lf 128104447402121)) (node (lf 57729796874309) (lf 1130538756333289492) (lf 57729796874309) (lf 57729796874309)) (node (lf 128108474212521) (lf 8560172037099036901396) (lf 128108474212521) (lf 128108474212521)) (lf 3326259)))) (node (node (node (node (lf 1204363) (lf 3227973) (lf 1204363) (lf 1204363)) (node (lf 15772000427) (lf 117653516058640) (lf 15772000427) (lf 15772000427)) (node (lf 119311039013061) (lf 1130522264866586662) (lf 119311039013061) (lf 119311039013061)) (node (lf 68727060930667) (lf 8781388851895389683734) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 900812293645844612) (lf 3383707) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 12282388627) (lf 138549740404776) (lf 12282388627) (lf 12282388627)) (node (lf 14564237461) (lf 7674476113383164837896) (lf 14564237461) (lf 14564237461)) (node (lf 141303419363537) (lf 9003083054849314373668) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 10182836931262867980292) (lf 819750800632234030) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12416614568) (lf 139650057355316) (lf 12416614568) (lf 12416614568)) (node (lf 2056403) (lf 8707908112678497615880) (lf 2056403) (lf 2056403)) (node (lf 9372058511608756486326) (lf 9076861041537218084932) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 125906229469349) (lf 15033720928) (lf 125906229469349) (lf 125906229469349)) (node (lf 680003) (lf 138004682096667) (lf 680003) (lf 680003)) (node (lf 16443613413) (lf 7674584203072756809742) (lf 16443613413) (lf 16443613413)) (lf 3211529))) (node (node (node (lf 4630814725) (lf 3539287) (lf 4630814725) (lf 4630814725)) (node (lf 130303739125901) (lf 756690503600504860) (lf 130303739125901) (lf 130303739125901)) (node (lf 1925323) (lf 138005219573878) (lf 1925323) (lf 1925323)) (node (lf 9298240007368016167084) (lf 7231871364596804927524) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 24740957888523) (lf 548880) (lf 24740957888523) (lf 24740957888523)) (node (lf 103916265447589) (lf 1080958476085624876) (lf 103916265447589) (lf 103916265447589)) (node (lf 103367511432038939215151174) (lf 7674521149379438624776) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 111830139851395719213236274) (lf 9076861025044543668262) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 118209782145171) (lf 12080930868) (lf 118209782145171) (lf 118209782145171)) (node (lf 1564851) (lf 123157516910646) (lf 1564851) (lf 1564851)) (node (lf 1843297) (lf 828744804203675660) (lf 1843297) (lf 1843297)) (node (lf 2056427) (lf 1153051260267364422) (lf 2056427) (lf 2056427))) (node (node (lf 88859811120682653817520134) (lf 1080981571400237142) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1630279) (lf 1130538755527983112) (lf 1630279) (lf 1630279)) (node (lf 7986798631) (lf 7969930266636251168782) (lf 7986798631) (lf 7986798631)) (lf 3293461))) (node (node (node (lf 4764803079) (lf 3211625) (lf 4764803079) (lf 4764803079)) (node (lf 11142328842320922066958) (lf 109961632350236) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 130855843971214) (lf 1130534361642156102) (lf 130855843971214) (lf 130855843971214)) (node (lf 140203907735787) (lf 1098979475154960420) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 9961448974183116652550) (lf 900827138327379996) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 30239992635415) (lf 98967723868206) (lf 30239992635415) (lf 30239992635415)) (node (lf 1108003719927611542) (lf 882806691161735176) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 13724936101522781798452) (lf 140751448506448) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 10478020865789331144716) (lf 1080963977066709046) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 8389107757) (lf 17046683712) (lf 8389107757) (lf 8389107757)) (node (lf 827427) (lf 891813890684928012) (lf 827427) (lf 827427)) (node (lf 14093884496544365527102) (lf 8707908156658962727000) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 57727112241161) (lf 1144052852273938499) (lf 57727112241161) (lf 57727112241161)) (node (lf 1646665) (lf 138001058480142) (lf 1646665) (lf 1646665)) (node (lf 7584161893) (lf 7231862348601457147924) (lf 7584161893) (lf 7584161893)) (lf 3211559))) (node (node (node (lf 13356032135) (lf 3309941) (lf 13356032135) (lf 13356032135)) (node (lf 16174653609) (lf 7379517376979811090472) (lf 16174653609) (lf 16174653609)) (node (lf 5839151123) (lf 1130533264412213352) (lf 5839151123) (lf 5839151123)) (node (lf 9372026984762366017710) (lf 9076689887159191650340) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1225023080250851340) (lf 1008898686447255592) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 135802102669463) (lf 138550143057966) (lf 135802102669463) (lf 135802102669463)) (node (lf 761939) (lf 8560181037701221892104) (lf 761939) (lf 761939)) (node (lf 7986798679) (lf 7674737355146901635140) (lf 7986798679) (lf 7986798679))) (node (node (lf 319523) (lf 131948912074816) (lf 319523) (lf 319523)) (node (lf 12819292335) (lf 123159664394326) (lf 12819292335) (lf 12819292335)) (node (lf 8929278100447367282850) (lf 1153035863212032012) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 141304291786976) (lf 9076897092324469669996) (lf 141304291786976) (lf 141304291786976))) (node (node (lf 101716168319113) (lf 95661806960656) (lf 101716168319113) (lf 101716168319113)) (node (lf 57729259970569) (lf 140754333909014) (lf 57729259970569) (lf 57729259970569)) (node (lf 8855486620552901755048) (lf 1153030366190682132) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3424567))))))
set_option maxRecDepth 524288 in
private def p32579 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x13ea85ec7251d1a0bfc18c90992103053c6f147dd9cea16cc8398e871caa399c66483ff00660e6402b8e1b21a2390c0bf90bd10ba223c3ee8825210204e41e450d180ee07b418e90cf85ea05d2866cfcd104d432e2508de2a0e7399c839803d0072378c6a4800d2193005c861c16501a541ce73380731cea01c4721806f1c363ac4743805720e607648618e54a18f210c3f150c5875e416c40d50c3863a0e04860c06d00de05d285fc5531d1d41ce1f29073217b0f941cc85eb0d021a0c7448e8f217242ee3ef8891213942e60bf81bf213606f416e8e8d04a6172c3b1904f216f15d433f50b584960352859c8730cb142c61e390afa03a2172856c2ff1d1942ae0178de30066399c84b802b1812059424a84a501a602c429150a9873216441d850a78f464296405882d078d428e3b18e8e82cf059c32343c587360f12850c48109b5427e36085a50afd427640e83b0a1370b9484450998e4e39541648e8aa12f00c40168d48a12b16f425e83c8a127012400f80af208e0d2a848c8430f41423e03780a08623174403983dc861f0c3c19f8310a11b010482a508b8b321802844c17f2101421e02280730141037e06f90858fc21ec644087b0a107132c1ee50818b6a019c0df507f841610c405242db833a04b416bc2db06720b5a83ec3cd09ad3f2e03f8fca9fb30e1c7ec507b8842166c2fd4ab386aa0d3c1a88ab2a0f3010404d801701a941de0c1804b0351191e085812e8c87191c2b28642a0eb0cf419b87710ed51fbe43d87eea0e72174838c88f104a40fa837c5a9036141b624a8522a0d702b406850698d821bba833c6c10b4a1bba832c13b021e418e16c8318a0c30dfc1844d679ac635943938d66a0bf158c2b2867e9db73b6c76a505d9e8e3d0c3418f4490c7202c431505b911e20941e34eb18b6616d4758419382fa00dc11681929db73b4c3938edaa0b31b04827505782560b5282ac0ad01a91c7639d87390ef51c6638c856f0e39414e0c281d78ba6075a828c2e911461ffe44487fea09f172c3b187168917122c29a81230959413638b8715060e1362825c2ff09b1412605680d28d9b120c3665047856e04ba822c187043a00a2821c7630cfd40ce02f9032a083006c2bf503f8b820f1e1cd83c69df33be43938ee6a07b0e6c03583c8a0771c8c7705039830a173c2bf5037902e1e7281ac81710b940ce1cd83c7012a2094447879ca06310141f58bb0a05f15fc39e86c70a4540b61cd817f0fba20940df8701079140ae2e185fca0530cd4406889f1009409e27c8780a04b0dd41c64887912e1ca43c9c793110d408e1aa8742a0430e641d7501f8fa640764478824a03705f40c947438e621d0a80cc06f01390d6e398835b0e851b0e39e86c2a02f0e642c383f7075d405611c834a8d871b0c29140d98dd61d3a06bc3890ed5003e06b800f01b1404e8058540a0231cec38887689ff30dd47fc500f8dce1b842bf47598e661bec3ac500d8a86402e1c88751909a213c40a40098e721d3c3a886c10b3e15fa002c009000a03220ffc183008a169c16381ff035d0296052800d01451e2603780a28f0f002c3c48786a013007c058814709a6148a7fdc5430ebe36d67c788449b6722243e24db18bb236c46d785d50e4e36d46d984d51ff5401e1c3876ca00b061417d81f503a9400e2c481928f7f06143df47db87461f6a3dfc1ed05f607523c6c78d0f7d400635984150c053ffe26483dc8947124c25185229ffb06142e481f103a53fee1838fec9ff30d541c84ff78216051a6d8cdaf0e4a36c23b6c73b0ed93fd61d0818300a600a27f9c4810a4521ae447886a89a3111426885229fe31f5442f4fef8b52014c1de4f978d663e5a3eac8910fa93fb6360871a9fd70a9418c47db8996104c1ee47918f221f6a135c26b04ca0d2a7f4cfc107613f9e291833d02d93f9639d81d70b9e174c3b64fe38ba607527f0c18503ad3f7e094812300513f762ba86ee9fb73f142a14fd98e7619f43b54fd7830a17540eb4fd5890212c23d5c8810f553f4e5ac877316b53f467e887710ee62e327e8cb870ede2e22434c88110d13f3e39c87509f9b224440e4fcb8baa07527e4c8691102207a41cc89f10713f1e3e488468fdb22543f64fc59126211a41ec84f107920ee3c9883a9f87208442187d89f832074448885e9f7f1b641ad874490eb21d43464fbd8b8a17ea7ddc5990dde15bc2fd46058ac61c5a301c6030ac6181244ec7cf113121e62e5871690eb227444f88748f2b1e5443c4fa786ba3e9a7dac3591f693ee60c3818906953ede3ee888f10353e663988f989f6b1cc429586d90e893ece1b98f9a9f63203c3e4c8950f911ede7ce838c8f2f1e5c3db4faf901e1fe644a87f89f5b0e941d385229f5704547d4c6cf09593e9e29586250e8d3e9614c8fa294c30d541a98a609f47086c1b1834a9f43055c29581609f3f1cc436c838d0e863e76449880e8f371e6c41c84c09f370a341744f998a561d127cbc207050d214e3e98817911e1f723ccc799102d1e163c288530ac11fd643d87f48fe7227c3f94f95821600a27c9c48109593e460ce820c912722544494f8f913e22727c6c3911f17227444f880c9f130d4c0ab8391018620540b187cf8f2e1f3a3d9c7c9112a1eca1cac39506420e4a2a3c1570a520d4c0b045458a8e13f42a24f8786e60e4a7c2c43f08b1) (ReplayFast.packedGroup 6 0x3d48558d9ea1bb386c0c285bd1cea171c6048ffd03e207540a48de31caa0bbc18f82c104d542ae1368ffc8b7b42ac2de85970b92440a2dece870b7a42ae8558e42a1af0e6c172909521f2431e863882aa157017c72a8207063a0b7486f90f88b7b3ffc74685bd00be0efc04185c91ffa07c4758825321563a244158609108621c432e86590eaa1a0474785fd0c06166c3bf855308693ffe86e8e751ffe435c74150e18b36442286ed0f11c8615748708e8300ba395486e831ca1c343c4721855d0b8a444a86fd0df0fc943762e0839b05ba0bfc87c8e1b0fca12e4405882d07913ffe1d185c508323ffa855ceb11d12157e2dc83c6892b059402480d281173a14045849503b216042af85c7204f441486e85fc8abf438474684952156390c72a805d03b2156473a855f0d4e44940ec8e550abe1a9c30184251cce164474590271d1d429685287e4a0e7099c11c80b3044d157e746805d0abe1564743858b0b1a3a2c733849d1d0641cc41588430fc643648889122a1c3125472a81d90b02171488e86011d0e16347338425223142ae24a81d90b0217242fe86011caa401470d90ab21bb399c2c690e71d0d42ae212910ca02b16447454495892a442c73a805f202a42ac04a50158ab2429a24ace870b1a399c24a91050abb081c72a44959d0e1634733858b1d1639d42ae85c90b8a390c24e84948abb017c743858d1cce162c745849d1d0640543d1880b105a41cc74686c10ab9405604a814d029e00ac84b8e551c36378c0b282c90c8d15762ae85590f461e844058843105a1f8c1e490e5096a12e48708e4281173a1486e808b0b2e076480a85c722014056045911d1d1a076473a805f0b7a447c2b685c91c8639543539015224b3a0c839882b10861f8c18e817f05ba448e0e08253050d40560ec8e55063a1a9c0bf8e8d0b7a017c1cd859718120b74891825306fe07043f2880b105a425470d864105e2092480a5123a2463a3a42ac89110aa15823a5c63d0c821d2c80a512398120a0c18f824904720a641a583832243154c3bf50278e92409a88fc59703b2440288ec59703b2171488050bd830a0752045c08b0b8e076485e8e83223a3a3488885fd0b32445a88ec1d91d0639540a68e1b22370bfc18e51058b8e103c2cd8600a17b022c0ec841920e34444301408b9cea017c1cd8e8703b239548828e4302fe170483885c30b8a3a247468609011642f47419073029e209c6f1889110aa0c7c2b082c90d763a2a85ece870b863a2430485c51d1a17040bf839b207e209c4488855103a158487986bb217941c60ec907122333a0c18e814d029e386c6f182ff1d1a0c7c16491178e463a2a838d0ed220a41c47215115904e40fa889d0ed20e3017c1cd91130b36399c1d790711035444e2fe91118d623a3a887c04902ca02bc11b80d0a20b017c1cd81850b9240140ea8e1b05fa3a3484a882711222074882910d829a3a0a882c39b21da052487a8de2a1bb3a1486e91052217395487385c70b2e081c2fe5109881e17ea883c2fd03a944168838e431cea42ac88251079d0a172486e85972207440c72a51058b8240ca881c1f52203439c2fe50ff899a3fda873c6a51d1d438638d83071c35437674290e121ba390c02e8e5521ce1e7c448881d2202103c87f8e66a203171c87f8e670b36081c30050ff87320ec2873c3a3012a00ac0198e67081e166c1de43b180660ec286ece8721ce3a0c2e390dd1ca943be111834aa1cf171c1d1841907ba132c2648e1b1d1a016c87787a30f42202c42188730fc6439c72190fd82fe16fc17281bea1cf171c1d1841907ba132474681851caa07d40e9860304a61a043378e890c1216dc32c50e19d0a39d487390e11d0943ee2e481f10d6217f287cc17f0b8206fa87bc5c92009438687690e11d1a16f481950f5893e43ce1d88e66a1c3438472190f1a1e20bf472a50f18b9206140f881d4a1c3017c87690e1012943b6019802f21d943be04a8149006643b66f1849f1ccd43ae0179032a1d305bc6cf50e79d0639548738e430b924372873ce83092a435e86b8e5505fe081c18e50e5873605fc2e081bf07920b7425a871a892b39d42e0817f1d06017c746907310562094421888f0fc61e740df809505ba0b940a780331c36378c733810b028e125426b50e39056431c0de50e18f46437e405882d207d437680290d7829a386a839c39b0b7a12dc1e44eb184de3ff23eec2050149125e3ee8057092e3324039806f00e201b473a8e1b1c863ac46cf907307be435a831c38120c5436e24084dea0e741cc0ec8e55014a109c741831f2132052c6f150d985ba0c72839d0731d06109c86bc0a5040a3952839c17f073612e41e4882b10861f8c43081bd0bd609643409072a1ab154c27d50bf8292378a839ce8921723a3a24bc7dd1caa41cc24f8de30292386c03a8d9f01ea352424b8e8d0e4242f624e8e8a892f302417f831d1d1e003400b855302f2127424b816901aa1d4c13f8780a0e73a0c3938e8b094e42023eed07319921f7403e80791c36367c07a8d49029a3a0c0a48de302ca42fc0bc47dda0e639546648c090fba07640ef8e4300ee367c07a831d1a92072c17a82ef050240b6123823706951f7673a85b30bb241cc21b8e551cce33241ff80330732015c3ee807b1c8642f474190d31d1a40b4447881b0761434e26690d1a17e)) (q (ReplayFast.packedGroup 6 0x208470d41bf8eca332472a81bf00ba43cc0f68e428b6305fc12c81bc837f1d9435c8e1b1caa33240458e871d1a16c43908e8f1d1643a4721817f0942378c0df802f0b9a3a242a9816f09f6367c20682591cce06f41cc8587217506fe35c8e1b01163a1c7468e8f0e423a2c0df876507463324604855302de05e46cf8499091e05c46a4852302d2114421f8fb90eda403c3bd4e878eca1ae470d807d1caa30242e882ff0e323fb47fb81472146035c18c90650aa61e861b28178837f1d9435c8e1b00fa3324045879f0f423a1c44888431c8620743f1817f0b6a06fc16e8ff71bc600bc7e58e8d01161c84745913301163fa61cc8587075d3f2e04585d1200a3fb42068e8b1cce161481046b98d723a34664808b10431c84745814921951ae67e58e4319921d940a48de30ba2022c2da90d1081a399c1cc858700663fa404585b502fe43d4410884310b21f8c0de908905ba1c6438d90a30d723a2432685609f97332472a8765030a07b47e5814905fa40546f14e878f3e224440e876507463324045807f0baa0f742068e6707320ec62c383b090c705fc0df48258b0a44d23b2ccc91cea017c72a808b0b660e6c43184b507922094447879d1056210c3f18c090eca133474687211d163a3c8748e4302fe06fc0de82dd04a60c6416182b902de05c46cf834b04b2352411b8e890d420a123b2ccc91cea017c72a808b1c361d94746872121ae3a2c72181ed063e0b2485f47659c36332473a805f1caa022c2d9839b10c612d41e4882b108621843f18c092272390c0bf81bf05ba05246f1831905920adc1608e8b0b0a17ac74786810aa642e43bf8e890eca438c3418fb90696367c74390738c2641ca89cc18503da0bf42e981d503a201dc137845ea26f0bec03d87bf039e173c136845e90c7218c746808b0bb21c847478e8b0aa613ec24e8436a1d307b417d831c90c739d472a886305fe1c648518e5505fe332402f808b0b663a2418e81ed1c8643a4871c17f0abe0964871486390c6386a89ace8b0b0e44ce24e8e66a12f1d8c38a4d499a92425c898c0f50129075e03d8185060e075a897c5b3078d44b6045814d1c361354896455b8ab617aa896c7251d1943b60c290eca1033fdc840512b81da00a288bc4b9079143ce02e90f3030a390a886c08b0e423a2c883c2c9063d43ce02e805b1c86386c876c2fb1f95439e2d990b0a1c3174c88348639992022c2ec81491bc6218c86850dd8c22148a869d0d31d194056746808b09421c847454fe98116127c80a8e670bd60e640198fe890c7127c21b47a38f46218c2f550958cfa401a841c7e50ac2202c42d507180fa420a248c4910a4540161d1807d09aa0f727fdc05107793a1629d8ffa8117022c72a47ad911e1eb2045ce8501160f7c802486f910221ba43bcde30292386a439c0430141201632c855d8fca202c4394257913e201419a408b9d0a022c12b8e5500e6332403e8e1b20e24432259c5c721c1095e04580571d0a39d41cd8e5504ae01bc038806d1c36390c6cf85c120fe3a0c25c83c91056210c3f1817f04160c7416e81c104a609648738286872709a41a542579d0a022c6648e550aba081c12b8e83029e378c18f911b0592445c74642579d0a332487684e10116395484a8e431cea17042ae820700ea367c098817f0736015c604831f063a446c14c82dd05ee437408a82c102a20d2c3e2888910ee20444248257038212cc3ef425789c23a14604825304ae096474485c30d3a185c33f87690aa61a3c1c9854516c943762e0817f073643740e087df0fca2244405881d105a157c74485c30d3a17f42c0859b21e5437612982591d12170c34e85fd050616641b182d88abb157484a90dd010144a61298280a1bb03bc86e51278d821c5284accc900f6386c84a910ca22b44542af509580f6386c72a81f51cea015c87681491bc60c741cd82fd1d1a42542598826a15b076405244b39122207480a90f4814715641e3408b9d0a022c66484b3011633247428e7507363954105907f0146026c7418429002200ac733912721ee42b4721806b0b820f244138891103a0eb2893c08b19923a1472a820b0136010c6f1907f1d06052c70d5125830a3f2a891c043013912ce20e911f1ca912be2578517096544760a5911ca23f082c05250ad896a12dc8568146a23b378c88cc0430135445607187b11051444e2e285fca14b2074448806b2229409e020809a8b7b010404e408b9d0a022c8528e550b8e16f42c08207204d437e28e84d6a1670e8402683bca14b39d472a8207011a017c2de85590ab60c7416e90b31a92437c72190a521f142ce103831f063a0a6416e805f181244246f181491c360bec17b8e43205a43e414082890fca094c340869d101642cc7445015893e128480a8e66a2230b0418f510b84a61962884d10f063e0c741c0910385820adc1a551018a5a155a878c6090c59439e34e8e88a1bb44441434fff85e60be481645bd811a16f473a8fff1a9203d46cf90dd02de386a86ec14d1d063954838c419200b081c8384fffa00a16f473a8fff181243748418e83029e39546f1820700920594085910f063a0c7c82382f705820d2a86ece8d1c86386c172814d02923a0c6f18e550832081c53f831f07020adc18950838b8e0e8c84150058b7a39d42e390dd200a3952841c419210543962428522a1bf) (ReplayFast.packedGroup 6 0x76416e909f214603dc6a68d411a9e351403188630d0e40d483650a380de076416e8a29213f40ec84c80f7014e427c7f2cfe51cf20fdc732509f87ba22042d6900900c6218c3f0909d8f62038284ccd4d07ee351284bc40107ea39aa847d06d0b0e00f442f90739f9a4082837c44108b941b62c385eaa0c717341ee504d9cb20fac72950479b460fac6ce503b9b460fdc6cd50099c8e0fdc71f50039fde3fee86390109fcb0fac1f08e6a913f227c7f74fbf8b420ef27d3c51d08b522264448e7707d63a4244fc82d0fca06f244ac26f1123173c0e9488f911e39dc1f08e68911f0fd41f48e64911310041f48e78910317541ee487d8b8e0f7243dc51908b51d2e2cf874a90cb005c804485b87423fea42cc5d3209907560f681d48f8b01243e243af87320eba42bc5b921c5213e0c28fe4909b01b483248438742427a420c06b21ad20de086904690631c8481d475982fa400a06cc73901b1058629e875882af055c0b0419182fa06420cbc17d032d063e0be818e832b05f40ca416382ae058a0afc15702bd0eae1cc83aa875b0e641d643b387320eca0e0c17f03810f261cd83c8837b05fc0de41bb82fe06ea3adc7330eb51d8639987608ebb1ccc3ae482f8e623e9a412c7311f7d1d16398874487970e6c1e547478e621d1a3afc7330ebd20661fd88248157206405548039032200a3e8c8190fa11ee640c87b88f07213c3c1480b909e21323e3c84f0f8d0a5e40582968f1f202c3c7478b90861e2a415c8431055202643d88308fd321ec3f447b590f61ed2403c889105d1f9e44487e68d7f225435f4515912a14523d2c8950f49042644a81088ff7227c3fd47f7910220da3d4c8910f51002e447800a8d7f21f435f460d90ca18322b0c85b0ac11eee42c85608f4f215c2b045159082145219ac80906691e964038334852f1fdc14b41098f760422055c7a701551e0e3d280aa80171e0c005478b8f16002a3c7c78f0015157e032855ea07f01bc813501180d643e2188c3a3062140160c1906e8d9b1cf436641938b1e064a7f7c06b207d1efe03d87be8fb701f43ed4227830e089a3b4c73b0ed11dae39d876a83a706140e941d1830a07420d8c183036106be0c181ae8357060c0d541ad830606b20e7c185039d186e39f861a8e9f1ce43a7474d8e721d321eec3a307b90a8e0c482a28353060c0d447538e721d4a7ccc3611f310ef61d083bc999301ec6644fd78ba24012746c07b21ed3a0e0c390729ceb01dc8554de38706404206bc73b01ad367e03f8fd68ecb0e847f7449780ca01ac6cb4341868a0d04185408b811639d424b80651b3e05bc6f141bf8902135a045c1bf1bc6022c741841b0ec9059e16681669d171eb440d4789840a1e2272ac1f321d9022e6f1808b0e4a1c9c72a8e8d1d161354747c5d105fe3fb2733c2bd0695378e6f18e549c8701c40c281ef04da074a70dc51908b9378e0df8de303e6390c7418e1b1cce125a70dc1bf1c863a0c6f181f31c3601a473a8e6788360292721c1bf1bc607cc038911d1c35378e70d81bf1c86019c24b80731caa399c741814b1bc6010c8324e8987f63fa2733c1bf00ce125c20d87dd037d302605380e2904b00f47f447c582ca04bc00f80d0892f022c73a84970f8a0f7c1f783e51d06399c24e8e8b0e42434a3e2c497011639543e28e830e4a3a3417f906c8f8b395424b81bf040a3a3c18f831d05e20bdc8478de31f96399c4128e750736302485c86a11d12157c41388912139125e0458e75037e386c24b8de30296395474187c507be0f947338047093a02740368175067e0cdc83147c59c36125c6f18e5502963a0c0df87dd084e399c01e8825011639d42d9839b2189125e73a808b212e3a0c3e283e51cce12747458721092d425e0df808b2132428c72a47c59c3639d485f8e431caa425c24bce8d037e3954102882509c2010c08a8083011630240aa809b063a0c7c3e2829905f2222485c88111092151474783950aa61aac24b8a20a17f06fc021908180e2420285dc5a12165427601e909ca1730a1c7d18288a1630a1c1448fa586fe3e92857c04701352096412808a876301c40f983b08fcb202c3f250a3840a0c7a84bc08b0e42435c74581d9220d423e0df808b00de128474587211d1a0bfc87f43af80720eba840c1ef013541b60df820506394196102809aa09f01b404e50158b96425a7f1d0350bd53f2e0238427211d33260c283071fc521de85885ea903b42bc2f541bf9992022c0df8e55181207640ef8e43103a01fc2ea81d521da386c0a491111bc52076664808b037e395440e8de303be390c0ec88771d1a06fc72a81d922192076664808b037e077c72181851caa076440e91371c3521de17e831c83ab06140ea81d305de09aa40ec14919910ec60c290e0837f332404581bf07fe399c2038e83093e332404581bf080e3a0c1f98e7507be0ec43b2c4cb21a10ec643b8cc8837f0ec43b281bf1d0644b466443b18eca12d40df8e831992022c73a839b0b66017c1e48827112220743938e8b029e378c04584a70762399a743c1ed21d935267d8838a8ecb39540df8e831992022c39287271d1a3a2c74786c10eca390c2da805d029a386c17f8fed209e17447448e7521c6367c03a908090430e6c88b47658ba60bf47f646b982ca05e2252c4a520d906fe0458cc9037e1d942648e8d0996))) (q (q (ReplayFast.packedGroup 6 0x39643f380f7029635348848de6820b170403287250e4e041418e831f05ba0a640e0825304b20a041b1855d0296196c1648e9f208e3a8232dcde905b237ac4448dec8abb387c71141058e4e0efc84f8e5f1cde398a064c08b03e600141ef81051c8e390403984110191041604581f3000a157432d81051cf2106c74841059cca0f7c6a9841b180e386472990d9020a37848848d3b1a8d04162da839900c605fc082803d202e206c40f881700161fdc43181c10bce03742384d539cee01cc8138d4b1a7703dc84e465ba07e413407b8d4b0836351a2aec06303e60f7c045855d1cf201cc20890271d1e39aa2aec08b03e6157439387250cb634ec7388e7e9a770c7416e85b500c601cc20890270136010c7408d3b10361eb440b81c1222e094c12c8d55208e353a32dc4e10cb6394c0218a2b80e6026a2aec72509c2018c037903f13da15740088043028e196c17f8d5301ee369232dd09f00c61c9c2da8e531bba397c73184110ba21b044448e5114561c5472e88190bce1d5412c865aa12f425c238504da09a390420d8e44a09b399403191350836413473c513580c63a446d28d4a9ccb44d420d8e64a26b39dc2088e68a2671d5432dc81b10d6196a2aec1312266104473587250e4e157472851339cf21c94729911b1cfd34ce89991091a6544ce01c83aca25b27b401587afa14a0eb21e2cc011c82391403287af1c2612e41e288290f62445c6a0814b1c7a44246ed47afa07e27b46a0802b01ee1eba88ec16501a2092c1d5858d1d25445e07b80e09a7b34f43f34dd59baa443601e83aca20f42a40708d511a9e166487fc69d205543e60f98429086239a42ec808321f2385c25c87e6a1f340fc0708d44a1a71a7422f50b587060d2a851c58d0755038605380e0a13b018c6d2504d9b4a351a823c6a1050d27b6037809a8fcf27b450f81e70fce40ee40883949fcb14bc3a64e2582963782710c87b0aad387e70f8e2511123882064ce3f204e350407b80a7116a00e47f2881f0a7e1eac064901582ba05e27f2ce3f2146350269dc8191a753a3e7478d4c9b4b029c6d288b49d1f00e407b80a71d1e206c1d64e8f8f5a0382740ce171bbf052c6ef4d3b916a34ea002c209000939f629684aa9b571c9c6d38e6f1b5539962138e649ce339f47408e6f9112117a2aece171ce23a3c7374005840a39641028d99000a08140f9808b0aba38f240ec3c70d0e20722aec061040a07641ef855d1ca6210442b90031cc2397416e87190ec6398a2aec5b503b2106c72b909f0e4e174472f8e630d821c6c80a871505ba39743aa908904b21a1c2ae865a800b08140028d989cb740747f74005840a001470a4167807a4082002c167000a08140f98e59040a025c04c81d907be022c7298e3d0b663fbc801901d05ba21740a3801f216a396c7dbc5830d1217aa0b3c005040a07cc04b809903b2106c2088e3d1cb2300c72b80631456042c0a38381213e1c9c1818e5f02ce443c1a54a2b9cb216d472b8e511bba434c40c85d110361c9c40b8e5f10c61b0416e871a800b08140f983df011600147298e3d1a86018c05380f71fde285684e8828800b08140f9809703b20f7c045841b08223944002810b028e0b7471e8e591a86018c2da88b51f6e218a002c0051cb2350c07b88b5103e13bc3fb846e800b0e647228de51a963a440bf8063006a03dc05388b51036207c00587ab022e00120f9c0a503de07ca505c125022522d601c901691131b0480a41f3a1e607ca0fbc139079107ce0f987dd1b3107ce05281f7141622d410281f31416022c4448a150082027400b81d908be05d422d83850712035430a827f0cfe394c2e58e3d1082398245ac2051c2907de05281f31416022c102807320c60f742d681d903ee0c4418785bd116a285607b8d42916b28ac09c8a14911328ac09c8a150ab70e040ba41f79c3a384c70f806304b21a1c0de87e1102e21bc42e855b0cb107ce05281f3011622240fb820b1b3107de8238da320760c4424e8da90e42369a0f9c8b503e607dc05241f3916a01c4440808b1fca011c05081f3209922d645a80a4a1ef0cdc18950f5808e42662cd83bca01319bc22f48b584120294102808b209a02940458a0b040a0294188807310fa0f742d68e15061e07642de809d224600ac0239009213203dc05388b5020a379c1fb8dde911f171430048898116223c44490f384120292447c88f21d3011c871c0730139438601e90a8a1af02c406950d3a13e395a868c29b0225433634c85faa197171489350c7853e044a862d0cd079142fe0f780711129428e01c901708de425e3fb881e911f223c039887d212e39a41fb8e909a7b34f425c8d4aa13f39843928e58a06b1ac4301501980e621f245ac063116a38541728e60916b05fc45a88631d171e2c3f14a0b941602923d7c0651a8238fc05380e10f5e1ec47e688290147028c8104a0b8412282c0524da59d160382505d019008e00ac008806f011607640a382dd1b4a282c6d18d9d1b36405c40d8817202207bc6cb4a0b9b4a022c0379019008e01040ec8011028e0b7484f80431416400c85180f703de3502505c02b1cf2351c7328de101ee029c80b881f0f56032408e8a0b062a394a6d2c08b00de4064023804103b200440a382dd213e00ac1ee888120c616b481a8da31b4a366c343901721573f04836503580de) (ReplayFast.packedGroup 6 0x3dac7bc88190d0e425a6a0cd41180a01847068d951ef235540378d511e3e00f46a2841d0f5f1ebc79e4d9b848606b26aace3b00c238346aa814b1ed536566a08d551ed601847068d9503ba3a7402289ed029638ea6cacef11a7a37440308e0d180a35546a08d951d3a3dac0ff8d978e4e3dfa6cac5b500c600ec2c48d910eb208a46ca885d102e44a40de4d958bd61a041444d918b6a1f4c3ea881710be06f42f582530d020a1a6aacc0500c238346a28427083610c478f8f3d1ef200f42c38d4e9aa7065474e4d4b8452090c74e81dd0eb130161ef8d4480c3301479e807300c23dac20d9122980b010c8408ebf180a35163ee8ef09a77127c78f4c0580c23dac2138f1f08623de42168f591a7a374403285b307be0f1c4138fcd116a36340218c05012e3bc469d81dd1d3a090c16281a89a7701942d983c7105a1f940de885704a6352a602c0611ed6109c78f84311ef210b47ac8d3d1ba201942d983df078e209c7e688b5104335146c640618086018471d806f1a7501860218d3d21023afc0308f3d00e6027420e8417180a3de2030c04321023afc69e8dd100c217047788205014a0f7c410882d0fca43641028d3d1ba2070412982591a970a1c7be86a11f01351e039841d013d34f60368d3d03b2351c8578f1e9a8f01b477890651a8e3afc6a583df1a7a00ac0228e9d0b2a07746a98f789a9f42948104d479de2352c1ef8d3d03b201b473a8e4304da3de42d685d5039e351c79e82fb1b1a38ec03483c7104e3f3414388b508ea3d626a6c0450135352e8568d3d9a8201b46a68d3d1e3e011c213809e9a7b35346a580a507be106c218842d1e7a3de47ac85b31a7935360368d4f1c1a35347bc8e751d7e354478f803d1a96011474e8595014a0f7c6a9c41d2042429479e4d51808e10a404f4d4d9ed601b47788d4d11123c7a6a6cd4f1c1a351c6c680351a9a0fec2c388191a96423c41180450d021e4474e901b04520a226a7c06d223135362d685b51c863afa6a5c06d1a75351e0368d45808234ea6a0c2051de134f60208d8d03e61a1c7be8f8104e23bc41029046980b3d646028dd11a7602640208d8d01ee27aa69dd0651de134ce01f9020980b077474e8ef1008a41925f2c5b503be06f25edc7fd05d109d613a85cf1fc12f2613a8890892304ec01441f3a15622d2082c3810619038624d8490800b07cc00280e1020a36740388bc91b2a106c6d081ef0136010c0a58d90979310746d1841b179120860348820979339546d840e1800a03840f9841d00e23ac422f4889808e419241ac23f1067184c1e240a38072028a28ac5410a2a211a051c471106a20cc7e6901d014503860708105877e001403881ef112a117a072c16505ad03860f980e5083613840828e65000a0f7c045807103de22548138e7b1a8e1a1c07b80e08fcf0a84366465b844615fa0b3c51d08b90396002807103e607bc0729065008e10cc74390cf22490396002807103de022c07280f70fce001403881ef223222540f9808b1ca610442ea81d304a6059c32d40e5800a01c40f79119112a07cc04580e5000a01c40f9808b1ca610442ea81d304a639640b3c7271cba39446ee81670b5e1a1c89988188fcf409c6a5465ba04e3532072ce65020a039473b455d8ada18f224bc617078b02bc1134167a13e449c72f4105820a39e42188e76820b106c20e8e9081cb01c41ef841b03de22548138e951a961a1c070d097116903262e185970d2617f2002c00503e60f7c0648d9701c2367424b81051b4210c42138da301ca366a082c1f301c236742e08bdb07be366408284291b3644b46ca84b90792209c7e6814b1a663642082cda30e4a36ac6d440e1883610746d08da30e4a1c9c6cc8da91b4e17447f680e105f205d2072c5871a763fba070cd990e4a446c6d440c9800a07cc1ef808b019210c420e8429078a07cc0648429083a10c400283df0116018c0708e771cd23fbc41388291f9a1ec488b8d4b0082409c00b80e5223a3792072cfcd007a40842c68e930d4e092c14440e183e610a420e83df0116041407080f701ca059c021809b002e434c8618bc90bc6350a0b3cfef104e3f340b386b10ab9059e2e08fef104e3f3441687e501ee059c6ea814b1bba2f942f1c31d21620c7a0b3c06300de40fc4f680110056051c85482dd1aa207042cc825921fe353a072cc051a8a40fc70b8e512212377a070c063020a07cc1ef8fef104e3f3441487b10862176404190f901c2039469e8041204e43240f98429083a10c40b340e580c640fc4f6802b01ca0964883455da21a37b20b3c87b1f4e12aa082c1f3083a020c0458e53020a301c07b8d47207e44247128e18820b176427487e6819300140f983df0116032403281051c8e16cc1e3882710523f343d8855d1c8a109c71f8587222e350472785530d72059c6ed455d9c8e0efc27087250e4e38f42198e4d1c96129c88d8ddb0296384a082c065011607cc1ef8fef104e20a47e687b1020a157474884271cd6445c6a690a31d32092c83c455d87be3fbc41687e50b8201942ae831d05ba400c0e085e304b2196c4448d3b904e3f341d5488985ba07041298e6d208e39ca32dc2dd0382094c2138e95208e3a5a2aec3df1fde209c7e68e57084e39442c383aa820b07cc1ef808b1fde20b43f283bf01061384219804713da04146058e1d0972)) (q (ReplayFast.packedGroup 6 0x1846948149029a38347b581650aa205e26d1c5630ad60e8c0308d29191601f43ed8f6b029e3834778804902ca042c0978029058205c484942cb80061f8c79e808700c234a402582cb1c1a39346e880591c4a053c04a81491ed603e471d8ef11eb207e43ed82431b4538967268e251ba13936025824320a9392e2c28d408597322c121910f0f8a0b2c15d87a9069605c471d4e2580c234a402c804b03aa3de47be879d102e393475f8e1984b22f92001c7e31e7a07547bc8f7d00c234a464580010056000c0188033005e3a7478f8e0d0b52102c7ac8e191c9637441218e2503d23afc12c80e3210a2f92725c453094938660308d2901f2392c6e8440b881642ca6cbc16502160b1409747e380c234a402f8f7d03aa3de42d780871b2e00ac026804b1e3e3a742c388771efa07547bc80611a52017c2d78e1903aa3de4340808700c234a43f187d90eb23bc41148289050a39160f6825317ca3afa6cbc0611a52017c7be81d51ef216bc0438e451ba2215c2af8ebf104e20ac3ea88611b2e393474e85890eb217ac11486811de239460f682889c9b322c0f4824d849a3bc26cbc3bf08be07547bc80611a5200c4019802f1d3a3c7c70685a92166107c2538d971ed5392e0b2824320d5391e0fc8ef0903b16bc40e4e45815a430c721ce0d00c234a40a48e3e9c83165480d822920a937862cd8421216534ee0308d2908060fe469d8f6a9bbb114c2914ddb8402167450ac2c5035d07566ef81d4882b16ec01680f51bb507560ea8a151d3a377420a8f589bbb0f7c0308d291bba36340168de1010e3df407d80950f3e3f347208e471e3d39062ca9020882b0f7c50a8e9d1bba36346f08f7d0842105478f8f3d0b2a16e482d881b075d28560308d291bba36340168de1010e167450a8e431e3e39142d685c71e7a39047ac8de508563dac82d881b029e42a47068f7f1de2013c16481ae9c8b16747228f590d6617f2722c0611a5237746c6808701f627aa721ca150b3a37746c680871efa01846948e431c8a3d6407d89e91c8f103c79e85b91c81391635984210bfd390e50a8ddd1b1a021c0308d290b5a171c79e8e411eb210846f24e41805a03ec8194de58d66180a6f0c0611a52017402c8ebf1cea37426eecddf1bc23772414c3df1051378635980611a52322c7788e1d1ed6053c706804902ca3e5c1448837070a40b26eecddd1bbf081c7784ddd9de237746f28ebe9bbb01846948f59142a377c1218e9d0062021c7be8ddd1ba2378471fc16f1c7538960308d29005600c40d68e9c9c47166c78f4ddd8b76017407c8ddb84b2025481b81bc83ab40d47c040879efa021c6ee8f7903aa076450a47af9bb638ea0eacddd1ef200ac00681d900c234a40ea8ebf03b63a74029804f1e3e383470987ae9c3f053c7b54e1d8856180a70cc82b078d385e2268dd09c2701846948149029e38ec8388f6a83ab17240308d291916384c71d81491de2383488881d49c273a347784ddd801a07640308d2903be078475f8ef11d3a014c027804b1e3e38346c683ff1bba3cf402f8e131c760bec0e7825304da374405380f52229384e03081491a5137760308d291de2077c75f81d921da052471d40879efa37746c68e13010d28561ef80611a52180c50a86b31e7a0fb47ac4e1380c2024c6944a1580c234a488290011e3e0fe47ac40c780c234a41f683e71eb23c7c359907a810f018469481d91916021c04680c71ef20bdc74e81db1d7e3bc42e48e751d1a374471d80a70292383418f82c103aa01fc79e8a150abd0bde0ec859d035e06b41b18ef1046a1ea471d8c8b056a0d2c17b831c8f53018469481491de20b1470640c780c234a4046802d03b2322c0ef81e11d7e3bc474e8e13003201fc03d80771e7a38ec6e88149014e157c7068827058a1ea40d4812f045205740634e13848207542b181af035a0ad411a826b06960bd40e7424184820afc0d44ded881e0ef26f5c5d503a537a60d781ad057e379e11a834a9bbb07640308d291bba3a740f081db1ef23afc7788de59d1a38ec6f0c0611a52322c0a491091c19377e14486b11f0137760ec80611a523bc46ee8ebf03be3de41218da09bbb0764645824d849a090c0d690770ac6159415a81d504d6005c0e8822705ea0d2a6edc1491c19093615f824c9bab12d42a884fa9b6311247f94daba0423f042f54da99cb63afa6d3c49f1c1936962d381ae9b47158c0d64da18b3a06b26cec5911a9f00f46a74d9590461e440ca4d559cb61f4a6a0c4a71efd093612681a89a7b01b42de4c058b864332414c5951043406c7e19020903316a40d74061980a0182216c1ef014901866a08ebf217e3df40388d3d1ba2208479e80650abe209c4148fcd0f6220646c680a700c23d6407b80e304a63ff47bc88b51e3e011c84040619a823afc0f780611ed6027e21680a480c3350475f807103de027c78f80611c1a20646c680351a7a374485f8f7d10423cf42af88271f9a3a248108f790b02172421786b30bfd027e0238423013d206669e8dd11a823afc85f8f7d10423cf42af88271f9a07bc03880611c1a010404f8d55085e10b42118f791ed6206478f4d559a823afc69e90bf1042117a6a2c5a9035920866a08ebf00e220846a08ebf03de351420b80a49a8b350475f90bf1efa07bc0308e0d1a7a37447ac80f7014a104420d841d1e3e) (q (ReplayFast.packedGroup 6 0x3ec3ea87e31b1907ae01784570005037e017800308ae018469480df1d3a00c4001802f00b208040f587d3203608a4138828083d707ac79e4201800600bc06f8e9d0b123de4138869d050d07ae0f5802f0006018469484571e7a0fcc7bc80030b86018469483ed05de09320f5c003005e016c6d440df9de200bc18f87a91c7d0166017800300c234a40ec805b1d7e076c02c8e9c80b701dc5e4405983b2000c0308d2903be3de42ce90fe805f0184694805b1d7e00bc02c81db0402013c74e40599de207ac0308d291ba2016406f8f1f00660bdc04a879d102e016c75f840b10c60b742ac8f790b0e0c6477881eb00c234a46e8805901be3c7c01982f7012a1e7c3ea802f054a0b146a9455980b63afc0308d291ba201640f580df1e3e00cc17b80950f3a205c205886305ba3bc43cf87d5005e1e8c1038e9d063616541528194881707ac0308d291ba2016406f8f1f00660bdc04a879f1f9a156481042f79ba2018469480f91eb20bdc2aa8f8085ef01846948dd101ea363435c802e83d7037c78f800300c234a41fc83e703d5037e01780510402037c24f8f6a8597095c3f58232840300bc02d8ebf00c234a40ed81df1d3a3bc46ed8f7881bf037c6c6802f1ba2018469482011ef237847ac80f91a760b2a100c0df1b1a00bc028805b1d7e01846948dd100b2176420382f702ca430c007801f0452090c74e80310eb23644106812f062a0802165c2cb01be3634017805100c234a46e88059012a05340188e3b1de2365c74e42f79c9600ba165c2f705963de217bc79d203a037c6c6802f00a2016c75f859b1bc23d6469d8fef1bda3cf2165c02f0e4e350206fc02f01be3de42538f7f05961c9c7b542cb893e00ba100cef10e4e0c641648f7e81bf37440308d2901ea00b4017805100b63afc24f8f6b01be3cf42e083f12066076c17b8e9c81bf166c01780511bd900be0178ef0818f012c0d6402f9c1a0184694802f1c3d021e7f58194805f031c7bc80611a5200bc02d8ebf1ba20164001808701ea03e46c68f590aa21a8c06f8f1f07fe11ec2098f3d1fde209c41687d50fca352c2058be481bf107c23d408780c234a40a48dd1018e3de40308d29005e016402d8ebf03be021c04a85b521d63cf4001879f1f9a38ec03e84cb20c6103416540c780c234a40a78f6b1c263cf402d8ebf04023a740ed80030b8600bc6e88059040e1a7406380df1c3a025407c8f5885df1a6c7ac40df80061a7436280030d3a1e7c7e680611a5200bc06f85810b360bba100c0030b3a080487f47a3809e376a362c3df0c05191e2ca8d328bff0d2c2afc6c505450bd603d82fb21790bbe8108f1e810f018469483f3010e3cf2141c04f0b4e0b3c0d74087800601840438d288483089c1a5405b8006173c0308d29191609bc02d81d903a6074400b800d05061a747bc81e11de23a7417a82ef04820d2c11a8617044d0a0e001826f0b9e07640e882830aca19fc1c190470ed10a0e001826f0b9e07640e9800d03a201846948c8b05063de40f08ef11d3a0bd41778de88507076406fd02b0005016e001826f0b9e374402d8f791d6207c434e807f1e7a093406f879f0faa40ac001869d00c234a42c0859d1d3a00c480d8229050509360308d2907be0f9c71185fe80b7000c6e880611a52016c06f840507e607ae7ac844b1e79037e00185cf00c234a402c855f1b1a037c74e8031012a03e47ac8e251c761efc77840df991607a4025824c810f10142258f5880b701846948dd100b23bc40308d290f3a4074001826f0b9e07b40e9807f1e7a0fcc897400380c234a47be80870006363406f805b1c761e8c75f86471ba2157c3ce8ef1203a3a1c0f547a380c234a47be808700ba037c0018d8d082a3744323c05b1c7d157e016805922610b2e7f48f1e83d7157c79e41d583d643b202dc05b1d3a1ea477881f9063d029e0fc82c7035d016e0308d2900b6037c0018d8d1efa07547bc85af010e16240718f59014e3cf485381d51ef23df404380df0b1216bc0308d290006363402d80e31eb2029c79e82cb0bd63e04340802d012a053407a8f6b1ba215443bf81730ed90b2e1cd817d00b600b442f885d10c21f5480e90910eb20f2404a8133017a1e1a071c02d0b5e03ec34387a30129029e0308d290006363416581d51ef216240308d2900b6037c0018d8d005a3df42d78087012a1e7c3ce90910faa1eb443087590bd608a4340844d1ba2029c071840b84a60a1206fc0df0c8e38ea06fc0031b1a07547bc80611a5210147ac83f31e7a101c7b5840b1efa1f6c2ea844d1d7e374402e8259014e037c70c464783aa3de40308d29080e3dac1ff8f1f0292369a263c4c70a45102e0308d29059703d470b400383aa3de40308d29000610141f9840707fe3d6479e8f6b1e3e102c2b1849f0fb61eba001c1d51ef20b2c74e858900063df42d7808700c234a46d186470f3e1e7484887d5102e21843ac81950bd608a415286811de20a14722831e9b470184694805b00b238ec0b78dd08c8f000c04380611a5202540ea8f7905963a742c480031efa16bc04380611a52191c7ac868701f217ac6e8885f0faa1f8e3ac819504520a943e28e428c8f07547bc82cb1d3a162400187e31e7a021c0308d291c4a38ec6d1840b1e3e191c706814f1ed6104c26590d51f01191e02481650c8e0a946ca90209c4b) (ReplayFast.packedGroup 6 0x159c2b1871aa15f11d4804827f06aa0e24862876d0d620e544078893223605d4078873b1bce0d8c7dc831d02f20a647ff87090e1e0d2c10f857f215e16ac36782c90e8a14940b650af843e0d8c42183b9215e0b62853d0a705b1454629a816ca29f0d2c7dc821f0afd40261d29008a29b3eb48224ff583463fd404d84369bcf0d8c15a8de6a297007c0a3514981b604c40ba514780da0caa8a1d14316b1073e03881cea2871e048a19130a28b189456640b38166089a8a1c395101a1fec7ec8287062a450639d899f13462cfc1b98389219a035c2e581790de20d8c29a812b02da40b406680cf05160a7414d82e90e3600a409883d5227f13d46c6513d856a0d2a89dc3890ed944e6095816ca26f19e42bf51358e1215fa899c4e902a544c67ec8284a25f120c254512d86e61eda894cf99022a1b3c257511d8cd61db288bc3810695366e0258d9aa22b1894779511191361e641ca510d8a563a7a861c82f0a56227474f50a7868a0942851c2bb04a14246128904784360a1a7f4c08d02a53e7e13087f3101919a633086670afd041614c81048cc7198c334857e90eb0df443a40e3880a038a051c3e101453a163998e8485db0f941764f7d87d6428a70cc6ab2121385e2da90469b230d547be481d87d620720f9c3f703e51056031841497930df470b45938b26429a3c1c59b1fd11cde1ac8bc88e6b0d8c6c846bf80ba3862306c7370c19056639a86be82130564084415b82b61e0a055c15b01550a5e0c082968f530dec3d44ef986c2430a017c06b005d06ae2d381aa9dcb0d547cf4e919df21c843928ee4821b0af40864d4580a63512101c5371d2107ae10181eaa1eb10a487a488180fe2202802c0532009397672e822e9f8f14a41ac84ef0a823f1c79e5109825205b2830c1c320c11ea629e87a8a20f14f41bb86fb1cfe0e5287fc351071543e61c280f302e943b62e884cf07b943ae29d8540a1b31e047ec50d5828a156a869cf8f0ebe1d6c28682e104ad433e2a08db50eb943361c48768a19313fc27e83770df638943ae50c58cd6035a861c52b02c542f60b187d18fa2226c3a350b788ee155a858c4f30aad42be0909044a15b1c74639432b871205d2176c5b30066161c27490c520410bae176832b05d50436086855ea15701bc7fb50a98a9e1dda853c2ad0329428e035881ca13f07e416a509d807e41ca7f1cfe30379425e1039112904316544104d958b2a00fc6ca509380da116a44fc06b113d208601f882090af01ac42b4d95a1520ab46ca5041803a410244fc5c1113d3f6e7ed8746a0f7012c83d50918e921de2842c711062541ee2d1824f035941ae35385970c8139b61228e6ca0b70f7c810504d90a6406a70ec6b3040e3872521c0db08b506be52189ea814f029c0d782c50959290e53980c31485411e2c181df0bd540de29583610e8d37ae03f8deaa06b10142c481e101c540ce3f78812a03316840238423077940261d18458a00317242fe4fdd9fba18fa7fec04f09610b3e02782ce9fdf017c1e4441f8b42107c1de4feb8ada19127f4c4250c013f862d384b09f83011c02184aa9f2f0ffc8104f95900a06f27c1c3a308c10366299836701b106ae16381aa9f030e9c1d184d89eff16842cf84a89efb149c6f64f7988ea0f3407990089ed70e3c3ff88109eb31cfc30ac6150a453cf62948bc89d1f04f40a180288c6b120427a84aa859f0b3c747462f8c6a18bc2bf4f1f8dc61ba42bf4ef18a761ae46da85409d7f14e429d8b628d730dec35c4eb18a523a7c7e3854081ff151407f87b98f72214274fc35d0186058a74ec3890efd3a567848d0b07ce3c9a749c4c708b53a461b6874e9c8b14dc7224e4986a2391a667cccf1d32077c7244e8f8b4e06c2744c1c3061d3a1e3b98e818cda0e1c3b54e7f9f161d7273dc1ed04ed39e60c5822e83a3174c0e84e778a4e2092739c489022539c603b81ce9cdf110405b4e6d8b4606b2735c56f216d39a64438f989ccb1ca43d7875c9cbf13f43a34e5d86660aba72ac6510eb5394e7eb845e9c97169c2d187528d7314ec35c4e47842208ca722c36d1f9d390e19582b087b70f6c22f4e3f8c921d7a0e5c1cb20c11eee3c587ba8c631c2438786370c6215fa6cbc53d1b2d38ee1bb875c9c4b15642604e239016222a6e8c52f06d61dc41c18fcf0ed21dac3198dd09b470dac6d14e1f83320b4270bc6510ebd384e14c82d49c1b1edc3a241c7838e0c226f6c38d1bd33e743a34ddf8a5e1d3a6d1c52f1b45376e2e781d09ba3172c0044da9853e369e2428112911b1e644464da38eea34ea6cbc6fb0eb91a462f386909b2306641694d8d890213626a9c3d70afd352e0da82e69a83045416b48758ca221d2177c56705dd34ee31c8fce90eb21d43af4d298fea0972645c4e30a892f967c7875c979304740ab47e38dfa3e0a3dfc7290f5f1e4c45147ad891e148a3d4c7050eb91e7609c82e88d8b0dec35cc6fd0eb91a6e2e481d08ab320f4453441d8f921f0a205c4ad09520c360288fbe85ef167c37782ef8aea18f20d4c04f035109d609886f1061909362ce81aa840317a469241eb8b3a01140d640df883a4062030c0751f2900be2e081bc8007000c6ef80de8007000c0178e9c80b301dc13a402f9c8e037a001c0611a523de40f58f3d07e616cc02f8589006201640178003089e40cc1e38f59104e))))) (q (q (q (ReplayFast.packedGroup 6 0x2941c08363011a2f0c816913888db0f7c14c868106c608a4152808d1ce20e048a18bc30696379c816823919a2329c69580370b1e065c3eb87f708ea11b468951398a6a44e28a1c38106c614d4095816d207e409c7d4c06d02e939c614c836319da310c1c0834b046a0b44093908113da0c2253dc2a50c62029447f82bb011a2dbc53d8b8b15470e0c388911c94f713ec2f484f11a2a1ac468e49018706467a47fc2bb02f229ec1ba8e7111fe240414c8363220e14d40958aa302da051486a8481019e044c4274e7182f20d8c152863115522a4404783550716376e278881310221ed46d981530a6a04ac581c13102da0cac05c914285770c7415d4ae79bb639c215dc2bb02f20d8c8c9808d0eaa45741aa838b101e224c4068f8f0ef633b405281cf1d5e472c57387a90d8a2c0c27e87450a6a04ac24084f51f51472e0da9107168e0f3429a812b090213d40b6903f09b1464e8ae83550716203415d8179232629ea8e4cfa709b1464e54187550ff63e3c1aa873106c61dec620853502561bf40b6875b05ce090c8c942bb863a0aea738cd9f1ce2117a8a8ccd103ba349215dc2a50c6202940bc8a9b011a33b43bd86b119ce2eb41b183892346334c0ee8cc7046a090c1a582bb22a1471e1b9838ea38b3e847cc91c3822a45da8e0c38900b1042e14d810b05a1466e8cd8b4aa37f0d543a251bd8a1a1d728ddcd4902bd395637e8e54a3730b9c3ad51b788c6040a8a0d141045d401e5a5919b039e3aba33cc679200d46d633c867322c146ce1e7843487b719ec014912b07b5088e3a98f1f044645f28b7d16f09b1464e8c982d0a36310fc338861aa06717141064e49a1fe40cc72451af879a10d28d6c0cf109d185e30b80b2a3573eb400451a9833a0b428d3c18b05a546961c38fad0afe44ac33c827680f702e4128405980f6016489d51a38712376c03d913aa3431cec39c8b9aa33f19ac3b5519d90ce21ac32a519b954e06d45835199809a12aa8cbc4fd0eb946561e6845ea30b19f48c250d38e7e087c1a5425da1a609723cbc7970201213e078884ea3270a2c12b42e786660954173518385363e8a532c52b06c229940ab512b81de44aa8aac63116b145060c582d094cb22747cc47ef8fde1f323b3c0db065518c68a08b8b163242bc3b3863102f219ac89d847507121cec1b28a6522aa0d2c8c785d1079a460c38d518f9f0a02cc22f51558a6a0e2439d83651f7219ac89d807b08ea402414e829b231e1c6c2f683cf08be0a0407880eb22aa00a404c820ca31f0f3422f845902de147427a84d894cb0e24532873b06ca0d2c8c4c2351feb04ac1684a6587121cec1b28fb9218a19ac89d847520120d1414d827f0d561ac453283cf08be03c407580291fea033c1284a6585360a741a2847520121c6c1e68f8508be15fc07880eb14ca033c01451838d82415a8aac36507121cec15d819d10ca05b2556c5351f5929961b18637034a0942318c66b053244ec378871108ea4024318817914ca2ab2318c38305321cec1b18fb9069618c410f91350be717cc0d29154955b2ab456a8ff9111a46227e4cfc90c5945063b38b1917161cec1c3866d2282425423a91831ef203cc87c845d08be05e428c83d106ca04ac0a3816d002221928b1c6cf0e5145063b38b8b215e2c6423a866d2012425414c838701e643e422e8307028204ec0bc844104ee0d948b181870052049c0d382d094cb2dfc2748395101e20443e48793221a1ca48a08a64a31313a439491418d9e415e1b290568ecf42bc58c8b8b23121e0406b87810ece0a141aa915d072220343fd91408ecf463c3b3873b0e120a1414c85cb06aa0d8c7dc834b043e0a1c39a91110d9e1d142928fad23231bb42bf518f8f0243328c6c12b02f1213e075802880f7075c42780770655016602c884f00f605d28c5c13902a1462686c8b8a9f070e947c151878f8e20528c2c3872276460e10d80f321f209e48c0ccc904ed45fe1b1812b0a6a05b412782d6a2fb10fc30d5165853600a28b0c3631f463ee414e857ea15f42bc5ac514381b603f23e8c35f0a561f4488650af97162c648a190af22ca45828bdc69722f545968b2861d06aa0e5440787ed11261d1c292852b15f62b34532812b1c920d9405c816ca2f71aac06b5179a0f60b628bbc6cf05b145d66d98152a26b1c3c89a5173844200a28b2c6ab1fb11e5e3cb8814a2c32e2c58c9143215e45948b051718de244ea8b7c51d08b1459613e866b22ca0c728b1c365053245aa8b0c35505020c548ae838b101e1f248b1915b850207e410285f9062a1cec1b2812b0a6a05b41c4916101ae1db435a8865009a456c8b7486581aa41544328174a2df18d421b85d10e35458639d865f0cca45828b6c22104ed45ae1c3873b0e1e1c2432d516585320e1c39d916506ca0d2c13381752236401a8b4c04d0879196e7dc865b069545861b28fb9025614d40b68fad092e0d2c15a829d22c145761ba915ca2cf3ec41ca5165872a203c3e4916394ca443456650afa15e25ec4bb916304fe0c74318c66b070618c43b65163a15e19ac13f8389218a1db4358873b1bce25dc4bd8363063a0a6438787090696087c8b0d1550afd42be85786970d5609fc3b583830639457e14d81211b4d45761b98ae6a2b70a74360915982560b628abc29d069542be33590aea2ab0ed437685aaa2a7) (ReplayFast.packedGroup 6 0x4504108835f0e624604072831d06ca07e45ac8395101a203c7c788930d8a13f4286874504ae1b3c1459158978333745e0825904ae32bc16f816f198945060658acca04f4464813816c820f13a45b040e581ca4504065810723d71dbc142479d8e021e728f4c481096212b427a90ba8ab3156425f51a986ca049c8d4514182f2041c3bf80e51fa71bac29b83651bb71aac3a94af39b660542072c0e50f02041a072cb8915e6041c8a0875502f20a948aa8ac70d0219ac89d86f106be084439883651fa62dbc7fc837509e2203c40887930e5244e436780b901c92b1e1b280cb157a2b1c6ed8ff895e745043aa817906ca0a945838aed22aa2bcc1ca8ddb811e376a6a9c45d08be10fc6a951a7a0ae031c16851418ef6041e06581070509415e16885a705a9041e86280d9020d2f3637884de85b7117c22c8173016906062208460820f2e2c0bc8afb020e032c0c08b5906a208441be873323c2203482b828b1882095a072c7ed06ca469c1178bcd0316039214bc07d028d06061b28abd220e310c56a82810a6a44e416d8ff308820352083cb8b019605e457d8acd020e2d9c1a8837d0e6608441b283951882203440782570fda0a2c0c09138820f032c0bc8afb159a1b3c108835f06fa1ccc5ac91e1101a203c7c788930e8a1d0c27e85050c42189c083825683030d9405c81652281041e1be875d0d7a06043af85b7054a26843628561025637d40838296a3cf213c14d8da6838f0e040e351178532445a8d3c7ed234e1e928f2c18b041e08c28f1c36508d91fbe3f7823284bb0df43f9825ca3c30ddc1c841b9837206dc3dd51df811a05528dcc3791f1e1fec8dc8256a34f0a2c8d3822ea3b701b404d4f9d9f3a3e628ecc37d0ca209828e8c0f70d1946962e88716a3030de41be8b4ca2ff174c38b47b381861eca05ac521016a10fc1204ca98b3e166435b42b78a3e146c25541e381f632a2065c0cb06c605e429b91810ea6078c0cc917f22b20d8c15b824b02d945fe065836302f214dc8c0917f0ea5460637580caa29b451c10691438b86450a20ec41d02a93e8e0a0813b229908fe1e684d883c7078c065873906c60c740bc829907020d2c7d1823f22713e8e06581790a6e0d8c8ec41e381961ce41b181790a6e477c7dc91db043609ec8c18fa323a20a743bf8fad23021d4c31d8633048a078c2bf82d72276174c09391a4a3031ce429b8fad1f46460c10d83631f721ba415e81e302da44ec067912b23020caa8edc0cb06c605e429b91daa3bf032c0bc853706c60e148edd1db050d477623a91caa3571ce486680d70b9646aa8edc63923b31bac3a951d78dfa1ca28eac3791ca93ea64f68fa90135474e09890f8a3a30d8c39c853704063914319824b0e960af40b645cf8b9e19fa8e7c76b0ed219c489a51cd819a02da7d0c3611f41472e1e7845ea38b19f413b51b581e609da8d1c6fb168d46761f28cfaa337023c2788152a28f01bc8a3519386c2471285ec3610a5642f28c4c84f02e944fe89f871aa2a3146423051438b8a1db2803c3cd08b13fd68a88cdc8c630a6431883128197032c5ac4eab8696148405b41d38ba601dc0e94ea98c92117a738c5c50e2d10be21786028f673be43d980fc9bcf0df46cb4cd1843e45f25ccc77b19d92a9e0da8cd294f7023c5a947d780de051a3d5c011028d177602182d68197032c5c441c78282071a173c6f10c921d6a0f1c3872369032e065827903c60b9c2ee87550efa032c0bc8363063a0dfc7d28a9b011a2f0c89c80cf207e21340ba45dd819609e42ee4631a07e44e22eec2e703c61d543be80cb02f22a6c2ee808d19d917761b19139207e43e2173c0cb04f20b9c0f182a50c6202940658781063a3e945b78a9b01222f0a173c0cb04f20a9431881e3014a1e046768135811a2a6a065c35503c605e41b180cb06ee0e44406880f1f1e224c09a85dd03320c541738afb1caa2cfa173c7fb1f1e0ddc1aa8731160a2d2436286fd025613f4286875b0e8a0b9c367825705160b62315c53d179104d60bc81e301960a1c0cc835506ee0e444078893101a3e3c09582d70d9e1d1427e8b8717922bea065c17906c617740cc80cb05320c547fa40cba2ba17740cc81d9054a18c409a8207040a07b447f817903c60d541c5878110261ed440682a50c620d8c1148b3f1a4a2f0c5e08cd119ba162431585b503221f4c3eb88170f56032c11b9138826b0a94318813511ff023c5b7413582f2078c8ae8355071617740cc87811cc6310c62088130f6a20340ec82a50c620d8c1148ced041207bc7778eaf0b1216d40c887d30fae205c3d581350c56032c1a291888c572e642f28b7881971fec398815d219a0e24378834b0516032c12b41359692179459b40cb85d204c409a832b037a036c10b80fd006e032a2eec1e3050d0aee1c28fa283c709ec0f141e59ef202920f1c27f05760e5440987b502f20d8c553808d03c61d54883877b1726079486a80db01fa11b605c913883cb0c748038cec83c70aec553808d072a20443c98db306c608a48d08b9b03c60a641c1834b043e07942748aa3172507961c1829913a6273c1b18155022a19ac3b686f1226a1ca40d2917683c72e6c553808d072a204c3f4868123360c740f281e3234616242ee8eaf0d561a847548eab0c12467431542bb84fe29ec3aa88ff05760a640bc877b08da)) (q (ReplayFast.packedGroup 6 0x1ec462087330c46187c312891901e6420c6db829100c6039c054825686b7070c75782dd06ee1ccc0658b23172e0d3c1c7880d101e3e3c90b825303761f7c44987f9139a05fc620827915ae48641ad86dd0daa08c410a9082a433189c310822b10a9485e2dd85bf0eb5420e0bf9083037508ae14886d50456095a8dec24b050946e67c78733237a46e290ac34f0721484e1aa8746a423013482a520f8a6a3fca817c5d1205d48363788728a41713c40aa520984220d5c3d252079fe6481621f8640a15f42bc22e5203819e05b2900c56d0c8108c63f687a5055208c28ffc5050e8d45168a28b86a3fb459c39b51fb86d60d2a8fcc5a30c7947de1c191f10ce21db28fac6330c7644d28f9c3890e763ee47e786332355462e274918aa3e315fc89a86770ed947be024812e8d971b2c24482a2a3db13ec25751eb85420c2a737c3771cdd478e00f801101a547762998fcea36f0d3c8f051a789fa20928d1c3cd0875460637d8728a2eb1edc7da51739a921cda8aec4551fe5418609c90608c572e5c3158b9297372e6c5838b4b23aa2e5a017c39b005d456e1b98377169945563608716a29b1b4c36d8560a283171c2bf511589fa2f2284fc76f21893a2e7c78bc8855f14cc3a742a7854e08ba017c06b1d1600ba115c22b055d2bce57987ca8c2f09c4142427384e6185a830c37b0e0a41443d44fdd8b3e3f721a0c26506813e760218fa884c733b488c8df484bf098c196825e90cb14ac4328fb49ed73dac7d94eab8a561cda73dc043025d376e2b186ee9033014c40c4da58b321bba5ccc355172b3e741c5486591321f3c39b46e98022006404d46e38096369232dc0210026034a135c04b00920b42083c0e523462d32072c6fd0e022e52065c10706ce1ce407281790a6e0e147dc8ddb01960a6418a81c720c20d2c8d4813b044209aa15ecd6119c603d46d6426b9f5a00a2065c10702f20d9c0659138838b0d4411840cb820e0d9c0bc8537038a2e646ed82230e72039406581650efe09ac1a2838501e6425433e8e7b0c5e2192135d09f05b107165cc8ddb044605e408383670e7203941c28fb90a6e032c37186e90e921dfc7d681c502da0b2415e812702420b3c32d826b229a3aaa0e2c3670e720e147dc86e30dd214dc7d69115068a071289bc673226d07161c2836701e619f40e28276a22b3eb41c2834b0cb60884134826722760cac38687ab95b61eac06a4ddb81960a245ccc223020e05e429b83671732376a857c461079a11ea740c351046534c66df8d7901ea34225ccc6eb020d2b6e00b800d01a9088e06c8106838b071411147a186ce1bac318c5330ea50e4e23a85ed079e10da12ec3df0c8d072e89d82ff0655041e072810706fe0a6406581cb062a05e414483650726097439d866d069644ec13382ff02e90e4e1bf82fb1731097608381cb07260514072837f062a1dec17f825d1716441c5bf425d82f20d9412e8b6916c218c437d8d30872743e407241cb8f420394083829903960dfc0bc8e810386418413e91a9061605bc0a2813b0f020e4c56d857d0ae61c5256dcadb0e2a15ec8b9883295b715c42e5916d00512b5655e8adb220e2b52740c10701960a6453d8178973309b40ba43938e760e4c06b4107820e2e220f2c20f0c9239ea083c10703ca2d641ca880d101e3e3c44983550f02032c1528643170e2b3459f8625011e1d1c7798b6f09fa1b1485741e581ca09f409a410781ca041c13e87810196190c88a8b87040a4514695410782f2032c1528289020e07943aa9155228107960bc831d0ef633b41b280cb20f244e2083c31d01960a2407282a51516041c3aa8e8122aa1ac40528b530bd2339a083cb31063a03945c58b9903ca041a88ac643170e44545664d418d9e35028acc20f04ed455e1e691c8a2830e5440987b501ca19b489d836501e643e47eb913908be02e48db50ef8aea15b438d4eab805244ac1108eaa839705040e54fd38b3e18fa737cf8d0ebd33161108e6e956f10fc7f94a7b86ca44e44bdc12b234d19ee39f90ee8ceb19d433d857e91ff050424848338e7a455a317c04900960b5a12ec08d1515039612e817901ca032c1b3873907123ee48f58ac688db0e243b6832b09aa117a072c0cb01ca23fc065828504ba05e47e9846d15f62adc8c0825d02f214dc06583670e72039472282030c3a167c37182c9057205b405c88331c920d2c4bd897714f605cc317866923b911b655b8afb230209740bc853706ce33148a087530c3a11b472451418dd60972662c53706ce2cc45b486eb0ea6041c89c812b23d1041e5b081070f5204e48ba88a2956f2bec12e81790a6e032c1b38adb157a2adc1ca880d1f1e47543758ad71783376c1014ac78a6e39148d5860f01ad097606580e504ba23fe18a828084bb032c0bc825d11fe2b645b3835122ba0e2c40988110f6a36cc5638b77011e13c48f1815301fa04c43b34ac781ca032c14290c50d56456c14248ff81ca05e412e8755054a42bc57d8b5922ba14d447f8ac696071b443c24ac7958e0d7c1c588111b66204c3da836516de13c40aa8153022a2c0a16dd14701390976065817906ca039418e877b15f646046628ad917362d9c5a582110e660d441c591070dfa20345c98f8f04ba47543ae8649172e143412b828b03da08145e0808f16ee11d41e682da998b2e2c59f817915f6) (ReplayFast.packedGroup 6 0x2cc2bb884f11fe457a093c365053219ac89d86f1024e44e402582d90d9e0e5440887930df10886277872a80b30e24335913b06ca1cec7dc80591f060cac315832b0cd644ec1b28011001a049c0a384d509a613342308519233205b202cc36500b2415489c405987120164335913b06ca1cec7dc8015044213b438687070c5d1be627787288dbb0d441aa89fc89db0d9487780b310661c6c37c91430f5d08861c4873b12320882204c4ed011e119c20442218712049c335913b06ca1cec87780b310660d2c38d82b9044244e21c9c7970729088629f908d009a0e4c8f640b586ca1cec1c48fb90cd644ec36e8299069602d407990f904423e0c17f87eb11fd272e4e5832a816b19ac89d86dd05320d9439d83891f7225cc05a832b05fe1fac4e5c8ff0882118422e84751fad1fae8d48a7a816b1b7455184ef06ca1cec1c48299069619ac89d86f1016a04ac89c853520aa012c29182d908fa1b3c39487eb1106118c41c918f077e2d5c29c84be8dbb19ac36e80f31f0643e41b2873b07123ee489d862b062f43e407983168fd713bc3a1c7eb0e511b76335913b06ca1cec1c48fb912e61b74195913920aa1d0c3868707139618be1b291390a6a18bc7f986ed087e15fa4e5c3890e7624660938365227214d4240804d1fe612c415c80b48fd7388c2a247438dba0cac1c480590cd644ec1b290ef016620cc38d91430e861be43d7cf9105011d0e335913b06ca0e2436e832b21de02cc419871b0ba21cec1a5812705721ad422c851d0a3205b402684b08df30d9484691388dbb25cc1c4866b22760d9439d8fb902de0c5c315c181089f0d6c06a9138830313540c08e8e86b7005c8a543178cd644ec008800d028e1354183c6b508bd0bce1bb8f8d1b2d08d611a8e4682d705ac0ba42a38a66403c3a742359d161faa111c5a70ddd07961c1876a82d7043c1a5411187121cec1b68fb9158d02a6054838901ae43340bc873b02220a1c144821b04e20da41a581750446043a088c17901521cec1c4831704f208a40ec80d7219a088c0b5831923823abc0f2832b022235a40ec844f08ae3b7c76880fb19da07ec1048e6306b63bba0f2c36902de043c1a5902d047208d40f28d691de6398c22581931da211ec3e983df1cb505ae0bc80a90e760e2418b83691f722b1c111827903b2035c32490cd05ba0c1c19580db02d607b410382051ffe0bcc1a5820f1d06113c22b862b05461b7407d84691ab6400c6bb46dd9d6e3d4c79783f3200518ae5b28b97160a3fe41ba8f9e82d702a439d90cd01ae0e240ec831704460c1c1958de302d635a416e81d90c563abc22784571dbe3b4480183df07d213ec774462b83de33b422780fb1dbd05ae054873b071205e41b48fb9019e05ac8168fad053e213a183c2dd02de0c1c08782ff205a0794757844b1da211ec313c3df2005044622a811086b700dc1f58d550eb104460b5902d0a460444115410f8606043a18bd131015107960f28db685e30dcc7b542a39a4a344c3448d2a84c7115c2278432821f043c115c6c9054504d60c68a8a817b1ebc39540a981962c640bc80a9017a032c1158135070a086c1b490f904c60c5c6218ced06963ea47ce810f008a37d42af835a84c743e41c2821b06d2098c5e1834b05e233b2131d0f9028203cc1c2821b06d23ea47ce903f002a004c022816d04a2146c1a582a105e20c0413b86750b3e098c1adce63055a3bea115c0a9050d084e29a8369019e44220f2cd6901ee3b7a073c59f240d02f614480a99716076405480bd02f2391410186cf06da14dc39c8b5901960e5458c880f0ff2092c11c816d022a0394145828d06960e0459f40e5869e0ac205ecb59050a0ddc0bc80a91c8a0e544068f8f04060db406580bd1b2e43e4590814501cd02f65ac828506ee05e40548e45072a20347c7820306da032c05e831901ca039e1c2859f21f204f42af81e481cb1c6477e80e51b2e2d1a05ecb59069e0a141ca880f0fda20347c7817901523914101836d06ee070c14282dd070a094c30e859f21f203cc0a28ad5017a039c17881e58cf61902073ceaf1b6e485c0dd806301cd02f610980bd046502a65ac817901520ddc0658279072a20347c78b8704560d6c0f28b9a86b72b8472a8b0a8457032c58c8b87045618745c483771dc908ae1bb8395101a3e3c3f9827906d20e040f289cf13a62c1c328862b0eb6051486a86f101b6098412f820f03660c3c18981f9053e46b412841e5872a20347c7880f112609e457d9115104902a60658b1916b20a140548377072a20343fd81e506b63b920f2cb4b0dfa43e40988fb281532d64142822b072a20347c7880f01962acc054837f06ee224c399862703ca1b5456a46279b2e1b72115c28504a60e5440788930ff220347c780cb15660ddc3998b23139627345cb8ad71dca2094313862109fa14143628e3b04562d2437c80a9038648648418205040e217c75e8cdd011e17aa1add1451711039e3f087b101cd079631280f30e8e1d0c27e8505046207943af4341869e0d4455840a981960d6c1ca8279101a203c5598f8f112602a45928ab10c4a397c1a040a9872a203c449880d1f1e09e40e18eaf05ba0ddc1a084fd0a7a02a436ecb930dab051487c40a981521d1a1a0c37f03860ddc71d875f0de2192474483410c4705bc13b40a984a63e3c90b81bb0fc2))) (q (q (ReplayFast.packedGroup 6 0x171c61a841f10ed3e5e39091eb243121de90385c7186a47b443b45c18b8207f461a45c1859e30b490381fb175a305c02e83f30b82439c43bce17186e47e43558c428b831a048fc8c370d061a2461c8c431862172c61f82ed8e721cec8549218859f305c1678c2f03fa30d42c381fb175a0f9c2e0805d03b221dc0fd8bad05da30cc39c873b0d0247e461b8689188642a461842cf8e7e1cf40c183a3059e30d42ce9140859f305c01681fb175a07dc61f85bf074607641ff82cf0b9a30e420f906d17f71a0434191f9186d107e42e88170d7e486a167c73f0e7a060c2bf819f244d07de39e873b09aa174438a402d83f6076439e83430e760d1c18481fd175a305c61a8bfb0b6a00b461f82cf083e30b47cb81f7185e17440a6871f099230ca7cbc73d0e7641b434091f910f23e5c61b41f78b6a017442e8817203a07dc808441f83f62eb40fe8c35059e017439f85210a36060c1d085a9205e30bc87392070b9630e40c183a10a361cfc29085a9205e30bc02981fb175a07f461a82cf03b2107c7db8c3a883f16d42c287271efa17ac6198c310d06107c61b4fb7829a127461942cf87fe0fcc6168c2f0ba2481a016c1fb175a2fec0fe8c35005a1c8461d82cf02922fa2016c1fd186a305c0ec8bfb2136205c42e85b503f62eb4122802d186e10147db52278e7a1ce43908223187500b60fe8c35182e07645fd909b0fbe3f340fd8bad048a090c61b8bcf005a30b491391ed880e47b2913c583182e2fec84d881710ba1bc42da92270bd648747cbc683187100b601685831f2d47e639f873923f148762e69207243948be39f87390d021a0c8fc8bb8a45b112c5dd522b87e60ffc622522998aa0f9c5e15227982e2fec6178841187d48969128bb518b20f9c6245225a44a2ebc1f88c44a44b0f8c1fe8bb09ce31cf439d8e70a43f487c62483f718cd488e26c8718a44330cc1f78c2ea43f0fec2008c46a43b112c623521b82de2f7a90cc7251865485e8af8718a40f1cfc39e8183074216a42bf51ed8e4230cc8f5c49d1875479e2aa8776a35b1c9461f519998b6312c1f38bb6a3230b1483b4fe38b6a3f8a805c3770a4e402a8c7c37522cb0e4419282609d0b19447424fdb86be18947ed514f8066163481046e3858e1b8a8a5d14b229e341a8afc2dd202144f689e8f2f1e0a0fd479b514f9e0a0ff479b514ba29634741f38f16a2970f8c1f88cf8a27b44f478b83e11e9944f61df83e9227945161218d44a07b170481e513d9e1e0f8c7975139807e065a73fc3770a7a39fc5cb51319f623e8288ac7c91f4144267c68e3aa1bb14b425450cf8a3a146425450bb825e12ba85aca3108ce2dc2232c46508d628a2853c4ef0a893e4e29684f31f2542361b18199214d420e7bf863d0e7e437281fc28d20c1402e1aa900b21d5403644391be9bd30d543128de921fd400e27585449fff0e3c093c12710293cf62a2875123c136d66da854489c70d3c17941d38a72138c2a041d183a6074272ec4b1095a103485d42ed80be0bb22c9c03b0b2533161ac8f3c81db03b46624e41807e3902248c3571cb901d603a84909fb7149c7ed4ae386f62b8a6a4c3531a913fae2658f6a95d30ddc1ba837315d13ece67983f71a293ea61af874482c70d740b14d499a92058a7cec8451f1e1ae27c1c52108b93dae03e83dc81a3005c00680d09e3f17542bf461b895a12ac37690b2844b089430d4ef399be0f946704ee19d8e0f9c7664c4199e6310468a4eb78a3a14642564ea786ce1d4a752c53b1c750746664855b03a13a2e220845a9d13437c2304e838a760ddc8064e5f8ea20e5200fc01f0022035272dc5370ea539661bb8e849cab148422c4e4786ca44e26adc0590a7e1aac6ad4a0b890a282a71ec08f02a52b5e14e8ad69c470f3c2eb4e0d87fe3c1a6bbc6390f41356e3d0877a9aab0d4c0b14b9b97363c441f38f309a97342471881491c01334e5cd8cf318830f9467e4b9b87e60ffc7804b9786aa478248cc91915192d961bb844e96933f143a24a578dfa295a591c3671e3e1d4a590c53b219d2c2e0eb84d6960f0ef4009857e94170a6c5054b058ac63faa578c6ed05a52b86293852914d12b5e37286cc8f5b149c519449989321eb256ac363229d2b1e7928f4307e63422559c33f066e0b624e9c04305b1273e1c1870923d50afe15f913c93971cec14c90b49237246c4e581dd03c2334a4e5ccc703be38f248dce591d4e076c673491988ce27aa387c66b15460e0c1ee870f0ed91fae1a2833b05b1133e2678ddc80b301643d7c53f02f11e5e1a8835512351be629391be8c5f149c5ae462b88ce2dca276cfb922ca0d2a245c51908b1113e1aa8e0c862f3a9477081dd03be395c0228ce48303119c57840b586f2352a02cc3650cd61cec29f838922763ee405a8059025614d47d68317065606048a9844f09160ef47eb84ab09a71474230448b88ea472c22f871b052e1b94245444f89f611d48e5845d08be1c6c28e840d0dca12c218bc16f23cd016602c83650e760e247dc866b22760a64384870f0696434c1b2812b227214d411d8fad23220b62093c80b0a8902d6109805986ca1cec1c48fb90cd644ec02c80f321f23e0c05a818109da113a05ac66b00b243e489d831705320bfc3f54059816a0d9439d83891f72016414c834b024e134c276c66b22763e0c4e544d381d6) (ReplayFast.packedGroup 6 0xf40ea839b038200b439f873d0e721cec0c18d9b056e2f4c34183af18da2a7c47d88f71542206c30f857f0f0a172c3798c70835b00e40e0868103e61a04001858d007200f40ea83bf038200b439e8183151a23ec8108437103e011443481ad045243c43348c80856f16342d985eb10be3f3480b83af17a507ce2d9908e800700e408a82b7007204540ea81c10a36147c25885a703e600b40e0800309ea2a32001d1eb0b4e0efc016873f0a421cf41a1873b068e000c37883ad11fa2a9437e8a81061640e422c43ad8de21cfc39e83430e760d1c37d870112122a1418590391ca90eae55086fb1531000e2d3873f0e72000c176c2450c89000e39d8c7f2196000a0f9c73f0e721cec2d9908f0d0218f43bc8c8c80730704016851b0e76147c176828309522fbc1d58039151a23ec55083ad09ea13e440d8fcd15322a6c40b885f0df62fcc5fa8bd70b6607cc23589ea97eb1cfc39e8739030616742bf85c50bda18f40014bf383822fdc5f98bd78e76321491f871922be30821d5cbef005a0bb4141851f0a3612a40ea83bf03822fcc5fa8bd7151a0eac21b8fcd10be2fdc5e38bd497ef16cc344906c97af00b45fb8a15058a168c0d4824317ad2fde0168c3720f62f3a5fac5870b22320a5f9c59d038200b439f873d0e721cec0c18a8d11f62a8427a84f90afe2a642e285ed0df61ddc64c4bf18bda1dda5f7c02d05da0a0c0ea851f0a3612a40e08a8d09f242b25e3c24320f11a4e31e86931ca9153e1df8e5485db07545f781c1005a146c28f84b1056e169c2a782ed17e5153e39d8a8d154213d454c90cb0df62fda176c73f0e7216cc1768bc703e61a04344863d17e90bb60168d9a83ab075417684e115250bb60ea84e118b107560ea8c330e761ce4176854f0d6a1dda176cc4303ab2fc417681d51b3b0c6c64c41d583aa2fc263cc73d0e76174c17e871683ab075418dc54f0e3907568f5851b0a3e12c40ea81c1005a1cf439d8a15058a16042b1831b0e2a0bf425a809f18f2312c5db8c21006640f4839882698f32f0c61581df21cd312691285ea97e30bb41df81c1005a1cf439d851f189231ec8f58c791b3a2fc450a85630e2a412c38b4d9d877e1cf428f873b10b2367460f42ed85da492c01682c5063d492e17691eb2493146c28f84b0a46b1c0c42a42ed85da1ad4621522b8e4240c491a45cf8e7e1cec13785cea44b2f0c0ef8c2a85db48ac9178c7d05da489250ac04f142948d68f58c78a45f1ce439d91e6a457075463a9031190d0bb68f582ed188548960ea90312333321c854c721192d40c639c873b215107560ea842b1bcb2a4c62cc51f0a3612a2549c02d05060ada53bca971526194453b41d5805a37920e0c3df038231640ea8765244a46649159031245148ae91583ed07ce311a915cbb307c22eba8cccc5907be1d940e081d5244a2ec462283f918ae3194818c54f0e721cec357877683ab075462c81c107be1d948cc41d5838231640ea922b17620f945d74f97a0622ecc1f98c5698b30f7c01680a4805f05fc0174bfd88020fa462d4a7594ea2ff462c83e118cd2ff61fa83e318ad29d66228c4707d231220e0c3df038229d45fe41c18382132c1ef8f970eca312a843c739210e321a7cbc1c1080a101c39c8ffd245e1c847cb91eb18de31e48438c96a45f0e8c0c1851b0e7e14842d4902f0e7231ec6388c99210f153c35a87809ffb1cf439d8c4918a248d46294c518e4230b48f58c5098131824341862c97fb07045d781d587be1d920e0c1830e7a1cfc1d181c10afe17342d6851b0a4240bc0f481d507ee0ffc2c3839907be29d45d98bab177e2eec2268ba304b205fc91785c11772182432c886d10aa1aec5de91eb175929d60169086838307541fb83fb07fe0f7c0168057210e2eca02bc5a70b46161c1cc844d14ea015c03e807f00e62e9c5d58bb517722ef45d185b508962eec3048259038248f45df41c182fe1aec17285610fca070253ac5a70752146c28f8ffd0ac611341a187b1176a3fac0ba47db8eee2f0a3d8c02d0141075601684cb03aa2edc1ef90868997060c2ce8bfa83ab0ff41fc83df005a31a463a8c3503aa132c5fe923d190a449461082e506920d0c225844d190209dc5f08259012629d2265d23d005a0d0c1a3831321f237aa0ead23d190a47ac64186bb0b220e641d4802d00fa1f6c26581d520c616b42268c2119022f840bf805d04b2492416e81c10fbe1f8442a87b10c1231fc83d8bd501ea3022924c51b0a3e3fdc258469f8d3e3192923cc35185a2fa4344908ea48b30d4921cc3b24831c9c6194f1f8066405a0f4c73f0e7a0e8c78f402d83d200b291fc73d0e76174c38a402d83f200b291dd23b183e47ac613923d0e4230a291ec73d0e7648d291dc3a30e7e148428d81830e4a30a481785a70e4e309a8d2c73d0e76469291cd1eb177948de5d98401176948d62e884c90e2948ce6288727189148c63908002a44f0ffc623521b8e4232428f5c73d0e7247aa8f6c73d0e72318c3908c6123d70b1c11151419f9a453a873c73d0e761c5438b84b505ba30fa7fdc6fb19313ede2aa8c66987f3fec81e4bfb8e7e1cf41d1914090ef0fcc02f90e68b831ab48fc441f874640ba167c5530e3907de60f814f17cd00b601681fb175a305c1678c2d240e170461781f70b8e173461f8c3518722fec90385cd1872)) (q (ReplayFast.packedGroup 6 0x21a40f986810d0a23d462f41f38e7e1cf487885ed18bd027e001802d013e2ec4022809b00ae118c2909092813f027c0f982ed177107ce6f28073008a00b40f940a385da31fa04fc02d013e028a121c89503ff09b47c141f388360282051c0a307461cfc39e8183176e2eec2e6857f0b4e06a65de87210e4e2efc91e8bb48147015c0e0802d0c121a140518bb7175e160c2d781a9174222d440d881f10d21fdc31481f3174607fc5d5826d1bd507fe5d7839902fe1e145d686d1247107ce34283aa8353015c32484631c9a3e0a051c02d013f0114515405780ae028c0d48003038200b404f8c4518b60e642c6859d04861e8c8f58bed18c2438440d81d518ca1abc2fe41d58b5a170c2e285c918be318c60d86090d7605fc3c2409f80ae132c051809f23d6421c62c409f899630d202bc00300ae027c622921d189d027e02b80a303aa000c04f81f3185d027e04f81f383e648b204fc003013e2ec20eac0570146000c0ea8c5f048647ac0ff8c588487000c61741ff8d3e40c463241d580ae028c0d481c1005a07fc8f5844b191e0754340922f192507561218c2503aa385a121d12505fa486a0ffc0570146112c61c41ab8e4e30ea02bc0a300ae0b140ff81a9175a06ac7e681a90b060704016833d068e30b41d782b7179d06ae2d786830c120704016885f10da385c18d8c1680af0b140ff85af03521a0c3048583038200b402b885f10ba3f3440b886b23d6104c0d58baf177a0ebc8708ba104862e92209c02d0637442c6f541aba3d63f340d48583038200b40d586bf1832309c1d790e117962f9c121c243232106ae2d781ab03be017443182dd1f9a06a40e08413234a453c6294057a3d60e8c0d481c10e7e148428d81830826105c393831b205e48f463c8c1f1c2e015c7fe4417977a325470b8c79184d104e8f585d923321c9435a922a8637367463d42c583fe06a43418583000607046228bb1185e0b147e6885f1c2e306c63c91ec858b070401683af17a2090c371907718c20b148708bec856f090c007897b20ed07fe00181f3013e30ba0f9c04500e6105c3d84057976a104c02b41d5a282217a0d5c44d17b9027e016851b0a3e07fc04f84a88353000c0d485c118b906a626581a90b8231fa0d4c5c10352170418d8c8c835331dc3938a931911028e0018c57099631a415b803998de1c843938c71247a319a001c1d5000607cc05185a318d20efc0d582ed007200b492481a9058a30c201cc22903e6075405185a318d2161c0e08c6b007231b4304868304862f4c7e483ae8073028c0ea85a318d2000c1df802d0a420d0c1d68c1d03be2ecc6188045007227b40ba41ab8b0e070401685210b4e0bb46cd8c6b17a60ebc40f8869035608a46048c6d075a30740ef861e835700b40d58c308c3f2ecc0ff8c308b4707541df8e55014607541df85a30d3231ca2d1c73f0b86148439d884c814707541df873f0a421cec38180a30b861a74426454f81e6116a051c70303e6075405185a323f231fc2c681c10b9e30842a78e4d0c3e2f522d1c0a303aa0efc0e0802d0d262dc421b804523b6168a349c7030146173c0ea91f900060efc29086891846077c5dc8c370072116a051c0a30e06000c0ea83bf005a14841d6869311ee23f47268bcb03be2e8401c8bce91fb00b45ee8bc503be2f1c5d148f7877e14845214693877e14845ea804b0486415422d40a38d021c0c0f981d5077e0704016852105da1a841d680a318fe30842c6861fa14a0eba051c521005a0efc0ea8703075a07cc05188b51f9a217c62181f30b0e16cc0e08be300723122051c06501ee028a0f9c1d5077e1cfc39c81f31896167430f86931899187e0f98c4b03aa311c1df873f0a421cec30f86810d0a313c47ac5c3109b19fc138845a8c3f187c381c3bf03aa395230fc1f31896167439f873d030617b62e1857f0d3a26a22d1c1d50a9f0efc290845a83e7000c6288c53185a07cc63c8baf03be30621d5c0f708e10bb639f87390b460bb20f9c1ff24660b3c62a4039808a2132001c0030072312c01681f317d6013c0ea8c47077e39b46268689153a31543508e5483e70754001873f0e7207cc62685a30c7a153c34a8c5483e707040168a8d000600e462585b30382075462383bf086e07cc2b183ab18a617b48738c188bdb04541d892468757000c01c8c4b0b0616cc0e081d5188e1a242f5885d077e00b4290873b0756153c60c83ad80b6116a0f9c0390006312c0f98c5118a50eae80e8817202240f43828aa083e7000c01c8c4b0b060754623873f0e7a060c0f9857f0ba6172c60c8f7d189d07ce01688fa8073000c0ea81c1005a1cfc39e81830b3a07cc01c8c530b8a23ec2bf41f3877e1cfc39e88f50afe06b62e18e548073060c01680030b3a0efc378873f0e7a1ce439d851f11f60eac2bf84d709ee2fc462a400387360704016873f0e7a1ce439d8183007200f4001858d035a16740f98a8d153e23ec47b8aa1204215fc40d85ad0b8617142f68a9d0d0a187c64886f30f0907ce01c81d503e60ade8f58c3083e7045492441ad8072045428d851f1fc2000c2c68039007a07541cd81c1005a1cfc39e87390e76060c0d681f318d22a7c47d88f71542408454e861f0afe206c34285ad102e32043c290390b9630846428703202107ce0d68003005a07cc3448a9c83e716cc001858d0072) (q (ReplayFast.packedGroup 6 0x15c41ef83a3049a0f8c1fd85fb19fd09362b4857107be0e8467983a319de0fbc2fd8cf480af33bc1fd8cfe806b0e8c1d0803519e633f41f08d08806b0e8c1d0803507da0fe4780403587460e8478383e71e49009e0138035049a0e8c1d283a700ae0bb42a9854907c23194291405784da09341d183a114ea118c2aa805707c63192136c3a3074a0e841d383af227a152c291424d87460e941d083a70506118c126913d0a9a29d4291424d8742154c2a4826c806b00d401384e109d6104a100c3df014315c42b485fa807b09341d183a1099500d601383df0ae215a41d18397006a0fe41f083f70756341c20d8cfe806b0e5c10080a1006a00f21d9c3ff233900d60ec8545108e1f244498fa11df23e6481b80350b220ecc41187910326022c75589430332244c88688c0872f080401383df0ae215a41d183a108de3bfc787839719e20fcc20d8f0888df009c1ef83a3074215ec2378f03080a0e5c677446f87460e842bd846f1e0915ee01383df07420fb42bd839719f115ee01383eb07da0f7c1d0846f072e33d2237c02707be15c42b4841b8d6217ea050c02707be007400a80a10402009c237841a8997132c67783e919e1132e1fa83e319f5106e1ef85710ad20e8c1d084cb19e233ec1f2841a89970f7c2b885690746132c1f083f70c0233fa265c3df0ae215a41d183a119de0fac3008cf4849b0ff4126446f804e024c47d441b8c023a52100c20100790c6e18d8fa0882f0a641b18e1e87570f7c1cb4201804e0f7c23d84630a5615c42b483ab1182443448984eb0a8a211c4498825072e250c6ad827f0c0223ec04882008757118c01387c9108e400a1cbc01d002a0272176c5510aa615246398fac80af3edc63e4027931e009c27c82ec804f009c01ec865082d009e01390a70836263c1d0884710921f244498db31f423be481b803d00ae0eac40d84e109ea26744608fa1022e3be445583970176002c042813702a5106e01390150507106c2aa854b0505106e1d08f0f188e0eba209c52b0e8215a42bd83a1119a105c06588250dde226425787cf022a3e8215bc5531e1d009e4c784131346009c29582b7108e106a15bc02708c614ac1d1841b108a13d415b8f8f133a11c4245864908dd11c64d4846b118111be0b0866b1371106e27084f50759104e27c8026875b104c2a04027875a0e840ae87410ad2009c00a857b05da233406586ef2175105e46680cb12990ebe2a68fac875b0e8420b83ad075d105e209846307463e041d2816f08b5104e29d853908c60e8c1d289c908b219ac4df846b118d0ebe29584ef0a810eb642383ab8f92224c8948fa08637227481b42ed87420e9c29682ed09560bf6367811514c90bb61d083a721b90b1639d8fac856f0e841d387c911263e847cc81150d9e12c2141c3a104db31547d6424d87460e8420183f11dfd090e020916883e7158c90041eb8b1217aa03fc35f0c4a149c3a340578b1a0eba019c3e1214a191a016c5d11085000e03f803300ae319c0019207005a206461882c718de1c9c3918c710b8a31a20eac0cb13dd070625c8bfe80af070401680031032015c163828317d207540168003084602920eac14f17590706016805700fe000c40c82c71865015e016800300fe015c2d48a150a36147c256405780fe000c02b8421248906b635a91e6814f48648d68c7a81470d843db90368067118c00192070066132c0d64033814e000c23187650a361ce439d803309f21de42ab4033800600cc3b280a70382028c39c873b0eee310a0e0c7390e76109c3ed40a7805a000c40c91451c8e1d9405384f902f1029e00180a708c61d94029843b2102118c0018765014e10ec051802d00a607041a1873b068e147c4f683092445070600180a7240e16a41d0873d030619a42eb40a780061d9401985a907421cfc290851b030640bc2068411176a028c8d68bb6806701fc00180a3014e481c61a84cb0b8600ca053c07f0106118c00192070bb2015c1e7843a8147000c2d48053005a146c28f80a680ff015c27c8003005a20648a28e4702f1015e3b280028067118c72a4003805a015c2318003006637ac03f8242813f13bc80540338146000c265809f00ae07040ea8c4b00661634810881f0fee07ac39c873b08de11c429f86810efa321a0f5c0030996027c02b80f901f62f847268bd483ab027c0ea8c1903be000c265809f0106015c23181c1005a2a3421e84e11ff9075602b80a30d12000c04f81c11e3e3f3442f8e172476305a051c0030996028c04f80830006132c02b846303aa10f400182ed186e47ac91e92311911075600184cb013e015c23181c1005a148454682ed18fe077c6118deb00fe2254136845c8007000c0ea82ed18b907560018c4503aa316c2c3805708c6027c04184370732070401685210e723c7c5b9898b151a206c0ef8c2f183647ac1d68c6118be18242d78b0283ab027c0018c450066015c0e0802d030616740f58c5d0b1a408440f886903aa08a41268c5f03e61a04815424d8d0a43c20eac003188a07ac62e809f006607042c69021103616741cc802d0e7e1cf40c1824d1b4200542bf81d518c20b1c61741f38e7e1cf42e1857f13521a6463241eb8006132c8fc86a518c9027e04f800309962ec40f58229188a167402b8463038200b439f85210e76060c1768d9b18ba2f442c683af103e) (ReplayFast.packedGroup 6 0x31942bb8c7d0e7a1cec28f8471185621642bb85c118f911c623885c18e4a3262238c003182a07741f784708aef15dc3148bc28aef310c2e08c79185615dc2b88c650b66000c60a858900620fcc87385630b96324c7be8c730c3e37547f7461f8006305439f8739104e20ac3ea88610eb207ac11486810d0618fc64645c18aee15c46328c430a3e32643148bc307e617045ff84df097a210454781ed185517062b88c650c522f0c1f98003182a00c464c85770b6616242ec839b02fa1ce439d85c1185621dc0f591990d3e1a0416e861f202230fc64687df0fca1bec37a87d50ac22df431087588d3f15c463283f30006305401885b30b121cec34f86e30e021a8c7f7901f20351b8e61f86fb16751a8e11485d923320fcc0018c15006216cc2c4839b02fa1ce438086f71fde209c41587d510aa21840ca862103d60a9464686811fb91a7e39c873b16fa1bf459c461f8006305439f87391fa608a424e882118a917062b88c6518861cec17d81ed07e62a5c37e8a7e8aef310c0018c1503c2187a2b8c46f188615dc63e85c10ae2321c2e39071093e1e0c5ff8bf9041605245e1469380e616f22b8c57718fa17042b88c99093a42a22e0c5c1151a15c464c8c4303da30ac2df8207190e170462a8003182a165401f873910422dcc6d582290d0218943218c8c8c531f7462145c198aa310c2e08c8707fe187e3ee8bc28b8331542bb8c7d188617045e183f90baf387463945c18b8e310c28d851f00e6082c439908b096115de2bb8c550ae232646218725190e17041fe911f1785170600a8571193215dc3928c870b8e310c39f873d0b8215fc10388f28b83138428d851f0b3212a22bbc5710aee171c2e08c988aef15c464c85770b831c946434577802a1cfc39e859b160d15c6621923d0ba23f5c63e8bff0ae2321c2bb85c1220915de63e8c430aee1706105814d178515de28d851f0aed169e8828577a11612a22b8cfd717fe310c91e8c7d000630542b88bc3076230ac0ee85b500ce15dc20083fb18e631542259019089a324c6468be30c121a0c12c8f948aef000c60a8c430ae22f0c1d88c2b03ba16247eb8bff247a31f439391a5192e0b74844814b0fbe2fe47e684a71a6631522b8cfd717fe48f40a68c7c8ad300540c2873f0e7a0fbc1f18c8718aa17242cd857e8a9f000c60a83e907de0f8c6398c8718aa378480c8bd9032632322a4c49f17f112562b1871488e3172c873446f988600540ec8003182a1cfc39e851b0a3e02945e181e103b6321c6158e75030a17245f1857f2116166c2378e1d095111be62a8c7301f20fe45144413890213cc25443af82da12ac256804d0b4a0ef21d6cb5917162c642718b7e874f0d3c79e43a582fa165401f87ba87470d4c8e340238df638ea00ac0150046268a00ac4ef12e6397c00a4127872a11ac0934015802a0e8c1d2854508c611621d0c52921d61d4413742ed88d61512162cbff097a3262137c35323c1028629d8bc880af04540ab40359fea076c0f08ebc804f0fac2028cee804700540119008802b00d44d181770029008e2a880a0802b0054472852b00ae26c200ac973004e005402b8022802b19ac00a4057806a0ebc4d14027806a268c02b88af004e0ebc468405791ca09bc013805684df0ddc6a44057806a268c00a88e51362030c6d18912806b015c29d8035002a19241d183a50cde24a41be875f114a22a43fa879908b6036c8b2897280af175c4dc40358d46005200eccf9003a341a00ac035134611c400a401d87ca349200ac01d0b8200541768178806b007400a8549058900762bb85710cfe153c00a85511346118c00a84e10c9215144288799003a11bc0bc401d934600d4231801d13722e5c4b940358c3e1ce42d34015814200540bc40238826278200acaad0142268c00a85c108de192401a85770ae219fc2d385690c7a118c1d183a100460cf41a480030efa323462a8c65182a163c00e805704a209bc24a8c2b1a9e2fe200ec9851cb2278200ac5710aee153c33f82c50a4a0e8c1d383a508b605bc26c80db0142268c01a8649074213bc1d6884510a21fcc3cc8015086a248c8c7896a802b0e8c00e80150742027404d82090865153e1d183a50a9d187e2928fac875b0eb42a2446588ca42d22f6c3f319e1175e3d785c18e762ab22d6c059233d16a63b789008b4f149c4d845a3823a05422c8c36b1a7516360aa8db310220e3a275c4eb1dc2339a2c3c88d0e5915ee1b6816c89d73bcc1f983ff1d81132e3bf80a8836b06d4756446f8e7214dc7d6441b9f62055a141c355238d09361bb8b2084031a8c06b40a18a5a0284100847905050806050824d0d660804141c0a1049a402434c8556840300d410040a1814211cc14191008827009c4774283814211cc80483a3074a116c2bb8571050603cc33f40a1814209321d7c52f0e723eb21d5c6fb1b950e5e29787710aad0a0e39d83ae849b0e8c1d0824d04db11cc219424d806a263a100c52f0a62265401388de80af26a43128912807b14bc2ab4035802a0f7c00e809d006a0e841d1803d00ae09341d083a3007a080402b424d8d5e452a02bcb9b07e2101c1fe8f02807b00d412680570d5e00f4136405787420e8c8a5403d87460e8402b83e307de33d201ac03d006909b61d183a1188109362b4857107be09341d083a319a617ec68a424d8ad2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ce428f808300ea029413f81c10376036c03691231a7a3f9c5148b73158a1ecc52f406b836e01aa0ddc069037601d20fac589035230e20e0c6b5243e011c82781bb8d6a1a847c140878006021c60141b78e7a146c39c851f0dde169425540ada0ce12aa03ac07500d1021e0ee8c16807300e403486b100eb1ce439d877880d7000c6018c3b055a2fa201cc0011869001e0f790bf0381000600080690aaa1c72000c06900061cec03580010b12160c1e48e1918190006000806903ea11bc01c806b036e02b400382dd000606ec03a885f10ba1f5480e81f7010e304a0fbc0030e76469438c84b5207a301c043c031010d01d62da87390e7601d20ddc06b00d207d42378039000206dc05680070b6a1ce439d81bb10be01d603a85ea837707fc0fb806b00d207d42378039000206dc05680070b6a05fc0dd885483ff07d401c806b000206dc056873b0dfa265a0fbc1f500d600040db86f7015907ae814838c837701a40fa846f007201ac00081b7015a001c17082e30e5e1ce439d86fd16fa2a5c5aa8355071a2034407889303762b2413c827f15ee2dec10c864d173e095a0ddc2150c4247fc12b400785ba06dc001873918023074612817d0b1200c434381bb0b5e07ac003805f10be306c3ea91a50eb230a411486f710aa18240fb41b78006077c0f08c00815b0004035803900d207d423780030e721cec0568c0f184a16d402e8863102e1de442e868103d502b6000806b007201a400187390e7616bc0db805d10c602b440b808b10ba1a1c70b87790d5630320dbc06b0b5e000401c81f500d2000c39c8c01183a1624018868703d6217c3ea81950eb20a9411481b71796064c0fbc1ff184506de0fa8069036e00020ddc003180200c42d7868703d6217c3ea8759045216240ca82a5206a2f2c0dbc2cf0f8a07da056c5af10c6205c42e87390e7607ac03ac6810ef1000600a87dd00d600e403481f508de000c3978bb317562eec5d48b9d02fe16d4343858903ba07ac7be885f10ba2ec47e687d5102e21ac0d48ba300f20b1405c80ad08e2001c0008067032a1d645d383571fae2efc0db81bb04aa0b2c0a283dd0ae6191c03a804d175d0b2e397873b16762cac3ab8653071a215440686bd04ad06de1ab800702fe06dc171828d059648d432b42cb8c161824165447180062ea40ee85b503d6217440b886305ba46945df909b02de2e9a162c00317521ce45d0803703261d645dc822903ff1aac32141a984b2018c7f1406b80d606a43ee8bb6835301a439c873b0ef201ac634806903ea000c6058c2103b600e43558c7f0e3a06a413f81ff17aa03ec11689f683ff05dc00741a98e721cec5438a95152e27a45cb80fb101e1f240bb8ef9148100e6034806b00720b3c6348c7503fe2ff201cc2c50fba00e424e81a9080a0fdc5d741a9a44e2eca01ccf970352101401c42c58fba0b12237c7390e761a843bc43c9800616242c28c1083ff0f246348c7507ea100c62581ff176d0f2690f81ff058b48dc202840718cd07fe039888883eb01a40fa86a10b9d07d672a81ed038307fc6f54071808e01c4832406b80d201ac2e3851b0a3e0b3c10385a680d701a439c873b00d61a643bc406b80d2148422c86af245d01a623780690382321c2b88c65188601ac0fa82c518fa0fc487a8bc2858b310c0e08c87040e07046438c430ae2319403481f50b361cec28f888f19320b145ff84df097a2a920facc5507c20f8c6398e1d18f901ae03481c1190e15c46328c430a3e07d42e28e7107920bfc26c806b0ad107d603481c1190e15c46328c430a3e07d426b84df00d611c4162cfcb17860fb42eb41f5993207d403481c1190e15c46328c43058a2ffc2a78c7d0aee082c5e19229029215222bbcc430ae231940e08c8700d207d464c82c50a9e31f41a183470dfa2a0418985c90ad31e0c238454f97fe32641a1834707e215a45e18c2b0626082c1728a80858b01a40e08c870ae231946218e8d18561bf480887df0faa0b1463e83f10a9e2f0a162c0690382321c2b88c6518860b14238d07f24510b160018471182907d603481c1190e15c46328c430006305425a81f518560f2464c84b70e0a0b1463e901104161f7c91487d508e3127424f8c970b262fe21e4c73d0e760ec62e28714858b070464386030ae2319403484b5096e31f427d847718e639541f085c30f0631520fac4b51d1a48fc16240698382321c621873b00d212d41d88c2b03ea48fc7fd8a968763310c0e08c87040e00540e08c870762324c2e18069096a15c46328003182a1cfc39e873b11e62a5c2bf85810b36315484e87df20220b74382871f19310ec60e08c870ae23194324806b08e2227a035c1c1190e081c62140698382321c2b88c6518860ec42bb8c930b7201a441687e5079230ac03581bd040e11c612985210e7629dc35984588793147c2384069a07a0f2461580691d1a2ffa2bbc01507620704643857118ca310c0018c150e7e1cf428f85c3040e23cc2bf85810b36315484e8827207a30ac238ce8d18f2137a1d8c1c1190e310c1038a8e838315dc63e85c11886000c60a81c103ba078461583b1178507062b88c650aee31f41f78c430e7631e461590e70ac611c438c82dd05fe070461f44718ae231942388c930aee31f41f78003182a16cc621851f096a136481e87890c3e00c45e144718ae2) (ReplayFast.packedGroup 6 0x196c009801b20ca0b846c78dd301ea34b2012c5c10e7215e42b9818703120094381834b070a19fc1708ef6804b196c009802506d60d9c0978df51ad21cbc33145c18cb61dc43ba873900260094470896f136a0ddc2e08fb906ce04bc3c145c1870a0e042e0478386a61dc40c381830cae24fc237871b06d609443a48f928eaf0d4c23747518bca1b8a351c97d124219444c342e186e20e141c082e10b830d4c1c8880d1f1e24944d2895723aa26d21b7c46b1d090c2e23589a485c3235c475865111d90b0e49d807b1292253c47086bd0a520d4c37c88991136202c3cc81d3238e251449b878304de254a03dc36f09e60dbc470807b135a0b0c42a81850312060c3dc884105c20cdc185871110410b860c1895706a60dcc8e385c117290b0e1b7856b002600942be884f135a01ec2eb88e080f70dbc2b58013004a15f442788e106de0b8437881870d4601ec39d83890e06440c16146a390361bc435182f9828a428203dc18703062774469852b08e224741b190a10eae028c03d8d4885c30dbc2b58013004a15f442788e106de26b43a882e10902136c17c875786e60ddc0a289668ea30d4c1c78b95101e1b3c3e48756871b1b3c3a8407b8c3a01ea170c38d135a0dbc470856b002600942be884f05c20be63ed870285c315cc2be87790e2e0be418a82e11037206c3edc2c105870b0c7c942e18ae615ac2fe8013030e006c010890713b6207c2f3891d190e0d8c170438d86de15cc2be838d0e2e0bfc42a885d058636340c387db222d21761b788e11f26045442e89dd06ee09bc20d880d09fa2f9242ed1671f4121561b7856b002600942be884f8dde04bc7c9438d86de1c443b98319109e15e42b9856b0afa14b4209838d2161213e2bc85730ad615f4164852d090242c4255838d88f20e3238dc0c3121d175e1b1884086df175c47089ad0e060dbc1b18865127d0dbe47085d7135a1f14381852b06a615cc00d80250afa060c1b78395101e1f244498fa10e8a045436782d705120a1418a871b028e44ec138832a909b444441745c18d9e203c2e082d6908306240c1882b85a60bf41684821903e24723dcc37706a614ac3dc481b86ee0d4c0c481830a562e548e1841a8f732e546a0841a8baf238440d87b906ee20842eb89c090431ee41bb83530312060c295860b172a106c36786d9022a251416c8363122a11c446147b98afa15cc38a89dd138a14ac0c38183103e247441087c911263be481b8825017218743dc895290430d4c0c281890f86203c1c7837106160c4c098886509d2054c4698953011a0c54483481f8a5611c4469481b91c20d4c0c48183103627744b3837307462e5440786cf0db21f244a98fa1022a0b641b1891d221a234a40dc37704de20347c78d971331206637d8e7e8fef37743edc3cd00011f163b990c48f77397c0e947b986c609423dbc355225a1d123d9cfc503a51ec62b5857d062a1bba3d1c4ef1de11e2627487010e511e0e1c081850312051484247778a4e15023abcfa10ea304547c9473d8186057a397c0c311c11c96394888d07291c7e21a820b08651c7627780ca8e071cec1c48fb88def0d44061846e89f7133427d457b8a6e15ea371c38f111a1caa35ec6d9127d1abe27c85a68d471bf44b145438ebe1a142a144d189a23a2234fc38512651a0e1ac91728ceb1ce41b68fb88cd3023c90546639216047446a4657933225bc88389b48c9b19b43b6463f94761bf450c46299c4e37c40a48ce2802f005c00680d28c432bcc7d0461f9cbe429a080c7b90201183e386870700d1182e1bb85d79b2e3e2c13745cf86aa37b220dc353083609ba2e0c115222916ce1a791748b4f11cc2ab457f8f92224c7d08fab0e8915de3b8857186ce1d3a004c52f0ed200243b545698db2403202ec6770ce201a2018c03103b6017482688628a9f171436480688a9302a446444ed9f4e41f2253c6eb23d21e82238d1671d3d00262e58fcf0c1e0022237c11d22ce057a1edc60f0b9a01a21e4c43f0ce21172030c71b13961c5200ac01500c10e3600a8b06867b005456a42e3802a2c8a170c01509d90a8e00a82a2859f00548fa42cb802a23fa162c01523e10ab600a91f684af005433a4255802a44da10ac0151aa507fe00a866883ef00548c441f5802a473a0f4c015109d070600a83da8377005489541b7802a45820d6c015226906ae00a916a81c7005433140a7802a3a3a043c0151fbd01d600a8dd080db0054822406b802a403a004c015001101a600a857e805300540144039924224ac8838934805b149c29d8b210a820c845a440078b7a05b2000c069059e00e4000873f00d6061400380a7248600b40364007800230cc03580390002001c036c73d0e76147c42c80a6800f00040018c0300d601b401c800100d206140f480070b0230b45d6803f03c201d407186a1010d038e01f80750b02173c043cc390b5e36aa03ac6810b9e30e43418727186e167c61d406d800200e40359241030a30cc9108c3b07f607a42d28c2c800f1ce439d81ad000d01ae01c800100da01ac6198407175901ae01c8001000601b4043806900d601d434086ab0d6a1a8461b85831866300c5d68c17186230e40d581f500ba385c07184a717be217c5e78c2d0faa0124720406b80721764000800300da0834043833d068e0b440358a7c80db00e403485210a36)) (q (ReplayFast.packedGroup 6 0x38e00980e2814f004c05340878026021a03ac01300e905ee009884280d7004c0354069802601a2014c013005104be03390fc80f70164862403989de404a01acccf006a3aec0ed8d1e806b07840ee8cda80671ac43538e4480431dec0e5831c803700d47fa8e4f03be3a6a009c033002619bc0c28187070a46d2009c03304a6008403d853f0072060c13c8905025e27743be80130d3e05ea009c1850026006c0c4417b93023ee41a6817a825f04bc01941839302094c3cb869f02f62774097c0f3025d05ee0c281870a760ddc1c8880d01e63e3c71f8276825f06140c38387238900e609788b712fa01ec0bd812f030600cc1c2802100f605ec097853f030a004c00d877d11e200e47dc81898e3606246154039851201ec29f8038830700cc13c890d130e14ec443412f825e0d5403d85270a7e00cc01081850026006c1c2817b0efa06dc13c858b01361c6c6158bc303b622c44838183120506de1ca83550a4e203c4499213134a1894459891d030711ac741417b806601ec29f802121b104be3d7807b82f601ec010878080f705ec010877900661cec1c3812f0042162c03d896e82f700842a48033025e09e41b7817b0b0a0dfc0c185790ae615ac2be858b036e01ec37782c313021b64750437f80660dfc0c1831d1cc505ee0198279004205ea2c2c549025e06142db8eaf006609e42b9856b030a004c00d818320ca16122dbc1dd006604bc13c85730ad6004c00d85b720ca17f477745b78ae615ac0c281830b0b17f401a436f80420614009801b0e3630ac0bd818983b622aa0bdc89511e104be010817700f62374486897d116e430c4c0403382f600cc0978021031225544b38963123e257c7fc8895101a256c7c780a0831305ec097818900421df42a4836f072a20347c786b913690dbe097817b130e22bc4be88b712420df4293836e83130084097817b0af215cc33f80330afa225435189870e2e1de43f1417b831221dc010870306c605ea0c4c8770e0600e61b48178806700e40198178807321dc1c0858b0af215cc09783690b6e19fc01982dd045200842b581850026006c0c482870efa30ac649803902de0c4c184909720ca1ec42c24039a1aa22d412c8038806704bc0108033050e0c540bd4585978630ac38d8c87192e16142da80308b6f1cec1c18fb882f722540bb89811276219446e403390ee008444a817711ba26042eb8032825f21dc0bd812f0e060da446e8389031215cc2b5873b0afa0cf449d802110ca26022c5c3691f7105ee097887702f60da4381417b825e21dc010870306c626b44708395101e224c35e8f98825f26d44b78021135a008444a812f172e203c449880d1f1e0d5443b8681045205ec492899f115a149c75286f91042173c2db858b0d76194c3c288670c5922f6296847909f2155a45acbe31f7121de43b896e915f00844c048ab978641946214877916a22ac43b828500421e5c49990c5025e22bc49a48b580421e5c4558877050a22d486289b4916b0dd44d688af872220347c78ea5101e224c37c8723201522ae0108895133d227637891a70eb922560bb807a90ef14fc4cf8021135a25bc010828510ee1dea444c6d9089d221e2358fda90ef01641ca880f11261af437c487586c6272a439cdb3207521b624084f309b5008601088bc90c30e1407243058776433a05ec6fb1b2e13a405e4301860a0c041a5485d853e39ca2bac5750c8121560b784d8909f149c36c8887104921061b68e5a802300440068146904314ec737481f859643e240dc35320251f6e6f9814919c91ee638191aa894f14cc25340238a76008a3d5c58318110ece1fb83b28f0714b485846af8a5a1aba2a7c1890a9d06fe27981be8c9b0e1c32644138a5a104a397c59522711c6e0018c1484630d5c11841b982fe06e233ac35b0f55196e1ba8e4885e30d3c17842c587060b120e0c57303810afe00182be8caf0dac8f941f5870607d22e0c60f0ed10e2e240830b89ea08fa170c485095500263b8800881cb1ce48fd403390ca24ea012c28d01c9008639c802106d63ee41b8803300420dac0c38183070a0e0417085c106160094128861d134a26d4492853b10e900961c283810b8200cc012877f237a0e2a2e0c02106d6061400981870036060c31c825104fe0e2c358809b063a246c47c438b9c8a196a170c02512ee032c4a4834f125e256c1c5880d051a00cc4ea86fd237100ce010836b0e050086019801300420352019c2e1006615e40c281830b8219d42bd838507020a1432b820d0592198e1b685371781195e83586b11c890b86012817905020e1433a40338026006c32b809d022a020c012899f121e00cc170867506e225bc1a881710b1a1384272899905bf120411f4033921e00944cf80330026006c832808305be0c2c08187b51096429a16fc025030a09f40bc896f124a19d41a8838106ea05c41c48957136a34fc6ab90ff05ca0b7c8dc880c8caf15ec2e0c02502f100ce00d91190af60b8447c8013003641940c280130036060c1448d571a8607746b286b31a8e35446b08d5f00663572276c3cd09d90b261648318804b05dc012896e85c31c6c4704025804a17046d180d911c2243c37b893e825f0ddc1ba8934804b1704012812f06d60d9c18c828521f205147ec8656825f15e42b98703030e1ce40c4834b070a19fc0b980250b82) (ReplayFast.packedGroup 6 0x33f42128cfe884f109c2148f308b6f065c06588ca8b0b1dc47ec457987b202720cbc19712e115968a185fa871b21cc71e41e791261f247d0838d1f31065e0cb81e71319099e3ba80d883cf079c2a984e102ee238c1a984f313360bec4db8fd9219a431449386f1134e0dd43a841e783ce22fc278852d0aca155c23b89a683cf05dc45f88e309e215944d387730eea26dc4d7837703ce099c4cd4565832e263404784690af215541cc839b0ac915e61cc839b0af115f6000852284cf14ac13345799a123c948748f068ad70ef420945659a3a3c5c8748f3683cf139c0f344978de212fa243c08f0b190d7e1ca9187233508ee08a823a85e304e417842e5a2223ed20cbc473032e05dc47141c7876e18d20cbc2e509f2065c1cb89b712e20d4c1bb8391101a13a47c7899b09020f3483e8d8d0de205bc3ad8649038d065e0cb89ae867b081c102843c85f70ddc0f342e589f2065c17289af072e26da172c97106ee079c4cd819709f226bc240852d0e72148c13ac39907360f342208d8d1e020edc053426986461e720f3c39f073614f437d85591b2d065e27c81968317179c046818b03cd065e0bb88e312e222fc29581970a5a155c4db877310ca11c44a08911072a203c3e488931f423be47cc9037022a02e4367861d230a098e846828684b70f3426c916f2392121c244869904c606dc1dc8186832f065c40c8970832f266c4b8837706aa065c27e852b071e20347c786c51c761bc4850817704b5065e4b8837706aa099c1c7880d101e3e3c44987450d9e209420983b71f2625c41bb817711b204940c390d511b61bf43ad81971d51099e1bb835508360e345ca425b828a236a11dc6eb1f2507561b68008839b437c80341c788be0f344cd4197879a239a0c2c15104ea1ca2018c2e50061031e0c28174804300840bb825b0196149c0ea8365053204ac72381c70ad60a9406389cb222e1dec00180010e362fe416c83df00761b3c11d8c7d093a13d462a8ebf0b2a191c2a08823108e1e444498fa9032d031e1b2812b1c8e031c0e6823b82ee1c7412d40c7815e0e0414c82d9009608ec0fa80c714161594014822701de05d20e6c02102ee096c065852707020a641b286cf0dda1b940e688851116224c4058fa90a8214e417d826721a607a2133c1d504ce2aea0e6c6e50dda1b3c010817704b6032c2938e47039a09a47d488991016150417d920d05a10bee0bb825b019607541338ebe85a344ec0e5849684d3075472381c714e2099c394872d15761bc437d85e715862afc89d864d092d073637286ed0d9e391c05783490a6a0e0414c80cf1f460cf45058029039a4834189425b83aa00841b282990256391c0e3856b017205dc1c08a2113ce13bc293825b108a211c4248f8f0fda224c3c982690692099c50f82d1144e0bec16c86cf0dda1b947d487290e5a27d437885e7067a44ec3328a2285f7083c05c818b047627d41af822e85a3083c6cb8de70df60c844ff802d04361b3c4fa8e7905b109a614c89cb222e1dec5138003000231f416c84f50d9e460450f425b83aa00840bb8a210a4e0d9427781d30a82287c29d82671396289a0eac02102ee071c13481d506ca0a640958e470702096c1ca42699c8e02e40bb8381072a204c40887b51b6609a4065808d09de03f48a4815284d309a40bb8a2e84d30d940958e4700420e5440787ed112620544058355053202e41c085270df2074c3678e1305b2062c15f820f0476099c11789f884b7203c44986f90d9e384c16c82bf009602bc0fa85728043096c0bb8365053204ac72381c70ad6038c01082d101720e5440987b50ab6036c07e808d153d096e0bb8365053204ac72381c70ad6038c01082d101720e044f884ef04d228141ca880d101e20447c787f30fda1e4c17d825b01b60cac86a8a3d1bce28da17dce47019e15ca12dc37513fa1b74108822f04b6062c0ee82d904d71b3c396426986ca0a640958e47038e15ac0bb80e3004243e2071c0cb147100861c081c702de09ac17d8e470afa07d4067829902560d9402582d90dda1b942c280e3069219ec034856b0c8a05dc2bc8463217209a401086b70b17171c22f45859c8e15f40fa80cf038e0a022bec26b05f605bc0e38e4706ca0a640958381019a02bc41982bf05b21bb414080e384ee038c14445798c3e0b42135c1c71c8e0a641b28a7b04d603340fa42d18af2071e723812b05320d9418a91a905a2000c88b80af038e07d450545799c8e0d9409582990ad62d722b9ca0b035915ae3d086eb22f1071e14c83152352071c01445498de21c92063c2991c260b6418a80c684cf391c29a8349028a43542408a0b0a4618642a4826701651526067818683d70ddc399821106a207aa2a1c5431e3a0f9c79d454387fe0fcc782441f8a6a021c25843db8c562e221bfc6390ede39121b7c34f023a46ea171c07910f90b3e10d827685972054405880d1f1e0ddc29d85270a8636420fdc1fb1a990b162cf861100d1004e00985c08587004c40f42ad80260f6a02ec01300b90a8e009860e8013004c00440158026005212bc01317f5095600982e2842b004c15141ff8026107a0fbc013059d07d600982ca83d3004c16241e180260ab20efc01304ad072e00982548377004c10a41b7802607fa0d6c01303ed062600981f4830f004c0f44185802606ea0c1c0130359))) (q (q (ReplayFast.packedGroup 6 0x173c36e87c9101e3fe457c4197832e0e923b5c197229906e60cb81b88ebf065c3c7400b832e002a3a8c1970f4d15860cb85608e9b065c3c54745832e1e1a2e7c74507a10afe3a2852b08ee1f145c282e516ca106c58b86cf022a0d8c13f85cf07020a6470982d903460afc2b9821d03e9173e54c8b8515f21c6459e8ae7063a1bf40da418b96ae28b41e8818b17022b2c861874483171d145c0852b145a2be47fc91fd06ea203c4098b17089e173c3e487e906c61b3c30e8d491f4202e408a908d1532062c848474582ee298a398c6af16d91c8e0008ddc8e3b1dcc8cf42438486035482a906e8cf7154468e45ad8aaa154478b43d187a22dfa118c8930e62484c811850504610f465c18179145a2d5c362861f08c6119c38e852701e619bc70d816708be2db422e83d1088216b45c28b6520161b3c2708087095916b61c285270c9a16b4378867b162d1c7638e83550a4e2be45c283750a7600e238ec389223a16b437884ef109e2c5a381c38102ea1c0c0fa852106924732362ca2d0d8a187c5ab470383ea3e8c37cc44123991bbe1ba82111f3e43fa0a3d1831f4a051a372c183227502d614680b48dbb4434565406190660182362c46b17011af63568e448d770dac00442fd86c6066414c882a85a70bf41694301860209da353c3771f1a2f22187c31f061d19ee36c84ef201918b6406838e8c2b0d54198c6c51f16471a165c2cb172d065e0cb815d0661183e1c187110cc916de3c6887e80270cdc3b58f590025145624085330e721d347e786e7066e004c30a876a873714cc035874c85f70e0c384876c858b44ec240860f065509d63918744832f0bec0cb8275058a18b216fc78101510b1617d819704ea13c44c882c513ae23a429a873b0902148c1cf827509c20bec0cb84f105be2642162c2fb032e23a413a84e1073614542db87390a6e080c72280d90dc213a427889bb1322120429182c507a636347688145063116de17d819704ea16dc316c4e9137516de17d819713a218b44bc837706aa16dc1c7894b101a203c36c8f8f1126465c8df4515832e0bec474851513a21d5413a84e109d213c44dd8991094e25e43bf894b06ee46dc4068f8f0c5a1d6c3248475079a096c31ac16f08bd18b617d819704ea138437886fd214205144ae45158eaa065c3a0877a890f029c0ba40259f5e00920e6c3cd0ebe1d7432486f1039910262cc859710810f561ec84d8873f11040e3c5350286029c04381c6865f0e240d642fb89de09d2174c3d51b1909d617d82e904ea0cbc243439d8a6a120433d439989021a9a197c7330a4e266c29d839f073a14541978b210de2402c29388b90a82212c404848107320e6c20486a712d1121e17d899b135e0cc4174827512e2129c4a0834f236e3cf44068f8f1d4a1ae43788959117e051423390a109ea263213ac2e906620bec0cb82751375109e389806a84eb065c4bc8427022a065c31a85370b6e252c465834f0e720ddc0cb84810a46121c316834f06ee065c2438275132118d61bb8427022a1d540cb89d106aa0e3c406880f10223e3c4498db30256252c0a881310c6a22748504635832e27441cc84a1093e1dec36c8f22884f065c4bc8377032e18d44e88355071e203c44981971196065c065894b084e209231ac377090214d40cb87390d4616dc367894b242a20443c987290de21bf44ae90d5028a0bb66ee84de85d30cc417d819705da0ba44e889bb13ae468429b897902221dbc1ca89cd102236cc3c984810a461aec2bd86a301621b3c392872d0de2179430c8991009a18d235dc3890b811a9e27a907c8d4715ec29b91e91081129e09584a70af518662408389014e44ec0ba860f88ae137a174c61905f60cc417683990736183c4ef8983119e0e2409389d91546431402c911d12ca25443788373069e0e3c146880d102620543fd880910160ba420485450262264c23184f504b5183e30c83310c1e262445c85370e720e641cd909f12fe11ac2a2884b10121024351467b89ea12b2307c331136e22fc093860f0221194e36787248c330bec19882ed138e270c4ba88c5024e26f4207c76f02210bb62078975118a271c0cb89bb07120bb432989bd0b5a251a207c9b7117e103c33d873b0a4e0e641cd8619104a225c40384090a6a1a8e24089690a4613d413a46198c320e243a08197127a16b43c046198e760e6c06b8619065614d48ae467b881e194c29381270cf6203c408881511261e4c40592130a8a18742318941134e1a7c33580590de21adc2ec872a8d3f19ac89d467b86aa1d048e3838f06e219ec38889610b5a24e233dc1970ccb1da43b6866b0f01194e29391111049103e0cb89d7084e103a323c64d0f01103e0cb88cb0712065c4bc87410196252c2b488250de2226c866876d0f321e04336840e8c5b13d44c842ed85da211c42888930f3201fc7fc8917230a24b2090c489027a04848684619a19a133426a8f36884f065c29389a085f70bec198c19702f10bee21382fb12e10c9e29387b310490bee1938527066226bc17d88bf136e049c307c76f134d0cc64d782fb022226da194c46b0c3d0c9e29c854110a21e641cf839d065214541978327071d0ca61988329071d175e24281868b830454094812302a204c40d64427832e2682212c45521ca061a207cff912611036212840d0822103c68a4425884e) (ReplayFast.packedGroup 6 0x1cc6c6473188c211042434707879a21ea09fc13f10b91be622f845b21be10fc2e590428d9711ac5c64147828e38aa2aec5630ab91966308845c8c53005c2de461b9eb219fa30cc51f0d960d2a2f6c521200e00022dfc52715fd15e611f857909b116562358afc8ad3101c1fd8cf08a8717442e2843a884b0f348b744158a7e0a7c80583da839b13840e642018d6a08021d7c21b10c10e9e08e8b0c870b11d41e68185014e0c060758e8a847b011c7df42238ea61f9c3c2402d87e63d9a00cc7af005a1cec24085350a46110421f8301154619ac1bf821306d20e248c2823d2276121c05385732382006409187070e1a0a8c6ee8449063205b489f85bd04fe18a448c8385083e3694111891a870b1d942cd891a860314fc016873b090214d42918441087e084c1c48619090e08f438684250246035c3c0806b0d4500c62df85950061096e6be8d1101ea371211ec25b0359016e02d8312810311ac5ad402d810208f4513802d042614fc18084ef094e284436784810a6e1ce4291843f088201ac05383d721f2137c50386f106ea1ca44469214847b14fc0168301094e084c240838506ee14dc39c80810a4610fc220806b014e0f5c26f86f1047a4854506438581022872067d1d302a100b6016808121aa13bc3d68a350a76150442887991de2284c5cb8a1a805b00b424085350fed00b609084e101021eb424080cf070a00b40668bcc805b0e9c1268a25005a28221d3ca27147a15a45084385842614d41b4816d0246061a067c0cf1c8d04860b78d8c819f033c0904371868a428a189c2990625076e6c48dcd1d72347474b8f6f03b6105211ecf8b1d4904860908186820304042a2406d80da03920e8ce95076617b477f411386ee0df457140b78286029c03680b6819b033439840818a7e044c09083690a6a084c010918d094e391c06680a70052031c11e84e109ea15cc0c383d9067e0dc486d86f105d22c8414f854510921e4c0e88081014a06648b182d883a307442e9819922aa0b62174c53f0a4e0f6c30f8b5c847b1204174861a8227044c11e90f906d2120429a8213070a138427a8001053e3fcc2a28441108e212442888930f261e641d38543075e43540788187010e431a1d7cae9075d150e5888e7716d50ebe1c7921506aa2ca21d3c53500023fcc21f853f06021b3c03583d7241a436a1c2c5350902363411f83d900023fcc2208087075d08f60b78213028604f411e4343829a3b4a14fc46716e9031e1c280c6803b150c00e402d8db200b2089c53b0a7e12040898527053e2c745ae834f06ee0e3c4068f8f0eba13bc37e83a716860f6c0a2830a853f084c29a84810a7e1ce42918441087e029c18086e70dc201ac1eb8d8d09be138427a84a10de2172c3898319053e03c4224809d0df20ddc75288a71152202c3cc854508ce4854589429f8a7605d40dd837108c636d43ae41138426044c09e825a8227084c29a8481053e05d419f834306e2148c220834707b200a40438112868f12046c684df09c21bc4590429f842614d4240836901d603c40c3808702da044c1a3829f0a4619646ee84491b1a13d42de83190df11cc606780a68df318a4362c46716a11a9e021857a8cb3377432c4669843e094232cc4d909be1384378824c88df134c26c43018406210431c877e84b7061c0a1823d814e01b437c41c18dfa414435c418588ea096a0a3c1491be902be0578147031628b46d186c50cb22d5c0c2878b162e11bc5314185815e051c133818a828f062c057823d0b0a2d5c516817714c60d4c5c28377072220446d981470d5e03645b68b17023a19a20a3c5850e720e1487c80f30aaa0c0458b83670f4218740c2821b1f4a051c8c186330c7620cc008835b038106165318353170a0ddc1c8880f0fda20347c786591596061411984fd041e38ec88b86dc8603298c1a98b8506ee0e444068f8f0e7247f423784fd0cb239bc71d836b0436192418086dc847b2e045168b57031602bc57c86c514c608f4142852f06d63f3c30e837506a60e4440987950cae2e14328868d08d21cc211eca6306a62be41ba87390ee20e445c2880d101e1a9c7c787c909fa47540ab8185167a04541b58683162e445c14c87a10dd608f416c46c582ee02be0578b7e878b01ac33142a7887e01aa0f5c385069506165658f8914c502be0bc878f16ae1e341bb87550d8a28b472f90a71596118c23384ef16da43ac87f8505101a20447c78db31d4a1b7405790f904fa04c47f48a98815f0ddc56590ff10221e4c6d9880f0fda0d44277818b06da1ccc39c8af9042207ac010838105162c5c2e0834b0af602bc05c80d5106a0f1411782a7009a210421f82a9031a12640c2833d15311e3e3c781788f2313bc1d0478f83161b143c68b570c72210436785370eaa1ce42778725072a1b7440883811b66084c2e087030af6061c14f902c8f1b05e4362818b081e2e12153c7ed069e0dd410882a724111e2e1a9834f14a107060e090408d8b1b145bf46419efe19023c3c52914c51e1631d863300d11df65b186fd165d1dbe52b8a6c8dbb2e1437e8b3c8cb32b2c0618a6286bf341c1f78d2483172e0c5ab818b06be0f422e7c65910de1d421afca2d02ee298c8b386dc8317062c13d83d103162d5c51690f9026246143bc835f0e610e9600587d2857f060c866418b96ae28b41e8818b057e)) (q (ReplayFast.packedGroup 6 0x139437d85478e521b3c33142bb8046006415d8547170a2e440e9835510a21e648e38b45064e008458f45478576006406e805917050aee5af8023003202bc0e98845108e3e3c44987a916ba17fc596409f864e2d0a011c0190576027c294878715c229ac1bb84431aee17b47c680228887138c527409f8576006404f8a6301ba29aa04fc0190576027c39c83530886074c42388510f921fb43cc85470e6e471c08a8791163e2d141b387a11aee1bac14c91170c3a2b4c8f282d8813f027c3dd84438f222e1215dc2bb0a52296a15dc62d0cda1a4439c81d3108a211c7c787c916be296c2218de705322bac15d8ab91d3e2872348c1d3108a211c7c787c916be296c5ae8de715d609ec55c910d143919b60e98661908e1f242f9c5f314b518b600c8b568c570474579426986e609a48e3454186d6477220ac363222d0f6e1ba9214878b092c3d04123842605e2063c1150252048c0a88131018d0ee6146879c8347224c3e4919280b7066439d8363222e08741c1829921a606940d1818303ea44ec02d832a83c31b3c37386e10e521bc40f0438d8ff61e7216ace5f0a8109361a2833b05a9037627286fb049902ae10b80dd0155084e10985350e0605bc07880eb030e021c6d4432982723fa213ac2eb0f3a38f42628379113d09ce3828e2483831a5c3508e4481cf04e471c405986aa0ddc8058b970c5a203c7c7889304ea3a9200cc7af00b214fc00c832901ce103c1dc40e78f5e0ca429b8739003214fc0738329078a09cc00c87af00b213bc87c80f31ef219bc098838d07b60c8c1a881c115690f6e1bb83db08c604ac22f43298032016429f832907721054194c019078a0e7402c90f9026218ac7bc8661146a0ca45c7466189de0ddc80583db0d9628ca315c4ef073a18ac1c6ca35071a2dd2315c4ef06ee402c1ed862b146518de1a8834f155d0f1627780590a7e006450e83c5010215144228f8f04e62cb435c83b916bd0f163d780590daa2cb41e2840f16be1ae41bd86fd1146129c3ff8b0d23a63e6a1e2c0590daa18bc22183c516bd17fe73b8021161917ce39b8b0c8bdb0d441a98a48899b0dcc30c44438f462cb221cc5331efe145220ac3c500b10ee687c90950cfa03cc23690af027a050c26a84cd08f610fc220802905460a241dc80990bee10e21e2c66d01e6080423640e78efe080c0738e4484e71b5402c40398a760ddc01c426b90921e4c42587950d22179c30e826b108109561398f85016508ae07d8154839b1bb4257413f828a04fc0d6412b8e72483c22085330e0e0f5c1ec806b0885016611585ed00b20954095829f09de10548058a328257006434a822b00b20e742f6860f0f5e0954231838f0256149c2df8b9116860f14568412b902a202c4078893101a3e3c095853b039a43aa095cb91237e2094367812b163d0e761a8835515a104ae095839c8bdb006402c85ed0509027e534809f14d5109e3308426853f0a7c51a41c186f60702080ce6b0201119e31b85f286e30d8c1b84465882243a21d0c3491f450e7e1b586390ea5016612a822b073e119439c846309de0e8429b836d0032129c90787070882089c17680590632080c10a8ee90dc21b9c2508667037615ec0b9801f0bfd0e8684f84ef0d8a119c51a83a113c9119612a839f08c91b1652f879116e91a9e1ba837315c90e7e39c87af07160e7c907461ba32a186c2e584ec8c33149c1aa80388c1f0dd41bb8b008a3b14a440d422b84aa08ac3628a1c84571474317822b16be13bc7788695165908ae28e822b0bdb14fc30780592189109e33384268a3b17b45af853b0a3a095423184ef0032287455c86c51d62296c3538e450c321a5c8ca46a7943a095436280590d2b05141c545eda13e147612a80811439110e04386a2884f01ac34a884084ab187c12a434783320c7212acaeb084e18bc29f844304aa051486a817916be0df424083470a6a0e2c3914443884e14fc307825485db051417690d4884f14fc12a814521aa05e4176c0eb01e214dc39c8481010e1c1c17684270d450f6e2778ffe878b1ae47c582e986a2409212ac61f0456016459684ef218a2d7c7ce8544845700641424225888608920d8c18121c5012e0d8804f009615ea0c0c0410d4d040682f82ac80b300641428d5b00320a1435a86a104aa116428e80591f0a02cc245831901b617b435882810a7e05e40b7817301e245bc17690530202198c1b684a1069605b400f822a82031bc48b78459088214747c280190a7e1dec151838b09c2021c0808181083e1b3c3928a1c830340141dd809d0419040629f82e902021b140c0846706ea0f6c4448b128203389c6f881490201095602c845300320a1435086b50bda14fc907817880b3006414286b50d4214fc22e845f087e01641eb817907120f143bd405980320a1435086b508be0f5c22e843f1c361aac29f871100b209543bd471180320a1435086b508ba10fc22082270a7e1a8435a845f0bda05d40bc813d09aa44743bd866306da17fa27ac4f521410b160a2871105891cfe6cf873f09b11e061db91ae81371e047e0809a8e7f367c58547078e7e2ada258ce1b0961186e1e691950e0e3e9c30d478f8e7214cc7f9478d8e76148a05bc175027a121c22080b689bb0f4c2e284dc8c3305bc1c546058ace1812115c16f0c3208ac26f478b89023f0404e878180de) (q (ReplayFast.packedGroup 6 0x471a1d2c3bb09550e364e782ca86f738dc7a584b91e590d9e1ba837714990d5e00780ec864f1ab435a8e448607191c86642cd859a399a173c74f0d521d4a0b1c35d0fde058a0d3c12d034e1faa16ac3ed1e610b4e02289d2828f051c676419d833a1772168ce31097a3c92165c5f10bee01a215dc66b08bd0aae2b78dda8553125c89d42a7833e2bc214fc6fb0ef90a563808b4e85272e143808b44827704ec5054275851a0de49048bda84d714ac6f442318462203a110c22b044109a619c90f6845708ac2b4803884570fd4200840319e9088e6858ac707de33ea110cfb31a1107de0b384b0823f0e9480d40dd823e19c433b876301b9017e08e815100be002a0f0c2e709d9074e380813909d21e743fe88010f4a20f428884c08393179c05e41a589d2069202fc05f0f8106ae69488a483131d3c7e7859f0311012e1b685371c96012a0d2c6fb0f7e379a0d1c21f2361049e145917681bb0dac29980dd0445047e1c1836b0eda07dc299875319a2037207fc4810871033e0d282d320ad02ae1b38008814314b4256409f86c215fa040c29905b101fe23984f7235d01ee39c82a7094501661b5863b0b321d4a01ccf091e860ff468540239b5200a200cc3030355002e31587368007000c01c800b0f5e0a9402c8019015e1394207807f004604e4272815d0e8228740408b5b0e0215140678849052a0a4c6d9879302a6054411087890112177c36f85b7023d008e380813909ca14e47c38023101a017e27f879a801700e400180190a7e0f44272800b14662d74093807b1719002e0018059007214fc00c83d10f5e027c29381d310a21e641418a1d09ca149c0e988491b660ca44288799050625b43c9884510721fec09c815d0a720a94380918b0982131411082eb02a6143c23f805f0b6a0224723811f01721ef440b800b015606f204fca17013e187c596409f88d601ec5a04039813e006401c80af09ca0164001840f00fe03fc0508b0c81ff0a3407f80cf8272139429c8a1d16b602043808545108a212413587fb107236cc13a409f803202bc02c85390392027c58484cd1639027e04f80c7851a03fa01cc059003200e429c84e5018e2c245278b0d06e61472063c539018e0a3406780ff86e60e541c6880c819f3f1c52d40398072298a063cfc714a901663d7802100321ebc0018059015e1394067853701fe068c1158811102a36cc3c9880b018e07842a2857b1082118c079867d08be059c72e422b872a03fa0d1c4e501420d3c1c18395101e204440a8db30f26202c0e985450a06141413482130b8208ac0d1857a84d31654501422b959e049c4fb41a386ea02e43f6836d0e7608447409209045e187414582a910820d2c39486e70dc21bc416840ff80321ebc0018059015e13940678383161a2d6c50e80810a8a211c425884904d61fb43ca8db30f262a240d18aeb018e070c2bd80b904f22ae41ab80ff01b60784420861d0d1a08cc324915883c31b3c37386e10e52072c8b841a380321ebc0018059015e13940678a1d0102151442487931b66211c3f68b0d0706084c2e08ab90af60d5c10880b9046618740f0884080b31ebc00180190a7e02bc0e48059034621443cc90d904d101660e4822b0392139429c864d0de2008c1ca84ff00b22032115c4e50a720e0c134880f102220543f68db31016074c2a287770a0614142df87ad163a0dd41a7911d04261bc456887250422482415482ab045608ba134c269163a0f6c57f42698a720c9c30c837515bd0726586832716b9068e27281d30a8a149c36587ac81bb1b8437381e8819f16a400140a183462c6a01cc52916ae2c5c3418cc5023a13bc1ba87cb15f236cc067402389de0b52001c00300322e145af8023171e13940938a348007008c0018019015e139401c807f96822cb40938a168073139429d837b0e0a09cc27f8b20800701fc001802300720db439c853f0efe391410186cf0702028414c91170c261d2a050c4e50142037427181a3824e283206ec4e3163502862728a1d0df602043a1407f803202ba01cc07f0006008c00c853f0efe036401c85290886296a01cc1d30072198203fc01916ae1e4453140599072474c2604003804600640018527171a2e0c272862f024e1eb2001c0230032062c0e988451f1e1ea4001805916822d0c1658b2c80b3074c428879900b20e545ae405983a6211c449805900fe0b2c1098ab880b32d6c02c8b8c80070064011818b03a621147c787a9108e02840018b2d05962d02050ca690f222d72001c8930f920374050807f0596296c2f98aeb15720a647d283630006068a06ecb5b0f22299a011c2bb01ba00645c284e509fe13f45af8023168a04e438084c1107e1e64401826880470aec01180dd0a4e2e445af873900322e14272802107022c7c1ca880f102220543f687f91b661e4c4058c8b08c60a7c10985c115a615ec05c86630d9e1b9c37087290e5a12440db86f10bb2063412181c915410aee01182bb0032037405791070a8d072624c843f00d60724711454789ca1bec2a386fb09fe13f44418f8f1072379c31684c08577006406e85271706139401182bb16b909ce3d4813904e50aee27190c9163a04e40108b4281bb006406e8b8503a621443cc839516bd037615d85ff004500e606e8b17069e00e2316d1d315d517fe00c80af03a621243c98019015e) (ReplayFast.packedGroup 6 0x1961b49202803f08c42df400782f2120429a800706da1e3c0958441003e01940568129010e029c24383d51d3a128421382e708bd02b6056800702f21a8c37386e10a6a1c1c0358065003e04ac32384b103be0c1c26540ad800e05e4351857b0f1e1104176836d0e7214d438382e9015a04f40b880cd0abe0902056c00702f21a8c032801f05da04ac24084df02ea41641838e9c80cb05e4174800705da0c643c78441025614d4383848101e205bc04384d90716137c2bd86a309c2127437885bd0d9e01ac2e284eb0e4a177200fc0070f1e11040bc812b05da0db439c85350e0e191c17480a90406164410a86e10dce199c03281bb01e203cc12a8173010e0d2c2bd801f0abd019600381790c8e1af4054400782f214d4240864705d20b7c0e3857d088201941ec8453088a114404390d5015a11b418c81750ef6051c19b800680cb05e424085350c8e0b7c0e3857d08821c1c09f844900ca1dec1c4866505460cac24384fb02520e92032c17905d2120429a864705be071c2be813f0892435418c8447096a43147688ef71b6e16e403283cb105a1f940f782ab22aa135c77e849d06863b241f286b31ddd07be77b8efb060a023c67680a503b216c40f78eae827f05e424085350c8e0b7c0e3857d08821c1c17480ad09be0c043bd834721aa1c2c38980f108aa01a40438ca9027e0eec7ea43478ef60c643028edf1da241a477d8305011e0fac1f08ced1dde43d4764430589721b642814301890202b426c84e109be05e429a864705be071c2be84410e0e17cc151832b01b603c4043839510261ed418081871ce60ce40b680b920aa03f413f808d011e1442180c6f10776194c20f40ad82f2120429a864705be071c2be84410e0e0ba40a281430632021c05383010712199415184fb015a0c12180c77b1dbe05bc6db80f901ee33b42de8d68838f0f341c584750602071a1a1c4cd0dfa18b2187c53300b10ba6065864685b3032c2ca42d58d020a12118c375042208c417442a7862a105a126c5fd2366180a11dce270686338a111c1d107d634520e8c105035a10041f48cfe835b101420182d4820b088c563840707e23c9a07fc313061d02061b1808080c30b6414c831c804f01840e883b3004d01de31e86ed0b4212ba030c1d100c20fe41f08cfe80c333d41f68f0280b70dac319866880232d6c0088a6702ee1412008c05b171a14140088061171e0ddc137880d1f1e01dc71d84fd0d06106c11d8b1a80ef141437886fd10da05145a0406180b62e3400885050ce2004e29784f30902145407f878d00260a9a02dc0110a0a079c407826f05062e3c1628b40802301845c0860b171e0e2428284e906a628c4338877110ca14ac58d8471159e00443b686f11cd21b3c02d8b4121de454c1b991c7027218f46a488110c4202e46d98115211a3fa454e405b8e760d4c7d2805b15fa0454898902480232e04518860b171e19c42958471159e219458d83890e761d8c0088131027205d45a08fa5020a0c4c18a8077112100465c08a310c162e3c338852b08e22b3c4328b1b0e7613a42828621022a00443808b4100b63e943678afd06ea2e62008c621022a057473485530aaa1b3c71c8f4b00b60d6c008816f01a6372c07b8d8680c32e043058b8f071213a451880d7219a172c37881ad00162c6c06c8b8d0a5618847348471022a1b3c567805b06c601843f58347049906b63058b8f219a1bc406b85050a5a0e2439d84e9026204e40ba8b4108aa148c242861700ea2e344328e6916361b3c02d812d035909d661e8274882b0ddc884400b80be13f4005405b8e76016c3f584148d6b13a402f45778a5e15da2b8c52f0ae10a7e14f83d116c51ab60bb8a488c831e8424087070c810be627982f88b0f179c2c383948d5305bc0a3469789d24602348ccbb1c52053c6eb4679818629aa312ca490c4a29a231fc5fd2056472a001c0030c7d0eb600183ac8997000c26540a9800602a233bc00322b519c60018fd08cdb000c5a3466380062862330c003171119360018a208c8f000c517462f80062cfa316c003166d18ae0018b308c3f000c5a5461980062d32309c00316c118460018b928bff000c5b345f380062d622eec00316a517060018ab08b7f000c58c45b78006283a2cac003161d15fe0018b248ad3000c5934547800627ea2a2c00315b114fe0018acc8a77000c55e453980062a0a294c0031515149e0018aa88a3b000c54d451180062a42287c00315d914160018b868a07000c5bb44ef80062da2276c003171513960018a3a899b000c5bc44c780062dba25cc00316290d361ae873c854f18443dc419f89f212ba02bc6ed05320c540cf82a705ae0d3402b44b18e1a19e21c3c3870ed1126603983dc8457114c26342258ec60894151422184423a4477542218d9e20c47488eec80730884115849900720fe47884499880a383209ac003157a04d4587434180060d021a7c00315f500961a7802485bf000c16f449786ee365a071c00301c5032e00180ca820f000c08344918c4a2ae2235c0031b460dfc5b44443a302220c4428f8f0ff2390c3ae443983121dba068c0d10b790f6e6e28dbf096e36e21e8c6fb0e022cca0c4c6fb0e022962089c11315de0de459940dd86d614cc06e8188853f1d5414f42738a7a09ca115c4e1045504fe1c0813e834f1bb40d34025804a))))) (q (q (q (ReplayFast.packedGroup 6 0xe962348118873f0fe408c439187ee04621bfc40302310da6273811886bf0fcc08c434987e204621a3c3ef02310d0e1f68118866f0fac08c432787d20462183c3e702310c161f2811886070f8c08c430187c2046217ec3c302310bc61e0811885db101c08c42e7880a046216cc40102310b562f08118859b17a408c42c98bca046215ec35105e5041e08382e884c714cc131412180c60482089cae90225099e13382e8857315c417442b58aee0ba2055c0ab05d108c61188ea68557018c09087e110de09642dd86090cb9027e295809e851f0cdc6ef42758b36216a132c3f5023102a60548646811f023c08c417b82f62b4a0f1c22b07b9053615e820303c634d20a5c6910fb6052c0a68cb084c71b84897424d849a00e212acd4b04aa052c0a78cbe84ab38046ec814d196900e601c843d023109462478ddc848330142c585fa846314bc174422389d2168a10ac737023a1072101c0f901ee3272049c0930231041621d8105023106ce2df84ed09d21b642a48302804f10dc0138118806706cc01941df898a141c26141db8a7a1bec2748e64823304645a841c7828a43542298d8c83830d6408e81b189d21bec29e8442828f478c8f741358902420a08cc11916ea071c5b9814706ea07040d881c7026a29841c8880f1126297c81b861d1f321b3c3e48fa1022a3be405c8fb5105e1a0456282631625071e26387710a5e195c0e081b105a9051e2638147036228040e081c715ea0e5440788930f921a044178ef91f423aac7cc9037155602e408a8add0d9e187413141c7871206c4263852f0ee205dc32b80ab14be2aac37b8adc838304645ba84c70f8a00420d8c1c10362131a0e0c11916e906c67ec90f901e619f484a85551ca506b6324801c83570c5417e41a985e602ba0d2c60b015d04d60bb84c68233131c1ca880d028e0ddc0ae81190269051e0bb8a5e826b0ddc1a9815d098e051c09a8390828f069440787991152051a0d2cb9716e5051e5b984c706ee079c6cb80ae8233131c7c784fd02322dd471d86f10df61bf405782f91669046652f852b16e61494263877101b22c4c32b811906dd04d640787c914be14bc6aa8119026a2dd43b88656826b203c3e48a5f101a3e3c6cb80af0e6e041c58941278a2e155a08cc14715890426122808a820f14bc27984810dd6102c3d040ef876a0192071c133051e046423f810880cb1d8c56b81ca80bf1e24093879c807b13a487c813100bd00ce1be81ab0ec100963ba803c80071414071802502f2193433183730a6e103c2728065000600cc71d86cf11520e7c3cc90ff0a8d019629e81de806738ec73288a909d21e6451684a7242a16da012c0e30a0a00cc0bc853700ca0dfc1cf86cf01de0e5440988110f6a1e4c0d48025022a15ec05c80fd011a053c13f852723ae14e2077c27b08d614dc1cf86cf0a1e06940ce40658a0a019416c82a50096103c29d836d0a6e0c64083850f04fa04d42948d99011a03bc8138cc6820f18ac27786fd054a0c643998007015e1c6409c827480cb14140328505081e041c06583410c320bcc0ed4065881e06a2019c0e30a0a00cc0bc837f00ca06a606585950ad2441c0ce406582f20dfc0d4811500ca041c30c84e303b5041e00380af020e0bc2032c53700ca036c0d6846a835318e442086cf06fe009431581c708d5009633b9215004a204430c87930d2e076a019c0e302f214140e083270196012c20780330632001c08387191cc23bb476e858901f233ac0c090811d5a018c0ee8ef5035220741ef81b11d9d07be2748ee681c7187c2ff80e30afe031c003861083bf001c51641db800e19b20e8c213050906b600387030c2640fc3154023812e026404381f50045041608281d1035a088c67e41d78ace12520e3d03f033b001c057417b8cf228d20a3ca290186297a035c06b005904a6016856a824316ec2d8401d800e0074090845f02e204a209fca530dfa2972094c55108dd04860b9801d800e007409080eb030e029c24484f309b1048600e8730815b2ae40618a5a803b001c0df802d0d8213cc6c681450902007419d816f08be11dc2aa80d722aa216413b828506c60dac155402d882601447c9401d805a0072026c20d04ca075a016c121000e155406b401d800e048423980ad028a00741a4812903b215540b7854b0aa2118426984d1088210fc2438fc1027e1d9402680511f2605ec2e985c5028e00b41af8d1c805b00b479b84071e7500b61f8802c828f076c0a3814f1b2637fc70788571bdd051e6578d071a5a215c66e413f9f8212ac20982c9009e45542e99032825714b47f94129824204a40038477051104a6003812108ee411c00e41218c6a02b600380cd015a1e0a087ce75040e0c22056c00702ea00741a4854b1b610076003801d0a3e148472a84610aa2215200ec00709e6048400e40539cae38540a68cc6803b001c056834b21aa118422f84d302ea454422090df0aaa11dc09e81430052043c36480d702521cfc38b855d0b8a014c00e812b059a12aa095c287033a3e4200ec31d056a440c15c81d9040a007409585ad1c0e3a5c6ca8f70825704ac3938e0b029e3492095ce11029e34ba029c04d00a609441424129a1aa45fc13b40ad815a001c094845f02de033406c4129800e02b42aa80d8815b001c056834a819b154c2aa916e815b13cc0df810f1b19) (ReplayFast.packedGroup 6 0x2140b7808881af05e4109853e803f05e40708021069e036c1ba801f01ae3b9410985c081af015c0bc80e1081e084c2a2401f8d02008402b86ef0c92035c00f8670811303c407580870a6a05b419c8da7030e0cec02b869f0cd6000c1c0917d03060eec0d08055004610b41028308810b191c1ca88130f6a203c3f6880d1072205406d80df06821a7c378866b0d021cec3aa80b901fa020c0478089010a17e48bd853f2422090c726802709c20efc1288ddd08a6077c2d5847d03fe052409984bf0c0e45f4284820f02b608bc740817d0b1e1d343af88711046416c6fc8df70b5e1952070c1d102f1037e2318475011e0e4a06ac47d097d02ce11380b320dd000e0ce80d5063e05dc32380df011a02bc2df85f300060af4114818d025e331c140804b01c104be0bb8003045202bc2f982bd075a451c83c9119050215ec070c1b30cc1037e0bb851c81ab05dc00340a9874a0042024c2d706e21cd2018c5f70bea012401882070b363b2410480a919da046420e4049846200c42cb85f51eb602a42cd80310b3a08c404582070bee16040ec8c311d860c1c01f820903e2107c6718ea320e2389c0a48df100921f4c40b812f1dba13240eb915301c20792024cc310326406c6b082290092003c56d905501aa14c443e84411d2500c6018855301be00c62fb82070462166c018822b0412107a115c5f5082d00c62fa8417084e1d542fb8001040e08c42ce859b0b2e17d40ec808b1dae3b0c183820903e241c46718ea31c4e05246f880311db20aac6d6849b045500c63b1867d1dba0a141148030884f17d489085f50efe037e10382310b3616642fb85551d863b4c20f830301be3b2a116c22d0805107e7618ed30232338a183cec31d96082418343e987d23c3a183c30719c510762a88ee8882f17dc23d440b88163c1c67883491dfd102e2058119060e3c92205ccfb06063422070c45101c1101e3b88fe481bf104c06f42318bea08c4008440584ca0e7c69585531a2d100e0178ab885271bec1494231846217dc2cd85990bb20e943238741143a104c0c5836902ee279420182e51419100e4f2835505e6213451a802f230a06ac50b86a70e021b8a118c5f7074a191c2fb83a5143a166c2cb8599146608c47f28771141a28d42718413015d0a3e3b882c9072a20443c9872b0e5a1bc4367828f0ed10ad637582b480c3018418f43ff87fe33b476f834305ce3b448828eee880332e419b8cb287870f0c200839f0722339a1e1cec319c60f0c76a440199be0b9c76343ff99da3b241cf8ede841b17b417940338ca200cc10643fd9a2e0d0c79943878ee20e1a1fdc3fb06020d0c67c43fb9a0e0e7c78243f987f23c4c1768f1887f30f0c08c8f5e87ef0e7c1bf8f1287eb189453343f39e8a3ca47f58e3487e33d9c1738f4c87df0fbc78b8f4d073e34721f7c3ef1e1e0dfc67c43ef84ca046468940cf86c6033a1f6c2c906d21caa1f0c08f02a50dee1d983e085d304142aa82e906f60d241af8f6687d3344c1838f2e86f7341c7978f3b0aa20bb479b4003800617ca168c37b05a212ec25b8e2c845708ac17143e399420b64651439d9af2327c1768d7a871f35c41a38d7a85d70bac1c78dc1064e36f21c7c2d9068e36e2175cdbf1b760cdc6e342e99a3a34941a38d0685c335ac6bd83c11af10afe86b845a851b1b2438a42598c1204842dd8259100909860bb8646833b05dc17441239fee0b8206ec12709b102d62798006800700bc00180dd0c5e0ba41b983550e8216fc36c838f0f6e203427e87fb0c2a13b432382df04fe1a7c13d851d0de202d41a740dd824600ba001c2e90b7e0e5440687fb000618bc1b9828d0f3a0672001c02f0cc2191c00180dd0995000e3308681000616a402bc2e9000e0eb2017c53f072a203c1f18ad100ae2ad41f480af0e0213a402b8ab506e60f8c29f89f7072a203c4498ad110221e4c6d987c9101a20e43fd87f30e521b5c368817714923e8477c903703ce046c08b80bb015e1e7409c8329066644cc17581df01ea00bc13086090371015e1f1853f072a203c4498ad110221e4c3e4839d15a60b1405784e900ae1dcc00886430aa60afc2ec85e714e60fb439486d9155e0c547738ee30aaa1d8c344905c87db1c847cc86ac857f0e74569853f13ee0e5440787c910221e4c1f18ad1058a02bc27480570ee600441c48db310261e54396872b0d9e1b643788aaf0eda05dc3248a490d1e3e8477c80fb074a045415f83b7033d0fae2ed86ff0e550afe1c48153026215ca02bc53f0a5a035c86686f10e521cac36c8aaf02ee292429583eb09f20b24166801114e6197c02b82be87d7155c774831504020a221f1c39d15a60e2429f8395102236cc3b881770156035c5248aaf023a004c057918b04462ad409885a90c2e0caa1cec3950a7e1ab429f880d1f1e125c56584f3073a203c296837706a6079c56886410f1e2abc34184fd082a1bf40e38ab4873b27dc29f852d073a1dd4133863705e62b2c27983e30766023c3c58d1c873b0e74568853f06ee0bcc1c78acb101e0fa60f386ac87cf34847a883431e710f8e23c83e287cb0ecc16686b11a290f8e27b802487c30b3439543df8b9a3daa1ecc3c903d10f5678d82651ec502561ef809487970f7c2f543c787be0f1a08cc3fd02310f0e1ff811887830fec08c4091812204621d9c4f10231)) (q (ReplayFast.packedGroup 6 0x12340558e0502920b9c17683bf18d63ad40458f5707e637742c985cd1b861f4c7aa88170d7d0b9617382ed1e8a03f47b642df85ce17641fc80ab1e150b5e07b800885a3100465a426d85a20ecc16b8f3507660cdc1368f4a85af02ac16880b305ae0cdc7ae42d781663d0206dc0db1a0a0b9c79642d187663d940598f7a857b0d7c19b8cb4856f3cec1738d06852b0a546bc428f851e0adc68383271a250ade1bf83491e5d0a3e7a68d1d06863cda13bc16b09021c8a12acf1303fe3d120c4c5c30111035e18f83c2814706241e880a301ad09064f189f30c16279a0f1c07903c50116022828f0b2e09dc0c68045051e165c13b86a501fa02cc05480af048205bc1684045808a1d2412a82b700e60f74355855c856f01143a482b701d203f4059803909261aac8414255808a1d2405986ab0269011615b80fd016601142b185a1007201cc0c083dc847b35b41c88d80845f196432240458d560adc07e80b3008a00e41868fbf02523adc006906308ba02a402bc16f04a90116054823d056e015c18880b309aa01cc8768579008a448c07480fd0002133c86a817515660c641174057856e03f4059846500ae0ecc7a587211e850ade2e386a501110a3e07e80b3004a08f404a428385060a3c35882090c050a3e147828301fa02cc0128047077a169407e80b30fba3b6a147c283001203f4059828f004a011c14a80f7209e0baa14acd73066e3602141c0fd01660414141828f8d6202a2141c00901fa02cc0478d0884ef1a947de426b82d61e2a113c48b03a100961138024809b102c026840b04d633cc1808cfc84db03f47b9426b88160d0c1cf8f008457417434386851ebd089e11582d9044d08ae115832704ca3c0a115c22b1e110936126825107823cea130c0ad1439094618283031ecd093678281bf04870d1c78e422f845e3b0a118c27906ad08be76a83c11da508ae1818f26844f00941a383c11dfd084e24081e680af015c1ea82d907223c5209ac16b026900960128f071e020cdc7884025804a3c941828f42804b0c041c88f30800f0094003420f85f2001a100c407000d07fe202800681bb037400341e79cfa001a0f2ce21000d075633d8006814302840034127824e001a035c06b000d03360668006805b00b400341298252001a095c12b000d067e0cf800680ff01fc00341d1a16e001a0e7c6bb000d072e2c28006838b1c7400341c3856e001a0dfc5ad000d06ce3e280068343079c003419d917a001a0cbce87000d064e3c1800683231abc003418d837e001a0c5c5a7000d0606209800682fb0e5c00341799f26001a0bbc4f9000d05b627b800682d714b400341698eea001a0adc773000d05063b88006825f11dc00341078aae001a07ec555000d03a62a6800681c314bc00340df86fe3d7a06dc33706be344206bc1890c160a52065c177000d031600383cd04d902fe23980068167154c00340ab8aa2001a054c0a9001100fe01f8828812b001c2a98007020a118c1744007800e191a044c603006217ea043c87d001a4262042cd2b1eb60d0c79f40238d36367c0e78104800f001c2f94019811e0e940814007872a001c0578085101a1fec0118018810b032c2df40758072165c126402180421d7202bcf511e1a0f047a4404d86fe0c9c1328cee8027180c0188fbc80170fec1f440098c8e05dc50e89e50012285c0058a35010a28c402b8a33056a01d4043400b8c8e28741bb8009142e05dc4f283530016283434184fd082a1bc417c84e3015d002e323817713ca28740098647143a05dc4f28a330a560ddc1a9864708362e6408a86cf1f260bcc0c540098c8e05dc4f28a1d001228d40058a3305061854407853d03ce28b2005c00b141a191c50e8009146a05dc4f280138e72182c516810702561104375848109e608fc01680a68017191c50e8009146a05dc4f2837306a61a0c27e833080130e243238373009a00244fb86bb14660e8c40781e7001602ba004c08514620e240048a0d0156004a026c04d0c8d021e506800913ed02161c480868017021450b83730b6628341c48087001628c2043c71d0c8d021632383830e3a015e4328a0d05320e0c39d8a31109a27dc0d590b8801713a442689f70a560d8409c83730e021edc31080a31a921b8c36781150c3a02e42f3908d13d50026004826113ca002c009c26b1465002e00482610712191c3b887690de243fc40887930c8e1dc44f2835111760dbc08e80bf018a004c05784e9001604cc1f6858d0e5604dc3a285e70f3e0252004c3890c8e0cb41ba83731406285c7438a3100ae07540048771070e279483a8de30de2172c384875723fa192433980af03960e5405f850109d2002c099880f10221e641cd828f0e4a04dc3f687930c3a168427c86d3038a0fac30681971e2d015e3238a3305ca01360bb89e480971594018860280470dcc1dc4019803218ba010c8a30f260dea00fc589032100660bc8003003e09f402b81790006007c0e182790c8e00841c082df0096008c04280f3065607d40c0836d2276000c0e18381065609dc17f801908120132042c0e922d9008e02b867d003f05e4070801f00ae080402b832b0d3e0bfc109866b0282191c01080030e760e0415d83c908ba1c3c059844102d6008c0b4814c803f17cc02b817901c2008400182c5015e14d400f861d01ae08a407880eb010e) (q (ReplayFast.packedGroup 6 0xc010802301aa02bc06bd10714d50356240814521aa13641c5827681370dec3ad83cd0359008e001801b0146008418e8023025e00241ca88110f2636cc0b5810701360354378860501ae02341bd8ce50d62150c67391550e4e33a206bc395101a3e3c0018367025e006c0038a45148e38ec3ad84fd0c92113c00e86cf079a04a206ac481214204c483e81c2804702bc38c843903dd0086051801b0012000c0978a3f14960234010831d004604fc5298aa7036a026c38c4021803600841d984e9015e026c0a281268043000c51f8009011a006c01086e902760c7c67240218702000c52580a314ba0df451f8009011a006c06a80af03b6365c29e86fb0d9e228c0108db323be3fa408a8131033e05d41db818681ab04bc0b58107013605140c283e4817b0f340c280dc813705ac240809a813f0df4097816b01ae02bc274853d017a365c37d85d91142228c082809f10760efc06a40d7825e06743c0838480ab02940978054814704bc12b815b014a015600d8054813b05b48ab407d80fa048c14b40979956335c1558d188053026404b8028812705dc10983b502d60e6438382a2810f13a47a5406f8b12078a02ac28f07de015403780871ea60dfc692408785da0b64689406f851e0fbc02a83f11a3901560c98086806b16849028522804f011c16d4017802e02ac00b80fd03ee03f41264017806a0092005c0af02d6002c06586290126005c879812f077e00d200bc0cb077e002c87a812f008e413c15d83bd03ae09b425e809d00de05ac0528017012602cc1028e2a8017009c1df812f00160132013c055004e166c859816b015e024e1df83690506074202ac02704ea0efc097801b0d621a7410386a908bd009e1df812f020a009c24f80d7093a090400d81d900aa024c1af87650116164c3e988170e42036c6718d1303da056c90b8cd4812701541df812f020a02cc7a94055877e04bc06f83bf025e0414013849f01ae006c0ec849d04820cdc1a180af0eca33342c987d3102e0bc417e827f03da336480881bd05ba04e41bc831900aa099c5598675038a032c6518093045a028a12dced301663b7a08cc25b023234e407c8ca484371684156420b84160c7a0eec17702f9070e1d983e0809b10d40264071811a0764340831d050e0a2418f821b03860294038842f0862077443a877883bb0c7c18e8fa50a36041a0e1c21b10ea3e943bc8bc280e3076418f82a50d020a24114828704360c7405288751f4a1de4643871b03ba070c615807118a907360b5801b020d03be05f81048113171c044406581de073403241f783ee3cda134c20d02f5099605a826a84bb0ecc68d405981c20164144407f8b860224815859b00fd095e0ad819c84a314ac535409181220b3468a41f784a207da121c295071e0c9c16c8d74847b0b8411e82d904ca35ba120c3e704820d7c19b8d0e8483340c1738f2a847f412415f41ff81020ec20fbc2431e2d03de07b80f907c5049e23a823f084a468c34c812683c706547f883ca8233096c07b80fb1959020624186c1014101560408118806b015405980348233046465e4081810238bc1738e2c838709747e1872e81bf037c0e18ecb05ce3b320e1c35f06863b5208cccc3066e32fa06bc2d101ae37f41a18e0281af0b4415e82e71bf501ae14482cf050d0156059806b06020e4479d4035838600d47a9400b8166002a00dc0d7063a015405a8177003641c4171855a803702cc0bb80ab0036029400540d782ee02cc055811880ab02ac00d8177014a0f0c0bb800102ee02ac052801b01ae009c18e8381019602d444081e3062605bc1ef83810532117422081f5025a07dc1638055205a003a0f1c31d070205dc0b5911b0ba2078c0ba40939986348c67382ff0e31006e059801a810b024c047824081030d0c1af8e32803702ac00d406180c20adc12b83431a4901867a98f2f06be344a00dc085016a127c24e8177014a1d940ff831f063a01840408365001e095465381af00363494689888104af0cdc15b4255811e00220ffc177023302941ff40df99c6338419b8ce6810b127c24e8177014a166c300888f0b8617243b283ff063e0c740308ab30fd602041348623050101ae0e18f05066e3c7201ac3051e5d003606f803500d60d0c1a48f45001a021206fc00d006a01ac794837f07fa0216059808480d7003401a8d011a1a0c9c17283fc806b003403580ab01fa3cfc1a48f6c801b00d4006806b81fa34aa006c00d01fa00d2006c00d006a04640558f6c806b003401a80b31a56003401a839f01663d6a01ac3a903fe095408c8d0c801b0b7c0068c7f189a166c12b400d85be003403582eb05f21d94226844b1102021c01a82e901bd0bae222812a80d7003407e8f20801b00340358f0b07ee02cc790406b801a0b7c035812b010e05ac7a7852306fe12347af406b8eca003416f845308a201ac44080871e9e00d41bf8f5f093a127c06fce991b9e3dd475d8f771c120484429859280d710fc22884530a32003416f83d7016a01ac06f8f4e80d7041c2cd9099037601ac01686c115ae1ac47dd400d85be33dc68f8bb90b360ef40b5800d10fa3fcc05a844509661ac408342df85be33dc5dc82e51a2e0b6468682eb1a4e0be622284a285d70b943938d1685d3111425242e5816634aa16fc2e705be024c17280b511021d9424f816b093a) (ReplayFast.packedGroup 6 0xac88380ae812b002c0b4800104ae032c537408f80460d4c005802b015e05a4000825705e62e4203cc0290071008e04b8079001600ac05781690002095c0478ac31582379c45087c9019629240118ef8811f032c52d800104ae2d7c0048079001600ac05781691bce22843e4910d16b901e601b8aea80e7002c059800100d2362c3938d86805700ac0008069001602cc01d402b80160004001809901c9008e00082570055002e0ce8001801606cc065809700e60f5c011826102f60ecc2f6839506ee00044088db30012070c0478131016a1204095858d09b6036c08a80810e2d008e03980cb012e003c011800b025e05ac05a8481032615f43588453073a002404780f7193501ce0658097001e008c0d980af06d2018412a8ca10166329a030c0970055008e00581b30196025c001812f04121a4c2328265015e12640118079016608f4015c26904c1008e0b4826500c2000c10480a30c3a02bc0d980cb006e025c201802b041a008a030c00b00e60994831400b812a02cc03087dd04ca002a030c061012a02cc001869d040e0074005c00b1da102560978095020a1ac434e80de812b06cc0658097000604bc10480d1048609840bd82650bda06a2030c12f012a0182032c17700c9044605f861a82031be40f24075800601d203fc00300fd03b605a813481d31924115404983320122043c0bf010d03960b6838481bf04bc11340db816a071a06cc0bf084900962198024818b05b406240d58006444a05ec16b1f8102c60b684dc813b02fc04e40ad80064002052c0030bf9028e09786b6813f000c144409b80060a1a04bc27f0005024600190b8810f01a431f407980f2000c09785630bde173413f822f0d6d01e6001812f00f20b8c22b83dd0d6e09fc58240858df6021a034c5f90005011607e81d4806f09f4001403586362d72016cb5f15d60044328837d0c3a00d43ad80090ca222943ca868b0d1a228c6d988a10ff21f240658a5b023a0d640af802d01f60ccc0aa8727056100d65af86f10dfa1bec596820f015d00b632888a1114a1f243fa879502be47448ec40078e720ad406c82670dd61e845af8045000e05dc31d8633005a0ebc05f803502e605c41c0861b165a02bc38c800d09d2039a01ac7a104720392016c17705160cfc1a28299053a2cb40349061015e06041e98179005a12946c6818d2206029c2a780b11acd001e0038169008a00dc5af8009001e02b401a400794b6002415c82af161a0dac08e8ab9069a1f2c6d98085025e001c2708155033a023a042c00914b60ae4586811d055e0dac55c834d0f9a1ed405680110322006201bc0e1028204441008657039600da01ac1f30eaa05dc01a80af0df613a46c381d70aea1c5201ac0e10e72120401a818080df02cc68440678c96193c3b5856105220562031cf731a3603f47a5804d01f60edc11f8d8680ab3d0c07e8f66807702fc8d140378c3a00ae52d8aeb1572002410880ad06ba08cc3f887cf02c63be41a684fd16ba00ac008811d161a0ad411a8b5e8057099c1d3402396be05ec32d8b00804312a40cf84851cf5007e0598bb5003e0a141448e5104a6076410381f919ae345466585890b6a0c641528021037a1f7c3ea8195005600ec01b8cb71942059441b910f058207aa010c06700c633040b78caa803f02cc00f82451996092c65080370472092411480fd1a120c6418e82a503b2081c0f68279031e041401c8d1519ae1f4c2da8817004220cc10d8d190d0e01bc054402181660e240b981011956048468c401f845202cc07e8d091a2e0c6418e82a50332076410381ed1996345466b858f003e1a242da87d510be0f2c054401b840a178a006c2930db9000e00d80230d620154010812f04f6000c007800d1ef21b5405283b3063a00e46a28090801b0084337805521f209ec001800f001a065c1298681015e13a404282f52236025c0bd8d811b0a360c6c38d590b0616bc30486f502fe173a04bc4e9001e083437d82611b0d0216001802104f602bc274800f001a065c04291271ac63b9c37d817a8123395c6b1822d1dc5021601080af09d209ec001800f01da43e40cb82211ace332438c81af062e0b0a02ac6ab004704bc0e6400d8ada158c2b7812f000e00843378197000609ec0798645001e117c8e581bb0baa171c2e880a50766003405780090232024404286fb012d008605180231542008c02a802100362a2453c826f1f1602f202ac023003600240008055011e029434083b301d20a0435586b10d4208a400680951a2a34646f585af05aa1eac3048cd710ce21a40bf825910d61d4465586550de603c46ee90ed04b9008e00d8009011a008c05283e500a9008e010809f072a203c01184e9015e0684051812f0036001c5c8802309d202bc04f839510221e4c4068f8f06ee026c37883988047002404f8021072a20446d980a3025e006c0038fe90262035401181a5172103560108009013e0e5440788930146006c7cc86cf072a20446d991df023a04547f48131004602bc3058329163e2d142578381076e15ca04fc021014604bc00d800301aa22843e4889316be036c4328ef91f423e645868aeb04c20454367846702d6027c2568eb7095e120c23281b708b1036e097800716b90356051801b16be2bac05ec12f06fa365c057802302de07848ca4023825e02f2010c0a30036)))) (q (q (ReplayFast.packedGroup 6 0x6405784e900060384004802b02ee02fc057804d19fa00ec68d86fb16bd00ee2cd818b0e32035416e81d90c4e43ec66b402b803202bc2748009003a000c20c85c701862d7c37d8d1b04c61c52004c01d017e006405784e900061ce4070801100120efc20c85c7018600ac0798ddd08fa2d7c575853d0df615645e4403584760cf402c402b8006020400e8019015e13a402c81fd005608a41b58279005a03e431890cb006a3c1c01f808a806b01cc1d58b5e805b040c03980691a6d00ae0ae800f005e34dc0398d78801302045448019015e2d7c37d801d0be202fc00c80af09d2000c39c815d02ee002402681ff0e320a341db84a5070211040fa810f02e9007600c80af09d2004409382550026006400880af09d243cc0154019802200641d9802b00320224097801c8053003c1278540803305b4001815d003200a405880590412081c0fe814b006a00b487c8036805b05b4005805b005900a601d8019061643e404e80eb091200a404d403b82da00ea01ac00f04961e840a3401982da057400c8035007605bc0b8813d009200a404c80b7046200da024c9ed008e031201ac003017e05b4070816f02e2050c0838019006a0dac18790fb009207ec10480fb019201aa024c00301c205b405f8107003205bc01a830f21f605c4024807f00d501260b68019017e000c0b7803502fa09e40884035813e08241038112805f0574051802f04c10066001815d001e092c123863123c61ce40a28171205a1bac2af401380de0362001c003015e004c02480350031000e001835300220e5440787c900ae055c27f84fd02be030405d8fa10026012440887931b66203441c87f3003213a41f5918b02a203dc0aa8137026602344d58a9f0e8a09e43ef882715fe218c12f83c70c920aa202bc11d022a004c024800300220e5440887931b6620343fd801900ae2c741b18035015e13a402e8a9f0b0e01c408c86cf1c262d0a02ec363054e06645a1837300bd015e08a801302ee000c1ca880f0f9220443c98893101a14ac77c91bf03421b3c057819f09d20174041806902920234030872b00aa1bc4061842100ae0f6a030c8390bb21c840ef83bf01dd01760088003072a203c009852b112646fc367819f034202bc27483530e8e012440887931b6644cc098805d0d121d9c091405d8e5612f42064049812e004a01ac16d230a02fc1e6810102de018c06e400380062d7200ac33d1da5004e0098010800700440018013824e0ecc12a802b025e004c032913b00c1000e00c8865161a0d8c1b08177012e1cec1c49185017e2bac00a887506962cb48e0828b05360de401a80af09d204e4380879d0c4239a43fe88010006046c08b86d10dae1f243e38217043206e477c815300d23aca01ac19102ee03b41cc80a5014d005605f8097003246140bb8865161a087401a809307160f34080812d002900d61a28011012e006405f816b03220e240bb8865161a02bc274803522762b5c02e83b5034e033c2b983a1063a01f438f403587121cec3b18049006a01dc7b082390d123da203bc23901d100d610f834501221a1401a80cd022a01da048c345046e02441048d8500d23462066d0bd012208240348d1680931d8c1a2873b1e8e08dc048823901d206ac8a182071fda0122053c48103ce04340c040a5876e0ed41978225014d025e030819080cb43cc06c401980320574066401980220e5440787c9005e04ac40987b5014600640ae8177001e01942318097029e03f46c4406581b600441ca880f0f92057440987b5005e028c00c812b022a029458e808f001e05dc07a8525020e018403284e9012602ba032c1771b0635e401b868500ca361206dc01101b600ba052c0a30ead008e34a802280c70f3403184f480df0114037402b824e0b2402a80b30055016602c80a481b3075468940ab8156362407e8d78815702cc0558d7e819b00445ae8ab914b6124406f40958ec6117a031c763019900b604e80d904e20252000c001005900260318008803f000400f401b8002006a02cc00100b10226000808880e301c400440ed800203b2035c00100d504d600082ee825f00040c4401980320022054c0010151012e000804a82570d34004412984060022093c3a50011004e000801282470e4c004412180020fd203bc00100ed0466194800882230004088410180020402089c14d0011040e698800881f7000484840f9800246f207bd1df001103d6238800881cb000484140df8fa2002206dd0c30011034600082f68187000425940bb81760022060c0c10011028e0618008812f040c0044095800219fa047c0010c85023607a800881030234004407381f20022034c0fb00110046000801080c300043bc4051807e3a5a020c041047d00de0008284805702ac7a940238e7203842408523016a11041cc830b00460204053805104c5008e1cc83cd10f20072005c389039d000e400883d0ffe000c285850d0669000e09c870109d2130428981d28003028c04a800b005602bc059800100d2095c00180970196018400780230d9e359c18a8072804700dc04780230002095c128860f089d01ce0008257006e044c0158719012e023c01180af04a20184007844f1a9210e403940a38146008a04ac023011e0d5401580af05e6032c04a800104ae2c7a04ac08f0002095c4328a6a811f023c01180950147) (ReplayFast.packedGroup 5 0x2bc274800301c205740038b5f0416008437d90cb1dcd0006001801d02ee002c01582290012006405784e90022057401480fd0066119402080ab1b021a242f38007161a2a246c18279000100ce0088003003202bc274801d001200ac0bb815d045200a407e8003003202bc00e817700160dac01280330c621e843678b5f03822c32019c17704c60f3c3c2402981c2041c6c48f67084600a42f38051037d00ae06080bb0012020c00c80af09d2000c008800d12da002c5af853d0df600ac586811d0d6a08540aa8137026613fc3e087c30ebe3e3c0b0835903621b6c033402b803202bc37d80030016003400e8177001213a40198043024a00ac38c90ab01ce2cb2019c0030dd6003400e81770012006405784e90142067c23e8485008e09cc596802b87020a64860806c801b00240418019015e13a4001835305e60e544088db302aa44cc08e81310272002c001836b00122c7c5a286eb14160e0414c90c105a601b2004c01d003202bc2748003002200240158033001a0bcc1ca880f10221fe46d98793136605dc01a8229007602ec060803d0d9e1bac3968587163e177c08e822301c60acc09b811e807b00ec06080bb06d608a40bb89b3072a20446d9880f09d20abc318803d163e047411180e301ee055409b874d00d21f6402a80fd0eb2042201ec36b0c620abc07e80b902ee1ce4070810500720edc01e806905ae0f3c65587851bba1b1c56b403d820605cc0b78572807705dc274875700760f1458f403582ba003c017803a801b00740bb8019015e00ac0068b5f00120074001873901c2004405f80b909d2041401c83bf006a01a416b840d19561a1c22b8d18806b13a408180850a861c543638ddc801b00740bb8019015e00ac5af8009003a13a4008803b017e000c00c80af09d20074004802b006a00f439c800d010a0e042a1828d205900f61b58463020a00e41e7807b049618c201dc0ab1b0232842318687020a00b422b8d84806b00ac00c80af000605740178b5f0a7a1bec0038b0d007a00da019c35d06a60d641918321064a00ac0048019015e00442018b5f161a14f437d8d970392228c54487ff03321e7413c8b2d15d60c54019402b8006006400e8141015e13a4005802f02ba003c0bb8d888013007400c80af09d2000c00481dd02820574215800b001e00bc6c4400d8e320a7c7a580b31eb900262ec801d003202bc2748003017e00241a98395101e20443e48db30f261cac39686cf001a10642e380c3033e04540a8815502be04c40348034801b1bc405f80e102ee01342cd800d076e1f9c01582cb087e3e147ac85d708b500ae1c08087015a05bc07f4009803a)) (q (ReplayFast.packedGroup 4 0x8a4002803f040a3b12006c3b708223a2c0fa400b8006000416280af09d200240a0800702ee05ac05f80f302de00dc114800b01ca04d42428187076e00340f4821f10ea034401084af007201d402781d9040e014c01f8ec4801b167c2cb84af008600e2005c0030002001c079803701e202fc0bb81a3001a0ed4007800b0135003e012804d0062166488c84ae801b05ac372818303d2115436187e6801703ac05f81770e7605ac22b8ddd05f61b9424282cb076a01e2000c009000e000c05f800107160e641e6816f012900060008003000e002405784e90016296c52a80c7149d002e0a08177001a002c090808f001e00dc6c180f305ae3722005c00d02ee0e241148363230a002c04d81d90332395c01f8ec5076e15cc0b7835b021636bc06987d70251002e05f8177063a0cf405f81770015003605f81770712096c18e801500170edc102801f0ae605bc1ad80d3005900260c880078006002412a83b3000e0e240258027228e005c83183112275002612a83b302d602d43c580078152004a001c16b000e0ecc12a80a9000602bc05a878b008a3422001c0010196000a003c0cb012e000401180af0007296c06b8001800200bc0ae800f0012007400c80af09d2000c39c81770036358a000c0030056002c00680010012007421481770032) (q (ReplayFast.packedGroup 2 0x2400082c5015e13a4005832b01fa00140068039076a0edc1ec81f508820a8436187090d990036003800b0006000400480fd0792003410381f10719003604f91850135001607e8177000a02f404c81670cfa026a002c32b01fa00341e482c502ee05ac0fa89ed088207643c6845d090619f40f480370336) (ReplayFast.packedGroup 0 0x196000c0b5800702ee)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32579 : (runProg 6 (evenMask 217) (s32579,get4 s32579 0) p32579).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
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
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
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
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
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
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 63] [12] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 27] [12] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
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
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6525 := (m.poolC false [27, 58] [12] 0 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [27, 63] [12] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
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
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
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
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h12 h24 h28 h38 h60 h64 h72 h76 h79 h80 h88 h96 h102 h103 h106 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u109 (R u103 (R u79 Z2423 79) 103) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s32579 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3578,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1030,(R Z4816 u72 72),Z1030,Z1030⟩,⟨Z1835,Z6352,Z1835,Z1835⟩,⟨(R Z2678 u124 124),Z7265,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z139,Z3854,Z139,Z139⟩,⟨(R (R u88 (R Z1248 u72 72) 88) u96 96),Z5357,(R (R u88 (R Z1248 u72 72) 88) u96 96),(R (R u88 (R Z1248 u72 72) 88) u96 96)⟩,⟨(R u109 (R u106 Z2110 106) 109),Z6660,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨Z2840,(R Z7538 u64 64),Z2840,Z2840⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z4296,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1400,(R (R Z5558 u38 38) u102 102),Z1400,Z1400⟩,⟨(R u45 Z2299 45),Z6851,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u60 Z3009 60),Z7734,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4546 u96 96),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 (R u79 Z1591 79) 93),(R (R Z5803 u38 38) u102 102),(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,⟨Z2522,Z7016,Z2522,Z2522⟩,⟨(R (R Z3316 u96 96) u124 124),(R Z7848 u64 64),(R (R Z3316 u96 96) u124 124),(R (R Z3316 u96 96) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3639,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u93 Z1082 93),(R (R Z4854 u72 72) u96 96),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1856,Z6428,Z1856,Z1856⟩,⟨Z2743,Z7317,Z2743,Z2743⟩⟩,⟨⟨(R Z191 u76 76),Z3882,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R u93 Z1293 93),(R (R Z5389 u38 38) u102 102),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u106 Z2178 106),Z6724,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u88 Z2875 88),(R Z7565 u64 64),(R u88 Z2875 88),(R u88 Z2875 88)⟩⟩,⟨⟨Z491,(R Z4378 u96 96),Z491,Z491⟩,⟨(R u29 Z1468 29),Z5638,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2325 109),Z6871,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u60 Z3054 60),(R Z7762 u64 64),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z925,(R (R Z4603 u38 38) u102 102),Z925,Z925⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5956,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2554 113),Z7088,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3735,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u88 Z1132 88),Z5078,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z6529 u28 28) u64 64),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R Z2783 u102 102),Z7492,(R Z2783 u102 102),(R Z2783 u102 102)⟩⟩,⟨⟨Z258,(R (R (R Z4016 u38 38) u72 72) u102 102),Z258,Z258⟩,⟨Z1345,(R Z5462 u96 96),Z1345,Z1345⟩,⟨Z2212,Z6772,Z2212,Z2212⟩,⟨(R u113 Z2921 113),(R Z7688 u28 28),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4435 u38 38) u102 102),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u93 Z1490 93),(R (R Z5676 u38 38) u102 102),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6946,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3158,(R Z7796 u64 64),Z3158,Z3158⟩⟩,⟨⟨Z962,Z4686,Z962,Z962⟩,⟨Z1773,(R Z6025 u64 64),Z1773,Z1773⟩,⟨(R u49 Z2591 49),Z7146,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3432⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3799,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1172 u24 24),Z5155,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R (R u103 Z2029 103) u111 111),Z6592,(R (R u103 Z2029 103) u111 111),(R (R u103 Z2029 103) u111 111)⟩,⟨(R u103 Z2816 103),(R Z7520 u28 28),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R (R Z322 u15 15) u39 39),(R (R Z4154 u38 38) u102 102),(R (R Z322 u15 15) u39 39),(R (R Z322 u15 15) u39 39)⟩,⟨Z1375,Z5516,Z1375,Z1375⟩,⟨Z2242,(R Z6830 u28 28),Z2242,Z2242⟩,⟨(R u106 Z2978 106),(R Z7712 u28 28),(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩,⟨⟨(R Z694 u16 16),Z4499,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1510 29),(R Z5738 u96 96),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u49 Z2505 49),(R Z6984 u28 28),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3237,Z7819,Z3237,Z3237⟩⟩,⟨⟨Z1005,Z4732,Z1005,Z1005⟩,⟨Z1819,Z6148,Z1819,Z1819⟩,⟨(R u60 Z2642 60),Z7206,(R u60 Z2642 60),(R u60 Z2642 60)⟩,Z3501⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3593,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u88 Z1034 88),(R (R Z4827 u72 72) u96 96),(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨Z1840,Z6372,Z1840,Z1840⟩,⟨(R u49 Z2682 49),Z7278,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u12 Z152 12),Z3861,(R u12 Z152 12),(R u12 Z152 12)⟩,⟨(R (R u88 (R Z1253 u72 72) 88) u96 96),(R (R (R Z5364 u38 38) u96 96) u102 102),(R (R u88 (R Z1253 u72 72) 88) u96 96),(R (R u88 (R Z1253 u72 72) 88) u96 96)⟩,⟨(R u109 Z2122 109),Z6680,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2852,Z7542,Z2852,Z2852⟩⟩,⟨⟨Z429,Z4312,Z429,Z429⟩,⟨Z1407,(R (R Z5589 u38 38) u102 102),Z1407,Z1407⟩,⟨(R u45 Z2303 45),Z6856,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3038,Z7742,Z3038,Z3038⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4551 u96 96),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 (R u79 Z1595 79) 93),(R (R Z5809 u38 38) u102 102),(R u93 (R u79 Z1595 79) 93),(R u93 (R u79 Z1595 79) 93)⟩,⟨(R u49 Z2526 49),(R Z7021 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3320⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3645,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1095,(R (R (R Z4859 u38 38) u72 72) u102 102),Z1095,Z1095⟩,⟨Z1860,Z6444,Z1860,Z1860⟩,⟨(R Z2755 u38 38),(R Z7346 u28 28),(R Z2755 u38 38),(R Z2755 u38 38)⟩⟩,⟨⟨(R u1 Z206 1),Z3886,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1316,Z5411,Z1316,Z1316⟩,⟨(R u106 Z2183 106),(R Z6737 u28 28),(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨Z2880,(R Z7583 u28 28),Z2880,Z2880⟩⟩,⟨⟨(R u106 Z503 106),(R (R Z4388 u38 38) u102 102),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R u29 Z1472 29),Z5652,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2333 45),Z6876,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R (R u60 (R Z3075 u28 28) 60) u64 64),Z7771,(R (R u60 (R Z3075 u28 28) 60) u64 64),(R (R u60 (R Z3075 u28 28) 60) u64 64)⟩⟩,⟨⟨Z930,(R (R Z4608 u38 38) u102 102),Z930,Z930⟩,⟨Z1712,Z5976,Z1712,Z1712⟩,⟨(R u113 Z2558 113),Z7093,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3373⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3760,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u88 Z1136 88),(R (R Z5093 u38 38) u102 102),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨(R u103 Z2007 103),Z6544,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2787,Z7496,Z2787,Z2787⟩⟩,⟨⟨(R Z269 u38 38),(R Z4030 u72 72),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1349,Z5472,Z1349,Z1349⟩,⟨Z2223,Z6798,Z2223,Z2223⟩,⟨(R u113 Z2934 113),(R (R Z7696 u28 28) u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u12 Z567 12),Z4450,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u93 Z1497 93),Z5698,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u80 Z2474 80),Z6951,(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3195,Z7800,Z3195,Z3195⟩⟩,⟨⟨Z971,Z4692,Z971,Z971⟩,⟨Z1789,Z6048,Z1789,Z1789⟩,⟨(R u113 Z2605 113),Z7153,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3452⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3813,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u88 Z1178 88),(R (R Z5163 u38 38) u102 102),(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨Z2049,Z6608,Z2049,Z2049⟩,⟨Z2820,Z7524,Z2820,Z2820⟩⟩,⟨⟨(R u79 Z340 79),Z4171,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1383 u28 28),Z5531,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u60 (R u12 Z2252 12) 60),(R Z6836 u28 28),(R u60 (R u12 Z2252 12) 60),(R u60 (R u12 Z2252 12) 60)⟩,⟨Z2990,(R (R Z7717 u28 28) u64 64),Z2990,Z2990⟩⟩,⟨⟨(R u80 Z711 80),(R Z4515 u96 96),(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u93 Z1534 93),(R Z5746 u96 96),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2509 113),(R (R Z6991 u28 28) u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R Z3260 u111 111),Z7823,(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨(R u88 Z1016 88),(R Z4789 u72 72),(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z1823,(R Z6192 u28 28),Z1823,Z1823⟩,⟨(R u60 Z2648 60),Z7211,(R u60 Z2648 60),(R u60 Z2648 60)⟩,Z3512⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3616,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u29 Z1044 29),(R Z4837 u72 72),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1848,Z6392,Z1848,Z1848⟩,⟨(R u113 Z2713 113),(R Z7291 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z160,Z3868,Z160,Z160⟩,⟨(R u29 Z1261 29),Z5377,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u106 Z2166 106),Z6696,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R (R Z2866 u24 24) u64 64),Z7546,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4335 u38 38) u102 102),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1411,(R Z5607 u96 96),Z1411,Z1411⟩,⟨(R u45 Z2307 45),Z6861,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3044,Z7748,Z3044,Z3044⟩⟩,⟨⟨Z905,Z4571,Z905,Z905⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R Z5816 u38 38) u102 102),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2530 49),Z7039,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3328⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3656,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1117 u24 24),(R (R (R Z4872 u38 38) u72 72) u102 102),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1864,(R Z6504 u28 28),Z1864,Z1864⟩,⟨Z2764,Z7370,Z2764,Z2764⟩⟩,⟨⟨(R u65 Z227 65),(R Z3986 u72 72),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1330 u28 28),Z5438,(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u106 Z2187 106),(R Z6753 u28 28),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u88 Z2884 88),Z7597,(R u88 Z2884 88),(R u88 Z2884 88)⟩⟩,⟨⟨Z512,Z4403,Z512,Z512⟩,⟨(R u29 Z1476 29),(R Z5658 u96 96),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2359 109),(R Z6883 u64 64),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7776,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z934,(R (R Z4616 u38 38) u102 102),Z934,Z934⟩,⟨(R Z1736 u42 42),Z5996,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u49 Z2577 49),(R Z7122 u28 28),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3764,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1146,Z5121,Z1146,Z1146⟩,⟨(R u103 Z2015 103),Z6560,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2796,(R Z7512 u28 28),Z2796,Z2796⟩⟩,⟨⟨(R Z294 u72 72),(R Z4044 u72 72),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1354,(R (R Z5479 u38 38) u102 102),Z1354,Z1354⟩,⟨Z2230,(R Z6805 u64 64),Z2230,Z2230⟩,⟨(R u60 Z2947 60),(R (R Z7704 u28 28) u64 64),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u28 28),Z4463,(R (R (R u12 Z588 12) u16 16) u28 28),(R (R (R u12 Z588 12) u16 16) u28 28)⟩,⟨(R u29 Z1502 29),(R (R (R Z5708 u38 38) u96 96) u102 102),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u80 Z2479 80),Z6956,(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨Z3208,Z7805,Z3208,Z3208⟩⟩,⟨⟨Z984,Z4703,Z984,Z984⟩,⟨(R u103 Z1798 103),Z6068,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2615 113),Z7165,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3458⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3824,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u88 Z1184 88),(R Z5316 u96 96),(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨(R (R Z2053 u38 38) u39 39),Z6624,(R (R Z2053 u38 38) u39 39),(R (R Z2053 u38 38) u39 39)⟩,⟨(R u103 Z2827 103),Z7529,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u103 (R u79 Z344 79) 103),(R Z4270 u96 96),(R u103 (R u79 Z344 79) 103),(R u103 (R u79 Z344 79) 103)⟩,⟨Z1389,(R (R Z5542 u38 38) u102 102),Z1389,Z1389⟩,⟨(R u60 (R u12 Z2262 12) 60),Z6840,(R u60 (R u12 Z2262 12) 60),(R u60 (R u12 Z2262 12) 60)⟩,⟨Z2999,(R Z7725 u28 28),Z2999,Z2999⟩⟩,⟨⟨(R u80 (R u79 Z756 79) 80),(R (R (R Z4519 u38 38) u96 96) u102 102),(R u80 (R u79 Z756 79) 80),(R u80 (R u79 Z756 79) 80)⟩,⟨Z1553,(R (R Z5757 u38 38) u102 102),Z1553,Z1553⟩,⟨(R u113 Z2513 113),Z7001,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3293,(R Z7831 u64 64),Z3293,Z3293⟩⟩,⟨⟨(R u88 Z1022 88),(R Z4797 u72 72),(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z1827,Z6208,Z1827,Z1827⟩,⟨Z2664,(R Z7240 u28 28),Z2664,Z2664⟩,Z3533⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3620,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u29 Z1057 29),(R Z4844 u72 72),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1852,Z6412,Z1852,Z1852⟩,⟨(R u113 Z2726 113),Z7311,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z183,Z3878,Z183,Z183⟩,⟨(R u93 Z1281 93),(R (R Z5384 u38 38) u102 102),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u106 Z2174 106),(R Z6712 u64 64),(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨Z2871,Z7552,Z2871,Z2871⟩⟩,⟨⟨(R u12 Z462 12),Z4351,(R u12 Z462 12),(R u12 Z462 12)⟩,⟨(R (R (R Z1462 u76 76) u96 96) u124 124),(R (R Z5620 u38 38) u102 102),(R (R (R Z1462 u76 76) u96 96) u124 124),(R (R (R Z1462 u76 76) u96 96) u124 124)⟩,⟨(R u109 Z2315 109),Z6865,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3048 u124 124),Z7754,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨Z920,(R (R Z4598 u38 38) u102 102),Z920,Z920⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5865,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2550 113),(R Z7084 u28 28),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3339⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3716,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u88 Z1125 88),(R Z4896 u72 72),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1868,(R Z6520 u28 28),Z1868,Z1868⟩,⟨Z2775,Z7381,Z2775,Z2775⟩⟩,⟨⟨Z247,(R (R Z4007 u72 72) u96 96),Z247,Z247⟩,⟨Z1337,(R (R (R Z5455 u38 38) u96 96) u102 102),Z1337,Z1337⟩,⟨Z2198,Z6758,Z2198,Z2198⟩,⟨Z2893,(R Z7617 u64 64),Z2893,Z2893⟩⟩,⟨⟨(R u12 Z522 12),Z4423,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u93 Z1485 93),Z5670,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2383 45),Z6899,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7784,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z954,(R (R Z4620 u38 38) u102 102),Z954,Z954⟩,⟨Z1754,Z6012,Z1754,Z1754⟩,⟨(R u49 Z2587 49),Z7137,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3399⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3773,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1167,Z5137,Z1167,Z1167⟩,⟨(R (R u103 Z2024 103) u111 111),Z6576,(R (R u103 Z2024 103) u111 111),(R (R u103 Z2024 103) u111 111)⟩,⟨(R Z2810 u39 39),(R Z7516 u28 28),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R (R Z299 u72 72) u102 102),Z4139,(R (R Z299 u72 72) u102 102),(R (R Z299 u72 72) u102 102)⟩,⟨Z1358,Z5501,Z1358,Z1358⟩,⟨(R Z2237 u111 111),Z6812,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u60 Z2959 60),(R Z7708 u28 28),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z4479 u38 38) u102 102),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1506 29),(R (R (R Z5720 u38 38) u96 96) u102 102),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2490 49),Z6964,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R Z3232 u64 64),Z7810,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z989,Z4715,Z989,Z989⟩,⟨(R u103 Z1809 103),(R Z6100 u64 64),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨Z2628,Z7180,Z2628,Z2628⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3829,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u88 Z1228 88),(R (R Z5331 u38 38) u102 102),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2073,Z6644,Z2073,Z2073⟩,⟨Z2831,Z7533,Z2831,Z2831⟩⟩,⟨⟨Z360,(R (R Z4278 u38 38) u102 102),Z360,Z360⟩,⟨Z1393,(R (R Z5553 u38 38) u102 102),Z1393,Z1393⟩,⟨(R u106 Z2279 106),(R Z6847 u64 64),(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R u60 Z3004 60),(R Z7730 u28 28),(R u60 Z3004 60),(R u60 Z3004 60)⟩⟩,⟨⟨(R (R u80 (R (R Z829 u72 72) u76 76) 80) u96 96),(R Z4535 u96 96),(R (R u80 (R (R Z829 u72 72) u76 76) 80) u96 96),(R (R u80 (R (R Z829 u72 72) u76 76) 80) u96 96)⟩,⟨(R u29 Z1564 29),Z5782,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2517 113),Z7009,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R (R Z3312 u96 96) u124 124),Z7835,(R (R Z3312 u96 96) u124 124),(R (R Z3312 u96 96) u124 124)⟩⟩,⟨⟨(R u88 Z1026 88),(R Z4807 u72 72),(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨Z1831,(R Z6232 u64 64),Z1831,Z1831⟩,⟨Z2673,Z7253,Z2673,Z2673⟩,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3579,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1031,(R (R (R Z4817 u38 38) u72 72) u102 102),Z1031,Z1031⟩,⟨Z1836,(R Z6360 u28 28),Z1836,Z1836⟩,⟨(R Z2679 u124 124),Z7266,(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨Z141,Z3858,Z141,Z141⟩,⟨(R (R u88 Z1249 88) u96 96),Z5358,(R (R u88 Z1249 88) u96 96),(R (R u88 Z1249 88) u96 96)⟩,⟨(R u109 (R u106 Z2115 106) 109),Z6664,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨Z2841,Z7539,Z2841,Z2841⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z4298,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1402,Z5572,Z1402,Z1402⟩,⟨(R u45 Z2300 45),Z6853,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3012,Z7735,Z3012,Z3012⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4547 u96 96),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1592 93),(R (R Z5805 u38 38) u102 102),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2523 49),Z7017,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3317,(R Z7851 u64 64),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3641,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u93 Z1083 93),(R (R Z4855 u72 72) u96 96),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1857,Z6432,Z1857,Z1857⟩,⟨Z2745,Z7318,Z2745,Z2745⟩⟩,⟨⟨(R (R Z192 u72 72) u76 76),Z3883,(R (R Z192 u72 72) u76 76),(R (R Z192 u72 72) u76 76)⟩,⟨Z1304,Z5403,Z1304,Z1304⟩,⟨(R u106 Z2179 106),Z6725,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u88 Z2876 88),(R Z7580 u28 28),(R u88 Z2876 88),(R u88 Z2876 88)⟩⟩,⟨⟨(R u106 Z492 106),Z4384,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R u29 Z1469 29),Z5643,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u111 111),Z6872,(R (R u109 (R Z2328 u77 77) 109) u111 111),(R (R u109 (R Z2328 u77 77) 109) u111 111)⟩,⟨(R u60 Z3055 60),(R Z7767 u64 64),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z926,(R (R Z4604 u38 38) u102 102),Z926,Z926⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5960,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2555 113),Z7089,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3756,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u88 Z1133 88),(R (R Z5079 u38 38) u102 102),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨(R u109 Z1917 109),(R (R Z6532 u28 28) u64 64),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R Z2784 u102 102),Z7493,(R Z2784 u102 102),(R Z2784 u102 102)⟩⟩,⟨⟨Z261,(R Z4026 u72 72),Z261,Z261⟩,⟨Z1346,(R Z5463 u96 96),Z1346,Z1346⟩,⟨Z2213,Z6773,Z2213,Z2213⟩,⟨(R u113 Z2927 113),(R Z7689 u28 28),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4436 u38 38) u102 102),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u93 Z1492 93),(R (R Z5678 u38 38) u102 102),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6948 u28 28),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R Z3180 u64 64),Z7797,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z967,Z4687,Z967,Z967⟩,⟨Z1774,(R Z6028 u64 64),Z1774,Z1774⟩,⟨(R u113 Z2602 113),Z7147,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3433⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3800,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1173 u24 24),(R (R Z5159 u38 38) u102 102),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z2030,Z6596,Z2030,Z2030⟩,⟨Z2817,(R (R Z7521 u28 28) u64 64),Z2817,Z2817⟩⟩,⟨⟨(R Z323 u39 39),(R (R Z4155 u38 38) u102 102),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1378,(R Z5521 u96 96),Z1378,Z1378⟩,⟨(R u60 Z2248 60),(R Z6831 u28 28),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z2979,(R Z7713 u28 28),Z2979,Z2979⟩⟩,⟨⟨(R Z695 u16 16),Z4506,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1531 93),(R Z5742 u96 96),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2506 113),(R Z6985 u28 28),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3242,Z7820,Z3242,Z3242⟩⟩,⟨⟨(R (R Z1010 u24 24) u28 28),(R Z4752 u72 72),(R (R Z1010 u24 24) u28 28),(R (R Z1010 u24 24) u28 28)⟩,⟨Z1820,(R Z6168 u64 64),Z1820,Z1820⟩,⟨(R u60 Z2643 60),Z7207,(R u60 Z2643 60),(R u60 Z2643 60)⟩,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3613,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1035,(R Z4828 u72 72),Z1035,Z1035⟩,⟨Z1845,Z6380,Z1845,Z1845⟩,⟨(R u49 Z2694 49),(R Z7282 u64 64),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u12 Z155 12),Z3863,(R u12 Z155 12),(R u12 Z155 12)⟩,⟨Z1254,(R Z5368 u96 96),Z1254,Z1254⟩,⟨(R u109 Z2128 109),Z6684,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R (R Z2862 u24 24) u64 64),Z7543,(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨(R u65 Z434 65),Z4318,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1408,Z5593,Z1408,Z1408⟩,⟨(R u45 Z2304 45),Z6857,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3041,Z7743,Z3041,Z3041⟩⟩,⟨⟨Z883,(R (R Z4553 u38 38) u102 102),Z883,Z883⟩,⟨(R (R (R Z1627 u16 16) u24 24) u28 28),(R (R Z5810 u38 38) u102 102),(R (R (R Z1627 u16 16) u24 24) u28 28),(R (R (R Z1627 u16 16) u24 24) u28 28)⟩,⟨(R u49 Z2527 49),Z7025,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3325⟩⟩,⟨⟨⟨Z35,Z3649,Z35,Z35⟩,⟨Z1102,(R Z4862 u72 72),Z1102,Z1102⟩,⟨Z1861,(R Z6448 u64 64),Z1861,Z1861⟩,⟨Z2756,(R (R Z7352 u28 28) u64 64),Z2756,Z2756⟩⟩,⟨⟨Z218,(R (R Z3938 u38 38) u102 102),Z218,Z218⟩,⟨Z1317,Z5421,Z1317,Z1317⟩,⟨(R u106 Z2184 106),Z6741,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R u88 Z2881 88),(R Z7584 u28 28),(R u88 Z2881 88),(R u88 Z2881 88)⟩⟩,⟨⟨(R u106 Z504 106),Z4398,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R u29 Z1473 29),(R Z5653 u96 96),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2339 45),(R Z6877 u64 64),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R (R u60 (R Z3077 u28 28) 60) u64 64),Z7773,(R (R u60 (R Z3077 u28 28) 60) u64 64),(R (R u60 (R Z3077 u28 28) 60) u64 64)⟩⟩,⟨⟨Z931,(R (R Z4613 u38 38) u102 102),Z931,Z931⟩,⟨(R (R Z1733 u38 38) u42 42),Z5980,(R (R Z1733 u38 38) u42 42),(R (R Z1733 u38 38) u42 42)⟩,⟨Z2574,(R Z7094 u64 64),Z2574,Z2574⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3761,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u88 Z1137 88),(R Z5104 u96 96),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨(R u103 Z2009 103),Z6548,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2789,Z7498,Z2789,Z2789⟩⟩,⟨⟨(R Z272 u38 38),(R Z4031 u72 72),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1350,(R (R Z5475 u38 38) u102 102),Z1350,Z1350⟩,⟨Z2224,Z6799,Z2224,Z2224⟩,⟨(R u113 Z2939 113),(R Z7697 u28 28),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u12 Z569 12),Z4451,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u93 (R Z1499 u77 77) 93),Z5700,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u80 Z2476 80),Z6952,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3202,Z7801,Z3202,Z3202⟩⟩,⟨⟨Z979,Z4693,Z979,Z979⟩,⟨(R Z1791 u39 39),Z6052,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2612 113),Z7156,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3454⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3818,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u88 Z1179 88),(R (R Z5164 u38 38) u102 102),(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z2050,Z6612,Z2050,Z2050⟩,⟨(R u103 Z2821 103),Z7525,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R u103 (R u79 Z341 79) 103),Z4174,(R u103 (R u79 Z341 79) 103),(R u103 (R u79 Z341 79) 103)⟩,⟨(R Z1384 u28 28),(R (R (R Z5533 u38 38) u96 96) u102 102),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u60 Z2259 60),(R Z6837 u28 28),(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R u106 Z2991 106),(R Z7720 u28 28),(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩,⟨⟨(R u80 Z712 80),(R Z4516 u96 96),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u93 Z1535 93),(R Z5752 u96 96),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2510 113),Z6993,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R Z3261 u111 111),Z7825,(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩,⟨⟨Z1017,(R (R (R Z4790 u38 38) u72 72) u102 102),Z1017,Z1017⟩,⟨Z1824,Z6196,Z1824,Z1824⟩,⟨Z2651,Z7213,Z2651,Z2651⟩,Z3527⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3617,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u29 Z1050 29),(R (R Z4838 u72 72) u96 96),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1849,Z6396,Z1849,Z1849⟩,⟨(R u113 Z2714 113),Z7307,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u12 Z161 12),Z3874,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R u29 Z1266 29),Z5378,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u106 Z2170 106),(R Z6700 u64 64),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z2867,Z7547,Z2867,Z2867⟩⟩,⟨⟨(R Z455 u77 77),(R (R Z4336 u38 38) u102 102),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1412,(R (R Z5608 u38 38) u102 102),Z1412,Z1412⟩,⟨(R u45 Z2308 45),(R Z6862 u64 64),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3045,Z7749,Z3045,Z3045⟩⟩,⟨⟨Z906,Z4583,Z906,Z906⟩,⟨(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),Z5855,(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64)⟩,⟨(R u49 Z2531 49),(R Z7052 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3333⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3689,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1119 u24 24),(R (R (R Z4874 u38 38) u72 72) u102 102),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1865,(R Z6508 u28 28),Z1865,Z1865⟩,⟨Z2769,Z7371,Z2769,Z2769⟩⟩,⟨⟨(R u65 Z232 65),(R Z3990 u72 72),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1333 u28 28),Z5441,(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨(R u106 Z2188 106),Z6755,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R u88 Z2885 88),Z7605,(R u88 Z2885 88),(R u88 Z2885 88)⟩⟩,⟨⟨(R u12 Z516 12),Z4414,(R u12 Z516 12),(R u12 Z516 12)⟩,⟨(R u29 Z1477 29),(R Z5662 u96 96),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 (R u106 Z2361 106) 109),Z6887,(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7777,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z936,(R (R Z4617 u38 38) u102 102),Z936,Z936⟩,⟨(R (R Z1737 u38 38) u42 42),Z6000,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u49 Z2578 49),(R Z7125 u28 28),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3393⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3765,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1148,(R Z5127 u96 96),Z1148,Z1148⟩,⟨(R u103 Z2016 103),Z6564,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2802,(R Z7513 u28 28),Z2802,Z2802⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),(R Z4046 u72 72),(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨Z1355,(R (R Z5480 u38 38) u102 102),Z1355,Z1355⟩,⟨Z2231,(R Z6807 u28 28),Z2231,Z2231⟩,⟨(R u60 Z2950 60),(R Z7705 u28 28),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u28 28),Z4466,(R (R (R u12 Z590 12) u16 16) u28 28),(R (R (R u12 Z590 12) u16 16) u28 28)⟩,⟨(R u29 Z1503 29),(R Z5712 u96 96),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u80 Z2480 80),Z6957,(R u80 Z2480 80),(R u80 Z2480 80)⟩,⟨Z3209,(R Z7807 u64 64),Z3209,Z3209⟩⟩,⟨⟨Z985,Z4704,Z985,Z985⟩,⟨Z1799,Z6072,Z1799,Z1799⟩,⟨(R u113 Z2616 113),(R Z7169 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3825,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1190,(R (R Z5318 u38 38) u102 102),Z1190,Z1190⟩,⟨(R u103 Z2061 103),(R Z6628 u64 64),(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z2828,(R Z7530 u64 64),Z2828,Z2828⟩⟩,⟨⟨(R u103 (R u79 Z346 79) 103),Z4274,(R u103 (R u79 Z346 79) 103),(R u103 (R u79 Z346 79) 103)⟩,⟨Z1390,Z5546,Z1390,Z1390⟩,⟨(R u106 Z2269 106),Z6841,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R u60 Z3000 60),(R (R Z7726 u28 28) u64 64),(R u60 Z3000 60),(R u60 Z3000 60)⟩⟩,⟨⟨(R u80 (R u79 Z758 79) 80),(R (R (R Z4520 u38 38) u96 96) u102 102),(R u80 (R u79 Z758 79) 80),(R u80 (R u79 Z758 79) 80)⟩,⟨(R u29 Z1554 29),(R (R Z5759 u38 38) u102 102),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2514 113),Z7002,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3298,(R Z7832 u64 64),Z3298,Z3298⟩⟩,⟨⟨Z1023,(R Z4798 u72 72),Z1023,Z1023⟩,⟨Z1828,Z6212,Z1828,Z1828⟩,⟨Z2666,(R Z7241 u28 28),Z2666,Z2666⟩,Z3536⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3632,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u93 Z1070 93),(R Z4847 u72 72),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1853,Z6416,Z1853,Z1853⟩,⟨Z2731,Z7312,Z2731,Z2731⟩⟩,⟨⟨(R (R Z188 u72 72) u76 76),Z3879,(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨(R u93 Z1286 93),(R (R Z5385 u38 38) u102 102),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u106 Z2175 106),Z6713,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨Z2872,(R Z7556 u64 64),Z2872,Z2872⟩⟩,⟨⟨(R u12 Z470 12),Z4362,(R u12 Z470 12),(R u12 Z470 12)⟩,⟨(R (R Z1463 u76 76) u124 124),(R (R Z5621 u38 38) u102 102),(R (R Z1463 u76 76) u124 124),(R (R Z1463 u76 76) u124 124)⟩,⟨(R u109 Z2316 109),Z6867,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3049 u124 124),Z7756,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z922,(R (R Z4599 u38 38) u102 102),Z922,Z922⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5868,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2551 113),Z7085,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3341⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3719,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1127,(R Z4897 u72 72),Z1127,Z1127⟩,⟨Z1869,(R Z6524 u28 28),Z1869,Z1869⟩,⟨Z2778,Z7390,Z2778,Z2778⟩⟩,⟨⟨Z249,(R (R (R Z4013 u38 38) u72 72) u102 102),Z249,Z249⟩,⟨Z1341,(R Z5458 u96 96),Z1341,Z1341⟩,⟨Z2199,(R Z6768 u28 28),Z2199,Z2199⟩,⟨(R u49 Z2895 49),Z7618,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4426 u96 96),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u93 Z1486 93),Z5671,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2385 45),Z6903,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7786 u64 64),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z958,Z4675,Z958,Z958⟩,⟨(R u106 Z1758 106),Z6016,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u49 Z2588 49),Z7138,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3403⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3774,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1169 u24 24),(R (R (R Z5139 u38 38) u96 96) u102 102),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R (R u103 Z2025 103) u111 111),Z6580,(R (R u103 Z2025 103) u111 111),(R (R u103 Z2025 103) u111 111)⟩,⟨(R Z2812 u39 39),(R Z7517 u28 28),(R Z2812 u39 39),(R Z2812 u39 39)⟩⟩,⟨⟨Z300,Z4143,Z300,Z300⟩,⟨Z1359,Z5502,Z1359,Z1359⟩,⟨(R Z2238 u111 111),Z6813,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u60 Z2961 60),(R Z7709 u28 28),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4494,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u29 Z1507 29),(R (R (R Z5721 u38 38) u96 96) u102 102),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2491 49),(R Z6970 u64 64),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R Z3233 u64 64),(R Z7811 u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z992,Z4718,Z992,Z992⟩,⟨(R u103 Z1810 103),Z6116,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u60 Z2633 60),Z7202,(R u60 Z2633 60),(R u60 Z2633 60)⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3830,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u88 Z1231 88),Z5335,(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨(R (R Z2082 u72 72) u102 102),Z6648,(R (R Z2082 u72 72) u102 102),(R (R Z2082 u72 72) u102 102)⟩,⟨(R u103 Z2832 103),Z7535,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z366,(R (R Z4280 u38 38) u102 102),Z366,Z366⟩,⟨Z1394,(R (R Z5554 u38 38) u102 102),Z1394,Z1394⟩,⟨(R (R Z2293 u76 76) u124 124),Z6848,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨(R u60 Z3005 60),(R (R Z7731 u28 28) u64 64),(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨Z830,(R Z4536 u96 96),Z830,Z830⟩,⟨(R u29 Z1566 29),Z5785,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2518 113),Z7010,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R (R Z3313 u96 96) u124 124),(R Z7842 u64 64),(R (R Z3313 u96 96) u124 124),(R (R Z3313 u96 96) u124 124)⟩⟩,⟨⟨(R u88 Z1027 88),(R Z4808 u72 72),(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨Z1832,(R Z6252 u28 28),Z1832,Z1832⟩,⟨(R Z2675 u124 124),Z7257,(R Z2675 u124 124),(R Z2675 u124 124)⟩,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3589,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u88 Z1032 88),(R Z4824 u72 72),(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨Z1837,Z6364,Z1837,Z1837⟩,⟨(R Z2680 u124 124),Z7267,(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨(R u12 Z146 12),Z3859,(R u12 Z146 12),(R u12 Z146 12)⟩,⟨(R (R u88 (R Z1251 u72 72) 88) u96 96),Z5362,(R (R u88 (R Z1251 u72 72) 88) u96 96),(R (R u88 (R Z1251 u72 72) 88) u96 96)⟩,⟨(R u109 (R u106 Z2116 106) 109),Z6668,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨Z2843,Z7540,Z2843,Z2843⟩⟩,⟨⟨(R u1 Z408 1),Z4306,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1403,Z5577,Z1403,Z1403⟩,⟨(R u45 Z2301 45),Z6854,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3018,(R Z7740 u64 64),Z3018,Z3018⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4548 u96 96),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 (R u79 Z1593 79) 93),(R (R Z5806 u38 38) u102 102),(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,⟨(R u49 Z2524 49),Z7018,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3318⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3642,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u93 Z1088 93),(R (R Z4857 u72 72) u96 96),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1858,Z6436,Z1858,Z1858⟩,⟨Z2749,(R Z7319 u64 64),Z2749,Z2749⟩⟩,⟨⟨(R (R Z193 u72 72) u76 76),Z3884,(R (R Z193 u72 72) u76 76),(R (R Z193 u72 72) u76 76)⟩,⟨Z1307,Z5407,Z1307,Z1307⟩,⟨(R u106 Z2180 106),Z6729,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨Z2877,(R Z7581 u28 28),Z2877,Z2877⟩⟩,⟨⟨(R u106 Z495 106),(R (R Z4386 u38 38) u102 102),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R u29 Z1470 29),Z5645,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2329,(R Z6873 u64 64),Z2329,Z2329⟩,⟨(R u60 Z3060 60),Z7769,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z927,(R (R Z4606 u38 38) u102 102),Z927,Z927⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5964,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2556 113),Z7091,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3368⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3758,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u88 Z1134 88),Z5086,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R u103 Z2004 103),Z6536,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R Z2785 u102 102),Z7494,(R Z2785 u102 102),(R Z2785 u102 102)⟩⟩,⟨⟨Z264,(R Z4027 u72 72),Z264,Z264⟩,⟨Z1347,(R (R Z5464 u38 38) u102 102),Z1347,Z1347⟩,⟨Z2214,(R Z6778 u64 64),Z2214,Z2214⟩,⟨(R u113 Z2928 113),(R Z7690 u28 28),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u79 Z557 79),Z4446,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u93 Z1493 93),(R (R Z5679 u38 38) u102 102),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6949,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨(R Z3181 u64 64),Z7798,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z969,Z4690,Z969,Z969⟩,⟨(R Z1787 u39 39),Z6032,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2603 113),Z7150,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3434⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3809,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u88 Z1175 88),(R (R Z5160 u38 38) u102 102),(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z2047,(R Z6600 u64 64),Z2047,Z2047⟩,⟨Z2818,Z7522,Z2818,Z2818⟩⟩,⟨⟨(R (R Z325 u15 15) u39 39),(R (R Z4156 u38 38) u102 102),(R (R Z325 u15 15) u39 39),(R (R Z325 u15 15) u39 39)⟩,⟨Z1380,(R (R Z5523 u38 38) u102 102),Z1380,Z1380⟩,⟨(R u12 Z2249 12),(R Z6832 u28 28),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R u106 Z2982 106),(R Z7715 u28 28),(R u106 Z2982 106),(R u106 Z2982 106)⟩⟩,⟨⟨(R u80 Z708 80),Z4507,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u93 Z1532 93),(R Z5743 u96 96),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2507 113),(R Z6986 u28 28),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3244,Z7821,Z3244,Z3244⟩⟩,⟨⟨(R (R Z1014 u24 24) u28 28),(R (R (R Z4759 u38 38) u72 72) u102 102),(R (R Z1014 u24 24) u28 28),(R (R Z1014 u24 24) u28 28)⟩,⟨Z1821,Z6180,Z1821,Z1821⟩,⟨(R u60 Z2645 60),Z7208,(R u60 Z2645 60),(R u60 Z2645 60)⟩,Z3506⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3614,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1039,(R (R (R Z4829 u38 38) u72 72) u102 102),Z1039,Z1039⟩,⟨Z1846,Z6384,Z1846,Z1846⟩,⟨Z2705,Z7285,Z2705,Z2705⟩⟩,⟨⟨(R u12 Z158 12),Z3864,(R u12 Z158 12),(R u12 Z158 12)⟩,⟨(R u29 Z1255 29),(R (R Z5373 u38 38) u102 102),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u106 Z2164 106),(R Z6688 u64 64),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R (R Z2864 u24 24) u64 64),Z7544,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4326 u96 96),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1409,(R (R (R Z5599 u38 38) u96 96) u102 102),Z1409,Z1409⟩,⟨(R u45 Z2305 45),Z6858,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3042,Z7745,Z3042,Z3042⟩⟩,⟨⟨Z894,(R (R Z4555 u38 38) u102 102),Z894,Z894⟩,⟨(R (R (R Z1628 u24 24) u28 28) u64 64),(R (R Z5812 u38 38) u102 102),(R (R (R Z1628 u24 24) u28 28) u64 64),(R (R (R Z1628 u24 24) u28 28) u64 64)⟩,⟨(R u49 Z2528 49),Z7029,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3326⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3651,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1114,(R (R (R Z4870 u38 38) u72 72) u102 102),Z1114,Z1114⟩,⟨Z1862,(R Z6496 u28 28),Z1862,Z1862⟩,⟨(R Z2757 u38 38),Z7362,(R Z2757 u38 38),(R Z2757 u38 38)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z3939 u38 38) u102 102),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1327,Z5426,Z1327,Z1327⟩,⟨(R u106 Z2185 106),Z6746,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u88 Z2882 88),(R Z7586 u28 28),(R u88 Z2882 88),(R u88 Z2882 88)⟩⟩,⟨⟨(R u106 Z505 106),Z4399,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R u29 Z1474 29),(R (R (R Z5654 u38 38) u96 96) u102 102),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 (R u106 Z2356 106) 109),(R Z6880 u64 64),(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,⟨(R (R u60 (R Z3078 u28 28) 60) u64 64),Z7774,(R (R u60 (R Z3078 u28 28) 60) u64 64),(R (R u60 (R Z3078 u28 28) 60) u64 64)⟩⟩,⟨⟨Z932,(R (R Z4614 u38 38) u102 102),Z932,Z932⟩,⟨(R (R Z1734 u38 38) u42 42),(R Z5988 u28 28),(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨Z2575,(R Z7120 u28 28),Z2575,Z2575⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3762,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1138,Z5114,Z1138,Z1138⟩,⟨(R u103 Z2010 103),Z6552,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2791,Z7499,Z2791,Z2791⟩⟩,⟨⟨Z281,(R Z4032 u72 72),Z281,Z281⟩,⟨Z1352,(R (R Z5476 u38 38) u102 102),Z1352,Z1352⟩,⟨Z2225,Z6800,Z2225,Z2225⟩,⟨Z2942,(R Z7699 u28 28),Z2942,Z2942⟩⟩,⟨⟨(R u12 Z574 12),Z4452,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨Z1500,Z5701,Z1500,Z1500⟩,⟨(R u80 Z2477 80),Z6953,(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3205,(R Z7802 u64 64),Z3205,Z3205⟩⟩,⟨⟨Z982,Z4695,Z982,Z982⟩,⟨(R u103 Z1796 103),(R Z6057 u28 28),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2613 113),(R Z7157 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3455⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3820,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u88 Z1180 88),Z5182,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨(R (R Z2051 u38 38) u39 39),Z6616,(R (R Z2051 u38 38) u39 39),(R (R Z2051 u38 38) u39 39)⟩,⟨Z2822,Z7527,Z2822,Z2822⟩⟩,⟨⟨(R u103 Z342 103),Z4186,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R Z1385 u28 28),(R Z5537 u96 96),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u12 Z2260 12),(R (R Z6838 u28 28) u64 64),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R u106 Z2992 106),(R Z7721 u28 28),(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩,⟨⟨(R Z722 u77 77),(R (R (R Z4517 u38 38) u96 96) u102 102),(R Z722 u77 77),(R Z722 u77 77)⟩,⟨(R u93 Z1536 93),(R (R Z5755 u38 38) u102 102),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2511 113),Z6994,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R Z3263 u111 111),(R Z7826 u64 64),(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨(R u88 Z1020 88),(R Z4793 u72 72),(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨Z1825,Z6200,Z1825,Z1825⟩,⟨Z2660,(R Z7214 u64 64),Z2660,Z2660⟩,Z3528⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3618,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u29 Z1051 29),(R Z4839 u72 72),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1850,(R Z6400 u64 64),Z1850,Z1850⟩,⟨(R u113 Z2719 113),(R Z7309 u28 28),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z164,Z3875,Z164,Z164⟩,⟨(R u29 Z1267 29),Z5380,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u106 Z2171 106),Z6704,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z2868,Z7548,Z2868,Z2868⟩⟩,⟨⟨Z459,Z4346,Z459,Z459⟩,⟨Z1441,Z5612,Z1441,Z1441⟩,⟨(R u45 Z2312 45),Z6863,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3046 u124 124),Z7751,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨Z907,Z4584,Z907,Z907⟩,⟨(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64),Z5856,(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64)⟩,⟨(R u49 Z2532 49),Z7054,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3335⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3690,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u88 Z1122 88),(R (R (R Z4875 u38 38) u72 72) u102 102),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1866,(R Z6512 u28 28),Z1866,Z1866⟩,⟨Z2771,Z7372,Z2771,Z2771⟩⟩,⟨⟨(R u65 Z233 65),(R Z4003 u72 72),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1335,(R (R Z5445 u38 38) u102 102),Z1335,Z1335⟩,⟨Z2189,Z6756,Z2189,Z2189⟩,⟨(R u88 Z2886 88),Z7607,(R u88 Z2886 88),(R u88 Z2886 88)⟩⟩,⟨⟨(R u12 Z520 12),Z4418,(R u12 Z520 12),(R u12 Z520 12)⟩,⟨(R u29 Z1483 29),(R (R Z5663 u38 38) u102 102),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 (R u106 Z2362 106) 109),(R Z6890 u28 28),(R u109 (R u106 Z2362 106) 109),(R u109 (R u106 Z2362 106) 109)⟩,⟨(R u45 (R u29 Z3124 29) 45),Z7780,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨Z941,(R (R Z4618 u38 38) u102 102),Z941,Z941⟩,⟨(R u106 Z1752 106),Z6004,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u49 Z2579 49),(R Z7126 u28 28),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3395⟩⟩,⟨⟨⟨Z87,Z3767,Z87,Z87⟩,⟨Z1161,(R (R Z5129 u38 38) u102 102),Z1161,Z1161⟩,⟨(R u103 Z2019 103),(R Z6568 u64 64),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R Z2808 u39 39),(R Z7514 u28 28),(R Z2808 u39 39),(R Z2808 u39 39)⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z4130,(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨Z1356,Z5494,Z1356,Z1356⟩,⟨Z2235,Z6810,Z2235,Z2235⟩,⟨Z2953,(R Z7706 u28 28),Z2953,Z2953⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u28 28),(R Z4470 u96 96),(R (R (R u12 Z591 12) u16 16) u28 28),(R (R (R u12 Z591 12) u16 16) u28 28)⟩,⟨(R u29 Z1504 29),(R Z5716 u96 96),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u80 Z2481 80),(R Z6958 u64 64),(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3211,Z7808,Z3211,Z3211⟩⟩,⟨⟨Z986,Z4706,Z986,Z986⟩,⟨Z1800,Z6080,Z1800,Z1800⟩,⟨(R u113 Z2617 113),Z7174,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3826,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1193,Z5328,Z1193,Z1193⟩,⟨(R u103 Z2062 103),Z6632,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R u103 Z2829 103),Z7531,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z354,Z4276,Z354,Z354⟩,⟨Z1391,Z5549,Z1391,Z1391⟩,⟨(R u106 Z2270 106),Z6842,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R u60 Z3002 60),(R Z7728 u28 28),(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩,⟨⟨(R (R u79 (R Z776 u77 77) 79) u111 111),(R Z4531 u96 96),(R (R u79 (R Z776 u77 77) 79) u111 111),(R (R u79 (R Z776 u77 77) 79) u111 111)⟩,⟨(R u29 Z1555 29),(R (R Z5760 u38 38) u102 102),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2515 113),Z7003,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3304,Z7833,Z3304,Z3304⟩⟩,⟨⟨Z1024,(R (R Z4802 u72 72) u96 96),Z1024,Z1024⟩,⟨Z1829,Z6216,Z1829,Z1829⟩,⟨Z2667,(R (R Z7247 u28 28) u64 64),Z2667,Z2667⟩,Z3540⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3633,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u93 Z1076 93),(R (R (R (R Z4850 u38 38) u72 72) u96 96) u102 102),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1854,Z6420,Z1854,Z1854⟩,⟨Z2734,Z7314,Z2734,Z2734⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3880,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨(R u93 Z1287 93),(R (R Z5386 u38 38) u102 102),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u106 Z2176 106),(R Z6720 u28 28),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u88 Z2873 88),Z7559,(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨(R u12 Z471 12),Z4366,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R (R (R Z1464 u76 76) u96 96) u124 124),(R (R Z5623 u38 38) u102 102),(R (R (R Z1464 u76 76) u96 96) u124 124),(R (R (R Z1464 u76 76) u96 96) u124 124)⟩,⟨(R u109 Z2322 109),(R Z6868 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3050 u124 124),(R Z7758 u64 64),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨Z923,(R (R Z4600 u38 38) u102 102),Z923,Z923⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5874,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2552 113),Z7086,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3351⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3722,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1128,(R Z4903 u72 72),Z1128,Z1128⟩,⟨Z1870,(R Z6525 u28 28),Z1870,Z1870⟩,⟨(R Z2781 u102 102),(R Z7490 u28 28),(R Z2781 u102 102),(R Z2781 u102 102)⟩⟩,⟨⟨Z250,(R (R (R Z4014 u38 38) u72 72) u102 102),Z250,Z250⟩,⟨Z1343,(R Z5459 u96 96),Z1343,Z1343⟩,⟨Z2209,Z6770,Z2209,Z2209⟩,⟨(R u49 Z2908 49),(R Z7622 u64 64),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4427 u96 96),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u93 Z1488 93),(R (R Z5674 u38 38) u102 102),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2394 45),Z6918,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7789,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z959,Z4679,Z959,Z959⟩,⟨(R Z1761 u102 102),Z6020,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u49 Z2589 49),Z7139,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3412⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3793,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1170 u24 24),(R Z5147 u96 96),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R (R u103 Z2027 103) u111 111),Z6584,(R (R u103 Z2027 103) u111 111),(R (R u103 Z2027 103) u111 111)⟩,⟨(R Z2813 u39 39),(R Z7518 u28 28),(R Z2813 u39 39),(R Z2813 u39 39)⟩⟩,⟨⟨Z303,(R Z4146 u96 96),Z303,Z303⟩,⟨Z1360,Z5511,Z1360,Z1360⟩,⟨(R Z2240 u111 111),(R Z6817 u64 64),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z2964,(R Z7710 u28 28),Z2964,Z2964⟩⟩,⟨⟨Z671,Z4495,Z671,Z671⟩,⟨(R u29 Z1508 29),(R (R (R Z5723 u38 38) u96 96) u102 102),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2493 49),(R Z6982 u28 28),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨(R Z3234 u64 64),(R Z7817 u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z993,Z4730,Z993,Z993⟩,⟨Z1815,Z6120,Z1815,Z1815⟩,⟨(R u60 Z2637 60),(R Z7204 u28 28),(R u60 Z2637 60),(R u60 Z2637 60)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3835,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u88 Z1234 88),Z5342,(R u88 Z1234 88),(R u88 Z1234 88)⟩,⟨Z2083,(R Z6652 u64 64),Z2083,Z2083⟩,⟨(R u103 Z2833 103),Z7536,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z4292,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1395,(R (R Z5555 u38 38) u102 102),Z1395,Z1395⟩,⟨(R u45 Z2297 45),Z6849,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u60 Z3006 60),(R (R Z7732 u28 28) u64 64),(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4538 u96 96),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1568 29),Z5788,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2519 113),Z7014,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R Z3314 u96 96),Z7844,(R Z3314 u96 96),(R Z3314 u96 96)⟩⟩,⟨⟨(R u88 Z1028 88),(R Z4811 u72 72),(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z1833,Z6272,Z1833,Z1833⟩,⟨(R Z2676 u124 124),Z7259,(R Z2676 u124 124),(R Z2676 u124 124)⟩,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3591,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u88 Z1033 88),(R Z4825 u72 72),(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨Z1838,Z6368,Z1838,Z1838⟩,⟨Z2681,(R Z7277 u64 64),Z2681,Z2681⟩⟩,⟨⟨(R u12 Z149 12),Z3860,(R u12 Z149 12),(R u12 Z149 12)⟩,⟨(R (R u88 (R Z1252 u72 72) 88) u96 96),(R Z5363 u96 96),(R (R u88 (R Z1252 u72 72) 88) u96 96),(R (R u88 (R Z1252 u72 72) 88) u96 96)⟩,⟨(R u109 Z2121 109),(R Z6672 u64 64),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2846,Z7541,Z2846,Z2846⟩⟩,⟨⟨(R u1 Z414 1),Z4310,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1406,Z5579,Z1406,Z1406⟩,⟨(R u45 Z2302 45),(R Z6855 u64 64),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3037,Z7741,Z3037,Z3037⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4550 u96 96),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1594 93),(R (R Z5807 u38 38) u102 102),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2525 49),Z7020,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3319⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3644,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1091,(R (R Z4858 u72 72) u96 96),Z1091,Z1091⟩,⟨Z1859,Z6440,Z1859,Z1859⟩,⟨Z2752,(R Z7345 u28 28),Z2752,Z2752⟩⟩,⟨⟨(R u1 Z195 1),Z3885,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1315,Z5410,Z1315,Z1315⟩,⟨(R u106 Z2182 106),(R Z6730 u64 64),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u88 Z2879 88),(R Z7582 u28 28),(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨Z502,(R (R Z4387 u38 38) u102 102),Z502,Z502⟩,⟨(R u29 Z1471 29),Z5646,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2332 45),Z6875,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u60 Z3066 60),Z7770,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z929,(R (R Z4607 u38 38) u102 102),Z929,Z929⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5968,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2557 113),Z7092,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3370⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3759,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u88 Z1135 88),Z5087,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨(R u103 Z2006 103),Z6540,(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨(R Z2786 u102 102),Z7495,(R Z2786 u102 102),(R Z2786 u102 102)⟩⟩,⟨⟨Z268,(R Z4028 u72 72),Z268,Z268⟩,⟨Z1348,Z5468,Z1348,Z1348⟩,⟨Z2217,(R Z6795 u28 28),Z2217,Z2217⟩,⟨(R u113 Z2933 113),(R Z7691 u28 28),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z562 u76 76),Z4447,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1495 93),Z5693,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R (R Z2461 u16 16) u64 64),Z6950,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨(R Z3182 u64 64),Z7799,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z970,Z4691,Z970,Z970⟩,⟨(R Z1788 u39 39),Z6036,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2604 113),Z7152,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3437⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3810,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u88 Z1177 88),(R (R Z5161 u38 38) u102 102),(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z2048,Z6604,Z2048,Z2048⟩,⟨(R u103 Z2819 103),Z7523,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R (R Z326 u15 15) u39 39),Z4167,(R (R Z326 u15 15) u39 39),(R (R Z326 u15 15) u39 39)⟩,⟨(R Z1382 u28 28),Z5527,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u60 Z2250 60),(R Z6833 u28 28),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R u106 Z2989 106),(R Z7716 u28 28),(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩,⟨⟨(R u80 Z709 80),Z4510,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u93 Z1533 93),(R Z5745 u96 96),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2508 113),(R Z6989 u28 28),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3255,(R Z7822 u64 64),Z3255,Z3255⟩⟩,⟨⟨(R (R Z1015 u24 24) u28 28),(R (R Z4788 u72 72) u96 96),(R (R Z1015 u24 24) u28 28),(R (R Z1015 u24 24) u28 28)⟩,⟨Z1822,Z6184,Z1822,Z1822⟩,⟨(R u60 Z2646 60),Z7209,(R u60 Z2646 60),(R u60 Z2646 60)⟩,Z3510⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3615,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1042,(R Z4833 u72 72),Z1042,Z1042⟩,⟨Z1847,Z6388,Z1847,Z1847⟩,⟨(R u113 Z2708 113),(R Z7289 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u12 Z159 12),Z3866,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨(R u29 Z1260 29),Z5376,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u106 Z2165 106),Z6692,(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨(R (R Z2865 u24 24) u64 64),(R Z7545 u64 64),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4334 u38 38) u102 102),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1410,(R Z5603 u96 96),Z1410,Z1410⟩,⟨(R u45 Z2306 45),Z6860,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3043,(R Z7747 u64 64),Z3043,Z3043⟩⟩,⟨⟨Z904,(R (R Z4556 u38 38) u102 102),Z904,Z904⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R Z5813 u38 38) u102 102),(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u49 Z2529 49),(R Z7033 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3327⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3654,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1116 u24 24),(R (R (R Z4871 u38 38) u72 72) u102 102),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1863,(R Z6500 u28 28),Z1863,Z1863⟩,⟨Z2762,Z7364,Z2762,Z2762⟩⟩,⟨⟨(R u65 Z226 65),(R Z3980 u72 72),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1329 u28 28),(R (R Z5434 u38 38) u102 102),(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨(R u106 Z2186 106),(R Z6747 u64 64),(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨Z2883,(R (R Z7587 u28 28) u64 64),Z2883,Z2883⟩⟩,⟨⟨(R Z506 u76 76),Z4402,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u29 Z1475 29),(R Z5657 u96 96),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2358 109),(R Z6882 u64 64),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3105,(R Z7775 u64 64),Z3105,Z3105⟩⟩,⟨⟨Z933,(R (R Z4615 u38 38) u102 102),Z933,Z933⟩,⟨(R Z1735 u38 38),Z5992,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u49 Z2576 49),(R Z7121 u28 28),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3384⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3763,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1140,(R (R Z5118 u38 38) u102 102),Z1140,Z1140⟩,⟨(R u103 Z2013 103),Z6556,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2792,(R Z7500 u64 64),Z2792,Z2792⟩⟩,⟨⟨Z290,(R Z4043 u72 72),Z290,Z290⟩,⟨Z1353,(R (R Z5477 u38 38) u102 102),Z1353,Z1353⟩,⟨Z2229,Z6801,Z2229,Z2229⟩,⟨Z2946,(R Z7703 u28 28),Z2946,Z2946⟩⟩,⟨⟨(R u12 Z580 12),Z4462,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u29 Z1501 29),Z5707,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2478,Z6955,Z2478,Z2478⟩,⟨Z3207,Z7803,Z3207,Z3207⟩⟩,⟨⟨Z983,Z4702,Z983,Z983⟩,⟨(R u103 Z1797 103),(R Z6060 u28 28),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2614 113),Z7158,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3821,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u88 Z1181 88),Z5192,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R (R Z2052 u38 38) u39 39),Z6620,(R (R Z2052 u38 38) u39 39),(R (R Z2052 u38 38) u39 39)⟩,⟨(R u103 Z2823 103),Z7528,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u79 Z343 79),Z4188,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1388,(R Z5541 u96 96),Z1388,Z1388⟩,⟨(R u60 (R u12 Z2261 12) 60),Z6839,(R u60 (R u12 Z2261 12) 60),(R u60 (R u12 Z2261 12) 60)⟩,⟨(R Z2994 u124 124),(R (R Z7722 u28 28) u64 64),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u80 (R u79 Z755 79) 80),(R (R (R Z4518 u38 38) u96 96) u102 102),(R u80 (R u79 Z755 79) 80),(R u80 (R u79 Z755 79) 80)⟩,⟨(R Z1552 u96 96),(R (R Z5756 u38 38) u102 102),(R Z1552 u96 96),(R Z1552 u96 96)⟩,⟨(R u113 Z2512 113),Z6995,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3292,(R Z7829 u64 64),Z3292,Z3292⟩⟩,⟨⟨(R u88 Z1021 88),(R Z4794 u72 72),(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨Z1826,Z6204,Z1826,Z1826⟩,⟨Z2661,(R Z7226 u64 64),Z2661,Z2661⟩,Z3531⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3619,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u29 Z1056 29),(R (R (R Z4840 u38 38) u72 72) u102 102),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1851,(R Z6408 u28 28),Z1851,Z1851⟩,⟨(R u113 Z2720 113),Z7310,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z177,Z3876,Z177,Z177⟩,⟨Z1278,Z5381,Z1278,Z1278⟩,⟨(R u106 Z2173 106),(R Z6708 u64 64),(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u88 Z2870 88),(R Z7551 u64 64),(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨(R u12 Z460 12),Z4347,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨(R (R Z1460 u76 76) u96 96),(R (R Z5619 u38 38) u102 102),(R (R Z1460 u76 76) u96 96),(R (R Z1460 u76 76) u96 96)⟩,⟨(R u109 Z2314 109),Z6864,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3047 u124 124),(R Z7753 u64 64),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z908,Z4587,Z908,Z908⟩,⟨Z1659,Z5864,Z1659,Z1659⟩,⟨(R u113 Z2549 113),Z7082,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3337⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3691,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u88 Z1124 88),(R Z4892 u72 72),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1867,(R Z6516 u28 28),Z1867,Z1867⟩,⟨Z2773,Z7375,Z2773,Z2773⟩⟩,⟨⟨(R Z244 u77 77),(R (R Z4006 u72 72) u96 96),(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1336,Z5449,Z1336,Z1336⟩,⟨Z2197,Z6757,Z2197,Z2197⟩,⟨Z2887,(R Z7611 u64 64),Z2887,Z2887⟩⟩,⟨⟨(R u12 Z521 12),Z4422,(R u12 Z521 12),(R u12 Z521 12)⟩,⟨(R u93 Z1484 93),Z5667,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2365 109),Z6894,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R Z7781 u64 64),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨Z953,(R (R Z4619 u38 38) u102 102),Z953,Z953⟩,⟨(R u106 Z1753 106),Z6008,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u49 Z2586 49),(R (R Z7127 u28 28) u64 64),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3397⟩⟩,⟨⟨⟨Z88,Z3769,Z88,Z88⟩,⟨Z1165,Z5132,Z1165,Z1165⟩,⟨(R u103 Z2022 103),Z6572,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2809,(R Z7515 u28 28),Z2809,Z2809⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),Z4134,(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,⟨Z1357,Z5499,Z1357,Z1357⟩,⟨(R Z2236 u111 111),Z6811,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u60 Z2957 60),(R Z7707 u28 28),(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4478 u38 38) u102 102),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1505 29),(R (R (R Z5719 u38 38) u96 96) u102 102),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R Z2482 u111 111),(R Z6960 u28 28),(R Z2482 u111 111),(R Z2482 u111 111)⟩,⟨Z3229,Z7809,Z3229,Z3229⟩⟩,⟨⟨Z988,Z4707,Z988,Z988⟩,⟨(R u103 Z1808 103),Z6084,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2626,(R Z7177 u28 28),Z2626,Z2626⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3828,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1200,Z5330,Z1200,Z1200⟩,⟨(R u103 Z2064 103),Z6636,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R u103 Z2830 103),Z7532,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z357,(R (R Z4277 u38 38) u102 102),Z357,Z357⟩,⟨Z1392,Z5550,Z1392,Z1392⟩,⟨Z2273,Z6843,Z2273,Z2273⟩,⟨(R u60 Z3003 60),(R (R Z7729 u28 28) u64 64),(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨(R u80 (R u79 Z807 79) 80),(R Z4534 u96 96),(R u80 (R u79 Z807 79) 80),(R u80 (R u79 Z807 79) 80)⟩,⟨(R u29 Z1557 29),Z5781,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2516 113),(R Z7008 u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R Z3311 u124 124),Z7834,(R Z3311 u124 124),(R Z3311 u124 124)⟩⟩,⟨⟨Z1025,(R (R (R Z4804 u38 38) u72 72) u102 102),Z1025,Z1025⟩,⟨Z1830,Z6228,Z1830,Z1830⟩,⟨Z2670,Z7251,Z2670,Z2670⟩,Z3561⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3635,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u93 Z1077 93),(R (R Z4853 u72 72) u96 96),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1855,Z6424,Z1855,Z1855⟩,⟨Z2736,Z7316,Z2736,Z2736⟩⟩,⟨⟨(R Z190 u72 72),Z3881,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u93 Z1292 93),(R (R Z5388 u38 38) u102 102),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u106 Z2177 106),Z6723,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z2874,Z7561,Z2874,Z2874⟩⟩,⟨⟨(R Z484 u42 42),Z4374,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨(R (R (R Z1465 u76 76) u96 96) u124 124),(R (R Z5624 u38 38) u102 102),(R (R (R Z1465 u76 76) u96 96) u124 124),(R (R (R Z1465 u76 76) u96 96) u124 124)⟩,⟨(R u109 Z2323 109),Z6869,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3051,Z7761,Z3051,Z3051⟩⟩,⟨⟨Z924,(R (R Z4602 u38 38) u102 102),Z924,Z924⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5938,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2553 113),Z7087,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3352⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3724,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1131,(R Z5077 u96 96),Z1131,Z1131⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z6528 u28 28),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2782,Z7491,Z2782,Z2782⟩⟩,⟨⟨Z255,(R (R (R Z4015 u38 38) u72 72) u102 102),Z255,Z255⟩,⟨Z1344,(R Z5460 u96 96),Z1344,Z1344⟩,⟨Z2210,Z6771,Z2210,Z2210⟩,⟨Z2916,Z7625,Z2916,Z2916⟩⟩,⟨⟨Z554,(R (R Z4434 u38 38) u102 102),Z554,Z554⟩,⟨(R u93 Z1489 93),(R (R Z5675 u38 38) u102 102),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2435,(R Z6921 u28 28),Z2435,Z2435⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7790 u64 64),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z960,Z4680,Z960,Z960⟩,⟨Z1765,Z6024,Z1765,Z1765⟩,⟨(R u49 Z2590 49),Z7145,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3418⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3794,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1171 u24 24),(R (R Z5148 u38 38) u102 102),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R (R u103 Z2028 103) u111 111),Z6588,(R (R u103 Z2028 103) u111 111),(R (R u103 Z2028 103) u111 111)⟩,⟨Z2815,(R Z7519 u28 28),Z2815,Z2815⟩⟩,⟨⟨(R Z321 u15 15),Z4152,(R Z321 u15 15),(R Z321 u15 15)⟩,⟨Z1374,(R (R Z5512 u38 38) u102 102),Z1374,Z1374⟩,⟨(R Z2241 u111 111),(R Z6829 u28 28),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R Z2971 u42 42),(R (R Z7711 u28 28) u64 64),(R Z2971 u42 42),(R Z2971 u42 42)⟩⟩,⟨⟨(R Z692 u16 16),Z4498,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1509 29),(R (R (R Z5724 u38 38) u96 96) u102 102),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2494 49),(R Z6983 u28 28),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨(R Z3235 u64 64),Z7818,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z999,Z4731,Z999,Z999⟩,⟨Z1818,(R Z6128 u28 28),Z1818,Z1818⟩,⟨(R u60 Z2639 60),Z7205,(R u60 Z2639 60),(R u60 Z2639 60)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3848,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u88 Z1240 88),Z5353,(R u88 Z1240 88),(R u88 Z1240 88)⟩,⟨(R u45 Z2096 45),Z6656,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨Z2835,Z7537,Z2835,Z2835⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4294,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1396,(R (R Z5557 u38 38) u102 102),Z1396,Z1396⟩,⟨(R u45 Z2298 45),Z6850,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u60 Z3007 60),Z7733,(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4539 u96 96),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1590 93),(R (R Z5802 u38 38) u102 102),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2521 113),(R Z7015 u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R (R Z3315 u96 96) u124 124),Z7846,(R (R Z3315 u96 96) u124 124),(R (R Z3315 u96 96) u124 124)⟩⟩,⟨⟨Z1029,(R (R Z4815 u72 72) u96 96),Z1029,Z1029⟩,⟨Z1834,(R Z6292 u64 64),Z1834,Z1834⟩,⟨Z2677,(R Z7264 u64 64),Z2677,Z2677⟩,Z3575⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32579 ok32579)
