import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s36463 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244397) (lf 5534689831825006821388) (lf 57349)) (node (lf 783718705347707014) (lf 139654084452478) (lf 1062968266563715152) (lf 783718705347707014)) (node (lf 118760746287240) (lf 9371864818334892130348) (lf 118760746287240) (lf 118760746287240)) (node (lf 13429720636300764741676) (lf 1130533258372415502) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 1122313) (lf 774706001822973982) (lf 1098956382189256718) (lf 1122313)) (node (lf 1071961176664260774) (lf 7896071240443822080028) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 12544308438262711205956) (lf 9298023803242437673012) (lf 12544308438262711205956) (lf 12544308438262711205956)) (node (lf 16443547829) (lf 90170355744804) (lf 16443547829) (lf 16443547829))) (node (node (lf 10134659219) (lf 131952939393068) (lf 828744801788035094) (lf 10134659219)) (node (lf 516147) (lf 900806791724974110) (lf 516147) (lf 516147)) (node (lf 1827019) (lf 9298167925027583557696) (lf 1827019) (lf 1827019)) (node (lf 3219847) (lf 1130534360702631992) (lf 3219847) (lf 3219847))) (node (node (lf 1286173) (lf 963875879145463872) (lf 7305793449980110340134) (lf 1286173)) (node (lf 11806208975238779568176) (lf 963875884648546368) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1876131) (lf 1130522262853320712) (lf 1876131) (lf 1876131)) (node (lf 3506487) (lf 1130538762238869612) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1204363) (lf 3219847) (lf 891789696731316236) (lf 1204363)) (node (lf 3154485291) (lf 9297870667660967264284) (lf 3154485291) (lf 3154485291)) (node (lf 59928551661581) (lf 1080962878292787246) (lf 59928551661581) (lf 59928551661581)) (node (lf 130307497500845) (lf 828743703551475732) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 7453250302387237781643) (lf 963857187447791646) (lf 738671705970737172) (lf 7453250302387237781643)) (node (lf 64324987412517) (lf 8265105201110486532124) (lf 64324987412517) (lf 64324987412517)) (node (lf 119311441748167) (lf 9298167918430513791028) (lf 119311441748167) (lf 119311441748167)) (node (lf 17114783975) (lf 1130504672680280102) (lf 17114783975) (lf 17114783975))) (node (node (lf 99516339626117) (lf 1008901984982138926) (lf 1062931982679932950) (lf 99516339626117)) (node (lf 2056371) (lf 8265042151815214858270) (lf 2056371) (lf 2056371)) (node (lf 761885) (lf 9372081006510169096264) (lf 761885) (lf 761885)) (node (lf 3162383) (lf 1130534361507938372) (lf 3162383) (lf 3162383))) (node (node (lf 14966579351) (lf 918844280247222339) (lf 108857020432432) (lf 14966579351)) (node (lf 112713432342661) (lf 131955758006358) (lf 112713432342661) (lf 112713432342661)) (node (lf 7315693637) (lf 698140415009931276) (lf 7315693637) (lf 7315693637)) (node (lf 3342661) (lf 6789077433839769534472) (lf 3342661) (lf 3342661)))) (node (node (node (lf 9463472261) (lf 107213659275292) (lf 1107962482066784268) (lf 9463472261)) (node (lf 90673421238059478307651620) (lf 7527046286976412385308) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 8707854107422429315212) (lf 9298023799943902789678) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 140203907735727) (lf 137998642249748) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 13758472325) (lf 95668787241006) (lf 9076626827968315326484) (lf 13758472325)) (node (lf 103915996881045) (lf 918826693564137502) (lf 103915996881045) (lf 103915996881045)) (node (lf 6510288983) (lf 1144024264971190326) (lf 6510288983) (lf 6510288983)) (node (lf 1040507) (lf 1130538757541249062) (lf 1040507) (lf 1040507))) (node (node (lf 30238650327059) (lf 1008905279020490804) (lf 882795691481890852) (lf 30238650327059)) (node (lf 12953559221) (lf 1144046257351671838) (lf 12953559221) (lf 12953559221)) (node (lf 8523603999) (lf 9372081014206750490710) (lf 8523603999) (lf 8523603999)) (node (lf 3359007) (lf 138003205521488) (lf 3359007) (lf 3359007))) (node (node (lf 1351843) (lf 963882483530252364) (lf 101162049732664) (lf 1351843)) (node (lf 14430036103) (lf 810742494550982700) (lf 14430036103) (lf 14430036103)) (node (lf 7047274535) (lf 1130522263121756172) (lf 7047274535) (lf 7047274535)) (node (lf 3375445) (lf 7305739390291907379208) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1543626759) (lf 963859940924637212) (lf 7969732108252646506510) (lf 1543626759)) (node (lf 61026184060967) (lf 7527082315773431414812) (lf 61026184060967) (lf 61026184060967)) (node (lf 1513262256791060552) (lf 9371954891426951331886) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 7986913395) (lf 1130512368188047382) (lf 7986913395) (lf 7986913395))) (node (node (lf 1215997190170861574) (lf 139649252352126) (lf 738672805482364950) (lf 1215997190170861574)) (node (lf 93696104730989123407855654) (lf 7379481342685233922078) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1007709) (lf 7527172407557188288576) (lf 1007709) (lf 1007709)) (node (lf 8523800687) (lf 138004682096688) (lf 8523800687) (lf 8523800687))) (node (node (lf 3825377289) (lf 123156241842230) (lf 891802891542118436) (lf 3825377289)) (node (lf 4228309039) (lf 864790095776448564) (lf 4228309039) (lf 4228309039)) (node (lf 15101321433) (lf 1130485978969063432) (lf 15101321433) (lf 15101321433)) (node (lf 3375405) (lf 1130538760896692312) (lf 3375405) (lf 3375405))) (node (node (lf 99517413499013) (lf 1144031964036055126) (lf 8707836088069808390212) (lf 99517413499013)) (node (lf 57730333745221) (lf 7527136367765052981292) (lf 57730333745221) (lf 57730333745221)) (node (lf 1621353597059760200) (lf 738668412469018638) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3318163) (lf 9076689871766028861448) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 90119) (lf 3285391) (lf 666609716033650700) (lf 90119)) (node (lf 1035923583015338118) (lf 1144052856904466556) (lf 134148204068944) (lf 1035923583015338118)) (node (lf 15772262603) (lf 9371909854331165917228) (lf 15772262603) (lf 15772262603)) (node (lf 132507057873069) (lf 1130538755930636302) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 13490004103) (lf 89620801306654) (lf 6051207677487115059220) (lf 13490004103)) (node (lf 35737416622125) (lf 9371810766343270563868) (lf 35737416622125) (lf 35737416622125)) (node (lf 12544308438262308438036) (lf 1080973873811882036) (lf 12544308438262308438036) (lf 12544308438262308438036)) (node (lf 69826975260759) (lf 1130512369127571492) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 14161207443) (lf 1135014320024813612) (lf 7305793441184017317910) (lf 14161207443)) (node (lf 94905178124558540946620442) (lf 131951998976030) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 2056403) (lf 9372081002112122585152) (lf 2056403) (lf 2056403)) (node (lf 3326211) (lf 1130538758749208632) (lf 3326211) (lf 3326211))) (node (node (lf 10478164998020038606860) (lf 1008913531800387648) (lf 891803991053746214) (lf 10478164998020038606860)) (node (lf 565315) (lf 1144019869743693888) (lf 565315) (lf 565315)) (node (lf 1892515) (lf 1130533257969762312) (lf 1892515) (lf 1892515)) (node (lf 3473723) (lf 630578721601978376) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1597587) (lf 3506557) (lf 8707691942095406694412) (lf 1597587)) (node (lf 11611234443) (lf 900812294920405020) (lf 11611234443) (lf 11611234443)) (node (lf 100344827939109294114947084) (lf 900815587817996334) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 8855504637150434525356) (lf 1130511268542185492) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 42333143932933) (lf 1008913529518686238) (lf 738671709728833556) (lf 42333143932933)) (node (lf 64324987297813) (lf 1080987066340999196) (lf 64324987297813) (lf 64324987297813)) (node (lf 135804250415255) (lf 9372080995515052818484) (lf 135804250415255) (lf 135804250415255)) (node (lf 1144050111280365782) (lf 1130512369261789222) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 98966046916740) (lf 1144009973803499566) (lf 1062931982680129558) (lf 98966046916740)) (node (lf 9224227824150015983770) (lf 7896125284738862252062) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 15101305037) (lf 9371909871923351961676) (lf 15101305037) (lf 15101305037)) (node (lf 3326223) (lf 108862053679174) (lf 3326223) (lf 3326223))) (node (node (lf 12953313437) (lf 1008916278633300040) (lf 6979977264) (lf 12953313437)) (node (lf 1026930679425286276) (lf 1135030262674980960) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 6778560549) (lf 1130494775330652172) (lf 6778560549) (lf 6778560549)) (node (lf 3260743) (lf 7969669054559328321544) (lf 3260743) (lf 3260743)))) (node (node (node (lf 10000375941) (lf 878297595318222876) (lf 666610813397794830) (lf 10000375941)) (node (lf 130303739076749) (lf 9297933718055750565916) (lf 130303739076749) (lf 130303739076749)) (node (lf 16040845511) (lf 1080973873409228846) (lf 16040845511) (lf 16040845511)) (node (lf 17114718439) (lf 1071941933398343700) (lf 17114718439) (lf 17114718439))) (node (node (lf 95118293049477) (lf 105564391891008) (lf 882786897804951572) (lf 95118293049477)) (node (lf 9002857885867424759972) (lf 1134999475678314526) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 5973401673) (lf 1135019264605519926) (lf 5973401673) (lf 5973401673)) (node (lf 2056427) (lf 107762541953072) (lf 2056427) (lf 2056427))) (node (node (lf 86871553228934) (lf 1135006070465912884) (lf 90166933192740) (lf 86871553228934)) (node (lf 12685058221) (lf 900814494748966956) (lf 12685058221) (lf 12685058221)) (node (lf 1827031) (lf 1144052859924365436) (lf 1827031) (lf 1827031)) (node (lf 3490079) (lf 138004547862608) (lf 3490079) (lf 3490079))) (node (node (lf 1351717) (lf 1135019267223158860) (lf 891820483728162884) (lf 1351717)) (node (lf 48933166964805) (lf 7896017206044386557996) (lf 48933166964805) (lf 48933166964805)) (node (lf 7986798663) (lf 1130533258238197772) (lf 7986798663) (lf 7986798663)) (node (lf 3490133) (lf 7305793433487435923464) (lf 3490133) (lf 3490133)))) (node (node (node (lf 4764917767) (lf 1008913529384468508) (lf 9002749776382260445198) (lf 4764917767)) (node (lf 61026049810471) (lf 9297969746852769595420) (lf 61026049810471) (lf 61026049810471)) (node (lf 1513262256791060552) (lf 864790088797044788) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 16577880275) (lf 972859991139221526) (lf 16577880275) (lf 16577880275))) (node (node (lf 11745353871) (lf 810742501865848876) (lf 738672809240461334) (lf 11745353871)) (node (lf 1515577) (lf 1080959578684112926) (lf 1515577) (lf 1515577)) (node (lf 778267) (lf 9298059838636526469184) (lf 778267) (lf 778267)) (node (lf 1148555360443547838) (lf 138005219033136) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 1261038683465875464) (lf 16106676278) (lf 972867685371740196) (lf 1261038683465875464)) (node (lf 8523341871) (lf 131953476304948) (lf 8523341871) (lf 8523341871)) (node (lf 876645) (lf 1130494775062216712) (lf 876645) (lf 876645)) (node (lf 3178801) (lf 138004682096744) (lf 3178801) (lf 3178801))) (node (node (lf 8412490009117514285188) (lf 131956428505155) (lf 9076861041537218084932) (lf 8412490009117514285188)) (node (lf 48933703852041) (lf 9298023798844391161900) (lf 48933703852041) (lf 48933703852041)) (node (lf 7449976939) (lf 1130504671069667342) (lf 7449976939) (lf 7449976939)) (node (lf 3514795) (lf 1098953083654373384) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1138821) (lf 3309941) (lf 738667307924226060) (lf 1138821)) (node (lf 101716168319113) (lf 6641539521041959993372) (lf 1108004263508639832) (lf 101716168319113)) (node (lf 44535388921925) (lf 1135039059036438572) (lf 44535388921925) (lf 44535388921925)) (node (lf 139104396091621) (lf 738675560972320788) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 13490266249) (lf 864777994370547742) (lf 7231799298206673846292) (lf 13490266249)) (node (lf 1466419) (lf 1080973872201269276) (lf 1466419) (lf 1466419)) (node (lf 48934106488855) (lf 1080976072835170356) (lf 48934106488855) (lf 48934106488855)) (node (lf 65427854778423) (lf 137999715794980) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 172051) (lf 810743601377476654) (lf 8707745990788493377558) (lf 172051)) (node (lf 1548443) (lf 7527136360068471586846) (lf 1548443) (lf 1548443)) (node (lf 9224371956932425629850) (lf 8265105225299742343240) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3547567) (lf 138001863278660) (lf 3547567) (lf 3547567))) (node (node (lf 12684861581) (lf 131954483134528) (lf 9076861025044543668262) (lf 12684861581)) (node (lf 1614019) (lf 131954818482248) (lf 1614019) (lf 1614019)) (node (lf 1990851) (lf 1130537656016338952) (lf 1990851) (lf 1990851)) (node (lf 3408193) (lf 666607514862911496) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1409359877) (lf 3408255) (lf 882782499758440460) (lf 1409359877)) (node (lf 1417261) (lf 131952670900252) (lf 1417261) (lf 1417261)) (node (lf 112713566560397) (lf 131953072717870) (lf 112713566560397) (lf 112713566560397)) (node (lf 1648378493627318318) (lf 81369229385748) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 9887797112474035109892) (lf 1134996726899245086) (lf 828743699055116308) (lf 9887797112474035109892)) (node (lf 93091568025198314593222676) (lf 1144046257217454108) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 135804116066455) (lf 1008911876090232886) (lf 135804116066455) (lf 135804116066455)) (node (lf 16443449529) (lf 91269867831334) (lf 16443449529) (lf 16443449529))) (node (node (lf 2080563219) (lf 864790095440904244) (lf 747687701318516772) (lf 2080563219)) (node (lf 4362575901) (lf 8265105202209998159902) (lf 4362575901) (lf 4362575901)) (node (lf 14832738461) (lf 1135039061183922252) (lf 14832738461) (lf 14832738461)) (node (lf 3490073) (lf 138001997692998) (lf 3490073) (lf 3490073))) (node (node (lf 15101075615) (lf 131954817695811) (lf 1108015258624950320) (lf 15101075615)) (node (lf 12027664485213765386246) (lf 1144052855092527228) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 16443547845) (lf 1130504670935449612) (lf 16443547845) (lf 16443547845)) (node (lf 3391821) (lf 7969732104954111623176) (lf 3391821) (lf 3391821)))) (node (node (node (lf 13221666949) (lf 107212853133340) (lf 6051207674188580175886) (lf 13221666949)) (node (lf 1062952877763674252) (lf 7379481341585722294300) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 130856783528134) (lf 1080976072432517166) (lf 130856783528134) (lf 130856783528134)) (node (lf 9372026984762366017710) (lf 1130494776001740822) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 7527046286980775231620) (lf 117659019796566) (lf 972858889278717972) (lf 7527046286980775231620)) (node (lf 9002857885867424645268) (lf 7084324430306089467934) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 6510288969) (lf 1135024762163740726) (lf 6510288969) (lf 6510288969)) (node (lf 114852565098911132447113276) (lf 10402529328) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 117658348609670) (lf 105557613084726) (lf 7305739405685070168100) (lf 117658348609670)) (node (lf 16980091053) (lf 95668786348078) (lf 16980091053) (lf 16980091053)) (node (lf 1826975) (lf 698134917183275016) (lf 1826975) (lf 1826975)) (node (lf 3227941) (lf 135250333057104) (lf 3227941) (lf 3227941))) (node (node (lf 10773348923200854310916) (lf 1144026468625399884) (lf 9002902928456405270596) (lf 10773348923200854310916)) (node (lf 57729796874311) (lf 9371756731943835041836) (lf 57729796874311) (lf 57729796874311)) (node (lf 16040911047) (lf 1130537656284774412) (lf 16040911047) (lf 16040911047)) (node (lf 3424599) (lf 8707745983091911983112) (lf 3424599) (lf 3424599)))) (node (node (node (lf 11208302727) (lf 1134996726765027356) (lf 828740403741523982) (lf 11208302727)) (node (lf 91277957943850287122169870) (lf 918820090991263772) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14430134419) (lf 131953475371060) (lf 14430134419) (lf 14430134419)) (node (lf 8389566517) (lf 1062934734277804054) (lf 8389566517) (lf 8389566517))) (node (node (lf 11745353871) (lf 878307491996762156) (lf 747680006884605974) (lf 11745353871)) (node (lf 4362543157) (lf 7379508364282998194206) (lf 4362543157) (lf 4362543157)) (node (lf 614427) (lf 1080976073640476736) (lf 614427) (lf 614427)) (node (lf 8523849793) (lf 101165472284728) (lf 8523849793) (lf 8523849793))) (node (node (lf 1261056277933621256) (lf 139648916504630) (lf 1098968476817162276) (lf 1261056277933621256)) (node (lf 17114341567) (lf 109962437656630) (lf 17114341567) (lf 17114341567)) (node (lf 843811) (lf 1130504670667014152) (lf 843811) (lf 843811)) (node (lf 3375413) (lf 138005219033192) (lf 3375413) (lf 3375413))) (node (node (lf 30239724199943) (lf 1135030264486920288) (lf 1098987168514834502) (lf 30239724199943)) (node (lf 110514274869385) (lf 8265042159511796252716) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040943819) (lf 1130512367651176462) (lf 16040943819) (lf 16040943819)) (node (lf 3342691) (lf 8781623031379431981064) (lf 3342691) (lf 3342691))))) (node (node (node (node (lf 1138823) (lf 3277175) (lf 738667310071709708) (lf 1138823)) (node (lf 828755251310133384) (lf 7526983236581629083676) (lf 9076897092324469669996) (lf 828755251310133384)) (node (lf 59928820162629) (lf 7084360467899201519662) (lf 59928820162629) (lf 59928820162629)) (node (lf 139104396091565) (lf 85222083657748) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 2885804043) (lf 900827138461597726) (lf 675621314945531924) (lf 2885804043)) (node (lf 16308936883) (lf 8265060165114212745244) (lf 16308936883) (lf 16308936883)) (node (lf 103366625961301253300994070) (lf 1080981570393391156) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 13798700558169410289718) (lf 1071946881670430756) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 172037) (lf 900815593925050414) (lf 891795196571336726) (lf 172037)) (node (lf 1564827) (lf 9298023791147809767454) (lf 1564827) (lf 1564827)) (node (lf 8389402717) (lf 9298167929425630068808) (lf 8389402717) (lf 8389402717)) (node (lf 3293449) (lf 138001863475268) (lf 3293449) (lf 3293449))) (node (node (lf 10551960982613777399830) (lf 1144019869408149568) (lf 891820483057057840) (lf 10551960982613777399830)) (node (lf 1613893) (lf 131955086917708) (lf 1613893) (lf 1613893)) (node (lf 7315726437) (lf 1130481581190922252) (lf 7315726437) (lf 7315726437)) (node (lf 3547567) (lf 666607517010395144) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2483134469) (lf 734173611149213724) (lf 76972793921548) (lf 2483134469)) (node (lf 59926672416805) (lf 6641602571436743295004) (lf 59926672416805) (lf 59926672416805)) (node (lf 1062970472097464516) (lf 7527136368864564609070) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 140203907735783) (lf 972858891627593748) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 11610988683) (lf 1144001175226966046) (lf 7305739396888977145876) (lf 11610988683)) (node (lf 103916265447573) (lf 810740302507048990) (lf 103916265447573) (lf 103916265447573)) (node (lf 9076770979996205891734) (lf 963880277192015926) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16510550200) (lf 1071947981182058534) (lf 16510550200) (lf 16510550200))) (node (node (lf 3691241495) (lf 918833290969448500) (lf 7969741127546529169444) (lf 3691241495)) (node (lf 8389107765) (lf 1080987066475216926) (lf 8389107765) (lf 8389107765)) (node (lf 8523620447) (lf 9298167937122211463254) (lf 8523620447) (lf 8523620447)) (node (lf 3440925) (lf 1130534361642156102) (lf 3440925) (lf 3440925))) (node (node (lf 1843393) (lf 1144024267454660680) (lf 882806689014251576) (lf 1843393)) (node (lf 14430052551) (lf 8264925065921484406828) (lf 14430052551) (lf 14430052551)) (node (lf 1892455) (lf 1130512367516958732) (lf 1892455) (lf 1892455)) (node (lf 3211601) (lf 747672311913824264) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1006706695) (lf 900805692213452828) (lf 6789140487533087719438) (lf 1006706695)) (node (lf 26941189349415) (lf 9371729701549977747484) (lf 26941189349415) (lf 26941189349415)) (node (lf 130856783495310) (lf 1080981569990737966) (lf 130856783495310) (lf 130856783495310)) (node (lf 16175186156) (lf 1130504671606538262) (lf 16175186156) (lf 16175186156))) (node (node (lf 9961448981879698046982) (lf 16107724968) (lf 8707836061681529323540) (lf 9961448981879698046982)) (node (lf 65424767508503) (lf 1080958479172468766) (lf 65424767508503) (lf 65424767508503)) (node (lf 15101272265) (lf 1144037459110920246) (lf 15101272265) (lf 15101272265)) (node (lf 1139548161054572732) (lf 10402725936) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 5972877333) (lf 112163272884278) (lf 7305793448880598712356) (lf 5972877333)) (node (lf 4362592311) (lf 1008901985317683246) (lf 4362592311) (lf 4362592311)) (node (lf 6510338129) (lf 698139315229851656) (lf 6510338129) (lf 6510338129)) (node (lf 3227943) (lf 1062968269717995608) (lf 3227943) (lf 3227943))) (node (node (lf 125905692598437) (lf 131955758227542) (lf 1062957271447371844) (lf 125905692598437)) (node (lf 57729259986953) (lf 131952938500140) (lf 57729259986953) (lf 57729259986953)) (node (lf 15503777959) (lf 698140415144149006) (lf 15503777959) (lf 15503777959)) (node (lf 3391835) (lf 7969885227341442498568) (lf 3391835) (lf 3391835)))) (node (node (node (lf 13355835527) (lf 1144000075715338268) (lf 882783599270068238) (lf 13355835527)) (node (lf 131403384971407) (lf 1134992876326273052) (lf 131403384971407) (lf 131403384971407)) (node (lf 7852466245) (lf 7527136372163099492404) (lf 7852466245) (lf 7852466245)) (node (lf 16443662517) (lf 1098963531296833558) (lf 16443662517) (lf 16443662517))) (node (node (lf 1155209) (lf 1008900880973791267) (lf 7231952421693516349462) (lf 1155209)) (node (lf 12953526441) (lf 1080962877219045406) (lf 12953526441) (lf 12953526441)) (node (lf 1810635) (lf 1080981571198697536) (lf 1810635) (lf 1810635)) (node (lf 211114554818624) (lf 101165472481336) (lf 211114554818624) (lf 211114554818624))) (node (node (lf 1286299) (lf 900827140743299136) (lf 1098968476817358884) (lf 1286299)) (node (lf 1144019871287591070) (lf 16107503670) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 1892581) (lf 1130512367248523272) (lf 1892581) (lf 1892581)) (node (lf 3522869) (lf 1130537662727225452) (lf 3522869) (lf 3522869))) (node (node (lf 10847144912192639614982) (lf 138554572562556) (lf 1098987168515031110) (lf 10847144912192639614982)) (node (lf 972888033719779464) (lf 7896125292435443646508) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 68726792478797) (lf 1130522263255973902) (lf 68726792478797) (lf 68726792478797)) (node (lf 3260777) (lf 1107960283043528712) (lf 3260777) (lf 3260777)))))) (node (node (node (node (node (lf 90117) (lf 3309933) (lf 6051198665889813790732) (lf 90117)) (node (lf 1035923583082487970) (lf 1144052852273938467) (lf 1071975465952673872) (lf 1035923583082487970)) (node (lf 1663051) (lf 8265105209906579554348) (lf 1663051) (lf 1663051)) (node (lf 13429788191944442740780) (lf 1071941932995690510) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 4899020807) (lf 783715955963707422) (lf 1107963581578215438) (lf 4899020807)) (node (lf 1071952929991475342) (lf 8265006121918684200988) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 12544200349672228290580) (lf 9371810779537410097204) (lf 12544200349672228290580) (lf 12544200349672228290580)) (node (lf 139104664461493) (lf 828752501791981604) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 12013707411) (lf 131952938606636) (lf 8707691947592964833302) (lf 12013707411)) (node (lf 516139) (lf 918821190502891550) (lf 516139) (lf 516139)) (node (lf 2056415) (lf 9371954901322555981888) (lf 2056415) (lf 2056415)) (node (lf 3227907) (lf 1098979474550980664) (lf 3227907) (lf 3227907))) (node (node (lf 10478020865789331144716) (lf 963877535526600768) (lf 882796791798988838) (lf 10478020865789331144716)) (node (lf 12953575609) (lf 1008911880922333248) (lf 12953575609) (lf 12953575609)) (node (lf 1925351) (lf 85221278810120) (lf 1925351) (lf 1925351)) (node (lf 3522871) (lf 1130537662861443182) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1335435) (lf 3391869) (lf 76971183046668) (lf 1335435)) (node (lf 3154468875) (lf 9371657643955939688476) (lf 3154468875) (lf 3154468875)) (node (lf 100344827939109294114947140) (lf 9297969756748374245422) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 139104127393965) (lf 1130504671472320532) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1155085) (lf 963877533244899358) (lf 6789140490831622602772) (lf 1155085)) (node (lf 31339638464533) (lf 1080981568782778396) (lf 31339638464533) (lf 31339638464533)) (node (lf 122610110881991) (lf 9371954894725486215220) (lf 122610110881991) (lf 122610110881991)) (node (lf 17114783959) (lf 882796796832153638) (lf 17114783959) (lf 17114783959))) (node (node (lf 810733704834072708) (lf 1008901980485607470) (lf 1071939182068891670) (lf 810733704834072708)) (node (lf 1400987) (lf 1080973872335487006) (lf 1400987) (lf 1400987)) (node (lf 8389369933) (lf 8265105227498765598796) (lf 8389369933) (lf 8389369933)) (node (lf 3211535) (lf 1098986071620747332) (lf 3211535) (lf 3211535))) (node (node (lf 12819095695) (lf 918844288233209928) (lf 108858631045168) (lf 12819095695)) (node (lf 1026932878649893058) (lf 1135024765116842070) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 7315693605) (lf 1130485979237498892) (lf 7315693605) (lf 7315693605)) (node (lf 3162439) (lf 7231799291609604079624) (lf 3162439) (lf 3162439)))) (node (node (node (lf 10000343173) (lf 774708756574732316) (lf 9076861010750892507148) (lf 10000343173)) (node (lf 90673421238059478307651596) (lf 7895981168451274506268) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1062970472097415308) (lf 9371810776238875213870) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 16175194287) (lf 1062934734143586324) (lf 16175194287) (lf 16175194287))) (node (node (lf 11611119757) (lf 107214062026798) (lf 7305793440084505690132) (lf 11611119757)) (node (lf 134702859460773) (lf 963862689837924382) (lf 134702859460773) (lf 134702859460773)) (node (lf 5973401673) (lf 963882476215304246) (lf 5973401673) (lf 5973401673)) (node (lf 2072827) (lf 101165472088112) (lf 2072827) (lf 2072827))) (node (node (lf 47832447049751) (lf 1008913530995081268) (lf 891802890870849572) (lf 47832447049751)) (node (lf 12953559213) (lf 9372080983420424912926) (lf 12953559213) (lf 12953559213)) (node (lf 15101321431) (lf 1135039062526099552) (lf 15101321431) (lf 15101321431)) (node (lf 3408159) (lf 10402725968) (lf 3408159) (lf 3408159))) (node (node (lf 1368227) (lf 1008918477656555596) (lf 972878681561825336) (lf 1368227)) (node (lf 8486466154191170060422) (lf 7084360466799689891884) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7986864231) (lf 85221547245580) (lf 7986864231) (lf 7986864231)) (node (lf 3391829) (lf 828737103596027912) (lf 3391829) (lf 3391829)))) (node (node (node (lf 2617368583) (lf 963856087936163868) (lf 738668411193950222) (lf 2617368583)) (node (lf 34637904994319) (lf 7896017197248293535772) (lf 34637904994319) (lf 34637904994319)) (node (lf 184723389907016) (lf 1135039059170656302) (lf 184723389907016) (lf 184723389907016)) (node (lf 16577896691) (lf 85222218137622) (lf 16577896691) (lf 16577896691))) (node (node (lf 10671480971) (lf 139651064332414) (lf 7231862349700968775702) (lf 10671480971)) (node (lf 93696104730989123407855638) (lf 7527055295275178770462) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 778323) (lf 7896107289032050409536) (lf 778323) (lf 778323)) (node (lf 115457101795695841518534718) (lf 134150821412912) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 5972860937) (lf 123151745310774) (lf 7969885242734605287460) (lf 5972860937)) (node (lf 4228309023) (lf 900818892795478068) (lf 4228309023) (lf 4228309023)) (node (lf 15101305049) (lf 738675560167014408) (lf 15101305049) (lf 15101305049)) (node (lf 3391789) (lf 129752774836328) (lf 3391789) (lf 3391789))) (node (node (lf 125906229502117) (lf 1144031961552699459) (lf 1062957271447568452) (lf 125906229502117)) (node (lf 48933166948361) (lf 7896071249239915102252) (lf 48933166948361) (lf 48933166948361)) (node (lf 1621353597059760200) (lf 747682759824424974) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3375457) (lf 972852292208951304) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 548871) (lf 3342703) (lf 666609717644263436) (lf 548871)) (node (lf 101716168335525) (lf 756691609286066204) (lf 135247849914448) (lf 101716168335525)) (node (lf 1925323) (lf 1080987067414741036) (lf 1925323) (lf 1925323)) (node (lf 139104127639757) (lf 698140415546802196) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 11342520453) (lf 86865915330590) (lf 6124994653782087483412) (lf 11342520453)) (node (lf 167129056133164) (lf 7527172387765978988572) (lf 167129056133164) (lf 167129056133164)) (node (lf 12544308438262711091220) (lf 9298059832039456702516) (lf 12544308438262711091220) (lf 12544308438262711091220)) (node (lf 65428660084791) (lf 90165322481691) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 7748434236364146507923) (lf 1144008874291871788) (lf 882787995705966614) (lf 7748434236364146507923)) (node (lf 1564861) (lf 1134993975837900830) (lf 1564861) (lf 1564861)) (node (lf 1728667) (lf 7896125307828606435400) (lf 1728667) (lf 1728667)) (node (lf 3350935) (lf 891820488761327684) (lf 3350935) (lf 3350935))) (node (node (lf 85837127663780156267462668) (lf 131954280759331) (lf 972868784883367974) (lf 85837127663780156267462668)) (node (lf 581699) (lf 918844286421270600) (lf 581699) (lf 581699)) (node (lf 1990891) (lf 1071941932593037320) (lf 1990891) (lf 1990891)) (node (lf 3506491) (lf 639585920856735752) (lf 3506491) (lf 3506491)))) (node (node (node (lf 7158066364012550996100) (lf 3539325) (lf 7305793435686459179020) (lf 7158066364012550996100)) (node (lf 15772000427) (lf 918826693429919772) (lf 15772000427) (lf 15772000427)) (node (lf 100344827939107644646129676) (lf 918829986595913774) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 9298226494919463764140) (lf 891794094777655316) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 42334217674757) (lf 131952335372318) (lf 6789149498030877360148) (lf 42334217674757)) (node (lf 93089501971846011145191444) (lf 9298167905236374257692) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 118211661586583) (lf 900825483422728246) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577896665) (lf 91269867634726) (lf 16577896665) (lf 16577896665))) (node (node (lf 810733704834072708) (lf 1144021519413788718) (lf 1071939182069088278) (lf 810733704834072708)) (node (lf 1548349) (lf 1080976071358775326) (lf 1548349) (lf 1548349)) (node (lf 16980386013) (lf 1080987069562224716) (lf 16980386013) (lf 16980386013)) (node (lf 3375385) (lf 138001997496390) (lf 3375385) (lf 3375385))) (node (node (lf 15100797085) (lf 1008916274136809539) (lf 129749620490288) (lf 15100797085)) (node (lf 1026932878448541828) (lf 1144037461929738336) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16443613413) (lf 85221546786828) (lf 16443613413) (lf 16443613413)) (node (lf 3293511) (lf 675614717875765256) (lf 3293511) (lf 3293511)))) (node (node (node (lf 11074117765) (lf 810737553593761820) (lf 6789068429939049660430) (lf 11074117765)) (node (lf 846771849111306380) (lf 9371720694350722990108) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14966907023) (lf 9298059828740921819182) (lf 14966907023) (lf 14966907023)) (node (lf 140203773452463) (lf 1130534358286712852) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 112710479093893) (lf 107215269986368) (lf 9076680871163843870740) (lf 112710479093893)) (node (lf 9002857885867424759956) (lf 1144006674933071902) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 6510288969) (lf 1144026463994478646) (lf 6510288969) (lf 6510288969)) (node (lf 2072701) (lf 138001863180336) (lf 2072701) (lf 2072701))) (node (node (lf 963857191810515078) (lf 1144013272338382900) (lf 1062939679261065252) (lf 963857191810515078)) (node (lf 12685058205) (lf 918828893258481708) (lf 12685058205) (lf 12685058205)) (node (lf 17114587351) (lf 10402881584) (lf 17114587351) (lf 17114587351)) (node (lf 3522847) (lf 130852286480464) (lf 3522847) (lf 3522847))) (node (node (lf 29140078338053) (lf 1135019264605519939) (lf 7969885260326791331908) (lf 29140078338053)) (node (lf 57729259987013) (lf 8264952087519248678956) (lf 57729259987013) (lf 57729259987013)) (node (lf 7986798631) (lf 1071941932861472780) (lf 7986798631) (lf 7986798631)) (node (lf 3539285) (lf 882780299124572168) (lf 3539285) (lf 3539285)))) (node (node (node (lf 4765048839) (lf 131952335355932) (lf 9076536752677232869390) (lf 4765048839)) (node (lf 34637770711055) (lf 9371756723147742019612) (lf 34637770711055) (lf 34637770711055)) (node (lf 1728595) (lf 900818886352879668) (lf 1728595) (lf 1728595)) (node (lf 9224480056519836713138) (lf 1130522263792844822) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1302671) (lf 94568939175980) (lf 8781388851895389683734) (lf 1302671)) (node (lf 35737953558581) (lf 9297942726354516951070) (lf 35737953558581) (lf 35737953558581)) (node (lf 680011) (lf 9371846814931498893376) (lf 680011) (lf 680011)) (node (lf 1148555359906676926) (lf 882806692436803640) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 1261056275651919880) (lf 16107724854) (lf 90166933454884) (lf 1261056275651919880)) (node (lf 8523341855) (lf 1135006073419169844) (lf 8523341855) (lf 8523341855)) (node (lf 942181) (lf 85221278351368) (lf 942181) (lf 942181)) (node (lf 3244337) (lf 134150821412968) (lf 3244337) (lf 3244337))) (node (node (lf 8412526037914533249156) (lf 131956429316192) (lf 972886377069412422) (lf 8412526037914533249156)) (node (lf 57729796874249) (lf 9371810775139363586092) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040960235) (lf 882790748645785614) (lf 16040960235) (lf 16040960235)) (node (lf 3539297) (lf 1107960283043332104) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 1204357) (lf 3162487) (lf 6789140486433576091660) (lf 1204357)) (node (lf 828755251310133384) (lf 711654506655629340) (lf 9076861052532334362712) (lf 828755251310133384)) (node (lf 44535388921869) (lf 1144046258291195948) (lf 44535388921869) (lf 44535388921869)) (node (lf 132507057823949) (lf 747682760227078164) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 900812293645844612) (lf 878307491057238046) (lf 7305586274501646270484) (lf 900812293645844612)) (node (lf 3691421747) (lf 9298059818845317169180) (lf 3691421747) (lf 3691421747)) (node (lf 65426915254295) (lf 9298077846437966217268) (lf 65426915254295) (lf 65426915254295)) (node (lf 13798732086116386390102) (lf 972867689868099620) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 1946329107) (lf 95668450803758) (lf 8781532967083465801750) (lf 1946329107)) (node (lf 2056381) (lf 7896071241543333707806) (lf 2056381) (lf 2056381)) (node (lf 1810525) (lf 1080981571735568456) (lf 1810525) (lf 1810525)) (node (lf 3178761) (lf 972885282054144068) (lf 3178761) (lf 3178761))) (node (node (lf 8117414155484147122316) (lf 1135012670153392192) (lf 891813885987192880) (lf 8117414155484147122316)) (node (lf 1630403) (lf 1135017068535447624) (lf 1630403) (lf 1630403)) (node (lf 1990819) (lf 1107970729612066824) (lf 1990819) (lf 1990819)) (node (lf 3440961) (lf 6789068426640514777096) (lf 3440961) (lf 3440961)))) (node (node (node (lf 2483101701) (lf 3441023) (lf 891789697402585100) (lf 2483101701)) (node (lf 26941055131685) (lf 1134999475544096796) (lf 26941055131685) (lf 26941055131685)) (node (lf 130306960629957) (lf 1135002771930923054) (lf 130306960629957) (lf 130306960629957)) (node (lf 140203907735787) (lf 85222083919892) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 9887797121270128132100) (lf 1134993975838007326) (lf 882786895388868628) (lf 9887797121270128132100)) (node (lf 101716973740181) (lf 9372080982320913285148) (lf 101716973740181) (lf 101716973740181)) (node (lf 9076798002144061571270) (lf 131954280759350) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16510779608) (lf 137999850209318) (lf 16510779608) (lf 16510779608))) (node (node (lf 3691175955) (lf 864790088998453300) (lf 7231871364596804927524) (lf 3691175955)) (node (lf 8389140541) (lf 1080981568916996126) (lf 8389140541) (lf 8389140541)) (node (lf 16980353181) (lf 1144046260438679628) (lf 16980353181) (lf 16980353181)) (node (lf 3522841) (lf 1062958374113345606) (lf 3522841) (lf 3522841))) (node (node (lf 1581213) (lf 131954818703432) (lf 7305793459875714990136) (lf 1581213)) (node (lf 12027736542807803314182) (lf 783720896786710572) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16443547813) (lf 882790748511567884) (lf 16443547813) (lf 16443547813)) (node (lf 3440973) (lf 7231871349203642138632) (lf 3440973) (lf 3440973)))) (node (node (node (lf 13221798021) (lf 864780749122306076) (lf 675618014800035854) (lf 13221798021)) (node (lf 8707709974640019669132) (lf 8264925057125391384604) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 122059348295822) (lf 9298077843139431333934) (lf 122059348295822) (lf 122059348295822)) (node (lf 16175186156) (lf 85222217875478) (lf 16175186156) (lf 16175186156))) (node (node (lf 1171471) (lf 123156577935456) (lf 81370840432660) (lf 1171471)) (node (lf 65424767508531) (lf 7527046288075924013086) (lf 65424767508531) (lf 65424767508531)) (node (lf 123709622509769) (lf 1144031961552699446) (lf 123709622509769) (lf 123709622509769)) (node (lf 139104664527069) (lf 16844980272) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 963857191810515078) (lf 109962102112310) (lf 828752496758816804) (lf 963857191810515078)) (node (lf 16980091037) (lf 900815594260594734) (lf 16980091037) (lf 16980091037)) (node (lf 17114587295) (lf 1130480481410842632) (lf 17114587295) (lf 17114587295)) (node (lf 3309861) (lf 138005219033168) (lf 3309861) (lf 3309861))) (node (node (lf 10773348927598900822020) (lf 1008923970718318659) (lf 9076689904751377694788) (lf 10773348927598900822020)) (node (lf 44535120453641) (lf 864785690750533676) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040911015) (lf 1130538755796418572) (lf 16040911015) (lf 16040911015)) (node (lf 3490135) (lf 9002893888271801679880) (lf 3490135) (lf 3490135)))) (node (node (node (lf 13355786375) (lf 1134992876326379548) (lf 7305793436785970806798) (lf 13355786375)) (node (lf 91277957943850287122137102) (lf 963856087936057372) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 16309182611) (lf 1135006070465806388) (lf 16309182611) (lf 16309182611)) (node (lf 7852564533) (lf 1130533258909286422) (lf 7852564533) (lf 7852564533))) (node (node (lf 9597722761) (lf 900827139401121836) (lf 747680008495218710) (lf 9597722761)) (node (lf 106115288703145) (lf 7527082316872943042590) (lf 106115288703145) (lf 106115288703145)) (node (lf 104576584825608356753915930) (lf 9298077853035035983936) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 8523620417) (lf 138001057972280) (lf 8523620417) (lf 8523620417))) (node (node (lf 1269787) (lf 139651063988278) (lf 1107975676206120996) (lf 1269787)) (node (lf 12819226783) (lf 112161460944950) (lf 12819226783) (lf 12819226783)) (node (lf 942187) (lf 882790748243132424) (lf 942187) (lf 942187)) (node (lf 3391797) (lf 1071986464089030764) (lf 3391797) (lf 3391797))) (node (node (lf 10846928735012479320070) (lf 1144037461594194016) (lf 1107994367903793222) (lf 10846928735012479320070)) (node (lf 119310502125705) (lf 1080973873275011116) (lf 119310502125705) (lf 119310502125705)) (node (lf 16040943787) (lf 85221681266702) (lf 16040943787) (lf 16040943787)) (node (lf 3178857) (lf 9076770936559321677832) (lf 3178857) (lf 3178857))))) (node (node (node (node (lf 1204359) (lf 3342711) (lf 7969732107153134878732) (lf 1204359)) (node (lf 101166412513416) (lf 7895918118056491204636) (lf 101166412513416) (lf 101166412513416)) (node (lf 44535388872717) (lf 7379508373079091216430) (lf 44535388872717) (lf 44535388872717)) (node (lf 132507057627309) (lf 81372115238932) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 9597722763) (lf 918823944785068062) (lf 9002686729286012026900) (lf 9597722763)) (node (lf 16308920467) (lf 1080976071224557596) (lf 16308920467) (lf 16308920467)) (node (lf 103367511432038939215151126) (lf 9298122882434240004148) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 13798732086115580952630) (lf 91269867372582) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 434197) (lf 918829992434565166) (lf 8707754997987748134934) (lf 434197)) (node (lf 2056383) (lf 9371810767442782191646) (lf 2056383) (lf 2056383)) (node (lf 6510321693) (lf 9371954905720602493000) (lf 6510321693) (lf 6510321693)) (node (lf 3326217) (lf 1062957274601717828) (lf 3326217) (lf 3326217))) (node (node (lf 10551960982613777399822) (lf 1144019866924638272) (lf 107757508788272) (lf 10551960982613777399822)) (node (lf 5167980613) (lf 1135019267558703180) (lf 5167980613) (lf 5167980613)) (node (lf 7852597349) (lf 698139315498287116) (lf 7852597349) (lf 7852597349)) (node (lf 3195205) (lf 7969660047360073564168) (lf 3195205) (lf 3195205)))) (node (node (node (lf 4630618117) (lf 711654507528044572) (lf 1062926485121794060) (lf 4630618117)) (node (lf 59926672416781) (lf 774704901438930972) (lf 59926672416781) (lf 59926672416781)) (node (lf 990904631520952460) (lf 7896071250339426730030) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16175194343) (lf 1130522263658627092) (lf 16175194343) (lf 16175194343))) (node (node (lf 13758472331) (lf 1144021518340046878) (lf 828743700665794580) (lf 13758472331)) (node (lf 101716973625493) (lf 92369580376094) (lf 101716973625493) (lf 101716973625493)) (node (lf 9076798002144061472918) (lf 1008916274136809526) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16376332472) (lf 1130534359494672422) (lf 16376332472) (lf 16376332472))) (node (node (lf 5838725143) (lf 963869287243235380) (lf 747687705076613156) (lf 5838725143)) (node (lf 4094009373) (lf 9298167906335885885470) (lf 4094009373) (lf 4094009373)) (node (lf 6510338079) (lf 9371954913417183887446) (lf 6510338079) (lf 6510338079)) (node (lf 3473693) (lf 1130537660177088582) (lf 3473693) (lf 3473693))) (node (node (lf 123158188507292) (lf 1144024264971190339) (lf 891813886658396216) (lf 123158188507292)) (node (lf 15503794375) (lf 1080959579623637036) (lf 15503794375) (lf 15503794375)) (node (lf 7449944167) (lf 85221547048972) (lf 7449944167) (lf 7449944167)) (node (lf 3244369) (lf 972852292208689160) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1543577607) (lf 900827138327379996) (lf 7231862345302922264590) (lf 1543577607)) (node (lf 26941189349391) (lf 810733698457960476) (lf 26941189349391) (lf 26941189349391)) (node (lf 1071978770662473870) (lf 9371909855430677545006) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 1974510) (lf 882790749182656534) (lf 1974510) (lf 1974510))) (node (node (lf 1215988393071165446) (lf 138549740724348) (lf 1062930883168501780) (lf 1215988393071165446)) (node (lf 30239992635415) (lf 9297933719155262193694) (lf 30239992635415) (lf 30239992635415)) (node (lf 123159866687688) (lf 138554572242998) (lf 123159866687688) (lf 123159866687688)) (node (lf 1139548160517701820) (lf 16845176880) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 3825393673) (lf 117658683621430) (lf 882795692287361060) (lf 3825393673)) (node (lf 4362592303) (lf 131953073651758) (lf 4362592303) (lf 4362592303)) (node (lf 6510321745) (lf 666607519896076296) (lf 6510321745) (lf 6510321745)) (node (lf 3260711) (lf 1130533263338471512) (lf 3260711) (lf 3260711))) (node (node (lf 99517145063557) (lf 1135024764781297750) (lf 1098986069003206724) (lf 99517145063557)) (node (lf 48933703852101) (lf 1135001672419295276) (lf 48933703852101) (lf 48933703852101)) (node (lf 1108016365720617126) (lf 1130485979371716622) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3440987) (lf 891787499989942280) (lf 3440987) (lf 3440987)))) (node (node (node (lf 11208417415) (lf 1144021518205829148) (lf 891790796914212878) (lf 11208417415)) (node (lf 131404458746023) (lf 1144000075715231772) (lf 131404458746023) (lf 131404458746023)) (node (lf 5973254165) (lf 7896071253637961613364) (lf 5973254165) (lf 5973254165)) (node (lf 139104664576181) (lf 1130537656955863062) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 9530605704) (lf 1008900885470511148) (lf 7305739397988488773654) (lf 9530605704)) (node (lf 105565532881064) (lf 9297969747952281223198) (lf 105565532881064) (lf 105565532881064)) (node (lf 2056413) (lf 9298122889031309770816) (lf 2056413) (lf 2056413)) (node (lf 3162371) (lf 138001058168888) (lf 3162371) (lf 3162371))) (node (node (lf 1302683) (lf 918839882200670272) (lf 9076861023945032040484) (lf 1302683)) (node (lf 1581121) (lf 138549740404790) (lf 1581121) (lf 1581121)) (node (lf 1925349) (lf 85221278613512) (lf 1925349) (lf 1925349)) (node (lf 3359031) (lf 1108015258624950299) (lf 3359031) (lf 3359031))) (node (node (lf 88859811120685952352403462) (lf 138554572243011) (lf 1107994367903989830) (lf 88859811120685952352403462)) (node (lf 110514207752328) (lf 8265060173910305767468) (lf 110514207752328) (lf 110514207752328)) (node (lf 68726792478765) (lf 85221681463310) (lf 68726792478765) (lf 68726792478765)) (node (lf 3309929) (lf 9076861008551869251592) (lf 3309929) (lf 3309929)))))) (node (node (node (node (node (lf 155653) (lf 3162479) (lf 666609713886167052) (lf 155653)) (node (lf 8486285992611741450374) (lf 1144052854756982908) (lf 1108004263508508752) (lf 8486285992611741450374)) (node (lf 5167996939) (lf 1080981569856520236) (lf 5167996939) (lf 5167996939)) (node (lf 139104396091627) (lf 1130534357884059662) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1188989884648439812) (lf 810737553727979550) (lf 972855591817641998) (lf 1188989884648439812)) (node (lf 1071961176664260750) (lf 1080969474154692636) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 12544308438262711205908) (lf 7527172400960118521908) (lf 12544308438262711205908) (lf 12544308438262711205908)) (node (lf 1135041812513980596) (lf 882795697320525860) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 14161191059) (lf 131954482970668) (lf 9002839852772854530070) (lf 14161191059)) (node (lf 1007679) (lf 963857187447685150) (lf 1007679) (lf 1007679)) (node (lf 1826971) (lf 1135039060378615872) (lf 1826971) (lf 1826971)) (node (lf 3293443) (lf 1130537659237564472) (lf 3293443) (lf 3293443))) (node (node (lf 10478164980977407000588) (lf 1008911880586788928) (lf 7969876236634862157862) (lf 10478164980977407000588)) (node (lf 12953559225) (lf 131954281611328) (lf 12953559225) (lf 12953559225)) (node (lf 1990887) (lf 137997836943368) (lf 1990887) (lf 1990887)) (node (lf 3359035) (lf 1130538762373087342) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1597579) (lf 3416479) (lf 76972793659404) (lf 1597579)) (node (lf 7181033515) (lf 810740302372831260) (lf 7181033515) (lf 7181033515)) (node (lf 100344237589254090412032012) (lf 9371756733043346669614) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 9298240007368016167116) (lf 882786895388696596) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 24740957888523) (lf 1008895937332641822) (lf 7305649324896429572116) (lf 24740957888523)) (node (lf 64325255864357) (lf 9298122869240100470812) (lf 64325255864357) (lf 64325255864357)) (node (lf 135804250415303) (lf 1135039059573309492) (lf 135804250415303) (lf 135804250415303)) (node (lf 16577781975) (lf 1130511269750145062) (lf 16577781975) (lf 16577781975))) (node (node (lf 85771907383428) (lf 1008913530592428078) (lf 1107967979624726550) (lf 85771907383428)) (node (lf 2056363) (lf 9298059819944828796958) (lf 2056363) (lf 2056363)) (node (lf 6241755165) (lf 1080981572004003916) (lf 6241755165) (lf 6241755165)) (node (lf 3244303) (lf 1130537660042870852) (lf 3244303) (lf 3244303))) (node (node (lf 8191210140077751713934) (lf 963880282359513160) (lf 1062958370958917680) (lf 8191210140077751713934)) (node (lf 918844288368394372) (lf 1144031964371599446) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 7852564549) (lf 738675560435449868) (lf 7852564549) (lf 7852564549)) (node (lf 3211591) (lf 7305586267904576503816) (lf 3211591) (lf 3211591)))) (node (node (node (lf 11074084997) (lf 774704902311346204) (lf 6051198666989325418510) (lf 11074084997)) (node (lf 90673421238057828838834188) (lf 8264916049926136627228) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 16040681671) (lf 7896107279136445759534) (lf 16040681671) (lf 16040681671)) (node (lf 17114718443) (lf 1062930884175167508) (lf 17114718443) (lf 17114718443))) (node (node (lf 13758603405) (lf 98967322124340) (lf 882786896194338836) (lf 13758603405)) (node (lf 134702322458773) (lf 1008898686111711262) (lf 134702322458773) (lf 134702322458773)) (node (lf 729175) (lf 1008918473160097846) (lf 729175) (lf 729175)) (node (lf 2089211) (lf 101163324604464) (lf 2089211) (lf 2089211))) (node (node (lf 118208171532435) (lf 131954483036212) (lf 90165322580004) (lf 118208171532435)) (node (lf 12953559197) (lf 783720904437121068) (lf 12953559197) (lf 12953559197)) (node (lf 1843423) (lf 1144046261780856928) (lf 1843423) (lf 1843423)) (node (lf 3440927) (lf 16845176912) (lf 3440927) (lf 3440927))) (node (node (lf 1400995) (lf 1008918473160097859) (lf 1071957873766760504) (lf 1400995)) (node (lf 1646665) (lf 7379508371979579588652) (lf 1646665) (lf 1646665)) (node (lf 7449927751) (lf 137998105378828) (lf 7449927751) (lf 7449927751)) (node (lf 3424597) (lf 7969822176946659196936) (lf 3424597) (lf 3424597)))) (node (node (node (lf 4764852231) (lf 1008895937198424092) (lf 8707601871202370748430) (lf 4764852231)) (node (lf 61026184060943) (lf 8264952078723155656732) (lf 61026184060943) (lf 61026184060943)) (node (lf 184724396580940) (lf 1144046258425413678) (lf 184724396580940) (lf 184724396580940)) (node (lf 16443662547) (lf 137998776270870) (lf 16443662547) (lf 16443662547))) (node (node (lf 1171595) (lf 783720904101576748) (lf 7305649325995941199894) (lf 1171595)) (node (lf 93696104703966975552176150) (lf 7895990176750040891422) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 778315) (lf 8265042170506912530496) (lf 778315) (lf 778315)) (node (lf 1148555360443678942) (lf 138005084799024) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 5973155861) (lf 123158389325878) (lf 891802893152731172) (lf 5973155861)) (node (lf 8523341879) (lf 918833291304992820) (lf 8523341879) (lf 8523341879)) (node (lf 123709958095064) (lf 1130493675550572552) (lf 123709958095064) (lf 123709958095064)) (node (lf 3457325) (lf 138004547862632) (lf 3457325) (lf 3457325))) (node (node (lf 6641602578041397330052) (lf 1144031966183538774) (lf 1098986069003403332) (lf 6641602578041397330052)) (node (lf 57729259970569) (lf 8265006130714777223212) (lf 57729259970569) (lf 57729259970569)) (node (lf 197919140266056) (lf 1130494775464869902) (lf 197919140266056) (lf 197919140266056)) (node (lf 3408225) (lf 74773770665992) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3482023) (lf 675616916899020812) (lf 77978150488493595035746308)) (node (lf 92919941079177) (lf 6346391615862070296604) (lf 1108015258624950352) (lf 92919941079177)) (node (lf 1663115) (lf 9298167914032467279916) (lf 1663115) (lf 1663115)) (node (lf 139104127639725) (lf 675621316220600340) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 13490004101) (lf 107212987351070) (lf 675621311187435540) (lf 13490004101)) (node (lf 167130062790702) (lf 7896107269240841109532) (lf 167130062790702) (lf 167130062790702)) (node (lf 1761367) (lf 9371846808334429126708) (lf 1761367) (lf 1761367)) (node (lf 69826975162423) (lf 90170356006948) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 1220629) (lf 1144008871808360492) (lf 7969876227838769135638) (lf 1220629)) (node (lf 1548467) (lf 1144001175226859550) (lf 1548467) (lf 1548467)) (node (lf 2056395) (lf 1080976074177347656) (lf 2056395) (lf 2056395)) (node (lf 3449251) (lf 1130512371275055172) (lf 3449251) (lf 3449251))) (node (node (lf 10537312397) (lf 131954281570368) (lf 91266445082662) (lf 10537312397)) (node (lf 614467) (lf 963880282695057480) (lf 614467) (lf 614467)) (node (lf 1925315) (lf 1130534357481406472) (lf 1925315) (lf 1925315)) (node (lf 3350935) (lf 5534689829625983565832) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1089541) (lf 3359103) (lf 882782498147827724) (lf 1089541)) (node (lf 11745452171) (lf 963862689703706652) (lf 11745452171) (lf 11745452171)) (node (lf 100344827939109294114897932) (lf 963865983540707374) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1957999) (lf 891797948303196180) (lf 1957999) (lf 1957999))) (node (node (lf 42334217805837) (lf 131951999082526) (lf 7231871355800711905300) (lf 42334217805837)) (node (lf 93091568025198314593337380) (lf 9371954881531346681884) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 122609976533143) (lf 918839882200645686) (lf 122609976533143) (lf 122609976533143)) (node (lf 16577896633) (lf 137999850012710) (lf 16577896633) (lf 16577896633))) (node (node (lf 98966516703364) (lf 98966985687092) (lf 1107967979624923158) (lf 98966516703364)) (node (lf 4362575925) (lf 9298077834343338311710) (lf 4362575925) (lf 4362575925)) (node (lf 15101304989) (lf 9298167931624653324364) (lf 15101304989) (lf 15101304989)) (node (lf 3408153) (lf 1130522267014070342) (lf 3408153) (lf 3408153))) (node (node (lf 1581215) (lf 1008916280780783688) (lf 134148203872304) (lf 1581215)) (node (lf 1630279) (lf 138554572603516) (lf 1630279) (lf 1630279)) (node (lf 15906676933) (lf 137998104920076) (lf 15906676933) (lf 15906676933)) (node (lf 3342663) (lf 7305649318299359805448) (lf 3342663) (lf 3342663)))) (node (node (node (lf 13221601413) (lf 89620667088924) (lf 666610815545278478) (lf 13221601413)) (node (lf 1062952877763674276) (lf 783712100693688348) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 16040648847) (lf 9371846805035894243374) (lf 16040648847) (lf 16040648847)) (node (lf 16040911023) (lf 1130537656821645332) (lf 16040911023) (lf 16040911023))) (node (node (lf 112711552835717) (lf 109964250382408) (lf 891794095449096212) (lf 112711552835717)) (node (lf 9002839869819446395028) (lf 6420241643651337650206) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 794713) (lf 1008923970718318646) (lf 794713) (lf 794713)) (node (lf 8389566573) (lf 108862053597232) (lf 8389566573) (lf 8389566573))) (node (node (lf 117658348609682) (lf 1144013269854871604) (lf 1071946878650023972) (lf 117658348609682)) (node (lf 16980091061) (lf 1008900885806055468) (lf 16980091061) (lf 16980091061)) (node (lf 14967038111) (lf 16844980251) (lf 14967038111) (lf 14967038111)) (node (lf 3178789) (lf 138004682096720) (lf 3178789) (lf 3178789))) (node (node (lf 10773132750418740527108) (lf 1144026466477916236) (lf 891820485338775620) (lf 10773132750418740527108)) (node (lf 40136939708425) (lf 1080962878158569516) (lf 40136939708425) (lf 40136939708425)) (node (lf 6912794663) (lf 1130534357749841932) (lf 6912794663) (lf 6912794663)) (node (lf 3359063) (lf 7969876220142187741192) (lf 3359063) (lf 3359063)))) (node (node (node (lf 9597689991) (lf 131951864864796) (lf 828740400520232974) (lf 9597689991)) (node (lf 61026049777679) (lf 864776894657511452) (lf 61026049777679) (lf 61026049777679)) (node (lf 712787) (lf 918833285130797108) (lf 712787) (lf 712787)) (node (lf 2007157) (lf 85222218334230) (lf 2007157) (lf 2007157))) (node (node (lf 1433743) (lf 864785697394393132) (lf 9002749780780306956310) (lf 1433743)) (node (lf 3825655861) (lf 9371729702649489375262) (lf 3825655861) (lf 3825655861)) (node (lf 679963) (lf 7896125303430559924288) (lf 679963) (lf 679963)) (node (lf 9408965512754617893054) (lf 1130511270958104632) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1261056277933637652) (lf 138549404860470) (lf 1062939679261327396) (lf 1261056277933637652)) (node (lf 12953575599) (lf 1144013272673927220) (lf 12953575599) (lf 12953575599)) (node (lf 942183) (lf 137997836484616) (lf 942183) (lf 942183)) (node (lf 3309873) (lf 138005084799080) (lf 3309873) (lf 3309873))) (node (node (lf 8412526040113556504708) (lf 1135030262339436640) (lf 108858631127110) (lf 8412526040113556504708)) (node (lf 57730333745161) (lf 7527172396562072010796) (lf 57730333745161) (lf 57730333745161)) (node (lf 15906726091) (lf 1130511268139532302) (lf 15906726091) (lf 15906726091)) (node (lf 3162467) (lf 972852293282758664) (lf 3162467) (lf 3162467))))) (node (node (node (node (lf 1335429) (lf 3228023) (lf 7231862344203410636812) (lf 1335429)) (node (lf 101166412513444) (lf 7084261378811794538524) (lf 1108015258624950376) (lf 101166412513444)) (node (lf 59928551710789) (lf 9372080991117006307372) (lf 59928551710789) (lf 59928551710789)) (node (lf 132507057823917) (lf 1130494775867523092) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1138699) (lf 900809546275553310) (lf 675621313334919188) (lf 1138699)) (node (lf 92487031301390908245950482) (lf 9371846795140289593372) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 65426780905495) (lf 9371864822732938641460) (lf 65426780905495) (lf 65426780905495)) (node (lf 13798732086116386390070) (lf 90170356203556) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 3557007381) (lf 107214061092910) (lf 9076680872263355498518) (lf 3557007381)) (node (lf 1564851) (lf 8265006123018195828766) (lf 1564851) (lf 1564851)) (node (lf 794717) (lf 9371909869724328706120) (lf 794717) (lf 794717)) (node (lf 3211529) (lf 1130522266879852612) (lf 3211529) (lf 3211529))) (node (node (lf 1302559) (lf 1135012667535679552) (lf 101160438923312) (lf 1302559)) (node (lf 1663171) (lf 1144024267790205000) (lf 1663171) (lf 1663171)) (node (lf 8929278100447367282850) (lf 1130538755527983112) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3506497) (lf 7231790284410349322248) (lf 3506497) (lf 3506497)))) (node (node (node (lf 4630585349) (lf 3506559) (lf 8707754992490189996044) (lf 4630585349)) (node (lf 24741897609229) (lf 1144006674798854172) (lf 24741897609229) (lf 24741897609229)) (node (lf 121509793800333) (lf 1144009971319881774) (lf 121509793800333) (lf 121509793800333)) (node (lf 16175194347) (lf 137998642053140) (lf 16175194347) (lf 16175194347))) (node (node (lf 9887797121271134789642) (lf 1135014319085289502) (lf 81369229557780) (lf 9887797121271134789642)) (node (lf 99517816152213) (lf 774711505488019486) (lf 99517816152213) (lf 99517816152213)) (node (lf 8191327264458147414166) (lf 1135012667535654966) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16510779576) (lf 1062940781927301158) (lf 16510779576) (lf 16510779576))) (node (node (lf 5838659603) (lf 878307492533633076) (lf 7305658340891777351716) (lf 5838659603)) (node (lf 4094074925) (lf 9298122870339612098590) (lf 4094074925) (lf 4094074925)) (node (lf 1826911) (lf 9372081008709192351820) (lf 1826911) (lf 1826911)) (node (lf 3375389) (lf 1130533262130511942) (lf 3375389) (lf 3375389))) (node (node (lf 1843357) (lf 1135017068199903304) (lf 882806687403638840) (lf 1843357)) (node (lf 98531217821732469624815622) (lf 7084333445201925619756) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15369543845) (lf 1130511268005314572) (lf 15369543845) (lf 15369543845)) (node (lf 3457357) (lf 747672310303211528) (lf 3457357) (lf 3457357)))) (node (node (node (lf 7231862348606289805445) (lf 864776894858919964) (lf 6125057700878335901710) (lf 7231862348606289805445)) (node (lf 1062952877763625100) (lf 1080959578549895196) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 130855441318030) (lf 9371864819434403758126) (lf 130855441318030) (lf 130855441318030)) (node (lf 16175186156) (lf 137998776008726) (lf 16175186156) (lf 16175186156))) (node (node (lf 25840603750411) (lf 123158389915744) (lf 1062930883168305172) (lf 25840603750411)) (node (lf 31339772698647) (lf 7895981169550786134046) (lf 31339772698647) (lf 31339772698647)) (node (lf 15101272279) (lf 131956428505142) (lf 15101272279) (lf 15101272279)) (node (lf 1139548161054703836) (lf 118757658394672) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1543675913) (lf 109964249595958) (lf 828752498369429540) (lf 1543675913)) (node (lf 9298023808193998979228) (lf 918829992770109486) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1843297) (lf 698136016694919176) (lf 1843297) (lf 1843297)) (node (lf 3326245) (lf 118757658525784) (lf 3326245) (lf 3326245))) (node (node (lf 99517413531813) (lf 131955757965398) (lf 972885277557784644) (lf 99517413531813)) (node (lf 57730333745223) (lf 963864884029079596) (lf 57730333745223) (lf 57730333745223)) (node (lf 16577781959) (lf 666610811988508686) (lf 16577781959) (lf 16577781959)) (node (lf 3539287) (lf 9076680864566774104072) (lf 3539287) (lf 3539287)))) (node (node (node (lf 10134610055) (lf 1135014318951071772) (lf 882783597659455502) (lf 10134610055)) (node (lf 91277957943849737030778894) (lf 1008892084880850972) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1089988771729391762) (lf 1144013269854765108) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 13724936101522781798452) (lf 1071941933532561430) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 1171597) (lf 918828892922937388) (lf 828744798566744086) (lf 1171597)) (node (lf 12953526453) (lf 7896017198347805163550) (lf 12953526453) (lf 12953526453)) (node (lf 1827037) (lf 9371864829330008408128) (lf 1827037) (lf 1827037)) (node (lf 8389402689) (lf 972878684984377400) (lf 8389402689) (lf 8389402689))) (node (node (lf 237595) (lf 900825489529700416) (lf 972867686445547556) (lf 237595)) (node (lf 17114325167) (lf 117659019165750) (lf 17114325167) (lf 17114325167)) (node (lf 942115) (lf 1130511267736879112) (lf 942115) (lf 942115)) (node (lf 3424565) (lf 1130534364192292972) (lf 3424565) (lf 3424565))) (node (node (lf 10847144912193109418018) (lf 1144037459110920259) (lf 972886378143219782) (lf 10847144912193109418018)) (node (lf 119310502109321) (lf 9298059827641410191404) (lf 119310502109321) (lf 119310502109321)) (node (lf 9224444023324234301610) (lf 137998239399950) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3211625) (lf 1062924286098735112) (lf 3211625) (lf 3211625))))) (node (node (node (node (lf 1335431) (lf 3449251) (lf 738667311682322444) (lf 1335431)) (node (lf 101166412497032) (lf 8264852999531353325596) (lf 101166412497032) (lf 101166412497032)) (node (lf 59928820162573) (lf 7527082325669036064814) (lf 59928820162573) (lf 59928820162573)) (node (lf 139104127590605) (lf 137998641790996) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 11476770955) (lf 918841536971112478) (lf 9076473705580984451092) (lf 11476770955)) (node (lf 1089970077883973778) (lf 9298077833243826683932) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 103367511432038939215052822) (lf 9371909858729212428340) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 17114783987) (lf 137999849750566) (lf 17114783987) (lf 17114783987))) (node (node (lf 3557007381) (lf 918841538044854318) (lf 972859988790345750) (lf 3557007381)) (node (lf 1466539) (lf 7527172388865490616350) (lf 1466539) (lf 1466539)) (node (lf 761933) (lf 1135039060915486792) (lf 761933) (lf 761933)) (node (lf 3195149) (lf 1130533261996294212) (lf 3195149) (lf 3195149))) (node (node (lf 10671546511) (lf 1144021520621748288) (lf 972885277557686320) (lf 10671546511)) (node (lf 97926681079912863791333380) (lf 1144026466813460556) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047258181) (lf 666609718919331852) (lf 7047258181) (lf 7047258181)) (node (lf 3227973) (lf 666607518621007880) (lf 3227973) (lf 3227973)))) (node (node (node (lf 2483200005) (lf 878288799225069596) (lf 972854492306014220) (lf 2483200005)) (node (lf 33538124849165) (lf 7084324429206577840156) (lf 33538124849165) (lf 33538124849165)) (node (lf 1062962225558880396) (lf 8265006131814288850990) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 132507192058031) (lf 81370839998484) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 95118293049483) (lf 94569275613228) (lf 7969822183543728963604) (lf 95118293049483)) (node (lf 134702591025317) (lf 864783498035593246) (lf 134702591025317) (lf 134702591025317)) (node (lf 9076798001593970114710) (lf 131954817695798) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056315) (lf 1098969578946330662) (lf 2056315) (lf 2056315))) (node (node (lf 3691175943) (lf 963877534721294388) (lf 9076545771971115532324) (lf 3691175943)) (node (lf 8389107757) (lf 9371954882630858309662) (lf 8389107757) (lf 8389107757)) (node (lf 8523604055) (lf 1135039061855010902) (lf 8523604055) (lf 8523604055)) (node (lf 3490077) (lf 1130538759688732742) (lf 3490077) (lf 3490077))) (node (node (lf 303139) (lf 1144024269602144328) (lf 891813888269008952) (lf 303139)) (node (lf 127008023060679) (lf 9297942734051098345516) (lf 127008023060679) (lf 127008023060679)) (node (lf 7986815079) (lf 137998105182220) (lf 7986815079) (lf 7986815079)) (node (lf 3293521) (lf 74773770403848) (lf 3293521) (lf 3293521)))) (node (node (node (lf 2617319431) (lf 918820090991370268) (lf 7305649321597894688782) (lf 2617319431)) (node (lf 61026184060971) (lf 7084360458003596869660) (lf 61026184060971) (lf 61026184060971)) (node (lf 53331750395977) (lf 1080987067548958766) (lf 53331750395977) (lf 53331750395977)) (node (lf 1974508) (lf 1130511268676403222) (lf 1974508) (lf 1974508))) (node (node (lf 1215997189164187654) (lf 138549740404803) (lf 9076861015148939018260) (lf 1215997189164187654)) (node (lf 65424633159703) (lf 9371720695450234617886) (lf 65424633159703) (lf 65424633159703)) (node (lf 761939) (lf 139654083887158) (lf 761939) (lf 761939)) (node (lf 9335178535360133824700) (lf 129752774836272) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 5972877321) (lf 117653516083254) (lf 7969876235535350530084) (lf 5972877321)) (node (lf 4362592287) (lf 1144009974139043886) (lf 4362592287) (lf 4362592287)) (node (lf 6510288977) (lf 1130484879457419272) (lf 6510288977) (lf 6510288977)) (node (lf 3309863) (lf 1071975468972752984) (lf 3309863) (lf 3309863))) (node (node (lf 125906229469349) (lf 1135024762163740739) (lf 1107993268392165444) (lf 125906229469349)) (node (lf 57729796874309) (lf 1144008871808253996) (lf 57729796874309) (lf 57729796874309)) (node (lf 1621353597059760200) (lf 738668406630473742) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3473755) (lf 8707754990291166740488) (lf 3473755) (lf 3473755)))) (node (node (node (lf 13355901063) (lf 92369916772382) (lf 972855590743834638) (lf 13355901063)) (node (lf 131403384938639) (lf 7379562406379015110684) (lf 131403384938639) (lf 131403384938639)) (node (lf 7852466197) (lf 8265006135112823734324) (lf 7852466197) (lf 7852466197)) (node (lf 16980549861) (lf 1130538756467507222) (lf 16980549861) (lf 16980549861))) (node (node (lf 1204243) (lf 1008900880973979692) (lf 828744800177422358) (lf 1204243)) (node (lf 516157) (lf 9371756724247253647390) (lf 516157) (lf 516157)) (node (lf 1810587) (lf 9371909865326282195008) (lf 1810587) (lf 1810587)) (node (lf 3187075) (lf 1062950677531951160) (lf 3187075) (lf 3187075))) (node (node (lf 1269907) (lf 918841539252813888) (lf 91264834207782) (lf 1269907)) (node (lf 4362575921) (lf 139649252048950) (lf 4362575921) (lf 4362575921)) (node (lf 1990885) (lf 137997836746760) (lf 1990885) (lf 1990885)) (node (lf 3408183) (lf 1108015261108060268) (lf 3408183) (lf 3408183))) (node (node (lf 127005338443943) (lf 138554572824700) (lf 9076861042636729712710) (lf 127005338443943)) (node (lf 972888033719779464) (lf 1080976072298299436) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 68726792233005) (lf 137998239596558) (lf 68726792233005) (lf 68726792233005)) (node (lf 3342697) (lf 6051171644292049518604) (lf 3342697) (lf 3342697)))))) (node (node (node (node (node (lf 286725) (lf 3244399) (lf 7231790286609372577804) (lf 286725)) (node (lf 1035920284480454790) (lf 1144052852273938499) (lf 129749620686928) (lf 1035920284480454790)) (node (lf 1679563) (lf 9298122878036193493036) (lf 1679563) (lf 1679563)) (node (lf 132507057873101) (lf 1130537656418992142) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 11342520455) (lf 878300893987373086) (lf 9076861011850404134926) (lf 11342520455)) (node (lf 1071961176664227982) (lf 9298023790048298139676) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 12544308436063285182484) (lf 8265042163909842763828) (lf 12544308436063285182484) (lf 12544308436063285182484)) (node (lf 2023543) (lf 891802896575283236) (lf 2023543) (lf 2023543))) (node (node (lf 12013723795) (lf 1135001675037114412) (lf 9076626829067826954262) (lf 12013723795)) (node (lf 417835) (lf 1008893184392478750) (lf 417835) (lf 417835)) (node (lf 1728715) (lf 1144046259633373248) (lf 1728715) (lf 1728715)) (node (lf 3318163) (lf 1107986673805738040) (lf 3318163) (lf 3318163))) (node (node (lf 10478164998020038606868) (lf 1008911876090257472) (lf 882796793409601574) (lf 10478164998020038606868)) (node (lf 106115624304824) (lf 1135012670488936512) (lf 106115624304824) (lf 106115624304824)) (node (lf 1892547) (lf 1062934733338279944) (lf 1892547) (lf 1892547)) (node (lf 3391803) (lf 7969624018563054534664) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1335443) (lf 3441021) (lf 828739304229896204) (lf 1335443)) (node (lf 11745468587) (lf 92369446158364) (lf 11745468587) (lf 11745468587)) (node (lf 100344827885064449117683724) (lf 864786790262161454) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 9298240007368016167084) (lf 882790749048438804) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 42333143932939) (lf 1008893184392585246) (lf 738671708118220820) (lf 42333143932939)) (node (lf 64325255864341) (lf 9371909845535072895004) (lf 64325255864341) (lf 64325255864341)) (node (lf 119311441649815) (lf 1144046258828066868) (lf 119311441649815) (lf 119311441649815)) (node (lf 140204310323415) (lf 891803996086911014) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 98966516703378) (lf 1135002774548742190) (lf 972859989864153110) (lf 98966516703378)) (node (lf 2056347) (lf 9371846796239801221150) (lf 2056347) (lf 2056347)) (node (lf 8389369885) (lf 9298122895628379537484) (lf 8389369885) (lf 8389369885)) (node (lf 3293455) (lf 1130538759554515012) (lf 3293455) (lf 3293455))) (node (node (lf 1302685) (lf 963880284506996808) (lf 118753162035248) (lf 1302685)) (node (lf 8412634141899923931268) (lf 131956429095008) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7852564517) (lf 747682759690207244) (lf 7852564517) (lf 7852564517)) (node (lf 3227975) (lf 675614716265152520) (lf 3227975) (lf 3227975)))) (node (node (node (lf 13221568645) (lf 783715955829489692) (lf 6124985643284297842702) (lf 13221568645)) (node (lf 103915460010125) (lf 1080958479038251036) (lf 103915460010125) (lf 103915460010125)) (node (lf 13624729743) (lf 8265042160611307880494) (lf 13624729743) (lf 13624729743)) (node (lf 16040943791) (lf 1130533258775068692) (lf 16040943791) (lf 16040943791))) (node (node (lf 13758734477) (lf 11275624502) (lf 7969876226739257507860) (lf 13758734477)) (node (lf 6936804533563976614036) (lf 131952670916638) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 6510288983) (lf 131955086164022) (lf 6510288983) (lf 6510288983)) (node (lf 2056435) (lf 138001057775664) (lf 2056435) (lf 2056435))) (node (node (lf 118208171532423) (lf 1135006073083625524) (lf 972867685371478052) (lf 118208171532423)) (node (lf 16980123837) (lf 810742502201393196) (lf 16980123837) (lf 16980123837)) (node (lf 17114603743) (lf 9372081019704308629600) (lf 17114603743) (lf 17114603743)) (node (lf 3473695) (lf 129752774836304) (lf 3473695) (lf 3473695))) (node (node (lf 1466531) (lf 1008918479804039244) (lf 9076861034940148318264) (lf 1466531)) (node (lf 44535120453701) (lf 7527082324569524437036) (lf 44535120453701) (lf 44535120453701)) (node (lf 7449927719) (lf 1062934733606715404) (lf 7449927719) (lf 7449927719)) (node (lf 3473749) (lf 828737105206640648) (lf 3473749) (lf 3473749)))) (node (node (node (lf 2617434119) (lf 1008892084880957468) (lf 8781388847497343172622) (lf 2617434119)) (node (lf 25841409253391) (lf 1080962877084827676) (lf 25841409253391) (lf 25841409253391)) (node (lf 184724396580936) (lf 9372080992216517935150) (lf 184724396580936) (lf 184724396580936)) (node (lf 16443662515) (lf 972862741730230294) (lf 16443662515) (lf 16443662515))) (node (node (lf 1171591) (lf 878297596391964716) (lf 738672807629848598) (lf 1171591)) (node (lf 93696104730989123407757334) (lf 8264925058224903012382) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1007711) (lf 1080973874617188416) (lf 1007711) (lf 1007711)) (node (lf 1148555360443678910) (lf 135250333057072) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 5973155849) (lf 16107462710) (lf 8707755005684329529380) (lf 5973155849)) (node (lf 4228243487) (lf 1008905283852566580) (lf 4228243487) (lf 4228243487)) (node (lf 843877) (lf 747682759421771784) (lf 843877) (lf 843877)) (node (lf 3457327) (lf 130852286480488) (lf 3457327) (lf 3457327))) (node (node (lf 8412526040113757855906) (lf 131956429054048) (lf 1107993268392362052) (lf 8412526040113757855906)) (node (lf 57730333810761) (lf 1080969475228434476) (lf 57730333810761) (lf 57730333810761)) (node (lf 197919140249672) (lf 137998239137806) (lf 197919140249672) (lf 197919140249672)) (node (lf 3440993) (lf 1062924286098538504) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1106053) (lf 3195253) (lf 6125057699778824273932) (lf 1106053)) (node (lf 101716168335497) (lf 6420178592157042720796) (lf 1062968266563846232) (lf 101716168335497)) (node (lf 1679437) (lf 9371954890327439704108) (lf 1679437) (lf 1679437)) (node (lf 130307900154029) (lf 1130485979774369812) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 110512261111941) (lf 864780749256523806) (lf 6789077440436839301140) (lf 110512261111941)) (node (lf 167130062790700) (lf 8265042150715703230492) (lf 167130062790700) (lf 167130062790700)) (node (lf 65426915254343) (lf 7896125296833490157620) (lf 65426915254343) (lf 65426915254343)) (node (lf 69826975031351) (lf 90168208523300) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1946329107) (lf 1144021519279570988) (lf 882787997316579350) (lf 1946329107)) (node (lf 1548459) (lf 7379562407478526738462) (lf 1548459) (lf 1548459)) (node (lf 1663131) (lf 9371864833728054919240) (lf 1663131) (lf 1663131)) (node (lf 3514795) (lf 107762542051396) (lf 3514795) (lf 3514795))) (node (node (lf 14832345237) (lf 131954280783936) (lf 972868785957175334) (lf 14832345237)) (node (lf 680003) (lf 1008916278968844360) (lf 680003) (lf 680003)) (node (lf 1925283) (lf 1098963530357309448) (lf 1925283) (lf 1925283)) (node (lf 3375425) (lf 6124985639985762959368) (lf 3375425) (lf 3375425)))) (node (node (node (lf 872488965) (lf 3383707) (lf 7969876222341210996748) (lf 872488965)) (node (lf 8633859947400709554314) (lf 1008898685977493532) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 130305886871749) (lf 1008901980485500974) (lf 130305886871749) (lf 130305886871749)) (node (lf 1648386740300103782) (lf 1130512368053829652) (lf 1648386740300103782) (lf 1648386740300103782))) (node (node (lf 9887652997285959254020) (lf 131954482855966) (lf 747678907372978196) (lf 9887652997285959254020)) (node (lf 93091568025198314593337364) (lf 1135039057962696732) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 135804653068439) (lf 963875879145439286) (lf 135804653068439) (lf 135804653068439)) (node (lf 16577667257) (lf 1130522264866586662) (lf 16577667257) (lf 16577667257))) (node (node (lf 1237015) (lf 107214463746100) (lf 9076861016248450646038) (lf 1237015)) (node (lf 4362575917) (lf 9371864810638310735902) (lf 4362575917) (lf 4362575917)) (node (lf 16980353229) (lf 9371954907919625748556) (lf 16980353229) (lf 16980353229)) (node (lf 3424537) (lf 108862053875782) (lf 3424537) (lf 3424537))) (node (node (lf 1843359) (lf 131954818441288) (lf 118754235842608) (lf 1843359)) (node (lf 12027736550504451858498) (lf 139654084231294) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 15906676901) (lf 828747552983023628) (lf 15906676901) (lf 15906676901)) (node (lf 3375437) (lf 738665111048454152) (lf 3375437) (lf 3375437)))) (node (node (node (lf 11074183301) (lf 85766403702812) (lf 8781316789903305113614) (lf 11074183301)) (node (lf 1062944631225090188) (lf 7084333436405832597532) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 16040845455) (lf 8265060175009817395246) (lf 16040845455) (lf 16040845455)) (node (lf 17114718383) (lf 738675561106538518) (lf 17114718383) (lf 17114718383))) (node (node (lf 112711552966797) (lf 112163273637964) (lf 891794097059708948) (lf 112711552966797)) (node (lf 9002857884217955877012) (lf 6641602572536254922782) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 729161) (lf 131955757334582) (lf 729161) (lf 729161)) (node (lf 8389566525) (lf 138001997414448) (lf 8389566525) (lf 8389566525))) (node (node (lf 117657878806662) (lf 105564055535670) (lf 1098968476816900132) (lf 117657878806662)) (node (lf 12684992669) (lf 131952939434028) (lf 12684992669) (lf 12684992669)) (node (lf 2089183) (lf 129752774959212) (lf 2089183) (lf 2089183)) (node (lf 3195173) (lf 138005084799056) (lf 3195173) (lf 3195173))) (node (node (lf 10773348927599370608674) (lf 1144026463994478659) (lf 8707755023276515573828) (lf 10773348927599370608674)) (node (lf 48933703852103) (lf 9297969755648862617644) (lf 48933703852103) (lf 48933703852103)) (node (lf 16577847527) (lf 1098963530625744908) (lf 16577847527) (lf 16577847527)) (node (lf 3408215) (lf 882780300735184904) (lf 3408215) (lf 3408215)))) (node (node (node (lf 10134560903) (lf 131954482839580) (lf 828740402130911246) (lf 10134560903)) (node (lf 91277957880799342247591950) (lf 900805692213346332) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 16309215443) (lf 1008905279020384308) (lf 16309215443) (lf 16309215443)) (node (lf 7852679221) (lf 137998776467478) (lf 7852679221) (lf 7852679221))) (node (node (lf 11745222795) (lf 864785690951942188) (lf 7231871356900223533078) (lf 11745222795)) (node (lf 4362543159) (lf 7084360459103108497438) (lf 4362543159) (lf 4362543159)) (node (lf 1007691) (lf 8265060184905422045248) (lf 1007691) (lf 1007691)) (node (lf 8523849825) (lf 1130512370469748792) (lf 8523849825) (lf 8523849825))) (node (node (lf 1261056277933637640) (lf 138551552344118) (lf 1071946878650286116) (lf 1261056277933637640)) (node (lf 12953575583) (lf 105564391079990) (lf 12953575583) (lf 12953575583)) (node (lf 843843) (lf 828747552714588168) (lf 843843) (lf 843843)) (node (lf 3195187) (lf 135250333057128) (lf 3195187) (lf 3195187))) (node (node (lf 1368103) (lf 1135030259721961539) (lf 1062958370958999622) (lf 1368103)) (node (lf 119310502125765) (lf 7896107278036934131756) (lf 119310502125765) (lf 119310502125765)) (node (lf 15906726059) (lf 891797947900542990) (lf 15906726059) (lf 15906726059)) (node (lf 3309923) (lf 8707836055084459556872) (lf 3309923) (lf 3309923))))) (node (node (node (node (lf 1597573) (lf 3252619) (lf 7305649320498383061004) (lf 1597573)) (node (lf 92919873962120) (lf 7379409283991684235292) (lf 9076870070726705397868) (lf 92919873962120)) (node (lf 42336231399437) (lf 810743594062610478) (lf 42336231399437) (lf 42336231399437)) (node (lf 139104396091597) (lf 81367081902100) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 1006739467) (lf 900806791725080606) (lf 7969669061156398088212) (lf 1006739467)) (node (lf 12148170899) (lf 7896125283639350624284) (lf 12148170899) (lf 12148170899)) (node (lf 103367511432038939215151174) (lf 8265105214304626065460) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 13798732086116386258998) (lf 1062939682415673380) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 237589) (lf 864786796906020910) (lf 891795194960723990) (lf 237589)) (node (lf 1564843) (lf 1080969474288910366) (lf 1564843) (lf 1564843)) (node (lf 6510321741) (lf 1080987069293789256) (lf 6510321741) (lf 6510321741)) (node (lf 3227913) (lf 107762542248004) (lf 3227913) (lf 3227913))) (node (node (lf 10551816850382935736334) (lf 1135014321366990912) (lf 101162049536048) (lf 10551816850382935736334)) (node (lf 1728707) (lf 1008918477992099916) (lf 1728707) (lf 1728707)) (node (lf 1876069) (lf 698136016963354636) (lf 1876069) (lf 1876069)) (node (lf 3522881) (lf 7305577260705321746440) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1409392645) (lf 3342721) (lf 972854491232206860) (lf 1409392645)) (node (lf 26941055082509) (lf 6420241642551826022428) (lf 26941055082509) (lf 26941055082509)) (node (lf 130305886822541) (lf 7379562416274619760686) (lf 130305886822541) (lf 130305886822541)) (node (lf 132507192090799) (lf 972862741596012564) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 10537246859) (lf 1144003926154002462) (lf 81370840170516) (lf 10537246859)) (node (lf 134702322573461) (lf 783718704742776862) (lf 134702322573461) (lf 134702322573461)) (node (lf 9076798002144061571222) (lf 1144019866924613686) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 135256306548920) (lf 1130533259983028262) (lf 135256306548920) (lf 135256306548920))) (node (node (lf 2080563207) (lf 900818892459933748) (lf 747687703466000420) (lf 2080563207)) (node (lf 4094074909) (lf 9371909846634584522782) (lf 4094074909) (lf 4094074909)) (node (lf 6510338135) (lf 1080987070233313366) (lf 6510338135) (lf 6510338135)) (node (lf 3391773) (lf 1071965573368102982) (lf 3391773) (lf 3391773))) (node (node (lf 15101075613) (lf 1135017070347386952) (lf 7969876246530466807864) (lf 15101075613)) (node (lf 12027736550504384708614) (lf 7527055302971760164908) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1099008066820014244) (lf 891797947766325260) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3178833) (lf 7969741112153366380552) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1105927) (lf 878307490923020316) (lf 738668407435853838) (lf 1105927)) (node (lf 1433647) (lf 9297942725255005323292) (lf 1433647) (lf 1433647)) (node (lf 130856783528078) (lf 8265105211006091182126) (lf 130856783528078) (lf 130856783528078)) (node (lf 16175186156) (lf 828747553654112278) (lf 16175186156) (lf 16175186156))) (node (node (lf 25840603750407) (lf 16107503779) (lf 972858890352525332) (lf 25840603750407)) (node (lf 65424767508519) (lf 8264916051025648255006) (lf 65424767508519) (lf 65424767508519)) (node (lf 14564384969) (lf 1135030259721961526) (lf 14564384969) (lf 14564384969)) (node (lf 1139548161054703804) (lf 138003205521456) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 3825393685) (lf 112161125400630) (lf 8781478931584518651940) (lf 3825393685)) (node (lf 1564735) (lf 963865989043896366) (lf 1564735) (lf 1564735)) (node (lf 6510338137) (lf 1130481580922486792) (lf 6510338137) (lf 6510338137)) (node (lf 3162407) (lf 138003205652568) (lf 3162407) (lf 3162407))) (node (node (lf 95119098552453) (lf 131955757334595) (lf 107759119499332) (lf 95119098552453)) (node (lf 48933166964745) (lf 1008900880973873196) (lf 48933166964745) (lf 48933166964745)) (node (lf 16577781927) (lf 666610818430959630) (lf 16577781927) (lf 16577781927)) (node (lf 3359067) (lf 891787498379329544) (lf 3359067) (lf 3359067)))) (node (node (node (lf 11208351879) (lf 1144003926019784732) (lf 7969876223440722624526) (lf 11208351879)) (node (lf 131403384971431) (lf 131951864758300) (lf 131403384971431) (lf 131403384971431)) (node (lf 7852417093) (lf 7379562419573154644020) (lf 7852417093) (lf 7852417093)) (node (lf 16980549875) (lf 1130534358420930582) (lf 16980549875) (lf 16980549875))) (node (node (lf 1171593) (lf 918841537910636588) (lf 82468741185558) (lf 1171593)) (node (lf 12416622761) (lf 8264952079822667284510) (lf 12416622761) (lf 12416622761)) (node (lf 1810643) (lf 8265105220901695832128) (lf 1810643) (lf 1810643)) (node (lf 211114689265760) (lf 1130522266074546232) (lf 211114689265760) (lf 211114689265760))) (node (node (lf 253979) (lf 900825483422752832) (lf 1071946878650482724) (lf 253979)) (node (lf 17114325151) (lf 123156577386550) (lf 17114325151) (lf 17114325151)) (node (lf 106994141370981130044981282) (lf 891797947497889800) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3506485) (lf 1099008061853302892) (lf 3506485) (lf 3506485))) (node (node (lf 10847144907794593103878) (lf 1144037463741677664) (lf 1062958370959196230) (lf 10847144907794593103878)) (node (lf 118760746303684) (lf 9371846803936382615596) (lf 118760746303684) (lf 118760746303684)) (node (lf 1941613) (lf 972862741193359374) (lf 1941613) (lf 1941613)) (node (lf 3228009) (lf 1098953083654569992) (lf 3228009) (lf 3228009))))) (node (node (node (node (lf 1597575) (lf 3187075) (lf 747674509326467084) (lf 1597575)) (node (lf 1400875) (lf 1080950782456741916) (lf 1400875) (lf 1400875)) (node (lf 59929625468997) (lf 8264952088618760306734) (lf 59929625468997) (lf 59929625468997)) (node (lf 139104127590573) (lf 828747553519894548) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 11476787339) (lf 963859941058854942) (lf 6125057704176870785044) (lf 11476787339)) (node (lf 1482805) (lf 9371864809538799108124) (lf 1482805) (lf 1482805)) (node (lf 103367511432038389123694614) (lf 1080987067951611956) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16577880279) (lf 828753601303609382) (lf 16577880279) (lf 16577880279))) (node (node (lf 99516339626131) (lf 963865983540813870) (lf 82470352060438) (lf 99516339626131)) (node (lf 1466523) (lf 7896107270340352737310) (lf 1466523) (lf 1466523)) (node (lf 1024093) (lf 1144046260170244168) (lf 1024093) (lf 1024093)) (node (lf 3244301) (lf 1071964473856475204) (lf 3244301) (lf 3244301))) (node (node (lf 12819095703) (lf 918844280247222307) (lf 107759119401008) (lf 12819095703)) (node (lf 125907840344261) (lf 1008923975550238806) (lf 125907840344261) (lf 125907840344261)) (node (lf 7047258149) (lf 1130484879725854732) (lf 7047258149) (lf 7047258149)) (node (lf 3293509) (lf 9076464691784659927048) (lf 3293509) (lf 3293509)))) (node (node (node (lf 4630814725) (lf 92369916755996) (lf 8707836057283482812428) (lf 4630814725)) (node (lf 59926403915789) (lf 7379472334386467536924) (lf 59926403915789) (lf 59926403915789)) (node (lf 1062970472097464460) (lf 1080969475362652206) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 17114734831) (lf 85222084116500) (lf 17114734831) (lf 17114734831))) (node (node (lf 11610988677) (lf 107213927809068) (lf 828743702276407316) (lf 11610988677)) (node (lf 134702591025301) (lf 900812295054622750) (lf 134702591025301) (lf 134702591025301)) (node (lf 1777753) (lf 1135017065582231606) (lf 1777753) (lf 1777753)) (node (lf 1024123) (lf 1130537658029604902) (lf 1024123) (lf 1024123))) (node (node (lf 5838921751) (lf 1008905283517022260) (lf 828752495148138532) (lf 5838921751)) (node (lf 8389107741) (lf 1135039058096914462) (lf 8389107741) (lf 8389107741)) (node (lf 6376054815) (lf 1144046261109768278) (lf 6376054815) (lf 6376054815)) (node (lf 3522845) (lf 118757658394704) (lf 3522845) (lf 3522845))) (node (node (lf 319523) (lf 963882476215304259) (lf 972878680488017976) (lf 319523)) (node (lf 15503909063) (lf 9371729710346070769708) (lf 15503909063) (lf 15503909063)) (node (lf 7047274567) (lf 972862741059141644) (lf 7047274567) (lf 7047274567)) (node (lf 3342673) (lf 7231952413996934955016) (lf 3342673) (lf 3342673)))) (node (node (node (lf 4764803079) (lf 918841536836894748) (lf 738668409583337486) (lf 4764803079)) (node (lf 26941189316623) (lf 7379508363183486566428) (lf 26941189316623) (lf 26941189316623)) (node (lf 1513262256791060552) (lf 9298167915131978907694) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 1990771) (lf 891797948437413910) (lf 1990771) (lf 1990771))) (node (node (lf 1215997190170861578) (lf 138551552704636) (lf 6125057705276382412822) (lf 1215997190170861578)) (node (lf 93694038668630720082395158) (lf 7084333437505344225310) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 761931) (lf 1144052852273938486) (lf 761931) (lf 761931)) (node (lf 2089087) (lf 138004547862576) (lf 2089087) (lf 2089087))) (node (node (lf 5973155863) (lf 117660831105078) (lf 882795693897973796) (lf 5973155863)) (node (lf 8523358271) (lf 98967321231412) (lf 8523358271) (lf 8523358271)) (node (lf 12986944728738600517712) (lf 698140414741495816) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3326247) (lf 1130534362850115672) (lf 3326247) (lf 3326247))) (node (node (lf 125905424130181) (lf 1135024766928781398) (lf 972885278631592004) (lf 125905424130181)) (node (lf 44535120437257) (lf 7379562415175108132908) (lf 44535120437257) (lf 44535120437257)) (node (lf 197919140266084) (lf 738675560569667598) (lf 197919140266084) (lf 197919140266084)) (node (lf 3539291) (lf 9002902895471056437256) (lf 3539291) (lf 3539291)))) (node (node (node (lf 13356032135) (lf 774708756708950046) (lf 78072305549326) (lf 13356032135)) (node (lf 855780147877691534) (lf 7527136358968959959068) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 7852302357) (lf 1080969475765305396) (lf 7852302357) (lf 7852302357)) (node (lf 16980549813) (lf 747687708499165220) (lf 16980549813) (lf 16980549813))) (node (node (lf 1543675923) (lf 1008913530458210348) (lf 7969822184643240591382) (lf 1543675923)) (node (lf 1007677) (lf 864777994169139230) (lf 1007677) (lf 1007677)) (node (lf 1827027) (lf 1080987068756918336) (lf 1827027) (lf 1827027)) (node (lf 3195139) (lf 1130533261190987832) (lf 3195139) (lf 3195139))) (node (node (lf 1269899) (lf 963875884313002048) (lf 828753596270444582) (lf 1269899)) (node (lf 4362543153) (lf 900825489865244736) (lf 4362543153) (lf 4362543153)) (node (lf 1876163) (lf 972862740790706184) (lf 1876163) (lf 1876163)) (node (lf 3424567) (lf 1108015258960576620) (lf 3424567) (lf 3424567))) (node (node (lf 127004935774343) (lf 139654083887171) (lf 118754235842640) (lf 127004935774343)) (node (lf 118760746303624) (lf 9298077842039919706156) (lf 118760746303624) (lf 118760746303624)) (node (lf 13429788191944845590604) (lf 1062934733740933134) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3195245) (lf 639588118269378572) (lf 3195245) (lf 3195245)))))))
set_option maxRecDepth 524288 in
private def p36463 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x15142b25393869a0b1a9c8c2d526ad4e3e0e19252a6c31a649b0875ea69301ac9a4534f80d64d3c971538d8686092a9c5c39107514e2696f938781ba4c343d353858a0e1404259538381ee417a9c0c1f7051a4b0e9618756a6ff0b540fc537d833a114c9bdc50709654dc61c8804d26e14d269a4933f25c54de62038456a5c706fc97153778bd218029bac2bf024d18be370862ea6e70e2c16e82b326ae4cfe99f87aaa6e310dc1d3536f886a10c4288536d8a9214429a7d34f0ebd4dae2e292dea6d3017c96f53678d3a16529b2c567257d4d8e042816702ba058c016932522a6439c853818d057e4bea9b0c78d10351e7e0e182068e0f1c1c3cf535f903e204a9aed16f089a417a971c5cb25c54b3e94190e68f37173495f469b8e6e1d0a34bd2cf0f3515b634d856d0d2d4d6e0df85cb05ba07e29acc4a702b6439a9abc1bf0b9a07e29aac7e50abd4d4e0ce905ea6a3097c0fb534f8f1a1eb4970534d82ce454a9a5c18d00924a8a9a4c38b0b92123c1da534783ee4ca6994875ea44f003c00f9226a68b06349a1c00f003604929a0d2550f494cfe3f0875ca67b162c328533b8bc64ce696f92b10fe54cde13081f6a66b4b3414652b58e361e343d692de87630e2c1d844bb87260fc495a44b9897213fc25d533381fa03fc853818f02494c6e1c480710126083c8a98157214e063c07c80f7024a406482f80fd00764c6a998c5b1256d4cbe1c89226a64f16f43308699091a1254249916122d20e4c03f85d907860f141f7932707e6456c3fd8faf0fc2016c01a932d8e320212995c2dd05a14ca63c687fd0bbd4c9e1e283ef0bc616748ad5325806600bc80c42b38b9212541da409d8092008404e82b306514c8e0d092f2a6431f8438c531f80de024a98ec5d500e60f0a98dc061012e0032953c1bd254d4c6603985d109460f0a168c1bf05a14c5e022807301254c56075814ca62706fc16b81f9258a1792988c1bf04be07dc06c930f8eb24c3640b8724a617004c0078148a613003c0a542d18b82019c0fc42cd85a20c3416653078a920ee4259525380fe494a982c54f0c7e1b9292dc37524b54c0e9808c81067a2f0a980c333065a0cbc5e7415182a21bd43798bb082a32ea43788baa829b054400d814ca5ff070402581e4a5fb101c22952fb8202048a3b2c80d0ec94be62df85e2a5ef16d40f652f58bd61942979c101029515ee2bc857b0ca14bc63c687fca5df207c3d192de83a306f401c823f03a14bb60808128a5d717ac31542098386175c10452e9872214a41d552e785c620cc3bfc81d0efd203e410880e85670acc09152e5838a08a401552bf80be4afa971c2d703f14b862e692df87160eca96ec38b00d60ed296dc05102494b660e185d30b294b5e3f68712a5ab0c4428852d38a8a114a968c20f0ba601c4102474f810a1d3c967c8210e294b363fb92cb902e1daa964c5e1258f07dc962c7ed0fe51ef63f087bca587207c3b452c1a5621eda95fc38b076602143d1881f0e254af61f583d11af14aee113827ea573209c3e2c81d0f894ade1c883f5256b011c1d452b38b2a1b1c3348510873b0e241ce43af87160eba958c81f0f454abe27e850f08754ab60de81d08ccb1b1c33252ab871216741ee839ca5531c7c3a846658cca1442953c2a30b3e00f40e952a58b3a0f842f152a382020492375c55306ee1baa950c17706c604e40cc46db8d8a0dc42a386e90b9e0d1c29586db0bd604b2216c547253d109e21384df08594a7e36283710dd54a7624d929b8e1a1d1294cccff1a8a1bc46a152978a5e1b6a94ac40b0d92153c32286eb062e17d2096c6c30db21b6c33185ab0b29049e093801302594a4e0e080450b660af410881eaa52301441d24701801a1c0437f528f8d8a1a7437484ff0cd51cbe40e872ea51b0dd4376528b8b3e0742944c5bb0bc94a1e34c856b0bc54a160288128a4e305e493852838202053a376c6c50dd94a061c881c100a600aa93fc5ad08660e8a408c7f3100b207c40247078e0e2042701ce051c06144293ed2750fe949ee2da8053074d49e63f0879ea4ef063c288527590421d3a939c10306511d56080804f058a04a2385c70b0ea902860bf80a0a4e314441898192a4df14a492fc40708751d0692f8740a4db1b14375526b8d8a08242e985d70dd949a62eb8206a4cf070c1045265820e0522931c101029149860788284a4bf20bc3f1525d83ae092a92dc6c50a9e193c37552598386176410448018f3a1c7e40b871e8ef3205c40047118e221de292bc6c30db54956410879aa4a7176410347cd905e1f32928c7370fc91d8e41287628fa71fa43e9470d8e1a1f42927c79f0fc21d4a926c3432475492e3ba881d0e71492617c86b88dcf1b14373400b801600042ce839d248f178c922c79b10421fd2921c5eb0c4d4906113828090531c3c414523f86d62c0291ec1c5038e0ca291dc22704a148a61ac9228a4731e4439bc8250e6d48de0ea8349049548d615787910ee720943b95233872a0e5c288523188da126a917c33306622a4a916c1750a4e061a915c35b06b230a2914c29305c5489e2d883a8a44b1d343f6c81f0ead1e5e38887968dfb1bf43f685768ecf20343b34823904a208a911c78f244320bc3a047498fd21d22416c82f1059487e1a4824c8e1f1c3c39e521d82ea146c1988186a43705dc29d835d0331) (ReplayFast.packedGroup 6 0x12342de82d9000a456c1c4803b04aa15b42ef476b853e060409342958c06454c873815f22d2000c1e283f3052a01a48b042558aea1764001807107260f0c25085490386439c7468e9101fa4ccc015840d0a21093e127830f04a91d5e27c84568e4b16c425d46ff8de6329a301c0030aea070c107860324a6001a301c0030aea083c03881c321ce01a4030916120be17649cc4575a1ce44dc8a2935320be45ac00180670b8206fc392456d8fea1fcc410881f0dfe204c00685750d310ea604b80dc8573190c32d4295a1ce0a54001800704c645cc9d6916b057216f4967932a8573000c8b5800704c645cc2de83f300e644dc0e1820f0bb208140498257008203b480c905f012e0374394878d0ffa4eda14ad16b0006001c13191730b7a4eb48739153262244dc00183f300e60e4c2ec83c3091a098c8b982d922d616f49d685e305721fcc3c6881f0e12204c99386990ada45c42ba80032662456c1f98073072617641e184a10946098c8b98e911d1a1b848b78157088a429c28880432635098e1f98393094a4c7205ac5eb0c49001e8b5916104c645a41ea85bf052a098c8b4800722d6451405a90e722c20f540df85bf07164a9214ac81f0fe6179205ad16b22c2098c8b483d5000e057c05a937322a6166c8b986ad22e1098e8a2800322d645849d68007037e16fc2ef87f3103e1d5c0fb825f270507e62d69370816b06fc2df838b25f21fcc40f87570f464e5c0fc4007a2d645842df8003226e01c49ce83c507aa0f2c8b4915b275a011c9988093041e454c8a28005214e055c873915322d61ad41bf86930bbe095c99a40058006011c1c893ad22d63a3c745810d07520e942d6840f22da177c3fa87f71042205c07c80f70ffe1c743b7876b2032417c9b180970476098c12d80b5051e02cc30186010a4e0cc417882ef000e00142b98187052a1cf639e83090fd21e2a9e2c20f00e2081e0e185d3040d4ede8b585dd275b000c8b5859b0b3a45c4998915aa73b45ac8b083b38b7e0e2c1d985e4a6ff01c410792688ebf1e343af536380064e7414552c7837e4a2413092c6a6bb101c21f535381ee000a964c1bf04c24b229a6c04707ea4c7a952c7570f4607dc1da825f091a4a92946c54b25194c9634386b4a6234b8c967d2c50bc54ad628384bc8323064406841318262036a934c1c324d14a969a9814c8f8720943e15287a4720e027d7c38b269919963328511021211d215cc5bd0571206e0df81f88e4306fc2e0937e8e3316fc95a400380064512349c07b041102762df92de80073ebc8b5869307da4d74246936322c202749e2938f226e17040ae90e700fa1c640b190a724c606540ce905f2622000c04242b98ffa206c943409da59e3ebc349935d091a4d8c8b0839322d60fb47488e8d042e070c03f815d21ce12c48b992590b7a095c0b190a70202498c0ca819f033a417c02c8721010a00b4992802b031a027415c92fa8e4345ac38d87130f1a207c3fe8721254a03648ad809500a200aa9d4c5690bc14d8e8b583ed071616fc02f83b50f561e8c3f0881f0ff61c4c9dd936322e14d768b58faf0d260fb49db92cf26ba4f140ae90e7271e44dc2e093a90ebe1e343fe8163214e040495285e322b6166c8b882bf25094ea68b585c1037e07dc9e193a8a6bb4edc7d78693042e01fc0ae90e725064eb238cd16b0e361c643c687e10ffa1d7494493c326b94ede7d78693097e0ffc9db821722d60fb42628b8ca76f4eb40ae90e726b301ec941534d89220ed2967cfaf269a1a4e7d7916b22d21a4c967839326b21abc35893c522e645c42de859b0cc2177c3f9881f0eae204c9e393c9276e0f0c24684a70d32439c16e938f226d4ede1e283ef276e456a9e4c5d90ba244dc8b79337837e4cda9acd2cf22d23ebc8a9935922a64b3c7d7815b02c2439c853807d25054f1e8b5807f00f244dc9e1905ea78b01749e281c3226d1f4627987d1103a1f6a9e2c05d24a644da9e1c5c126a14f062ce93bf8b761782967d1691f5e45ac8b083d9277e1ac48b892cf27754efe7d7915302c23ebc8b0915302b6439c02f916b07b216fc853934b264a02149dec71b0f1a1ff42f253bb8b364be2967c05f22d60f6493bc5bf26710ece3f9881f0f460eca349cfaf22d6085c10e86af0d620bdc8b991710b7a166c33085df0fe61fec40f87e10e421e8c4098719277645841c9807f0bb2496412b9277078a0f0c24684a70d261a6487386e100b645bc226905f0272038293bc07f0bb245ac8b985bd0b36177c3f9881f102619847488e8d259e123425184a709421a4c87386e102aa45bc853844524ee049a967c39307860fbc8ad847f214e4edc02d92cea77745ac2de838b07b2017c1da82b3091a439c03d814f0202429c02f916b07b24ee60188084a76f00d4996c7fb0fc24cb29dad24525f14bc638d92f10bc14ece978871aa763193c94653af8a5211623f8c75f0aee1e343f853ad82c6429a225c44b0a214eae1c9807d09620f0a9d4c26126b94e9e41087fe88b3101c288445588aa140422c53a581ba4e8e40f8720900f205c4035377847616842109376a7434b0c1455381837e4e029cfc0430125202e318875f0f1a202a9cdc19d02951c9612f81f70eb2205c39280dd012e4e6a9cec23b273703e480c539981da08123c2c82f0f0a0c229a8c1bf26a14e5e09f83b4a72b)) (q (ReplayFast.packedGroup 6 0x4d041da53278f761e722f3c7f30bcb179c2b385e4a64716b49ae531d8aa60692948c5470ac93a267438e890a2145e687483d121c945a6382875ca2b7106c1ce400780de001c009814ea2a301943d187a7261a036c070809704be404289bc41b171544c6807841b226542969629310a14345e48b283dd22b1427e80e83dd2029001e852806f0102001404980f922b6427c003820f22aa41948a84007a2d2001c89892832141001e003906520c5001e00390a720ca44ea898c0070716415c8989011037e1e8c04b80370f5a1c2407e814ea13f04bc00283930786207c98785b90b1215e4948909f097e136c0dc81af0cb62c8c6898ce702de14fc1ae872b2442066284fd09f226e418483190450bca11ec3fb931d20b5427e89c913b213e179423d87f722664c763dd83a7260b103c2315137a26e49fc8a6c195029944de82b9131229a40440319136a2b701bc04980f9214a00148ad930525ee4b848b483d1000e44ec92c901ca5230404991802b081a115a8adc00500de03e440f83c30b72456c93d528b835e053293dd27b25224a2c031825f03ee1d6498680dd012e40741f3901aa52f4a5c3d1531b80c64f0a98cc5c103ed4c4e23387bd0ff54c462ce85e0a61f17441e15305841e45541e89150a5ef418c1e8905ca5c3450c1e89148a5a3418c1ee905aa59344ec1ee9132a58f45241ee9140a54b16fc96f9297a582119a948d06107ce418a945d13907ce44ea93fc06304be07dc98780e0a4f7451c1f39148a4d71e8c99f8e8ca4b3097c04b85cd21cd494e98781f2a2d34a0c8b4524788364aaa914c6bb0cc61ae28bcc3d1078e457a852c06f214a024a8b9c00720c2451c8539138a2e30194853505fa0be1e8a852d0a522b705340d784daa0cb16fc2f287f30fee4ac43dd92df08c601942078ffd0836107482d915b20c945be2cd85e6a2c3103c20d841d22b2459c8adc5ad074d42968ad82e900de45bc10a81c322c2429422a85d305d245c4349864f0d52198c35d5171a2e245d40b290a8a2e316fc2f287f325624b7c1d7806520c2123c83550a5a2c60594852516f85d201bc40f8214a2db13fc2838452a2d3450c82e9135214a405c0df825f00c600dc04b80dd0e464c343ac81f70ade053c07e8700a2b701bc17482150386207c8ad916182024c8c2298395081a00aa8add15b00de00141748215103e45b41e883c72152457c9989179059a0a9c8b48215103e115400291610c861a4c35a516da2b601bc00282e9042a207c8b283dd22b245ae26d91698ac24bf41d25161993e117464892fd0aa205328adc2e900de001410a9153903e2082850c00721424114853909ea28b106c01d859d248e4aaa89bc09704da439e06e930f03ed2086410916307a245d2853c7a30b9a097c82fc7ad0ebe07da80cc5d30409207627a881c905f151497e4825900e18c2410c3e7079e459240fc5d90785207627c84529033170498948178b824b22406c5990bc120262e092c68fdf070c93547e980b24f0a3f0c05d26a11f7e1c993188fbb01ac9b942b387160aca3e4c06b27211b6e0de928a885b1b6c216418782ea061a0cbc177032d066e0bb819a8da31afc36841cf837a073a0e6c1bd0399074e0de81d2831305d40c4418b82ea062a0c1c175030506160ba81848f330bac914419982ee06620fdc1bf03f507ce0df81f2876b0e2c1da41f7837e07da0fac1bf03e91b8e36086e2876f0e2c1db47838f321e0a3a5c7990e951cfe3cc873e8e671e64399478d8fd21f22398c7e90e611c263c687088e531e34394471b8f1a1c6a382c7e10e091eae3f087aa8e4f1f8439347b5901a1ed23bac81d0ee91e2641287888e07209438147b1904a1ec23c5c82f0f151dee417877a8fb7202440c47bb902e1eea38ec8210e391bee40f86fa8aef1fbc2bb44f38fbe13ca3ecc7db09e51f5e3ee84f28f171f5c27947898fb213ca184c78b06111e1e3c483088e071e1c184400d8e06003237dc6fb00191c16382800c8e131c240064e918b16189a747c06526d53a3603593569d170e4c98e481383824bda3ffc1c325a107462d181d08ffb1b1498247a380d64b823b7c6c3252d1c961c892908dd70e4493f410b82fa042a335c6c70cd508be0e2822e8dcb1b1437246e98d8a1ba2102c1c30409080e0e18202832705e40c941ed838207b20f5c1c103d5079e0e081e683d307040f44201838608021d2c39107490eae1c883aa8beb1b242fa46d98d861b6236bc6c30dad1b5636186d487870e4c1e1429d838e0a7223ac39708e907960e081e4834b05ec0d246dd8d861b721d3c391074d0e8e1c883a28ccb01ec93446038a9e4ec22bac5d5275515b636286ea852b01fc92c418f872249ea003c06500d64152002c003000a458400380652705001600180050ada09548a9818f07e645a40b290a700de0ee41f8915b26460e4c08081c3008600ac2068e8d1d2211e414a418f8006001412a91530bb2070c1c9806f1d1a3a441e184a7095612b48b48165214e010c080802b081a14440c792a28adb44dc9a9856d20bd038e071802a8adb018c2b6916b0b8206fc8a2825f268d15b6001916b0b3616748b8872522b50a569519171031e199212ac20f271d0016001916b21ce15d4038860322a6055c0af90a722d2010c9d6829501f203dc80c905f228a025c03080070726176413183c322e6) (q (ReplayFast.packedGroup 6 0x4b7c3d392b10f761fcc875427d84fa11862e9926681c7040407192f2875f09f480c42d180d23eba09ac6770b29001e2308135000e4f1422a4275832a06ea003c2d104ea4144003906102be4162003c2d1000e0fd482d9063000a0f14318427588c209d409a8071040e115213ac2d1026a41746ee8de108c207bc00383c5000a083c831905920ae17943fa87f30fee495495892cb0f761d7c83083f520b6428422a862d0b7e0ebc23384630a6e145c20c841108da1e2c3eb87610ece0dfc146828f0442091417e82748ebf41649ac9044826b0b4400383c5000a0fcc830813520c518c607c87231ff90ece2b490e085a30b442308071000e0f141d99149012203e480e80970c62081c8bb463180ca3a3c132938687670b440038065078a0eca168c007078a001416884bf07e62e343af80f90e46405a232c7bb08c50b4600383c5000a0b448b2813522c50b4600383c5000a0b445c6875f20361792168c46105a201c42ec820504ae001c1f8839303860f14002808d01f240548af901d012e00ec20d8631088a09dc050802b0aba119403090e9020211ec8544631a2ee118c3dc87b724aa20141ce85690ace18c280ac007078a001489d86430bca4054989513b800a001c1e285e50fee1eec233865b2029038692285e481bf038400480dea2731fd42ee513581b64b7a58fd2b1163d44ce282850f08a543861328630a14b160c31250558aa206923afd16507e645d2391d0a1083644f2230c46120aa0014003875f20ba17341e290a520c20fd4831872320b542962309055000a001c3af905d078a157494b475f878a0fc4831905b0b821c8e98887f524aa4292230c007078a1c8c03284610ebe44e41fa913b2266403e2df859d26751d7e0038723000a11841e2913b00ca16fc96f87a70f7615742334461800e0f1439187a30f5a1d7c3d3930d0b9a01941d6846104be03840fd900f02724382230c007078a1c8c3d1914925621fcc2e68461228e0fd4988914088c3001c391800522920eb425f83f7008e0f143d192b10fe61734406914b0b5a15742309131881e0eaa807d14d01c11c8e00383c5000a1c8c89a83f1227603e48999131201e118c99390a09003168404b803b047602cc400839ca02b131c5d04723800a001c39183c5229d1c8e1e283f101f21c8a808c5c10f7d1c8e03190110e46170498d87bf0fda025c3f9931120291c8e12f806322be407404b803b083603743919255073a159c3df5011a292450480885c1228a45228a8c5550375453e8a1872922c944fe20c92aaa27b4c9c2314b8da27a0fcc5c6513da2c60fc48ae44618f464b0423050ed8a521592872c4070871429685080f91ff9427e29586d4a0d720742b25069903a4e52390c0670e4141963c58734a0371fd492a90a101f2406a822c16520892e361fa9158963f1fcc9884769a14a4c6a394d06b263515c60c6812689231fcc234d2b10f450b460488006826b1574055cb8d08cd001e002800705a21ca4055905100e2207c82e806920c616fc2f287f50fe61fdc92a92b10f760ed4248906101f23ff4850905b008e136c1d28555081e11a2055c72905a2001c58f80ab20d1036e96084628157001400382d10e522c7c0308071103e083c84f90e5011603e4876913d00c2419480e80ab07621e9c3dd84670aaa136a055c061012e0e2c09a813b01b61c8c9d1930d0ed21edc3d3837f08c64b7c147857101561c02876d0ed227b41948aa50ed82be41948ba50e5a27e057c8a491470b7e03e496f90110f4a4ac492a87f321424504998914f21bf166c2f1509fa13e4592850c03b248d427e04580f9202e45842318b8d8f761fdc2f24b1f80e2207c8728065268d20964128b1f027232e2412c13f02762c02394c2d1000e1ca4828905520c6019c2e08825171a04fc40d906b8fda179a412c729000e4154168906320ae20940025067827e0ed2412c5c120a2022c043882520ba1e8c3d392b10f761fcc23193110bc2103c9a9905a904b17040338e8b261e41ac833932b04c2205c3ac856910491ca616880070e52427c83490e0a13f1ca41688007000a43840308215011603e484f90a107621e9c95887bb0fe6437c89d900f0b7e4ccc89990eb88c617842079352a1bf49ac09c9150a1431254248917321421abc89e50a1a4d6050c8a8509fa2ca44d48a190170b82208255fcb8d02762afa834cb8d027e2dc2394c073078616e498782d1000e1ca432d8d13027e32f2394d0e921be43ac031826d03ee1d643f688070fe64ea431842d1800a427c168905500e2207c97b42d1800e427c8288729000a4bdc83192d11d161704998906b20d20b742cd932905a1427e84f8071103e1ca400290a1008e45aa006c00d01b9119623280dca1cf190c22a50e3a4a6038284fd09f000a439c8768005000e45e403080f921c6208497050ed8b8217348b250e7a26a0f4489d50e3a03a0f4480b509f800a001c3948073261e0f0c2dc90e300c215e407c92b7213d438e87190e921be43ac998806304da43b42cd932903ed427e964909f258e208604b87bf84be439a394c0050e5201c48a94729800a49ec410446588ca1ca43df527b80e60f0c2dc80f924f54d4e2cb83a6a68f0ecc87450e1a1be018c87290a721c14d0616a926aa67f070c01553358ace0e72006d30d0019438e87483dd21c54cce01d85bf248e) (ReplayFast.packedGroup 6 0x2ac7fd908700b246c48b5912f22c24064042871524ea48ec8bd92e10fbd48ee8b580ab1ff6421c02c9135225e458480c83b30ba6013c0f2812702520d3c00d8205031a48ea80cd2190b360a7c989871524ea49ac0e99018a4d702ac9358ffaa62702ac7fd808524d700cc80cd01922f5458689780ab1ff6458415f926aa2c3421c8d8913525f245ec989916102514c4e0558ffb0092014482191e925c20f943a99321248d4be602785b3058a07aa8b0d1350766174c00d879ea26b45ac0558ffb210e016489a91e9006a4bc289ad13523fa02ac7fd908700b2458297bc04d074945868b580ab1ff64584978d05b010945868b580ab1ff600b4019917b0b6a45848a5c3ef271544d6843914b226a47a28a5c5bf01563fec1ec914aa2c3484c82d9160a26b02ac7fd8059258245ec2df83d925a2103c89a920ca2c302ac7fd80850066059c8b0917aa5c3167c7c052d18b6a014c1d5505ba642416a966c2310b2e07a2964c29d0afa07aa963d2cb05154b062df83d90066167c8bb527b845e0ca22f9c5f3045d49ae0ad91c6a4a7167c2dd905d1f01491e017921780b202121d9d247076545ce105938e8767494c89791730766410c90b92150b7602ac7fd926b00ae017402c805f2322421c8fe920d228a47a494b9213033a49ea94bc4a707de207a93dc0ab1ff6058c93190dca4d745cc0558ffb0766410c92cc02f0109494e8b980ab1ff60ecc821802f00b60214923d173242e48542dd93bca48b014c9c55179805e16ec8bbd2f1010945ce90a916b8156456c7fd44a38946128428843b3a42a02ac7fd83b322b70fac9064805881e0e721d9d15b01563fec07a908700b2021407a9087242e48542dd8713264220143fd91b1076617828b0c20b238d09b61369318a2b7483490a802d01563fec019917b006a47a401890dd22c248642cd915b23fa485c2dd85e10fee1eec231840f031e0fbc909815d02ce44bc8e39165831a04048b1c2bb024545862da82c50756031c0f6515ba42e48542dd80ab1ff6017c898d2df257e1e9c0168033006a1eec8bd91e90b6a48348988462a2a716ec99d514f80664afa8a6c051265d452e01a92be8897169c7c04447888e112a8a3c5c7266d450615d81eaa27716a41ce51398f421c6c04250eb8b52456a830c5c5005e4afa204c4090be9415e05590571ff5416604292d703ed415e1ef920c854f0a9c89747ab8f564b7a80cc0ab1ff6056c0aa91c7057643726f0c5d904090a9e0aa90dc815703e405582a7238e083c8c891b1203244bc03392150b8208448bd9043007208dc36d874d0fda4d4484381f704c2485c93a87f51bc211348fe920d20370f442f040aba41a410c05590572036024c1e283f307ea47f48f4875f2429406e82191b1008e01148f4917b049e08dc80d5057a362015c039807100da47f48c89259210d406682180ab20324d348f49057078a48343919214a0af410c0559019269a47a48d8931f008a45ec1278237241a406e20d843d1695406615391c723620844107917b242a46442cf82370b823e043a6875124ea1fb496587f52636421c90685e105160f4480c482180c62082153c2a724293e0601c823725591f7e2b890428ed3019c16a881a854f46c41539191015617043ef91fd1bc2177c3f987ed26361da48438067225e3df625393149bc302ac2ce859b23d24cc490c47698b824c6c0fb908704c21da23efd14101561f7c8f493312432166c15391910b8246c483085e28fbf0a9c8c8806b0b8216741e5933a854f02ac90a82a707e60fd48fe91e90b3a44e221ac7c50fb10a9e153820d22f610d405582a524324cc48f49215241a0f742f287f524aa428482c4435a42a0a9c106917b0b3e378403880ab1f023df489d91e9086a437482b928523fa049c3928105103e14c420384a30a2110d605582a7041a45ec90a913b23d243ac2cf81bd00e23e047be803d254e1d3493a87f50bbe15bc2dd85bf242e47f43ef930f089a0e9425084a7210e111489780610a2203fc37d843520350a9e6f08071273e43748a382a7054648648bd80450b6607aa8a3c071242a024c875c047008a47a489d917a9bc348540558de1266247a414f80710b3a44ec8bd8045041a43aa89dc59d007e074c93a87f50bca0f749064de1853e01c417480ab243244ec8bd85a7242a378482b91fd0bb2207c25084a3241a451c8f4803f07ba074c8a4d27d0bc9451e03882cd243245ec2d3829f23623e047be8725080e144421a9043007208dc0e9875125960a2c12b9266a0af45ec90a905722830f4490650578b7e4be43fa87f324ea4ac482b4de181560f141f983f523fa47a497c803f1bc21fd289dd21900e2011410692150b3643ae87591fd012644e62df80ab078a0fd497c920d23d21fcc3af92b1208603cc843806525bd43ae106938ea1d30a2c870d2cd0bc942a60228092a0c31fcc3f6931b20c1418e0388092a0c303dc843505da4ea44e2055d20d0156133490940aba42a484c1f380aaa0b71fec2f2505981f2410a82bc1d300024b7a828c4910bc14116031825f0b824e0280dc09720854066130876923f940562da81ea9ffb0c5c1284faf8b6a07a2747c5490965378693a81d28ed3113490b44438b821da221ec43d09f2110a6eec5cd00d6098482f4b8d8bb203b410247d78c36195a3afc59d276a4282318c5bf07a2)))) (q (q (ReplayFast.packedGroup 6 0x13f40bf940904765004473802b07221104a06c8f50842502e751825f1bd550266d38d971b4a097c11c88e6a8031eac11d8311064609443d592ef27e622f42c0850f0a0a13f421f845311ea50049fd54078a0a4fa61c9845291ef05f40bf88f6a5df1eac188832304a24fcc28784fd087e11340be817f27d208ec47a93fb083a0e449408eab1e5200ac00285cd00d616040e883a70e9a0f1497753e982fa05fca038da5047223d49fd83910056164c2c085890b1e22f41d3809127d1501e2268db71b7605f40bf81c1250200ac6d993fb078e233c4d1940581220fea96bd2d7010923de0f481c10afe00aa47ac17d02fe23d447b802aa7f74fec20e84191b654fee6dd84211e1d1eae188832304a24fcc0be817f1b8e3ad43d5802b0382160474b8237117a4fec78d94011e6617346e381c11d2e08dc45e80390b02500c1d383c5257e02446c354038a1e13f421f54018a1e13f4a00843f074d50061f88216a7f70c44191825103823a5c6e382370a1e13f41cc844127f223d23d5c311064609449f98f631d6a0e4c799806b0b9a0e4478d83cb0b3a1eac2e687fb20363d1a9f9c50f02fa13f40bf81c300560e441c9857f08824fcc6e38f1b1e6600ec9fd8e9703d208346c38f6327ff0f949fec5bf257d4fee1c88f1b046e23dc9fcc41b1e8d23ce1c98f3307223c6c1e586db11e622fc3a980912642361c9fbc05f01094fce27e850f072211049f884fd0a1e0e44220823911ee4fcc6d984191b754fce1c893f2a7eb49d43fa85dea7e315fc1c893f1047623dc9f9c421083a3c3a9f8c17d02f236940f4820b041a36bc6a88161024a366a9f7cdcb1b8e1664188832304a236ac0be831902fe369c140826111ce08e46d281c1250200ac6d983931b6e01ac1e5881691cf05f40bf88e711ca00aa9f6c2391b49079e0bf817d250236cc022804f1aa2366c23f8dcf0b6605846d7820b057a079a9f5c0ad03114fa610b81c10056077c2ca53e78c0e184c2ca53e586a614cc9e692570cee1a0a873c3b901e2439a9f1c77f0f2517c636485f10a214f860e281c304fd4f7e28d9164a7bb05140a3802aa7b714e436081750a361e229e3c2c5278d4f661168284a7af0e441ca84388d07184430285948cf719ec3418594a7ab14dc29c8cfca7a70ef41fb52b58196064a22dc549256a116a9e8c5390a762c6a9e7d1d71fca0f348f652b98a3e19c436892b927954f361a986d8a79711b42628484a6af14cc9ab4243865e0a2412153c98b161a129e3c5b303d91046275841109050a1e351854b0dd10a0e143831705054f0e076864305094ef635187fc8c071a8c30153b780f20f0a121c22104854ed630b8438a76319041ba926c8407175c10153ad8ce20aba1e0c3c125f94eae1a39256a75301dc100539da71e11529ccc29305bd4e5e20680a0a7230cec89786710e7e20ac9ac533d8b0a4cf2334c66908e94e1e11982aaa70701ec93153818cfe0b229b9c07b04014dc62d781e6a6d71c0c3be82dea6c716cc2d786dc89db0abc3b887770f0a1e342768484a6b317f429186d0a6af0d4c92b42ad860e08cc15653538c8603b422b534d8cfe1b629a3c4e309094cee20680e501414cde3828576a66718543048594a66317ac2d58624a3630d448d8526b817e49aa98cc22701da193c1ba8284a6270754163526b817200aa922c1d5042548ee1cc843aa43316b49c5521586a214ac36c52138efe1d128d8c52b236148362e98202a3fb1cfc3e551e983aa0b228e3c3bf0b293fee2be8ffaa363186492b5191842242a28bdc61b018e09428b5c5f704a1459608a8186a2b717f4557514f8f8a120289ac2a10f0944c61498784a25f0cd428e80ad023a062a86ed05702d1421e3e98834a0af1cdc3965043849608ac3124ffb8b1618920f2c04f03c90ece2d48f8084d7040494040b18e9e3e02055c0b1076602ac7fd904300be09aa821c0b1076609ac90a85bf01563fec1ec91309eff01dc13e4f7b8b3e00cc38a871324ea1fb436d81d326320cd411082708f0f0f642df914e8ed700cc3a792e084e3170402e931910360a4c1b082710ece1e1a3b0c5c10b3e17821d7cb7f03722e3a153c5470dd109ae22691fc81b701dc1d740b181b602ac7fd908700b202c48f48035010a4c843fd826b26224852135c2a72322170490a40db8162415c8f440b1854e46440558ffb210e01647bd8f7f0162485406d917b006644d42cf80330b82016438a871324ea1fb436d81d30fd24c6440d8293066a099c13587850ec2090a06dc2a723224374028876b242616d4968914b2716103c8fe83c5241a036c3d1476ba42a02ac7fd83ed0ed602c482190dd00a202ac7fd908700b202140ae8167006644bc8e3916522f51dae153919101563fec84387130fda48543f491b08163485486e805122b64cbc90c859b01563fec8438097005e01649c583a50b6a103c8bd80b10e2a44d2058c0ab1ff600bc38e927501621dac0e9515b878a0a9c8c880ab1ff6421c90a85c1248e1c4c3f687e12361437686e921522b646c28b0c5b52489456e153919101563fec018908700b24c6c3ae9321226b456c04242a7854e4852333c66705391f7e2a786e8854f44d41d985d3203202ac7fd82a7226a0ecc2e987df203301ec3cf47dfa2d644d40558ffb210e0164897916120321f7c0168033006a45ec80a91e88fbf) (ReplayFast.packedGroup 6 0x5549858e52888313f428783990882029c6d58edd08421714188832304a2240c022804f1ad6386447b81611d8523de7718e19057a23dc5e34ee39c3211fc771490389fa143c1cc8441014e36ac76e84210b8a00b4188832304a2240c6b58e81084216840e8875324f20e741ef8ed09207010c89e8e189017034c89945a38a0a114a053c0a706220c8c12885c50b463c6c4058d87008a010c72193ed09fa143c2208dc71e8e106c89e480b814e17142d18f1b1b8e00b47b183e510164ffc799844d1ee616ec8a28f469017029c2e285a31e36371c7b183e51bfe491c38a925521423d1a2d1c04700a2361c72181551ce205ec98540a78b8a0c4419182511206029c2d1808d09fa011c021850f088244e411d880b08422fb489e8e3707b638ca405c04704763c4c9fd84cf17d9168e05385c51206168c89c47ab812e02ca2d1cd7f04760c4419182510a1e141427e843f1af610742b2855d17f5029e188832304a217140538903227208ec016850f09fa1eac21f8d7b083a03ec8bb880b1ae6168c5f6844d1aee0f446c145a38b460fbc6c18d770b7e406c93e81d0a2ef08ec20e85a122ee0f145db517797da11341e38d768f5744e428784fd008e1104023823b27f61eaa89ec179022e290289cc02d1aa2011c0228db327da36946e186db0ea649e489f8dba976f44f41ce490392062edc6db80811c92029a5dbc9030b8a00b46e1805f0b320f642df9176920702040538bb712061074853cf291c93113407d4903976e143c27e843f0102029c2e283110646094407d8903047602048538bed1c9211341fd50a787d611347974e4980a205e4520844d022e38b25dbc50f09fa10fc11d85c506220c8c1288bb70cba2ff25dbc05f083a4fec7a1805325820012481c44d1e5123de0bc8115148123d689c839c900310844004803900649e41ce40a786460c6405388f381da0a12405c80b00a6011c6b1480b9ae601147424779a616396a0f3c0511c22043e0be817b02aa03560a48e4e814f1714188832304a2079c9f680d51016029c6b1810f11e639fa087c1e71016029c6b185c5005a043c9334601a5960dfc147410f8b7217647438e9500be16641ec9176814f168c47a880b06220c8c12885c503ce03542f493ed03a21d443bc8601083a35ec47a8311064609442e281e701aa17a49f685a303a21d443bc8601083a1d4c9fd81bd27da17140168311064609440bc80511c66195c52380a7021e0f149298f42821f240c0bc8a4717e6043c041870491eb202c188832304a217140f380d527da00b46d28d510b464ab43a687ed11ea369c02e914691eb36942d1802d255a49d43fa8dc30b7617841f283d907da36cc6db8dbf00a24a5c6cd81551b41202e188832304a217140f380d527da202c6d285a3008e17a401688f52559202e27e850f0b8a011c2208311064609440f380d50bd24fb440585a303a223d63a8877927f61802424c2650515202e0238e8508421eae0458b4a81ab4fb474c85a31b9600b428784fd03a21d443a9871f24f21eac02380511b16392421f8f4b083a143c0be850509fa142c0bd8bb715a602cc06a8e0302c605547ae8e7508a2129c9cd47ab9b9600b4287817909fa110478f842114820e743d58d8b0086045c72447ab87be3d2a0f3c5c506220c8c128850f02fa05e427e817f2502013c22081e71e3e372c7248421047629045a581db022a2f1a0f3c4fd0a1e05fc0be9281088217140228311064609442f487ab03ce08ec40584210cae2ff2405c23b1ae6202c75182050bb23c2c78b805f07b216648bc480b84c22d123d5c04f008a05fc0be9281005a076c3d5823b101635cc71388491d4623ce13085c700ba0a2c96181f6909305fc0be928104160584775480b847605e421085a126ee29045e3880324f20e7408e8d5907ca38fa3d5c5e9008a079e6a887ab03ce369a3d5c2610b8e017440581f68b8b0c4419182510a1e05f427e817f0f5623cc0e081c9250223dc853802b088223d42e2823b27e24fbc6e145c5872613f42878441064605e418c8dc71ee63c6c79985c505023ad4130891d015a21222e2c5c5007608346c38f63079a4cfe02f92ef810a4ecc98848f586220c8c12888f302fe05f427e850f2502110447a93f706220c8c12884fd0a1e05fc0be88f32502110447a81c10056429c0e487ab06324fc4140933f27e523ce3d58311064609440be831902fe4bbca0193ed11ea23cc14081c300560e449fd839127ef371c9fc8f1a91e74fb447a817d02fe239c9f9933f1ee63a5c13080391d6a070c01588f31ec54cfe47388f50a1e05f4282817f083a3d2c228826107264cfc75553f391ce05f40bf8dc71b9609846d381c300560e449fd53eda7e64fb46e353f3846e08ec74b4eb9a7e6099412f8eb8a7e7143c28284fd0a16378c1308e02a5df0c4419182510a1e13f476e92ef1b551eae188832304a2143c27e87ab1dba36ac85392ef887e3a0411f88f5083a3b42853cdab1dba0c4419182510a1e05f427e817f03824a0447b802b08823b241c984210b4200ec76690a713460e7404887a11ad61c6c9fb50a787963b623d5c31106460944287817d063213f40bf93f30f564bbc13f940103824a040158441072650246d38d971b6636dc03190a70796370aa04c23b281a239aa00c31906220c8c12893f325de09fc3d5850f02fa)) (q (ReplayFast.packedGroup 6 0x239a4d7c3ad00aa22fe28785050bc703dc22940a582fa05fc45e88bf0055015604780550bc602924cfc0ed01f5044e042871524aa4d941ce40b19e3e37ac06d8ea2814b143c0be817909fa05fc6e18d831e863cbc01783d30716017c4d780b1046e3a540e0928108760fec545899f13460294015804f1c7e044c38a80848227044c38040b19b86360c7a18f2f135e0f4c287817d02f213f40bf80b11d2a0704940843b07f62a2c5f689a30056013c0f08e3f022a3212058c05f07a600bc05849af80be0f4c017817d02fe106c78b92811d2a02c69b280b08bc701546e58d83135e05fc0be8393038600ac0288e3f02aa39b494b85e2935f023c02a8d831b9626bc78b4dd982aa39b24d7c17f02fa0e4c0e1802b005a370c7a18dd91d2a013c71f9173135d37661ef8dd8971b37845c682849c9305547314df78cee1b626ecc3b3249e43aa6e5c055011e370c6c18f431d62372c7248f669b970174017817d02fe09848a387590eba4b2c990828b010a08dc1ef8e9525023c5a4d7c1611df1178e0b18f548b8b4c2c73640b3a55202ca13ec033005e36920f3c097271101560f3805504fa35ec1e88e491aed09f602a81e707d60f6485341e780aa05f40bf81e7250209c613883e507d63c3a138cd7b07ba35ca0f3c055011e079c0be817f07da0f941f583d91e1e3cfc6dd8f4b000a3ca41c8823725c21d44965828b04c23aac0e192970056398c02881551c65079e6a88d8b1ac616ec0edc59f01ab4fd4970405581aa01540ed8dbf0b8a3a6c6d2859f006639e499087fb0bc216ec7248dca83b703540f381db1c92143c27e817f02fa079c940843b01aa376402a827d04e23c4c200841b1a1909c606a81e702fe05f40e083930056013c9408ec31c4e05541388e5a84fb05fc0be92811e7e3b0c78741e7811e035402a85e304fa079c73a8df683cf023c06a85e304fa0e4c6ec805502fa05fc74980051d7a3a642dd91451d0a0fbc4d781e700553af604780d50bc6392413e4dd9811e035402a8ebd005e37640ed93fd04fb143c28284fd0a163a243b5925300ba016479b8ea704fa37ba76acf0b0f0e3a120edc02f0a1e05f427e817f250210ec1fd81db1d9b4ff478541db805e076c79485bf267d076e0e0817d02f205fc20d914513462e2c54585bf0056076c0278c85022a38b26ecc0d5011e015475e850f02fa05e427e817f0726376479f8df71d260704940802b1e2610ec200804f083638dc08b8a8a9bef1dac92980591eba11346fb4dd980aa035475e8dd90cb5162e2c5862a9d870e4c76687f524aa3b0c850815504e2398a766d3c10e463d2a6ecd05b1bb13b0e0be817f03824a04015804f1c6642847134dd9805e491c042805b04e2376273ac76b24a6016402d82711cea37662268dd89d7b36fc2e28e9b1b4a00cc82d8e79810a016c73c4e9b8b8a0e4c0be817f038200ac0278d9b02aa39e61388da08b8b05f40bf8db70b8a16fc02f92811b6636ae01a92ee8bc700bc9fe45c59b4a1e1c6db40e18a1e141422840d59aa203546b987231af503566a8808f02fa05fc0704055811e05f40bf805501aa35446b980e1a50203846b140d5811e03546d985e5005e1fd43fd927526424b840428e8502ce017c02e8eeb1e1645cc75140d5811e05f40bc817f250203546d2859f006617943fa927503a60a7c0ae81631b42366c02892fa81ab03840bf817d250205f40bd815d01a903868a492e080ab023c82d85e31b56038401a839908f611e402a8daf21423bc202ac08500aa01740bc8ebd26ea384a02ac08500be05740be817f03863a6c1058e791c5a01542e24e7982f205ec73c4e9b82f205ec042815d00be3a6c73cd383024e0afc73c4e9ba71e38b2729c17d02f2013c09245e39b5635446b785e30b7216f42e08d931ace49a4933820b04ae358c11b90e88bc716740be81790bc611ec3fa8d5924ea11e41d98d8f1ac60afc027812a9b5716740be81791b56178c23d87f524ea059c6a88d59076611e46b18d8f009e0b140954dab9b561fd42f24dab8b8216fc0be817f24ea11ec0b38d511aee359c6ac83b30386358c02785c5872600aa11ec5eb25b1023e0be817b0292023c729823d0b8a240e0be8179024908f60478e53047a010c2e2c1591c3108f6729815d1ad5023e76c823d011e17146b583eb1da117160238ec907ba3b42138c17d02f609c2047ced9047a3b340168dab0a1e05e427e85c5008e01140218ec91d023864768843b2142106c3d0870b03a60454515808f1515171676c823d1d9a00b476a8dab1ad6171404289031d363b0a766c59d0b3e3b240298e809d373a6c3578ee69d374c843fd8d4b8b7a178a481c71524ea49544818ec921423b42481c05300a23a049538e188b8b05f40bd805f00b63b347298271894e054a11eced51db2352c6d580a702fa05cc0bf85c5005607040e185811d023a6c01c859f0b82240c77185e10fea1fcc3fd92750fda4c8495681d3047a08d490c92b707de35ac7669061248e09c2771c581078a4e2a481ced11b563b2447bc3dd228917167688ed91b560e4476490a10f3a1eec20d83dd08c511062c1862a83a3016c04240a78b8a029c76e8dab08823b240298e81047e011c6b5802d03a21d443a9871f26423b64768841d07d602cc00480848883029c6d58edd0b8a110411f8e81009e38640228d6b02f6) (q (ReplayFast.packedGroup 6 0x3d0a481d1330ed7020402a807901f51d3e025874e8ebb0144481474f8b5e09240f4471782b23bd22b7c0f900a903660218124814f3d1c06c80a701f2371a06ccd870ade03620a0c17d02fe070c03f802a81b3050474b803301b237fc02c80850e2e1eec0bf80a71b8e1d3c026817906460c44126930501a11d3e0a08e971e3613f4287843901b237fc0538dc702f205fc3a78d8707be016437d823101a20124721816108f611fc77e8f590d623dda3a7c323062205e40bf8041049a034237dc5a9007e1d3c9564141814e371c0be817f0382012c0a08eb50df61d74940802b1e360e4c799876b01e6361c405c0350f351dae0538dc702fe012c287817d0eba0704a03802a8ebb029c6e3875d101603d46ff475d8df6050475a80791bfe1d7478d8edd08863d8a3aec07d00f201cc6c380571bfe39c437d81411d6a029c6e3804b1ec6056c77e8edd04be1fa43ac875d25964c841458085046200c440982bb1c851bee37d856f1b0d1bee37d80731e660f447b146fb814e371c02581c102fa05fc940802b07263c6c1e38f328283143c28286fb00ee050237dc0a71b8e012c0e0850f02fa14140bf802b0726114c06cc0a701ea371a053c0a301b237fc053876b17d9029e05386fb1b0e143c27e80a3087e0f141ef818f1e351dae7b186fb1b0e00bc02e80850e264ac43f6871524aa029c06c8dff02fa05fc2e090a110363c6c940807900ea3ccc8338e70814f1bec6c3802f01b2353c0b98e971ec60fac2cf80a71d6a01748bc80850ed63dea053c0d91bfe028c03b80a697db3ad403b80549697017404246fb81b237fc0518b4a81b3143c05180d91b0e1414069845300e6029a06cc0d30a1e028c28280d900aa050603f845281b315bc04b80591d6a0504738802f248e1c4c06c825f1db9050675a856f0282491a2b7c3eb1ec5050638992b102fa05ec3d18f3300fa052206cc1bf27461fb40fb81f301b215bc0a086fa971b15040cd4b4b80da029a5a2c5d50785247613892ef1e1d246603f8de091cf1e441c048cf87a24a923dfc2f5070d1e8607380fa8e470f4c83045a380aa168c0738d548e1709849d091468b4735446b5805500ae025c2d18d7700fe359c8088d828b47034c2d1427d8f0a1f8a102c17d02f200c413e91631b35079e17c838681630dfc4bc40a58b822082047c0630f7d01560588f4300aa239c0e180b102fa05fc0f3808f008a00ac0bc8841022e394c719408f8162023c47381e700aa070c6d38f0f0a1e13f421d83230622092c48e80a5169602341cd8b4883cf015447381c31b4e02c4787859d1b76023c0be817f041a00147c092750fea022c01583931e5203861e585bf262102c602a88e70386369c047817d02fe2e34058820d168a038478b8e951e5e106c01d82370b524ab41e3924f07390386287850509fa142c07081e7214245143d085bf0e164b8474441e79e163a142df92e10b3e4172058c05511ce070c6d38bed123202c4070c3d107ba3c2a058c91917da239c07085d3040a095c5c6862d00aa070c6d381ef0e463c2c05885bf00ca079a391c17f02fa239c0e1872300562e3428784fd00aa369c21d841b119d1c8e0478bed11ce01540e18da7171a0c8c188804504961c8a48cc08f17da239c02a81c31b4e03842e98205171a0c8c0be831102fe0e4c01580450496365c391c723008a24640468b489b2f0f743218919169d2fb6473850f09fa01540e18da70876038406d808f171a0c8c0be831102fe3c5c20d9133072600ac022804304963a5471f823722792e366e188e701c22e3406d80550386143c0be850502fe2fb40228d9697db070c6d38db307ba143c0be850502fe2fb46cbd3e900552fb60e18da71b66010c6cd8bed08fe11ec6e786b11b7d2fb60218d9b1b4a0c4418f8daf058e0a8c0468b62971b015447381c31b4e36cc107820d1b8636bc6d2808b007e16740be817902fe00ac1c98db70b7e406c3fa927503a64a9c14f812b1b35038602a88e701c2143c2828451038605f40bf8b458726022c0154a8ba5c24b1c3a840e191ce0c8c18c8b8d01c126be1c98450923b36ec11b80049233372c6d9490182364ae2473ca8b06220c8c5f6824b11ce015404780a71232247475c89af046e2d1497087510ea64b2c93c89012142502a480c5ad008e029404883a71b4e240431f86171216241c378828e968b37ec12f8eb0935f39fc12f8dde923b023c48c8319064609fc4d7831117da092c02a8179123a16044728847046e02b4743891b09764aba48ec8e7011e246418c832304fe26bc1888bed04960154287817d09fa05fc6d3843b1b2e24740158b45046e3a141ee8e94968b022c5a24da782fa05fc1c880470055365e4738319064609fc4d780550a1e05f427e817f08762474015808d01162d4a48cc9af11ce0154047817d02fe36dc6d38d970726246401580471b66398c2218dc2923301544738319064609fc4d78db7011e369c6cb825f0b02230404889190976398e6d983dd1b85396e32182809b9708dc74245a38a1e0eb42d14bed80aa143c0be850502fe0704022802b0726114c545c0f700a924761c98055011e36dc785841b01ee0e4c7538323063209fc6f7825f1239239e02a817d02fe26bc794839311ce0704022802a91cf3aac6dd8055011e0c8c18883190496001411b80f704fe37cc12f8b450116) (ReplayFast.packedGroup 6 0x207a409c0531025192e1ba864b03fa49026dbc52527d536ce292928727d536be28f8117067e061a6d3c37301e206926d2d3230875368609c921a9b3719042b64d979b8236fc2884d8ba53a06626c3c45709f215926c1c53f027606626bbc365247d35ce26092309adf154c1bb86e89ad719fc36b4d678c7e15b26b1c31d061a07541264d5f8a4e06226aac6490d421b926a8c547163f1a8c372491d80a24862311c6230edd240e322859491870dd432086e6917f1a849b3480586ee154c2b686e90c724d9a043c0c3069e075417b9237043a0c74043808b058e047c972443386ee4c72180c04b049207b2173c42f08661442172c2e706020b92333c1030ccd1dae02883aa8b4701bc94142718552074a0fbc4d70d71054e0359152805b4b3c0fb400382a6000c6bd82711aaa00b46bf85a3014e360c1f3876b1aee0ffc03285bf03f24b7c58f8d728ed700b400181531afe35ec6c183e71ad609c46aa85a3014e05e40bf83930ed605046b3825f08864c6c6b98759086e4b2c068823105151dae6bf85a3009a01246b9847b1ab109c60018153100900b601681538ed601cc2b7402d800609c41e2876b07de35cc6c1839302a605042d180491ab2012c6b1847f1b1e00b46c593c10fea49d495386b11add00b600185a30ed60e4c13881530282029c1e283ef1ae6360c2ce802d009235640258d6308fe363c2d585eb25b2198c6c985bd26221fd493a8da082a70fbc6b98d830b3a35ac1e28d670886355422680791ace0f146b5817d02f6362c40b80670772054c6af42718006360c00185a3014e07e413880031b06000c05385a303f235cc6b5876b072622fc0a08d6701ea110c6aa48bf8b3a003c46187f5278217846c585bd261e12946c9476b917e000c3b585a2918749d42ce802d0092012c6ac8da11ac5044e0358112900b03d42d147e981f2084a3bcc17d02fe2304461802a8ed7143c282872981ea114a2e2c0f500a9081618c926c8227173482f410f8c4a033431340038102029c1028003078a07e41388003040a029c1e281f91e2e0f7c7a140038006043c75881131e5e17142e6876a8b8b000c0878eb100ba08143948f170102029c3bc8e950b5e1d3c12481ed04360aec15e8e3f08fe3daa089c003021e3ac402e82051db21ca478b8035014e05e40bf8113001e01e43bc8dfb010a3a5438a8713049249543f680d126a2103c99a41138726000c102817d02fe044c74a81c1009600aa089c205021e000c758805d0fd1043e001820502f6044c1c98141021e016c2e2410f800608143948f1702260e4c0a0804b1d2a16a40248e3f00fe00d4042871524ea043a089c7291e2e00d4053817902fe3cbc02f88051d2a092402580d1081e044a402c05f0fd31ca478b8779009238fc0b08ef908fe11ec7b586b11ea91de63948f170b5200d40bc817f010a1bec38a823124aa20140684729814e1b6e2d6804d1b4d000e1028081014e05e40bf86db0e5200b401a80331b2e000a394c6db1206081439487791b0e0e4c0a0804d1e1d1de610289030e520e4c3f48141009a01243bc47e992061b6c3f4817d02fe247494080051e963b44755859f17d91fa602b807f00f23b443f48eaa8e531ca436d89031aa2361e755805d1da211343f4cdf325ae1fa26a8c72907321b6c48e4bed80ba205a48ec0811e9616ec755805d12391ca610289030726050402486db1c66240c10286db0e521c5493a807f07260504025859d021d1ca61c981410092012c2ce8bed010a1ca422693c11e951ca602c8df28db7081439486db009a012402587790b3a17945f6c00f02f61fd43fd92752642021402d810f2616382a087cda1021d1de60bd8e2702aa1de23b0c5c10bc11b6e394890307260814053817d02fe050436d840f086e1d845f680850e2a1c4c92a87ed1b364aac7428ea303821fa401580791aa12fb60be817f00ae017401581c11cfd1d8610287290db6240c1c981411b0e029c21b840f0e2a4c8492a87fb25561d8475146db92060e4c0a08729040a05e40bf80d104622fb436d87532642361e042805d00b203d46f14bed814e05fc0bc80d1049208c41c981411d0239fc02e85c10e16021474c871326421fb43fd87e9262236ba394c9030726081404080a702f205fc000802d006a00cc0188bed0282369421b80d10462092473f870b1b0e1ca46d7c44d1aa136967428e270b5e1d3c12481ed0576086a481c205014e3694000802d006a00cc01889030b7e36bc21b8ed51c4e09249e38f232672437a6d7c17902fe03441248e850b5a0eaa001c0d10492000a6d2cda527fa3ca26d2cda51b5e1c54042805f00b203d46f74daf814e143c0bc850509fa142c0bf925524ea36bc76692ab081e034411882490db64ff47444daf814e16b46d3c437075536960258049009a05ec6d28715010a017c02d930b1cbd369676a92750b3a4ff47168e871b43046c0e94d9b881e10dc76892ab1d912fb60bc817f17d9365e21b8f0e9207143c0bc850509fa142c0bf8e8912063c2a6c3c17902fe3c7c4818e989aa305e40bf8deb1206377a5f6c02d006a00cc7648e81120710dc12480d08ed700b495f420580aa240c03a800f0ed600bc6d0815b040a36ba3b5c05500ae1dac48180771b0e35445f6879b1d61361e7978db71e5200bc1f592f09aa316fc1ec92be9a9f16741ce4bed87a6))))) (q (q (q (ReplayFast.packedGroup 6 0x50e61338784a86f16bc31253fb866e4fec8b2523186ee1b140bd923d2462495aa1ac2ed05c548c63069230a8670d0ca16524ba49637aaa18c2930e7950be19b811527fe37aaa16c37103cd4eb619b916524964eb2a15c6f116751d5e27a875688e711cc335542986ca4dd4347813f25cd509e1b980f127c148b619b922d1a854dd629e937484d309a437154258bee508e33686d0a8430ee41ff541f8736122aa0ec2eb19ad506e30d865c8c470d4431154198382070c10a539ba73627b29fdc11d27f548b608a922ca82f185c36a541586b20d7c66c5413827605b2a08c8bf0c3b14bc30e540f86da079aa06c3470db1187630e931d8cfa1b5209ac52f0ede1b64305861d0269385e70b8e1b0e0509e698e8738813f09e404f540b8e6a1ce43c28775270d50261198784a80f12fc0b654038ef61e1410f866701e204bc13f81ef05bd0c0e119830884e719b435a426f84e60c0c13753e3a7c61e629d6c11d275950062938deaa7c74f8c1c05165866e14848b24e7586c639d29b2c37326c940560299014a7ff1ce43ba82aaa427050c29f82e3242606629fec7750e894fee92582aea277149c19f913b1abd01260258049058d4fe634382e2a7ef3ddc9fac69b1b6d4fce7bb8d44a7e30b2c02782c8a7df15041b58198971b0dac5c645e78fda0f142f353ed8e7e1f526e1c3c51b854fae3219378a7d336443668d88a79b154c078864f880e193c22b53c786b20e027b1c3b90a923d8a9d9c13f02722cc29ced39d05054e860f7812f05bd4e6e4c286f113e54e5e4c486f113ed08b61169396a71322a44fb8f7712c94e0e0fe8282a6eb1a3c37153678c8e19342ca46278b06189a9b2c0f10cce4d9403d827ea6cb0a14103827e8be70d349a6409f813e17ca9acd23d267d4d4621984b108a94cfe299817926ae48c42f5856ca67314bc3b7860b24610486298834b02414cd6203863f08ad4c962388510a6471d1498ec72f02d9471e22b84550816471a4e1c9c3138e00aa97dc2c70b660b2a977c07d029d4b5e3369324a59f30343788c0ea2a714fc2629152a58f1d2418452c3859216bc76a52c18c5a4ae641a86e2a56b133c1cd8481255f13ac21152a9842a08740389266a54b01d40a4529d8a9a069294bc08102d54a3e2a89378a51b0efc228513b8e7e44ea941c371070d49e61b887eea4d305d439e52538c721b9a927c46d1b1714fc6c551778c8a45da82bd05702e148fe290923ea48f1484198923f822e061a918c6c31ade15b42a985cf1d01488e08b93caa4370db41c351e9825e199a8bcc017005204928bbc6490cf545168a28744a2e70cfc916516388de1a7c33c8ed89d934ccc7648594a2a711b46c5514b87963f5a8a4c4f703254516397816ea27b48847bb513b90561b4289cc3b921d7152422850e3824a0b1a86ec4750a21240e2a78d55120649b2853c33f21ba48b215ac2b50651419e3bd8734a0c30674050505f80de053a82ec6870dc5406e3e1872ca02301c43cf500f843a0854038820888c301c4230472b8ef61caa7acc22706e63d627d7c4c524613e0609c82e29ef718fc32d4f778a824a827b9c07b08b53dae0678f678a624d727b1d16d09693d7609f868f05c901de2a9837700ed1bb631f86ec9eb3190c9304f55869a3cba7a5c6191ad53d1e2a4881e9e8719fc6dd4f3f8d0207741664f378c36093a402c56d0c662012773c61926ad3a06919812c80ef01dc7738e809e671a1c3fe4f2f8c2e1dba794c3b908a93c8e2a8864301e24de278fc1c71d853c6e92d89f69d57089c1ba864111863aac2eb92409e2f0d240f1868105913c4e2a493789d6b033c75a4f0f83c61a041664f0b8a9e49b277ec1d504293be6148878484d30c1c13482e09deb193c2b64ef18d021ada090c12125693bae12187650e751fbe2a7863f24d9047e08f8121005501de34987ef00ee10ca716c4d71c593b9e7bf87ef00f60692771c31d061e0b2276ecccd02762c1a76cc2990cd53b5616482cb009e07a2398c7310f29279e4f389eb0b293b4614c8679251d3b36351928c9d93102c2fa4ec3852e00aa75ec6810d693ae639a922103353ad629881929d63190432d4eab85023aac1424e9b86b63a6a755c0770f3d3a9e90982e49d47075410b4e9b86b230ba74cc39107260fda129c253059d3a5e194923d045616524d7c395135d3a560f1824e9d27488c1c04e898042053a0e7c7f524ea073a743c54f0dc93a16038820083c307841274e818aa60ddc37644098456102273cc6410ca939d60a1853f033139c60ee821c9cdb36fc0f480450801398e1cf85b684a70c7412946358c6a18ec2ca4e5f83aa0872729c3b907ed390e2a484569c5b0ee425c46378c6e18f42ca4e27878e49da6ffc06321c537ee2a28d8682a70f440a944df8b822032208c4df08210ab619a82ac9be70f448a9475f87a21d7a6f7c5bf2035110e1ee84429b4b0f2c8074d73880e36926a5c5371ae5169e2cd8d4a84e3169c1384901867224026f5c33722c9378e1a491e89bc301d49cd426d80ba09b26efc06326a136de19d8db69b9f15149bc4dcb8a8a43b26b5c34d1ad5357e19f8d5e9aab153c6aa4dc78a524d726e1c03f2275370619e93589b4f01448a542b380d20aca333c5511b4d0c062d78300856f0adc333476b8b621daa0a0c393028136fe0298fae9b7714cc9e6481f80fe) (ReplayFast.packedGroup 6 0x379c7be8ed7058a3b2c9a0c5b509750b16022847b08f2387477282c525d9168e95886c90a1a0c9c28184fb0382168c76b87a31d9e0e4c2ea92b32a4216cc76584791dc9168e95882630f463b3a089c7f30226179476d41138fe6084410685e51df63acc2d18f31269e044a7b6c6c90d8e0704a9085951e3216cc23f8f6c822708343f985e51d66168c79881131ee2168c798820d1d66084477d86c90d8e0c4c18d86c5038209847b485cf268239bc35481e709523d5ca908f1907ee02c42ca951d8b665472a90c6c90d8e07041c885b50b29168e10682110d921434193850309f607041c993111e32168c7b892b304c6547e2d98f572a3b11e47b645e988323d122d1c20d04224c4478c838907263acc77d86c90d8e07042e582d72a3616542cb85af0b663d947b6847f0cc239042f48f690b461fc612f844d1bf9168e75982d70b9601cc0fa875b0fb61a64246930f0b460fcc737815f1ead17a613085e90fe1546e75982d7064a0c6c2e882811ed2098461483bd07e630b47ab849302ca39bc2d18e40a6230e4c7598efb0d920c9428686c7064e140c18d84fb038216d41f892b30b2a3dc42e882d705023da41308c28a2df0e4c36486c7038245bc2ca85b90ba24c449448f20a2df16bc2d995190b8245bc75f5519901a437c7bc55178b7e170475455159e623c641e68d84aa2716742cd8f24805b018c12f802caa230bd490d550f8ba6085aa86c3c70832168496f8001073900b62e0802caa170d741968293070250443c75509822e09e491f534d869a14ac9a6550786e21ba2a82c13925420bb4991537780de4e7a96ec8c711920bac46245cd8b9a4b72401c4210076200c9bb55038086418aa80c6f11a3d53fe09f879889ff13fc2b254fd868253241c354fb86e20d041c354f9830a53de928855ea9eb45cc34d8198a9e737aca78c69b1b0552fe1a38f2ea8df0dd437353df866e061a721ce4308a94cfe1a9933e9dfb0bdc77e48cf80ca233a239c331297d09c61a8946e807b00f4138422d866e4f7a077c0ef04590a6e14d847281c701d40714db3867636caa77c365184d53b625394d4a6f715249bd54eb86be0d6c1ac8c349f9b3f341ee8feca29b0b248a682c6a9d30cec0c454bf867652fa00cc019001e0342a73cdb717a5539629c853b0a6e2cdaa71d4cd271553862818452a9bf16c41d554dd86ba360aa6dc81f08a95366281850d08ad535e2a484b4a9ab01f41e154d38bb21652721ce430785204640885dea9a33efc1e58fc0a99f46e41e691bc8b6f1a042db425384a60e922dbc1e30b6d3b262ca822b1d9152e67e694b91fd953362bc83c2a9970cec0c344cb899633aaa64c31506160b22a63c05d103153160828124a9770704a5d54c38a661b72a60c5030a1a1142a59c1c3296552fe19f8be8a97b0a5410d443d87ca4752066c0cd04a610f2946c549251952ee0e2824ca9730f2c7ec54b78b5e18aaa5ad161087952ce1c985d9103e458c2ca503b847208dc81d54b1831e0e8c39285b1059952bea518656a95b04bc25a425380a6094aa55c3671869525627a9494a1bb0a5c86e458b8afa162a86ec3210532437208fc34b1e3e0b2c16481c1023d1a4e34984b28427070410943a7874e00542ca404980920342568cad11b6e2852060c0c1005552a62c0858f0c5511062bc8440a94f146428d851715393a5e1a48e968427070c10954a5a3d647fc1ec8fe2a6f74dec22854a38b5a0e8aa50c31506160b3a55acab51579527e198832f06662922a4ec7410331094e1a4804d00a2094aa4dc3c30b0a11d2a4cc3f70b5a18aaa4bc5190a2e33ca761d23d1d860ca27b5c61b1ed5525627c8450956f13446254ab5956e0a2455a54938a6e125a744c0191d11524627b866aa91f4594a3fc69b1ce950461b3817728fd4ce61bb93388c1735542a794110c164a52a08c13528220c2c374540b82ea0474a059164a91b39d464b548b870a43d2a44c3671b05521e2d58628a90b0cec91f53ff823a4ffc8b253f385260cdc08a8f7727fa0aaa916c1b3245a327c1768cd4a45b327c0d693f30a9e0dc4374868724b62aa459c8c5d06ce33541498f810efa1cdc3b9922d068e52129f9c1ad03664fcaa42c337022a37ac1578513290719b436c5481a4424a82a3fd2210ef61e140cb826705bd4fce5548b39193e33549f987430e6e4592a3ec293288d4ece2d586b49d0305e47404edda7663b72740c5331d01512e1b1944aa8f70dc43ef547985e60a72a3bc5b30d0951d62d781eca83b50746504f3f85ee3cfa9acc37702f21b141a99358a8e70ddc143814ea7c70d649f154718a9649b2a37c61f28db19f436b533982f61b1491e9338a8d7131464b521386c6484aa34c17502ee287275ac34f1d694dd61b29374a8cf19b49fd54659b762aa2a31c29327f5518619682aea8070dcca01545d8cda12fca2e47f1837e1fc40fa545f89ae394aa2ec6870d65514634f9450a8b711bc28854598d3e11bc25954578cda1acaa2ac69f0d4a4ccaa29c11b055d514635293e6a89f096416f52b38baa4acaa26c11b2795512e3a2877f1f0151261b1836b19b1511e11083350e053e0614982ed1f01511619c86d08413082410d54438af216bc954544185da0abaa1fc4d724910a86064819284831d8c38182a1048137de1a88df6a87b0bac749543b86a20ca29f1c2eb27c5)) (q (ReplayFast.packedGroup 6 0x38142da83910b82206c364850d064e140c27d81c110163e149598f3920b649646e683011eea137c3f992b10b9a04fc73b80750135202e02e914726363814a9086872656176c73b80790136373482d925881370174180809b1eea4a0426f81010ff6392c99093b884d717a42f285e900ba49dca9085cf0ba24c6c6f88f3d2656398482d807500ba49640428db90062026c1358e2e8f37055472045e99bb63acc0058d8505ee1e6c73785e90e2a3c644098de91e621f261e98f448e2b38246c245e985ee002c6c2805d1db61b2436381c10f923c6401a80850e2a1c4c92a87ed228e3da44058f31072617442ca85970b5e0e742f48f6490171f740ae8f710d5e3d5a3e4c05d1db654844098de904623cc43ee8e031ee11e6e6ed82f71d66002c6c28edb0f363c6401a880b1c122d2c1c9800b1b0a017436486c703821c4c3f691471ed217442ca8f6d03be1f22704c3df1e89202e6c28f191d663cc4a8a880a8f371e6c4094e038b9e1c2c7b4479b9d6637a4798805d1db61e6c6e28f4507a649648b887131bfa4ac42e6848d26291e6e6f48f3100a60e440e08edb1e8a0f4c8b88dfd00ea026c01581011c8200c43cd4de9aa4217447b4823100ba1c2c76d4ddb8016086a3f8c1611c811f269768e408ed3002c04283c522c25452058c38701611c861ec805f24ed1ade1f58f108b8f00bc0188d9e8b470174996457588420e7225ac15b1cc9124e0ad8e72876b0f746be43a9894a1aa2162d2b10139044e8b08d74821736141e88d7c80df1bc4660400b841a0844005811300de042c1d482c50baa548425a8f1507ba3d02162c2c507530f1413191612a2e0ea41e58e5d1d4a3bb439087ed0fe61aaca8985de8753545c1da410b8226002c1e2810b07510ed67778ea91cc23c34390859d2651042e037800b078a140c2848073021612dc98782d181ee5362085c06f0226002c108820d00e60e4c02283250a1a0c8428481c101f203dc050802b01fa042c16883b51e4e3a947658db51bda16f441043b587120f747328ead1de636f46fa80670e4206fc01d809722d10b462da8da680df002c1e2806f05a20ed42538f7d261e53621dac3b500160f1416885750726044c108820d0d921b1c0e086b70b6616542dc85d1092612d61f083e71e21124e7578ed71dee3d847af8f1505ae09842ce932903e90ed69a082d182260b4400543a9a2c20ea2168c2d107530ea41e883dd1e190ea679583cb1e210b461e29160858b0b1479683e71e550b161ea83d11e810a362cd8f4e8227044c0f9c50d0a06178a089cedb041a3acc108811303e603dc7598efb1cde0b5418d832504fe53641c986c90d8e13ec0e085d12a4216547a28f190b5e43947b284191855044e1068eb302261d64986828d01ee37f403180f907523712146cedb041a3acc0f9c2610519044e1068eb304223bec00583c50aea3dc416b85cb1db6377c0fa8dfd04c211347b4400b8422083408987ed00163bec7598edb03e639bc1688f31058a098c1f98f712a3653b2168c00b022608342348eb2858b002c08987ed04223bec1068eb31db607cc73786c70d8a0b146fe80631bbe4b8c2dc8e031ee10b16106821100163b6c988839302261fb477d8eb30d921434193850309f607042268f690b8e09840fa82c505ae4acc7b842c5aa3e3c620f9c0670f920b548a38f3103e60a363f88f688017044c95887ed04220834162800b051a170498d83b50926019c3b491471bd23c0477b82d1089a3bba249c6c70a061b142848e591bb639ac2498e7d0b46398425a806b0d52451c2e78e768b471b2428683270a0613ec0e083930baa4acca9085b31cba11e473d44939cd60b5c9a485a2876b4c6c2e083b51cb2376c2498e7d05ae3a342d1c1f51cc209842268e768927098c3d18e60876b17043b4932b1e12098c3d18eee851b083400581132562394414695171d5201a496f428d8016083472882111d420c6c08982c526be0c941da85d50ba23b041408ebb05b20a341f98c2904ca39521dac5a300e60e4c36486c7038216542d98ebf076a3b0416c86610d32123424983c307e63aba2d1c5bd1d820ed6131828d82be3aba005c20d001616e42e0828d2a2d002e106821102260b143f686c70d8a002c2d1931b1c120ed49a7c5d51c0712c435443b5a5621fb48a3931b0a1a1b1c28184fb0d8a14241da86a90b9e03dc70143b5891a0ed407b8df09c13084470480f71bd1382608987ed25c603dc70445a38016083408992b10b464b7c75445a3851a174428685030b46115a146c20d0726011436486c7038254842ca8ea50b66077475f847f25da3852005c00b051a02442ba428d841a084408982c50fda4d3c07b828ca69f083475480651cab03dc6f2400b841a084408982c50fda002c07b828d1d5201946f2428da63601ac6f841f19d5a01ac795400b81ee002c106821102260b142f287f725961fb40f8828d2636382416b8de8851b3a84177828c83e307c4a91400b87260c6c106821102260b143f686c9064a1b1c0e08e5504fe4d3ca91931b04c238142e895210b2a37b42d7800b1c0210646fa552387261b2436381c11bca099475d85d12a42165475285af00163adc20c8eaca69f02446144e5584223df41c986c90d8e070435b85b30b2a168e1df9314858b1fb474e8ec70e4239542d18ee905ae4b8c74680631d9e) (q (ReplayFast.packedGroup 6 0x30c093411f876a077c3628001173a1b0c5cd806d171613643778b96816f0c942868089023e02dc07b80a088730eb4a6043b58002077c0368b8b075a0fda1d4c1df075a01b40008e35076a2e2c1d484391c760fe423c92931c9910e600086c3173601b45c586c50d6239343388b6509b20bd412443b58002106420d83b19c8e1d3c6cf43a99c6a388c0008313063639043af8d9f0e9e38741c3865d06fe2e12124c15104910b1695886c90d8e23342ca85d70f463a92159cb930ce22d8a124cb8917061bbc5c3409b809e4502036c3c500da09240c7809b05660f4c1e68f10856735f41e38d74813701b41e28249031e026c6bc8f0d07be3caa124c3c522c2077e000850d09f610ec3a7843881634af46be83d91e5501b6058806d0a06026c286845281630f1400090a881370f1404d810b016107461308b5a8217000498b409b8136042c78c8113838216d40ec8eb3000237a46df410b87d6026c1e291611e2102c604d83c50225016e6c68d69064a0c6c140805b1ad9026e04d83dd07ca0f1400093171af9026e0008e091b0a0f1498b405b84c22d42005c6c70d8a17541d440018016026c02d80010bb25484058871507ca0ed2058cd750d6e3c62000c05b0002002c6bc8f3107d63caa02dc05b00023cac0e0809b03b207740ef85b30162016c085820b03a212d477941d19e9e4bb4080c47f1c6902c6058805b1e2102c602d8001013607042da81d91e55016e085809b0002070402d85b303b2082c777815b1cc205843aa8e2e80b7042c04d820b038202c408081d10bb20764a90859703be0774124805b0bc21fd492a81ff1dda056c72e405b9e3239bc01a841900b623d2124d2ed04923bb4782847f1c45092612487bd0ff620343f8424988c610640b08e2883a304042fb80b10216000404d820b1dde3cc4a8c87f524aa056c73081611c5e074478681ff806a44fa0e8c50d09f64b449a5843e8203042c000809b04160c9428681c103a20e4402985b52a4207640ff8eef02b639840b08e2f25460404931934b250a418408f41d18216026c10581d10b5e077c0ee8eff1e3a3de423f815b1c8e4bb473941d183a202c4085800101361b2436181c103b23cec78690df006a23dc3fa8db924aa4aac207880b1e69076636486c70726534a0e8c00101361b2436381c11e623d941c985d903a102c608580010136082c36486c7038216e4a9081d901623cc47b2839303a316bc2ca40b18136082c000810b0b72548400581c103b2074436486c706260c6c2de824904da16bc2ca83931dde0fec058426d9dfe02ac7bc847902b63d6c04e8e7284930004364850d064e140c27d81c11d9e3ba476f83930b5e4aca0ecc1d903a33bb478c8f0d0b7a3c9c0ad8e5d096207420ecc567006a10645db410b8002026c105800b0d92143436384fb038236146b88d7907261764a9085951aea165c2d785b303b207746c48d910bca1fd49d3880f1afa10e420c810b27d217fa085c31306361b0c2b9810b0cea079c1788cf2821719c42fd8bc68003002c13682c51aea00046be409d89520742000c00b04da36142ce810b0b7e37bc47b87f50fe6354c92a92b12a1a00042d78d88800316fc36486c3013a54340008d891a9e092415942c581360eb4364850d0d8e140c1c885b525b21142085c00b021609b613687c904da0b141d887a70f763d1498292d087630b14a9085b926d10b1604d826d00be0eb478c80350ed21c4c958805f25be0ec42e4848d03a23dc2159c40f0c5509b61ec87210bc9074636386c50bae1aa204dc09b0bd2002c6b4826d1d4a376c1f282b31d5e1ac475f86af1d82169c3fd932103a10ace36386c308f6385415d847928ee3afa0e8c03508fe385402782bb025204040e88e5084db002c04d8d691bb617a41368ea91d5a02562818391038216d427d86c90a1a0c9c9598ec107d6025475786b107de3afc0c785a7081e02be23287f6812b0faca9085d11d76014c94487f50e3a05740b18e511c2a040403e82bb02464a044098181031a02541188da9005e02ba136c0530016026c6b48ddb0bd20eb402f826d07fe18c4756426d9d5a1ac475f859b07b2017ca9080531be637bc75d87f30ff6173c95893211d820acc0428e510062385415d92ec813717a4005809b103609b495e8d7c84db026c00585e904da1fcc40d8d7900d60b1240dc09b001635b42f4826d0fe61fb498d8d57089a002c04d8d6d04da1fcc3f686c70d8a36348a380671ac2206c9a78d949037026c0058d8d1ada0984192831b05021b14370865b18c909b62f485e50136002c6ed85e90b82177c2cd8d910d6209ae6be83e71b01026e04d87ed0fe617a42e08ddb04d609b4146c5df051a0fac2f2426b84d6544c3b083eb07ca3c42405c2490c55026e02e85e901360fac1ec8ed32636451c7a68f2b089a37d204dcddb04d617a404d881b0ff64c846d5805d0bd2026c40587f3228e4c6c7908ded089a11a47864dab806a2d2a40dd5130ec1202e2e0805d1b563b2a135c6c70d860af4a3b409b8bd2376ca90809b04d6202c2e892891dc1202e1358ecf27763b94136c5b50d8e1b0c15e868484d7548402e87f3256209ac77085d1013a3b3a135c26d1bce1fec990805d010a00bc07a8dac813701742f485c11bb6451c135809b057a0aec7c18e4b0b3600c42d1c5a30bc1026e02e91472636) (ReplayFast.packedGroup 6 0x2e2a057c065015e35e407080651e1a3cc420f8f3500da000476781e51b72054c754844301e637c20a9d4c10002054a0f2c59d100620040f28f3901b637c220fc0651e1a167407081df00da00043a781e91b7208c401d841b21421e7492a871f0fea1eac6f881e501b64efc79c41e5aa2e23da057c0e1000202bc20f81e51b1235d43a784631aa616ec47b41e583ca0ec421c84631eb6070436386c907263dd42e885950b6611e47bc44638726038400086c90d8e07043a785af0b2a16e42e888f71b990ec61c986c90d8e070478e8f210b5e17442ca41e583be01b40e081e51e3a16bc0f481d91d9608c4752826121d107962dd80e100da00042ce84390bba1fd492a90a108c611ec23c81e525f20ec2231c0010a1a140c27d850908c910e603980450002118a20fc0af072603840ef80010d920c94363831b03823d9478c874f0b5e37140ec85951db6106c75985d11ed20a0420ac26116a902be0368415087202bc78c80f71bfa03e476d88011b8902be0578f2100da107c7528ecb0b3200b42268dec883f000448c82571d9601b4874823b01f236d2057c045000211dc0e080af03b216cc0368001083e3b947c180db1c0e200407c8dd0883f02bc20f84791ebd107e03680010a1a140c27d850901b611e476b8df9100203e46cb40af81c210642fb839303be01b400086c90d8e070420f85d10b2a16cc0578ebf09be11e475744df9d7e01cc1f9939f08fe3852057c5c1083202ba23bc07308c70fcc04944398bee03840ef80011aea106421c40af815e203221cc65d1731105607084151aea106431685f703be000420fc65717311056070862d0bee077c0368001082a107c32b85670b3218b4192831b087203cc1428ded123200b475244398bee0c9418982511b6a107411d8bfc883f03840ef806d083e16cc31685f71d96195c77284191a1a0fcc23c8ed6883f038431685f70726077c03686c90d8e07042ca8ecb0cae10641dd8d0c882b03842fb8f1908323b6c78c862d03be01b432b8d0d07e63d5ca8e806d03be34343168001063607040ec8e6d1d6649041308c50876b095c13089191ad107d634b8b4a8203017482c40e180ca01b400086c9064a143436383270a060c6c27d86c30d8a07040ef8f2b1e220e4c7a280e102023d242d78625266607649598ed30b72174475682811ea63d3413093c116ba2d4c3f983bd0fda2d5c34781f482030194795800102024e3c75641019e223d142ce806d0ec21fd492a83b51b7a3b4c01680f51be9038678880651e563d142ce81df00da00040e081011b7a07a47a483b524aa1fd40708f4f0b66076426f8eac81c3038478841e98d921b0ca5b41019e22000402592ff03d216cc7a784150576040220ac0651e56000402581e90b663d3c3a78f491e2235340ef806d0d7a1b0c3628ef3087212fc3668b9317622e6c1f984d9082a107c26b8d7d17522e8c29c815b08ee1f4424c44399e9e3c4423c8f40875f03b422941538a1a140c0a942c58d921b0ca1b42b38a1a538208fc6010fed019603281df075a01b400086c90d86047c78e85af0c5608c476582b31e320feca6086c70d8610e416288df075d10e636386c511c60ebe11e8ea522e203dc6f642c58de2438414742b38d861b145c98b950dde1bc41d7411f80ca077c03680010d921b1c36186c5038217dc78c85bf0b3217843f9811f119a2e4c5c58b910bfa2d2432b82b3058a4b6479384631d490ace03680010d8616cc0f182b31e49047e03283ad0d8e1b141fb811f0af210e479384d70d5110e60328f190b3216fc03685e10fe6077c1d680010a1a140c36186c508c610e4752815381b6114a08fc0651e3216642df806d0bc21fcc2fb81df00021b2436386c30d8a054c793843908c63a9408f92d888c74ac43f6838b037e3a342e6868b0d1e1bf45d885f91739054e0328f190b323c4436486c70382118c2ca85d70b9e3a940a98f2088c717dc000811f8cba2362032c463023e077c00080650acf10645cc406588c601941d6806d00020c4c18d86c30d8a2e441fb847f1e9e1ac425ac4d9070e0922231c11f0bee197208fc06500da0004189831b0d861b142318ed308f611fc7a08f4f0d62047c779446380ca118c25a847b1ead12d6000850d0a0613ec284847b0ebe11967ad874f1b2d118e03281df08c611947b280010e9e3712232c10d00020c4c27d80a30836064c08b8a2a88c70194231875f08fe0792231c06d00020c4c18d86c30d8a1ac4231875f08ca3bfc08f8ede88cb01b4000831306361b0c362874f1b62047c6d6446380da0004189831b0d861b1477d811f1db50ea696c94c083cb00047bc874f1ba1038636184210d9a2e6a032c06d00ca07946be805f006a3d1499680e083cb01941d481e500024be40368f451e923d3c2d285bf2a321fd492a83b501f236f21dac03b0ae9079600092f91e9e01b4189831b0d861b142d7809b1da63bcc23c8f41023f0e1c1bf824909b22dfa032c3a900ca047a05bcddd1ee9019620d841903ca019405b83b51b8a354c02f8e2701c10ed6000874f1dfe36240ad934b1ce502de0009377016d019620c841b03ca013c1d683fb076a019495180b781f2368c0348da51b89019620d800125f2013c05b857f03d2030c07b8dc51b3201946d243b5809e00040f585af01f237220f2c00101360aec2d781e51b92)))) (q (q (ReplayFast.packedGroup 6 0xf3c8eb41f5872207d40ff42c58a560af62a18564851b03dc83e42818dea27f2136c39b12f90996393876c83ff0e4c1c891cb23ea0f748f541f583ea47541e591fe83eb0f441e391de83e726443798a0083e304e409f88a283d30bcca7d41df8b1a161c2bf859113ce076650086ef13f9026e04d8393072252e41c9839103b20f4c1ef91ca83b30e4c1c891d5079a47aa0e8c52927ad047e2a289ae8137026c1c98391023d063e1f2914a82a703e4817411f823e3f241e78fca823f0f6c1e48fd681370f8c04d411386825442085c1d5049d04061c98391280903ce1b381ad115103861c983950aa20382071c7390f8a120a070c0eb08a5036e31f8450815f1b142a39232813b2264950895481370e4c1c883e907ae472204ac0f9206e001411b91a6810b17ac2f7828480db15e42c1862880cb045c512405980b20fac042402f84761c2a016c52b2819000628485030d8e1b24000806d005a0e446df85b52a4200bc0328f41012a3bcc9688ed31e8a026c2ec92d90bae3cac3eb8f530966027204dc09b0976059c6be409b9d5a3cac0f8934910123d4c2e78f4c812b01940178f41000200b480a85b5057a026c7a7847d1c6901ae35284b280cb0194016800106260c6c36186c5096a4582032c02f000200b4a9080650bae3d4c36483910d8e16d496c8f4d1b7e1b1437092d10fae2eba032c02f1e8a00bc000802d202a0af47a78ead00da166c3b087f322c20fbc2348f2a80bb2ebc02dc6ef175900be01781f3005a0fc4085402f805a01ac02d80af00b6000401685b5005e026c80a82bd00d654842dc8dbf04620e4403686c90d8e017479d8e2f0b3600c476781e50bbe3aa43fb92d925963ce4145884904ae4ea46f8405d838200b42da81d900b600bc04a802d2a42000480a805b038216d40ec8503072213ec364850d064e4acc01782bd00ca16e4036805d01c2021499087fb0519016e000802d00d636fc118952100da35e42e88d6d1b0a36341da90e8805f01ac01695210b6a0e4400086c90a1a0c9c28184fb038200bc6bc8d7103b24acc2e88d691b2a0b5c02d402f80d600040168dbf046254842da839100da1b24363802f0bb24b647988ecf1dde3ce408f9288816f06040dd402f80d600b401780af82263cc2017c06b00ca00b4a9085b900da000405b874f015e36e47678eef1d5200bc080805d1032098479e85cf1e7102be01695210b7200046df82310b6a014c1c8806d0d921434193850309f6070495985d1015e036c7638f0102a63a8206dc39101b63a7475d90e904ca37940ad816102ce394470a8eaf094e038a06dc05d10323ba43858f84816f00040168dbf0462548479a8edf1d6e174402e870b1ee901ae1d686c9005a0e4436385b5075201ac76d806d005a54840358d8500ca16e400080b70b9e3d943a780af257d02de06d806d1bba3da2035c06d00d602dc6b68d691bba363205bc065000201b402f80db20b6021401780f30e9e02dc76f40f39b5a37746e640db80ca000475b8ebb0e9e1c8c6d4406b80ca00b4a90800100da173c035805f01b63adc3a780af25e1036e016805f2a42173c03280e100be01b406d8b4a81c300b42da806d000200c4057874f0156391c40c809b1dfd036e0368718815f00b42da806d000200bc2e3809b01b501ae01695210b9e000480a806d1ad2365403588191ae20af46c884910b4d019601695210b7216d403680010a1a140c0e085f700ca02bc6c2859901c235e422885d320a235a2070cd6d064a0c6c0ec85d11ad2195c6c6828103a102be000802d1b7e17dc192831304a202bc286850301e6114a057c001005a36fc1f880c7031d01962fb80af00c9036e6e28da91ba6531c6d840af805a16d41c886c7038218d432b409d891e2e82032c065010200b4a90809d07760ffa04ec06d00022e42032c02d000201946df85f7064a0c4c12883ef01ea0aca032c02d000214342fb818f1b7e13ec063843e805b01940168001271d00b604e8065015e038403680db0b32077c7658ea5005a01746f68817089a3c820efc0e1013a01b4057806501b607fc92a87f522dd036e78c8eb3006a168420c81f5073902760328393015e01b436486c70382027478e8f65006a077c7ba85d10b2a16cc7bc80db1d6e170402e808526421fec86f41e58b82168a06dc09d03821b1c36480650726077c7ba85d10b2a16cc7bc80af1e3a00d47b2806d0002036c7008059010a4c843fd84790b4e3d6c05586af04d9077e04e806500020c9418d862d03be3adc479891883bf027478e8f650b3a02bc036805d102e3b7a04ec09d00ca0e4c05780e103be01b400086c703821d3c2d782c503d24ccc0ec85d103ca106c6e28dcd1b5a36a42ce8bec83cb070403285af03b202bc0368f1907623b2c752805d1011027603281df00020c9418d81c1013a3c741d885af0c5a07647658281082a3a9204ec065072602bc0ef806d0d8e070401a809d1eca16bc16281e92666076476d85b90ba23acc7b4815384c2040204ec0af006a020403280e102a61004036859d255649543fa809d277e118a04ec59d00da02743b08eb6813b0194057806d038207642d98f790b4e02ac357809d09263bfa0a9c1df00da00045c54065815e020407081df00ca01b40008f0d07f6054c79a874f226e36e20a9c0651e1a0384057808107f6077c03680010832) (q (ReplayFast.packedGroup 6 0x25cc950813906c61d0ca7a910b104611fc36841f581e2077c06d8017004a21ec37e80d1035a186445d8a090a7607d46af46fd81e2036c1c98391206640b481c83cb0bc726f408088e28a07133423144fb92f21bcc4de41df83be03c420f88df01e2036c0ef86ef11c5077e07880db083e077c1c983950722040427d85fb01f203dc40e843a89f726dc37789bc83bf077c32e80f083bf03c420f80db03be140c27d431b8636282437a899c86371bcc18d44fb90f61bbc43a41df81e2077c20f80db09f6282437981ad132d13ee06d86ef0dea06b44ce41df81e2186c20f80db0726077c2ac84fb0dde22ec32192fd1256034c1b3819b0e86141639b8dae89f7036c20f85591412242445a836b06760e4c97e80d3089f066c1d7c5e30e85077e1ca839109ea10ec051853503be1bbc6af88bb03eb1cd491092a112e5077e28d8a09121222d419d81890e6a48847bb896e81e3077c04d828101e1077e07881f50a8e0e541c98453003e03d42b18055015d03c62c3858d0ca203c44578a0106d6077c1c9839507220ebc482844f103a114c21d85490a8a028c4ec809b09f621bc19d851b29e2062227dc1df07220e541c9844f103a13ea227c5870b1a03b432843af8b0e163432881df01da0e4c1ca8391103a031c21d41df8b0e16343288393072a077c2a283ae83e7000412641df83be16342c386fd0a8a026c227850509ea07cc328470b821a028c0c241f383e61b0c2c685870afe00a400f859106da0d1c9d58629044e0ca41c3827f28f21e7a37ec5870b1a19441ca8393075d1af60f9809a8c0300041928313049916ce1a3838681e30e4c1ca855101e2114a0fac1f51d3226ca234c28101350e5e0b0909685030a041bb828705020ddc2a98029003e053c07581a48503036c014801f0b6618040a483970a9e1af429d899112d625144ec84c72a0a0454437846905011af606d88ae8d6f146c2d14697866254221cbc393072e152c35184bc8c0316cc06d86010b6618c62aa863083e307c44af813b111918c67a181ba8b67036c457925b0c620d8c2d946318a76153ca83868706e20a1c31887450efe1c3434586970276352a34bc95f1f0224f2345c3410f7d18c69508d8312bd18064fe86f5132117ee1c983910bf64f3c1e585ff87b23f2a2fdc393072247240c791ec8bf348fc08b90568b43131c2d094dc8bdf53744ef45e9866213342af9251247d178e39b923e8bbb0ddc14345cd8a32145c4cb841f12f9171e4c18935032a00a400f8017029604a408d813b212916ee1c9839103ea0fdc4bc45b386ce24522d3c11b2a09168e2af9251045916863a0855e8b330d9ca794597827e54221fcc11502d9036e1c983950a9e036a079c51b0a2e217a058c61726ad026e05883f910d2005c0148025003e27ac079841f138615d447f80d1015a235408089ad013600a400b8391024a0e6c803457586a2186436b40b187f221a4058898901360cc400b8029004a007c4f580f3083e270c29281870e721f1433688d5020226b4267941e87f315d44a181b313120bc40798dbb06a614cc04d83930b2e064c07a80f907f21ac485d90b92096233c85f45978aea005c01481288aeb3d0c079441f8a5e107a2b3c30b0fdd14368b28443a3fa1212079c8d5020203cc22189f109b64e5c14383770a19110e1c9839103ea110c4d6450d872600a400f83970a961a8c0a484bc8a13537409d93228a070e541c8853109f7031421d40f3816206cc43440b18a0602c44f8834701e6250c19b809b09f6142430c93ab0a2614340c3450981e648b227dc0f311fe48b42848925044202c44f8834701e6250c19b8175297e4a0c1c389c713ee0d5c6db86c128622592058c509124a026c2b391730e6a4884058830b035a22a41b384fb0a821fbc4fb45678afe16342c3859113cd143639a92210161142678d836d035a22a42a0836b09f6140e17c88d489f7026c1c3834713e253d409c896481e70d0446a82f3243613ec4fb88d505e60d040c0809b0052005c49280f3070e25940d683151152150409c94f513e2049423e44fb83d2235225ac371050d124609c908e81634a0c0d69388813713ec25a80b101360e4c1c8881d01ee0fea058c58d0b0e15fc2c889e7013626b40fa84db0a6627c41bd93bd272d026e0bc8491021a0e4c1ca8391072e046c4a1834b032603e41fd89ad013602c49b684da8923124408d8942892312440868393072a045c434834b01f2064c27a85e28923124427dc11710d1124646a8101021a046c4a1834b09be271c4d6839b0921137e29880c50325124624883911f9d12d60d98988892323541fc811b128605540b08393072212444d682f7299d1246014801f09ae0bdc248449386a6064a248d101034e052a1fcc393072207d41fc89ac891f14bc2f9447d8cfe0d341654477a9a20f641f291b288d31b0c0bc85332465119617b81d50599118e08b94f8888702441fe443981020ff220fc39507224ed220ac52b27290eee2828564876b14ac94843a987260e441fb81f5075206e44bc43a98a8a0ea41d8c52d0ac90ea60fa8393072a1514229885b0662034c2a281f507260e5c0d7889906ba48fc39a922129ba065ca5689a6864f46948a1823f20410c6e377899683ff0db495d41f583ea0e4c0ff83c907c20f6c8f641ff83ea0e4c1c881ff239a0f9c8e441ff87aa) (ReplayFast.packedGroup 6 0x1a9e35387a6907b0baca31417f82fa05fc01585c527c1206e40d8fa721fa058484a481b90363e640ad90ba9037055c0aa8fc2903315241dc92fc902f09e48b9480f8a76203628d84d10b4513ae35f851f0f1110962928117040a0e6c39d87390f6a1f1421284eb09051d7e65986f519aa32cc584880114ee1d7c667880ba9ba20263a188058e6e491a3afc5470d4635bc3af480386be0d6c3ce8cdc9003200c0da8cd5036632cc4b3880518620d6c37986f51002337466d8b090bde14cc1a98dbb198e064c336867d0a2e04343a087b3199d20160da8cd5036632cc92d86f319b9200e0d98cb3036a335406180c50dea336c07a86f31b764d5c66e85ab081618a2400c1b519aa06cc65989670de61bd466e933f19b51fee28e92b48fe314741cd842a8faf04b437447d18a8a12de25b84f70ac91f2617887688e834f2c3a08d828f7b0ee4a6b47b38d4619dc32287a78a961b923ced25b18611db629993571b761b74a43476986ba1d8699181988ebf1a8c26a8dcb0aca331c27b852d096e4c1c53b930b197a045c1d292a30736133c8634443822e110a3aac5470a561ba4096926c8a1b148408e850c8e9f04ec8a947418f8a1d12322c6490c8a0e52394cb85175e1bc45d647278db213d427e86e9247a1632391d16d260d1c865d3871f970a1bd45d646dd86a237dc13892570c1a0e52096c5cf24ae17ac09646bd8bd617441ca43a189b21aca065c3a1019610ea341c46d0a6e1262190c3210d860c4c00082c70d0919ee29d949d0abd102e2a7840b0c8a115a1d3c04d0db60eac2d886dc802f005c1d34637802e3a5a31ac0171d91182e00b8f1e8bf7005c76145ef802e182a2f1c01728a1176e00b9454826b005c09a45cd802e4d9a2e3c01722ed16ee00b91c68b67005c31a4595802e240a2c8c0171009163600b88be847b005c11e4087802e021a2c3c017266515fe00b86368ab7005c9ee44fb802e4f92234c0170d05118e00b93e688b7005c33d442d802e49aa210c01725c9107e00b92d88753005c216412d802e04b21cac0170b2900ae00b802a8727152c58f431b808e0e92142c63b0bb509aea23879083f309ac1f583ed1e8103c600083250626092c0fc80f0840b045c0c241df877e116a060c237151502ee00b80bb0181019608d806481c31334070411f80264c22080c101023e40dc20c902e823f107421091d48203480481f841b23c103862628cf681b706f42d4803f266d02be3e287b281374884a6e40298d0e352a012c0e906e6007e1138284802f040400f80250136036c18d8017004a040407040178052005c1a985331e8604a40ef8192803f007c08f83930752158c2b08205015d0e4e234811f803e047c08086bc83eb045ca6541d986e64982080c101035a22bc1c9801f08aa034c1ca84510a9e28045c687430e6e52540d9886f004a026c0ec85f303e90e461b885b285030db4920426d8186092a0fac22d1289076614081d883e70dac6c141e7868e079a0f8c0ed0505077e00f839301ea11520e8c23f046e46aa080c01f0cb503c619281f2813b0f441f58fc8804b047c00fc09d013606d408080f1003e027404d81d10c36107c0ef84730a5217dc00180af004a0ea40f88997116a48fc39a922109aa17ba0f8c391072a14a421d80a30752357c39a922103e2267445d94dd09aa27920f8c3a90de2224c1b58d8309aa260a0efc10101e2007c04e809b03a214a42fb8003015e107c42b88750de221ea080c09d0372026a012c09d035e026a00fc09d01360ea41c983950ac6158401281010e52007c02a923306260c94000824a820303c42c6857f0c561972012c09d01360ea42b0856301e2007c00b80250d8646c491980d100a903ce236811708221e2a04ec09d03ea14e40ef80f10de604040d680f103be07d429c809d0de603cc37781f1116a13342af87e324424a844b741f181e2077c0fa8539013a1bcc08080f3068e06cc8bc84cd03e20bd423e8315070d07c62af87e30fca488439b81f1110e4a8449741f1845a046c41e950510a1040607980db0052005c1c8831b12fa16ec25f81f11e86069c49a88930252046c2e390c50ab604020f8c8570b4624d42318f4b015a23c2079c0f303661732080c26d12f102760fa86f303be02740d9897d08ba25e408088ca813b07d40ef80f101b60e4c014801f072213ec04e885f22f2045c4ac81f10ab6268c0d6889d029204e484883c72125156e26b8e9883e325642c38029003e16440a786a913821a3c09f909c813b117404e885b0202210204ec4fb08ba07c48bc809c83e306b48bc83930052007c1c88899022e3a6426b814903e217ec1fd409d88ba07d42ad85390052007c1c881950bc6045c0a48955013a04e43a190910e6e106c0c245e3832a0e4c014801f07223a6426b814b0bc60fea389c2f50cfe53f22f1c5e3022e17ee1c880f92002106c84845e3832a07c227dc55501c303840dd41f581e2197407880db03be27440fa85e301b613ec07088ba89f7036c4ce831b0a2e15540148017032a1c4c27d85fb01f206ec1a98f430e3314cc38ac12903251c4e29d839307220fdc26b85a113c9178e07880db03be178c4e846fd9d2653720fac0f101b6077c4e881f50bc711742f141f581e2036c0ef81b310f617dc4e885170052007c1c881f5015a243c0d686191176282429d833f0292))) (q (ReplayFast.packedGroup 6 0x1f949f7808f070a25b44b0813b12ce256c28a84cd297e157c1d5895708ba517c4a9412b82e60db41b8836f06ae04ac4218907140a251c458896d0ade249a421c84302e60db41b883570d7e211c0bb853b10ae252c485897112520ce4110886185261c0c3a192a090af1bbc4214847908605cc1b8836f0dde22da421c08f02e60db41b8836f06ae23ec4f988a512c224842b7893e8ef31cf4897412b8cda36ec00a802302e60c2c36c852f01a2144c013812b06da0dc41b7835704261de44a58971116e24a44e68877066a0a4c0bb8221225e02b408e87351b3a1e123bcc027002a04ac3bc8885125a24e442580ad02fe53a23bcc6c1066a1de444d8889110620e489787bf85260884934477982ee0cd436081c10ef2244c4ab884d044244bc056811d0e6a44d4801477982ee0cd436081c1052615bc423891b22ca0474056873520065024802456f852605dc3609447070b1d0c7bb421382e60dc41b7890b11d221fc475884322ca05fe89e873482e705cc10982f902fe023c36186c511b60d1647086ef11a5084e0b98313070d05fe0b983130f7d05ce00a81c5003a071c0118173068e217c194800300aa17dc3b780d082e705fc0b981c5003a071c1c2821282ff05cc0bf81c5003a071c109c56f065105fea0c834482e705cc1c28213068905ce00a81c5003a071c194838700aa05fc051817302f205ec00a801d05f20bd443e883f11b622f43bc88c7118a0cec35f8d5f04420d9ca18434591b60d1441f8527068223140d681b910fa234c6f5853b0e6a488495088c690930dbc1a3923c8e2f1a3c9094491a77a218218cc68f10810a8e262859681330a4c9d6408f836a12440da81b9035e0a8c01380150246023c4258853107221c41ae851f0ce21d04378886110ee4ef4435408f83860074013808f12622214198924706ba1cd439b92210f2224b40a4813905aa3ddc84581970702252c12f925b1221023e151833722ca1cd439b870f24421dec3c883190ce221244c988b106ba0e04458835d066e05d40e1801d004e05244b6813905261e64706908b032e0c242e58099011d0c668b2873f105614842c0859305461a1400e80270292426c18c8139107a223a18cc3370546253c4b686f10da225c42fb865d0ebd0a9642b88da8547105425f84d509b20c6400e85890786160400a938b004e04a41528081036a124415142a5897e0c6400e85890786160400a938b0b26009c23a81290a561b0c0e081b50ac206e40d7814b09220a8c07c80f7000e015428884030e2e05d429082a5127624c4442846d248e14fc09d87351c1a1e2a152c521066e45942fc873905e20a943e293cb12fd1c5e425886110a60b6c41c4491822e046c4254319926e269408d81b9035e25d444a82db85e21422154c13b0ed10a8e15182a9219a0f7c86142a9879a0f4c86242a39f2e3e541e38f9884d311ac24141a3899e17e20cfc2a310de09a418c8931033e48f436286c30e2e252a0cfc49104d221bc18c893110960aa4013801502460ddc4a586c106e624441ac833102ea070c0cf81a3022e491c855908f20961cd416d94388e2f1bc44a3449190de09a442582a9004e0054091801d09210c66437826910960aa4013801502460a8c0e2801d038e0c64194836f092305244428139022e423a18cc4910d86251c36283191295124600e80270292221409c8e5884d309a4a0c883e84d3071415181c7004e00544378123055204547118329038642ac19b817505260074134849110ea05248478139027e0b7445b8717113d21d61ab81c3215638841b98377034624a4825826704be1c0c473449189220dbc1bb8998892300740138149211e04e445b8371111d09a608a8027002a21bc09182a9038a0a8c0e38e230652070c85581c121463884149887504d24eb424842698552009c00a886f0246045471081c12146070c85581c50546071c711832910ea0d5c19b81750526518c33686d90a2614ac6f58735244220b43bd87851eee09a41b783730346245c133904a84d30d5c0e190ab003a009c0a4888f114a423c1b6853905ba09a44414491803a009c4c9836f02921244458487586ae0cdc08a8293038a070437886f310ea1cd43b8878f1bd6060ca3083810a26028c33682370db2092c48348758de20dec1ab8337022a05d414992210f0a3ddc8b287390e6e1dd43c89461070219b412c88750db214ac0dd8373124121d64588373124d1c5e35190c08553009c43782a3003a0aa40a482d506de48f436186c505aa0bb44a58947063306c4377893e85ab0bb417789308553009c00a886f02460a8c0e181c5038e0aa416a832906ae0bb4177893106da0dbc1b88911110a252c09c85411eee422c3a482d7106a423413086e285ab385416a8e0e85530bb4437811710950a8e00a801d004e05ec0bc886f0246052418c82a3110a212c09c81171c150a8e013801d02f605240e181c105463a7c7418e571c3e0b741548f071e061aac38b42a38386070443a82a31c9e0b5473f48759c260b547054319804e00540bc886f02460c64426892d022a387c1788387129d21be00a8027038e07048714869838e07049c0892c90bf05e436183532479216e2a393b090af1bc447048518de61bc44f64849928e0bc44c94841852650d22fac605108249b427a850124ae0c3c2fa484186160c5c92b84f90be9) (q (ReplayFast.packedGroup 6 0x10b2015c0150751009e00a839480470054015401d80ce4d6a00bc52d2729005600a81c5002e04ac013808f0382092c1a880230386085c07b801d070904ae00a81c3038203e410b408f802a070c0e0888305f21fa2013c015002e07140e0826c8047023c00a801703863bf200ac12b1192008c00a802702e6236c0d781a7111e20fc16a8351069a224c46282fb033e048c08a90b082e704ac46480230d961bd443f88d28257008c09581730686236c16a81b10689008e01181c7119204ac2b388d6838f217c152885f107e234c44788d70046159c45e821311820a24198887d06ba0dec46381c70e86488439b878f243a0e0408682e9096d071e73a81c690bf21f401181c50382217c13688bd036a223c1ba88d71182231c7a18289118a163c0e3d3bd11a1008e46d81c71192008c37a81b511a5008e0e388c911b6008c37a88d2838f236c0e281c102560d0c12685f70006071c0dc8344912722f44648289284e2302441c1c503824e3409544b7896e4b72152c2a50045007600e8027110606ea2c7c32d0b1d223e47086f311a522361989287248d22260568eeb1b6d00e604b8038910f03147b348858a8613548764883a8e610ca1c2c385273521fe0d5802289270dcc3424385870a124c4cc487b868e04d243bc65b0bd6197243ac21b008a0852006c061012e003208ec521023a1212438c353298521be10780928d07004c007814e8a0f01148314501a17a05547e241d183a2408a27ec5010a0d0c8636383208983130434140cb8a62032a102c52104090eee27e83ba831f0f740c7486b841e540a434c80114ed1026307840890cb00046b248578676502a120c3350481214e3618e808b7715242dd4253a946094a31ac5b30c69214618f90dc909b0bb49f9484b865a4f8a424c3631f01211e1a892308faf0d1c1b887d7253d20e62a493ea8e470d2c26f456786a2159a355c0c71e6d071e0e281c70d8a0dc419446858d8650ea136c34f04d902ce35586e4807300e405992ac8b1f0d74a1e8e748b030bac14994608acf1864a5d45078a0e111425944b7838e07049c9449187721c8a152d34d011d05ce0bd86c3109103461988525030d026e08a88168047026c26a82a50136150c0b980150382008c047886f0692124425b890721da272406894a9015a25b417790291b6608e48094491811e0a94437830b01361bc41438580854b0a9424844b786b225b2248c09b0a86007401381af029212da152c09b011e0bdc35182a48137026c248854702e606bc2b386850dd21a1c2c788ab0e9e2752342c30b011e163c2938015004e071c0e08125059e19b445589d5022e1d022b3c4910ace023c00a8027038e07044378125059e1ab43fe45938d5e1aac166409b8136023a2c4c46d0a19026e4ed849102e616241a482d51162164c342809b0e691a164e48525066207140e081890146092a2c9c589069207140e080c70495162624889070b26276c00e8027029e25b4177813f0b11164e14489f910b6249a2c4d0f505ee236a248c49105d21624a0c88da8b131bc424882e90b03506447044918b12164c354808f09220bdc1524491804e0074047814f10de0d2424889db0de22782248c491002e2382248c6f112da1a3c09f910682e721c44358173035e20e41ae86f110ee1ff424883558d0e1d3a0b9c6f510c9005e2c081c30b260704a0c801706aa0bdc10b80f90d0a0d4c0b948438a764a822b7c28907010d5600b866d28320ba409582f706aa214c4989463129d0d56095801728320bdc356808f037635bc0e181c1042e024404082e906aa210c2fc856f099e26a216ac17b05a9210e43286f310ed1c6629794168b1f0d741ac888887070a246d94017a83204ac17b808f002e23b4498894f130a0cd4149858f111e069c4298175045a1c3ca13891704420d8418486c1070626622c7c94f052626140ca817706c614ec0dd92a10e861d143bf8f810d0e36ec4c986bf0dde511c4c689991186245a1aac32d065e23a200bc12b28320bdc047801703760ba42c785890b02164c6dd885106aa24fc4b089ed11f627cc45286bf0272279c32d864112420a24a8543558386070437a896d1162368409c8745042e1cbc040809102de13444da4017a8320bdc04782e9034e005c47d83830add005e0139419002a0bdc0d38123011e0ba42c785890b02070c00e85930382008c1aa83830ade24fc432811513ce085c07c80911352197430b8017138602b4804900707ba402a2b7c1c303821bcc4a58877022a08b439c82170e5e0204048817109a226e21c1c1c3003a009c0e09473086603dc10b4355a8320bdc0d3817b011e04ac1aa82d50705124e3778992870b1bd43798a04870721444f986f514090b5636283772479084e1ba81c3038a396a0fac5330925067e16a892d05e2253a0b9c015004e1c62095c17302560c2c17a819f02e604ac1b88971053e0c2c17a886912da1bbc4b081b710dd04ae4218173070605cc1b7812b283221f2095c12b02e60dc44b8830b0706067e0d9819e825704ac0b9836d03ea23941b6891312221b040bb836f003a009c0a4813904261d0c9f7421386da244c1768293066a0d5c3b98703055a0e0c87a41f5870a1cdc423808f0e6e06cc0fa893f22ca21920fac73702e60d5c10985150ade07d44254847925a45940d9884c870b15042c080150e86) (ReplayFast.packedGroup 6 0x13ea211c40f002e0e241c7838d26ae36ec0cf85f7074e226c33684810f8e1ed4211885513a6213c4fa485588ba21546aa89e290ab213c4dd84d727a5213e31c83928ddb12dc431801710ce0e3c1c688a110e6227c42e851710da215425a887910b21bb4360853909e61d2c7bb884e90db005c43386f310f24ef443648a1802e219c37a86ef10aa21e493c886c913f227c42a94bf10d9227e00b88670de6116c43c489b802e145428e89c490e30e241c7838d0a2a10d22c6c54f0b190e9e1a98533074e07d4028876b075616b443844c98d621b6225bc4c9002e12dc453888b834e219a41dc073299a12ea3ecc1a71121132626484b7071e0e2c3ec87cd29261a3c41d884f034e1bcc448483b86f606cc37647d98a2a0e241c787c1090219b437986ef0dda36ec45981ad132913763798994899312dc2648879096e20ec6b3886c8993005c26484dd111627d445c86f50fb1222e4458017114e1bd445692791121222e3f486f51ace06a44c747e9802e359c4f444dd940e22cc00b89ef0a2a0e241c7838b1ade1a1ca4987cf0f86120c086811b129227ec1098f3f11b9132626484dd034e22e23ecc1a91335137628a853707120e3c1c58dbb26b219b424087c10f9a126409f888a8993005c4fa9359114d12de00b838f071a05dc44f853f027613743ea870d0e96066418287d90a2a06de43381b3130d005e0dc889b0992260400b897709860e241c781b710aa05d4290811709061f043e592210e7e12dc4cd8daf290a061c4ca88ef05fa14ac4238d83112112de1c7838d0d8214f43c541b7913613244c0801712ee130c0d58891036e1fa44cd84b7132902be2fb866d015d226e26a81b90992226c4cd889da77a263a44dc4c903720e3c1c686c11b9625ec4c781b5035e215442c88910a4a15043c587351b6e23bc8d88daf1329225e6ac8510910345cc293906490b305d40bb86ed90aa06b441d44c9836a1bb426488591106217242cc4c9036a14a442c82bd1106228a42cc4c9035e06d445044c98dda132400b8529099e2682264c4c90a8612fc2b244c9897e1bb400b8dcb0991196632c8677038513264d084c9137d1bb60da86ed002e26c426788808ddb21649de88590dda005c2a3863f0ffa361c2b294950baa4eda42cc1af113a229444d8017112e150445584cf10b1225e267889691570cc40ba851d0d820e3c1c6878b11531cd491f48a5913a226c28e86c1114215041af887d110604e4427489d913621e44418017099e26ea44dc52d272a1bb626a86ed113a278c25f889f1135228e44f8862913b06d426a84bf113a220c431489d913a06d425f889f1ace2286441883a913b12fc26a89d7035e227c4564881910621b2422c5410f151f5e1d283a3001e533221ac43509051bb637686f10fae135442281af11392116360838f071a05d42928db70e6a06bc3c5853d11411f5e25f87d7110621123ebc1b50fad2116422886d035622b2422d1b1110206ac42246ed8d8215043788177097e0e3c1c6851d0f161f0426a889f0dda2772057c423015e120244fc53f09ba4a6ca6e489d836a20ea44dc1af11712266343921290a70cc417892871bd51e563e987948faf220c4394017835e226400b81b5107614844298389071e491c44181170e7213143e288a10fae122244cc853002e06bc45c84d9272a14ac37888b2912b04fc42548938a561592447d1e90931220e1c4838f10bf1484071c11701c6491a429c1b9002e06bc44845ef881a0fdc1ff80470381005e00b852b0f6506de2a0836b1b06131442f40179106005c26c85ef036e1fa44f188630a8e36bc2b2873509f2488492d891f06ce257409c819701a6115c31f89d68fd314fc0bb838f071a13142758852836f1afc29681b70aca14d42a389e31336147c09d835d10f9005e44184d90bde1afc0bb838f071a15043f4813b0a3e1e2c39a8daf002e218a3f4c54106d613642f786bf0fd221f2441c4d90a86159443fc3b9103a03dc1ff487d82ee0e3c1c684f30e9606622f7c4d90bde27742a1856509ee13e4294852d139621cc08b81b9132a0d740688735105a44e4983883f0c5a1a1c503887b8a821b8a2f7c4d9272a14fc28984c509ba17bc3e7485f8e8a1c3426e48538f9e137241fc6a3260d1fa628993948faf19b435183a08f6713649ca476d871e0e2c0a184990faa1d2c73a44b78a7e13743ea874b06a612dc3aac3571b0517be29f84dd0faa1d2c0bb85ef060a360a376c4bf07120e3c24084830cda045c6dd88628dbb453c3ec44dd871e0e2c09d8498890f121c26e848a8d7b153c37642bd89aa0af2322c1d5201d18d66f59067108117be1c6838f0f11178e29586b10d5e1b6418582a68bb72efc3798bb483a340ec0e845cd8d064c7a2e3c1af164d16ee07482828b6703dc22a45078236045c52f420d841a141a2cac5ab0bda009a2c8c59f0bbd005600a887a8b1b00543eb4587802a1af22bfc0150c8904b600a812c8acf005436e455b802a1db227dc0150f6512de00a87548177005405d4469802a18d2231c01510a5116e00a85ee885b00542f143a9802a176a09ac01502690e5600a85cc870b00542e34345802a16ea16ac0150b650a9600a8594842700542c841c7802a16320e2c0150b0d070e00a857e838300542ad419f802a13ea0b9c01508d104ae00a8462811f005422d4067802a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x36bc68248d3951236bc684447d8cfe234c23e48d587ee011c1ff48d3a7e24a8a468c6810d7516c630f8d6a84a70e8c2d88252919b0d7c1ac8b0c919710fc74a48c99906459454448c79952459455948c5a2c2093a249c22709250e7e26b839e8cab186413885758aea19dc16a865488470ccc1988ab2873f15241dc839f0845230e0be932488a3101c2288d730afd02661758098845708ac12848c183aa4aa245fc63f292922f609c87688c6f4b441fe46218dea34c2307c29d0b0a1e7a21fc6210c1e009a21dc43b123a10fa2ffcf170c6d0ad600082b488434f3c0c785ff239107061af836929dd02860a381c10842028238ac4f708e21c52064c2ef05e231d205ec0bd019122ee8b185b711731a9431d81de8b6f07142db8468916f2c6c3778b188c83190476648b5968222ce3778b3e916318ec32d41038042040c93d48af82361602456c01b0785229e30c857504e219622fac6410bea4ec427a88c30d421a74453817326391fbe31f87ef0ffa35542fa830b0d3a071c0b9946c915709c40e348a7838e51ba064c0c900452296299838e9147046c0b6464b82124bba30fc61f0c1a009a1baccf90de634fa0a7c64b0c820dd473c86e70d3a071205bc54f029e188434080b690e715f474842a586be21ca00bc2a52715003600b800c81b7005c06d4709802e1c222bbc0170aed1c1600b87048e03005c38048a18de234fa44fcdc7243249ba44ec4d90d75226e28f86712889224633c868105a9222e267842484d3101c8728511073209a2441c363110304e443fc11729e921f629484d9252121e690094a323a921ce1ad8c5a90e30d84420486d8dea33e2433cc99045a2a8a431c6ef154d216637786f519f9215667d86f31a81211609c867a8fd31bbc69e47d98e861d14381877f289d191632286b88f5f09c42ab476d899a168a2abc54f029d127e2fb82c903920912244d44b25410a960098474829f1ba434e82a4820f041c03d814e871f35542b3438d8ffa18fc34e8d55038a194a0dbc6b90cba48a432d85cf038902de0f18e62802f06dc00b851b02ea0e3c1c680b70d8214e43c587c1099a127a05bc489016e06dc50385570f961cfc6d74557816e122450386bf036e155c08b876c8aaf005c0db8557093d122624487390f8a005c26687ae891302dc0db9165091225346b585f30a5e273c6db890d0c3227fa3d7c1b7002e127e08b88548913005c3608539036e005c0ba8489022e21c2244c4cd002d0e2e27d94910afd02de1c58489016e359c9de92790ffa260444886870fb10e2e24480b7036e005c28d8175071e0e2c1c6898f096a275c29b87af0d0e04fc24f87cf0e6e1e2417f923e8fb3005c29b838f07161f623d7c0b728f6263a244c0b712a249e44b4442b90fe1b621c4c6c30be635ac1a6867f09ee13d430886050e4e071c18a866b0dca18e40b943858d4a1a7c01340b7802e06dc2668882802f06dc00b8389071e0e144fa842b130e0d7c19880b70a4248fc08b88830e721cdc25f84c5099e1f143c889d31356122433686f113de27a42ba90e711fa248c35d828905d20e0205bc017085602dc0db476d836e05d41c7838d110110ae0db80170a420e144fa86c1035a229c2a0836b10fa04e44b14385802e258c00b838513a61fa4453853f098a1db21c2c6a30a96005c37487a7062a0c2c1b88375130e248c1c28017085627bc36c84f70a5e19ac4e286d7036e005c21589ef0bee222447e861f0afd0e1600b81b70d46152c3748371130e258c3d3842b13de19b441e83851281137631985f488571fa400b88a7085614fc431442b802e10ac4c3835d036e149c35f887d13d2258c9de814313a510ae0db85270d7e05d400b838f071a12d44e981ad114e14fc3c48743002e12d43d789d288470ee420390ea836f005c26e8423036e13144e940cb8a62032a0dbc4dd002e10ac4f7884513ea1bc40db4845802e137442c442b802e137443386c30a6610ac21184cf135613144e980cb82f2101c2a488190196144407280e708e2008a3d7ce7512c510ae44d84dd002e271443688a710ce108c25f842b0f5e16544fa47af82ee0e3c1c686c1108910ae9ab85f71b7619b41c4838f071a1ebc3e0842b0912028c08681f490db005c26e888a90bb15340e081a48fb3050c73a929b093d1bb634395068dbb0e9c1fb455b87264d5c2e8813586a60e4c09a819f0bd6156a2cac54f0a661b0c0bc845b1b764d5c6aa83a70cee19f42ca857f09f6144423a801b020a07d407a80f90802390a26ec4cd08450e7ea2c83f7073e0b52211c4230dba1bbc37681b308461b7426e84230dba1bcc3ec485587120e3c28a84828fb3215408684230dba14e436086ed10e205dc3ec485590ba21544c7485d8dda108c36e85390d820e247a180b1074e1bcc499811b1c4a21c242ac6dd0de6108a36ec4230dda005c0d98987034e229c2a081770d820e241c7838d0de227bc6dd89e90cda02c444d86dc8b1b406c0b644b78a661632211c6ed096e108c42a885d10da260493c89d690db12d444e485d90ba27749de89fa90c721644e9485d802e217437a89d290bb005c37a8859a77a27a242ac4b7002e27d43768423140e06cc37a899a8f8f043426f442388464d5c3e389cf0c2e27fa3e3c353084612044df8f2f13ad12066dd848126ad108e21193571b7627fc4eb84818b56) (ReplayFast.packedGroup 6 0x2bc07185150a760d6c33d855f025e1f8c910819b01a6454445c819e81c734cc28b853b06b6246426685331b764d5c33d855f0be619b42fb81370fca1f9c3f58ca70ee61ec43e1872f0f2e0bc4196811b0ff60e0424382b102e20a2437d40af965e2d0428b84cd090a157c27284e30916038c5118dbb015e4d5a245c3990736517c593448586b61f943f587370f2e491c5118f431dce2bf456e82f1065a15ba13ec27d277a0d6c28a837d899a14ec33d855f02721f94402886884fb15541be835b16120bbc2428791071609f456c44858e6e1dcc9238a1f1b763d0c33688af15f109f6197856e83bf036c0ef949704fa22dc26683670cf604e4240ccb7068b1bbc65a427d83be525c06d827d050e0d5c1c988db06890ff6266867a868b32d431f875e84fb4ef458b41df84fa14ec1fe848103be33c428a84cd0abe1f8c3f292210e6e2e34069891118f208b453f8dbb033e18ec1a241df84fa0ff42408367091636ec33e8677099a060428b853b0cf6157c09781390fc648845c680d310d2067c16a86a503bd12061b38cf50a2e133433d8139196d04b62a483b91e5245b409684bc88ef36dc5f543fd84fa0d9c28a83fd11b632b21fec36709020ff2231c67d09f50ff6266853b0cf6157c09c87e50e6e0e2c491427d81b62c4428b847727a22c5c266855f0fca1f9c39b87c30e5e118c2428aef04fa2c3c08d83a7033e135c1de86a509720ff4097929688ef036c58885170a962bfc3518287061613348a88dbb26ae156c7a183a70cda19f433b813515de237c036811b05da030c482860f02e2135c358808108ee2c3a245c0db22a112161cd846315de09f408d8dbb0cda122a231cf4b1e862b42213c5f7255d10962aa837d8c7e13742a587a728e21a9c1858463037509f650a8deb15dd036e06d85dd06fa53ac37986f51a6a319c13e8c150512248448e427d81b617741be86f30dea34d428b8cdf05de53ac46c827d122e13341018ca909c6139c2748d21065a0a4c08d839b09061f043e587850e7e1c4410f88c705560724136437d81b6177448a80db0bba238ca4b842506fa1bbc21381a71511109e5f585fd1b6e02b439d873722761ed43f28429084e139423c855e86fb109406d85dd034e0df2212c0db292e177446c820304fa239421286ef196e33ac26884cb018613b2212cd0919d214e4268855f0fca1cdc11681a7150d0e0e1bb80eb070509f60759163084a115479483bf04f910968b1863b038a19721c1c63f26a21af21beccf31a122a1c5f48539023909f612985b681b7036c2ee827d0de6315463286550bb6133407581a714b224440568117024e109486884d7189909f62ee80db0de60d6c07581a7090a0e0c28a8911024e03241be888d04fa42d21bec1270de60d6c1be828914962f742f48bd102ea48fc08b84e705261cd4826825b0f090e0e1ad8ab119ba304c69982ef070512160d380eb06a219545588d330a2a1334923811712361ce427187c5090612141cd866d1a3e240c36c427d823629aa06dc0db187217746218539187e19545da811d034e293a08ec5171225036e06d80eb034e177449389110a2a049c13e811d19ea31e429c876c84fb28f45448a6d14ba0884360853906d20cd4149811b099a38c413e855e823b249439a87370fca168c5f5811d015a139c28147798d820da41108778924f33c428b8a8517ce36dc39b8d070fca168e29c84cd0abd04760ba8cb717d6320c1b08221067644c206dc1a701d6177432a8cf10a2a2a14659817506c213344938c7f05da168c1168293022a0cdca1784e309ce14e439a87390f0a1f1411182252a120474241813d026619bc1cd80db19d616e42f849279ad6458c2f9861f077e2072492cdb71bd62f0a491d4e714d924866d9891f85de337a48bc6f30dea133448b891d834e2aca48dc5170caa24662f48ab0922f157c9289246922b31043778c42922702b428149119ad6458c2f9861105aa1d5a276c33905260bb41b08671023613b4157821f04421dd45f58827069e45ac36844ed8d7e19c41768293023613b23bcc33b02ea0a4c3bc490fa99224368b18681004d012e0f6804f009607d2485c29524ce18ec22a457b8af6161a484d49f0a1a4c0a1a2c6770cfa0d12300c36d044e0d0c300824d25920ca2349c2950d26535a483c04707551a4e14a8692920b1cb439787c30fce4d1c2af45f1877244cc1dc85491e52240c8b685f08e2b4a8461a460f897212cc985871483af004c0eb860e814341540a2885d081a02821f9c3f32979240e1dc881c91ff085ca87926680d713dc27a806a91fb0ce453348fb8af2429247bc36d044e0d0c92688c9010a189247ac17d24e523ce821824e91e30754771923691df2b2c3778ac88407152426b83b90cb61974a2c863b0389080614a93a9241a08041018f7291db2bb43778aea88ef11dca6748eb989a1bbc62548e9a432497a328d0d11fc6055488e45f18be21942464c2510b5e092a115d33d0ca210fc115450d86720cdc54344cb9a12239454485271192132c39b86710a1a1f94271855e91cf0a4c08a944091cb320c3778c8091c733cc3778cf491c30fb41f08fca91bf213c26e802691bb134433d48db899a2112322c2f70c8922ee12988ba87170a1c18a83930d460e2a46cc8d90de61bd46a448d99a0e1bbc682438b84e20e2c1c748d7950a)) (q (ReplayFast.packedGroup 6 0x94235bcbdd02721e9c3078bf68d4f0d9c29d84b503661a9c09c87a70d6e29ac54a848909ae1a1c9248a348d6f14ec95087430e6e0d9c09c87a7045a080c64646a798ea29ec1018cc108ba203a213c4cd0b4d016e02d85390dde008c2138d31099a1adc5fe8cc70d4e3ddc2d3874319221cdc7a1948515351ade0d68b2b198e169c648871303aa2e62213c05b0046109c32a8779035a0da436081b30d6e2c0c5798ad31432046c19a87bf27bd1ade26687790a721adc384ca610b4e29c235bc4cd0caa1de429c81170c6e3ddca828743178e1cdca4246378f5a2dca213c023035a1bbc02d80230a722cb421393ef0e861d1439b872f0c6e157435b816d02d602043848bff0366521454e470985d23324a828c931cbe2e6a35bc11703662a7231bc42706d20ff2213c1391991016e38486ef0046016c17c81b3035a1f9c21384d70122086c10e82950c6d109e26681e7062a0be429c842708ba2a445918cbd022e3ddca82874319121cdc33f8db71bc62fca213c5390abe1f8c3f292210e6e1ec43e184271eee287c04786b715f2075438947e7835a0da459f87e71a3a135c04894208fcf1e9c3e0c13919b51e9e22e88dc80b71c2429c86df0046016c3d384d7035a06cc1dc806b0f821574563827d0e6a1f9c53387fb8b4e21a23f3cdeb16d11f0609384cd00ca43423d3c02300b61c240d687a68a1b14342d847a7899a1e9c22e8b908f4f14e42af87e30fca488439b87b10f86109c7bb8ac6884f21a465e8deb022e0e6c6388483084e35aa02dc05b0e13008c0d980230e121de41b48539035a10e432a87ad0f4e1f0422e855d142e141c52f950514dd1f063e08a1114be296c26888448f83282c5138065099a54123d6c2f90cba196c43b8611070a0b5433b86b48f4f05d41b485390d821e9c1108db706761cd49108785023a11743d68af11eee31aa3d6c29316e11e9e29c8b470f4e11745a447a7899a1ada3bcc67f22c635ac17a81730edb1a9435a4709804606b41b485b70df714e4377860f099a1bec5108adb164a117408e46fb8a721bec22e855f0cf61f9409c873714f236dc5ed46fb95262fd49fb8cbe8b6f14e43778203099a094c2db8a21164a2bec22e880c8b6f14e437d845d197e322c283950484a7080c8b182530cb618ec2db46fb8a7219ec2af812f02721f8c53c92210d6e2e3463980d311751b761b486c128f91af66f58bc68d4f06b4595462f835a2cba307c3b909ae197443b94988be306cc55845ef836629622edc33f11f9168e0d98a228b4303dc10d457b949a36dc5d9455b868e19fc6b58f4b0d160bd418a92c28ab319dc013450d877e1a9425e450390d236dc5ec44fd94f636dc5ee44fb88ba347a1becacd1b6e283a057cadd1b6e288a047cad91b6e287a03ac08f1db1008e0118075015e1bcc37a8d31277a34d206dc2ef2a1102be05783a700ea008c05793bd01b60df428a86f318aa325454f88530512195460041d7801e075a011c40f004513b699e857a85830cdc47342b585820ad2274c4d7107d0c661b2831889cb236494c44e3865a1432265c35d1199122e1f8883a890b083c742446385d6542a18cc13f0631109629f85a083cb0fac0f2438b8b8618ba057c02300ea02bc2ae86f31a660e2c23185dd17fa331c6dd8b2b065e0bbc09c95091535008e057845d00ea155437986f5004610949de8c4d1a420df424283a7037512169de8c8d05e20d6c0d38655152a2fdc215c289111910966248d1f1a3a0d6c1c5846317e632f46dd828905de36cc54840238772135c2128075091602bc011842b09ae0ee4379855911b22d04035848502e2329c0698ab11d7208b225cc28910a5122e26b84390bba03ac242cf290be2173c248442b86b60d7c1ae8aec81cb0d6440140db86b60d7c62a407581b601d467893bd11c501d6057807501b611746748ce7277a1bbc675407589ae10ac06d88d900470ee426b86a3107e38b4248847100ea235407280228873135c215c3b9084b0ffc1fb8907077b16b432e427d86d609f2071c11529e9036e07180db074f22c40cf40db81b645421bed1631ad617cc308817309f20b5494642b181a6244213ec3b90a924884416819b0332034c0978f2922da18b482e84bc825b034c09789030259077e38487ac81b7038c06d81df187233d41b486c10caa2f84110865517c203ac0d3891114fe32b463c8175290a0ceca1841df81c6036c057845d0caa03ac0d3891103be30dc6758cab14fa2f7c3bc8c7683bf15341dc84d708a617bc7b140e399e2036c05780e30aaa117467381bb02e3135c1dc86dc80d735ac2f9806b25ea525209bc1a71509038e678854d08ba339c07583b90be23ca422985cf09ae13f206dc5dd084a02bc143830b19e21174673846309ae10aa057c0af01c61bcc37a80db18ce4ef463140db81c61bcc05780db026e2bb462a8c650a76145c266855f0fca1f9c39b87b10f861cbc9238a591b764d5c0cf8f43074e19b42fb8c250ff60bc408d8c4d02e2135c1de8438826f038c05780db050e0d5c28a813706fa213c0cf84cd0a7619ec2af81390fca20145264137a77a2ba2071c0af01b630e456f8517184e0d8c46d40af81b6077c37986f5015e038c69a8b43099a1bd4379851706b619ec09c8cde81c702bc1ad86f501c64ef46988cdb0a2e236a071d3bd167d02be37984cd04fa) (q (ReplayFast.packedGroup 6 0x4bc033863d028a1bcc09b8cb319ce0ceca84890305da17cc63f41478bba139208ec88b100a04b401183730aaa03a494e81a7025e496c27280670c7a04740a2c24b1a0d019e1b980e9253a051c0a2822700ce02841a8925d26c904763798539023a2a12445c1ad0259211625884a70d6520fe41f8beb0dea305241fc6f30dde2fa241dc687287d203e0b88172901b0bb445147ad85da05b2125c4cd1562337419780da83af4a740a2814700ce05ec1a886850496075c050463d98261bcc5f342538bd21bd455941718c7a4e0a096c0230c061eb40c0812d0a2e008c2aa880d100a1db4272853b1b7619f412986f3099a05c42af480d8f5a04b43f19221100a1db429d92a11001201615c802290070d3c11380c311911fee076939c8fcf067c31e865a8f5b04b48a8476d962e1bcc5a04715916e1bcc37a8b4284a7145c266855f08ba339c2a484d704a60ee4a2c83948bd32a1c3778a8888ef11dc54445b79b6e491c5f5443997d617a4525412d836604b2129c0ed1e5104b6011836d025a12d421c82530b6e079c56345b791662d0a129c36d0d16094c2db46fb8b4e29aa2dbc53b14ce13343fd425386da1a2c25a85b7068e079c1c382e90fce14ec1b5863704a631c21fec11707f918de29d822d0e6a48849508b788b6f0db429d868b194a08b439a92210b634a8466d443980460db409684390b6228840f38a0a8b6310e4011836d0d1612d409685b703ce2b2c28b8023114e15ec39a8ab90d82008c0ba83370b622aea2dbc17506da1a2c25a8b4315f61b0419b822d0e6a2c2c2d8c36505261e1410f93c28873008c1b6868b096a04b429d84390b6229ac26685a714f516c629d836d0d1612d428b85b1114e079c286873524424a845be45b18a760db434584b5195208b439a92212542337a21cc02306da1a2c096851706d616c42db81e70c6e296c09c87a70872297a31bca270c5f14ec21345b78a760db43458a69084e29e22d8c36b0a76008c1b6868b0b6e0d1c0f3921b05d216c4317825382721334129462f8046229c5e0811d08ba10e463545b1845a1cd49108b8d01a616c2307c7e30fca488439b92a11bd636dc5e045b786d6145c37d851706d616da2f8cdeb1b6e2f3a2f7c7370af516c6321939c8b4704e41b182528af737ac6db8ace825b008c1b684b5025a1bbc5a0868b194e2ac429d85a3045904b601186ef022612d428b857b144629ac29d812d149629ec950813906c612243a187a70d0e208c54a8dc109ae515a2bdc6ef022612d42bd8afd025a4e4456e457b822612d428b853b025a143439a922125422f749c88c748a1b37ac6db8bd086fb04e41b180e284631f8c3f292210e6e4a846f58c74825b0db402dc2272785008e01184b500b6008c0968c550dde14e46298c510ef2307426681ad15c6169c615412d80b6008c118837d18ca06cc09681ad15d104b652a84cd0a7204b45dd811d290a117439a827d189104b60968c210b4e30c21bec0230462016c3bc837d184a13340d68aed186a14ec2d3437d804608c43bc805b087219540d681b3099a14e428b837d0abe11745708c290a0e541460d437d8fc61f9491087370af63ddc1be423180b608c427dcc6509a31bbc631423180b6008c28685ef0a2e13ec3078c4d08ba134411881ad11d913ee6338517035a23b461a853b06c604e43d394f511d6045426b84fb18491436011805b0dde14340d98a568a1b14e4377802300b6145c286860f177a2adc4758db708ba53da286c6ef0a2e06b44768c3306d63ddc09c87430f4e1cdc475822d09ae308c27dc2f5036d08c629d855f0fc6488438a405b8a2a016a035cd5f1b6e305202dc023096a01ac02d82311a650ff609c87608463016c118806b07fa008c0d68b2f0a761de431b85a719290ff626884391a1d01ae01184b50f5a016c011806b0be104b617a91630cfe1db42d8406b804608c43d6805b06ce18bc03583fd099a04b2035c4fb09ae0ee4035412d86ce0d1c33d812f027217cc27a84f722c60d9c286812c8c5f1eb4118805b00461f9c0b8836707fb0ff409c862e82e313ec0b88ab08fcf13343dfc53b194e337408a95048f5b008c25a8023046206b402d84390caa1eb45938add08ba06cc51180ad11151eb61b3853b099a19543bc83470f5a18bc09c87a70b4e32323d6c53b025a4a8409c87430f4e1cdc1168c8c8c5f06cc53d412d830214ec5ee84fd0e6a0474910845d033606640968cc084a7045c3b0423180b6008c1188253096a34ca129c23100b6008c93c8d3503662a7c317853b1106332a118c05b004612d411882530be306b45a04253804612d4118805b04a614ec60981b3156236dc2d1c73524424a8466e425386ce12d46a483430a76337495081390e861cdc411825305ea1a2c18a8317036609445584253994e37ac2f842318462008c25a805b04a6168c11087ad05ea06cc0d68b43144602bc2fe833d015a1cec89d87650cda09140e494fc8f5b12d43d681ad16851eb625a85a3036606b435bcafd2722288a2d1c1ad15b9094e25a81ad1686094c0d684b515fa168c58686a785260bb49d642318046016c1b3853b096a1a9c11886b7254204e43a187a70e6e36dc30781b315291ade35382310a7612d43078cc108ba13442af87e50e6e06cc27e46a786ce12d435b82530d4d094619f94f51abe043405182cb284a) (ReplayFast.packedGroup 6 0x6cc01194e50a2e01d426380f31b7619b42ae855b190618bc65b455d95fe2bbc09f880d203651322adc51706d607cc3a1818518d20626347874e830b1f0ca2640f3907e1c54472817701e6342465b86bf06c639d41498743288e0ae462140f38dde234c65a40e186ce1d0203ad4e5162631ec26685a7195d019e014802300ce06b49ea818500ea03842f980f3151229b4347813f1f5e1c34419818881e703cc23b8cb70e6a04fc3e684c101d6110a079c4c70a2e1b0440287cf0fca157c0798db709fb1cd439c87c500d506269ba80eb0ab903ce5e9868f027e352a070c075004600a403381ad27aa03845448a5d14da1a3c09f83190f021f4c6a540e1898e145c49287350e721cdc39787c50fca157c0798c83196e04543d64075804600a403381ad030a4f5467e8a8117c636dc39a882d01c235ac2f986110c0a13dc657836501d61d5c316863b05aa1b8c343807481c3008c0148067035a2a045f18db70e6e1f949ea80e108ba338c0758b810122196c32e80fb0c86006418088fe81c3145c2aa80e10abd06169ea8517107e17a447e80ad0676131c0c487350e721cdc3e287e50abe061468484278d7e01aa0c2c83f098e145c056833b03121cdc3f2855f0e721f1439a80f38d8201ae0ba80f280cf00a48a8802329ca01ac0338555048a061426384fd015e2c3457e8739027e1cbc4064185a9ca2cdc66984271939019e0118555048a0614263855b00ce284c508813f063213ce395880c80cf131c360851702ea15ec03387390e7e157c3e2846d022e13ca2adc4c70a2e05dc09d836b03e619ec3a187450e961cdc3e1870d0ab636dc2f88a5b0d1e352a2f8c6c108da046c279c41109e5156e1f98a390c5e28ea1f9c1f3100a1d0a122c1130cfe0bd4389855b25a21aec26d83f32809061636081271166061450d8ad5160a2bd41b282ed0526215c56182f9216106163f18185099a22cc28b855f048a298c2d38a72848b0dac0bb86c10a2e36dc19d87350e721cfc910882d0f8a196c32e8411057218b431d84f30e121b8c0b9846b04421a1c33b8ef90cd506165e4862f17a901ae011824529ca145c03585f10682044c17a868b062a1adc56e8b4314462bb42fe80ad044244ec33681848d6f145c45d87430e6e208c35b8db71566370432e866d10ee4b0ca21862a8d6f3054525833f030e196c32e810d10ee22449618f3f0c5517c627e8add0d6e2d0a27ec4c70a2e17c43a187370a1a1bec27e45f1857222ea035cb3718122a9c056806b0e6a48844218cd2848b1bbca728517114617c408982f50d160c541ab88d515b6288447680ad0cb6197411085f71122061619d834129fa0b2c0e4810d030a1cec3b2824491ab07cc46d87490d1e4b0432d45f18a2e1bbc46a87350be228845348a7911a71a3c24448a3980e2cd45528db70e6a48844218cd088870eb440e40298caa00a40d384428f1719c4a26444391d6008c01481ad11fa4f542f489011906145c22181751a121afc263890511a611b408b87350e72228c3c549058bd234242aa855f0fca1cdc8b9810d08ca0922221c5e9098e19b4469846d08852406684865d0bee2402475c023005206b447e81a70bd21bbc32d862d11d632d247ec85919f5231e09f809a80b704fc31a40298caa008c02d8029118e06cc38a8d0903e61d2441a865b0c5a239e9ba8cb4918f06cc67d402980b6008c2aa88c70376008ca7285170572239c5a18ab318ce22ec09d85990e8a32a438682f50cb6224401486b491cf239c5858a210cb618b4475d375100a20c2473c1f30e9220d446d88dfa6ea2376316865a91b707cc3a1880514f12356910877b03e62c2c18c8afa919b1d2441a9374918f539428b8cfb154a350459a836b19a24a843a187490e6e20d432d8deb0c5a326c37182f50d0e22e644886b480b7008ca7286ef1172231c0d98715119a0d5c1b3805b18852336377813b02ee131c1a786bf0a2e360c33d87430e8a1d2c3e1870d0186197432d85f70c2a11b44808d4b05aa13cc6418687082219e476c810d2291231e0d98cfc91730ae437788b90aaa06ec26386ef29ca231c5118b0d027e196c32e863b0c2a11a404d8afd05ea224414c8de31595026e176809a918f131c45d87430e6e36bc52c8a7b06ce196c37d82f511220d5435a42318abe19ec118836314f522ee95094ab1b0522e6a728aa7166e220c66948b786f645420a7c14f1d55027e04f822f1d1210ca438c13f10e122ce08b811b14c51f8e28b87e300ce488450d884314e51c9e1a486c50cfe35ac138860d0e4d229e09780eb08651eb609f87ac91471f14208488b883a3e1a402c7c30e6e131c28b846d022e08149ed8417882e120a385c4c728251c2661692a115c91af60ea88f10e160b32118c7e50e6e37ac1188afc8c1f337473a8b408bdf18b42dd455d8c5a1d5a0a2c0e7011203ea033c7e50c1e17ba011c0670046157430181450de61bd469a87e71a65157603380230c0605143798a9f06621334923873524421574597837301d24a74665812f01b5157629d92a1199505160118067028a0ae467845399bd631e20a2c1ad100a019c25a81451a65092e64a862f19950516033802306da201429c868b165632442138cc6826f1334384412d943237ac579411d8d7a2902033c11d1116201401186030aaa04b40a3855d08ba0dcc07481a7253a)))) (q (q (ReplayFast.packedGroup 6 0x32644538634846322dc014415185de22f208cc6f306f615541ba84e5098e046429985f3194e0bc408d8509034e1db208cc4c70a6e0dec2aa84e50de62ac4405876d0232329c2f98d6b08da491c07587350eae20743e683ad111e13b208cc6f3098e08b439c872f07f204fc66e40099ef60022064c2f1065a0e02004c231034e08c400480290de6145c011826f0a6e131c08c8151057203242f9867f1ad61844a7584111496296453d832f051203ac17782a50f2a0e02208c37b0b6e1cd43e680eb054b13dc3ab881d05aa0eb476c868708da125a064c0c9082203ac152441194962964535805f0f221d8c3e1846d0236120c20c841b04850a9628687390e6e1cbc3c882a507f204bc09f905506ae214c5ee828918690a965e8805f184904660118029001209bc26385370de6145c2af87e50fd61cdc3cb811905720dec28b85b7087229ec06b8a588233008c014800904de14dc08c426f8de62a9c15c8c5b054a19546048889051217dc6d98d6b019108c600483a70046539400480290de6145c0a8823104de53745118add08220ae4576441186b6222414485f710a635ac57e426f86f61d0c39b826f0b6e0ae452c426fa4421e3c3a1873706f616dc53d80d7149508c65538b37181236dc39a92212542334a0a8c65500110466379891a81af0bbc02f40099ef6002202fc32f06b615ba004c029004608c437986f51a8200240d38b42801315541bd86f50de6145c1ae94dd084a488422e878f1a42002441f832f00be0e04144865b0c86319a02fc2e905e20544654809110ee1974738862a80131bcc37a94dd0e8a1c3439787470ece04ec2638a030cb619742608d4b0c5a18ec32181c50b92319c32f80090f521f6c34a82ef02321422004d2df0f46002406b805f06fe09ba118c029004608c46b388b684631bd437982311a81101617b815087f30bc41fc42318de60dec1298331098e1bd466f808f85de165a014c029034e007a014c231011e007c0148023150a33e45f385371b6e1cd43e680eb080a35bc2198687025e3eba118c231011e007c0148023150a33e420283770f5d1016263853702ea145c68386c108da045c40287e50abe0c1627e82050836104c21a4231803e023c014855509ca35bc343802304a232cc09f88d70e6a1f346a540af8f9a3eba047c1ad003f00a400f808f015e12dc58b8029003e023c05784b726ae36ec2d5853302f2008c11886290bda17ac3628cf9098e04ec2a78f0b0dca14441ab868708d6362a118c01f011e22940574145a4b63102057c029003e023c0d98b1702ee008c128813b098e14dc28b8d0513161afc0578be7067a32cc73a83630e861d143d3872f0e1a496c61f822108da3ebc260870309d61a44169840500bd02be014801f011e06cc58b802304a204ec2aa851719660d8c3d38ce724b635540618721012205149338ea30c5e31fa047c01f0052155405781bb00460c1411883711666023c39a87cd0a9e1ba43438d4b07e704fc584423187e614ec18282310e861cdc28183630a9e1bb43a743f380460c1429d8410860b0dc43d740af8052007c057915084a321b467d40af84a2008c05784c70a6e145c182808f0e6a1ce439b87c50fca157c50f8427167d0c16057813b0a6e153ca8382310d0e1d143868d4a84a3008c05784c7053a094450f8b3f15f2231c5844251a866094214ec3710d15094629b82310e8a1dfc3a187370a2e09442a795070d0e21245b4425190d237ac6384231a542360c1b3879c815f0dc4599868b00d61a6c433406b8a760fca00fc02900d6007c0d98d06803f008c014801f00d602bc6dd866d0a66145c0d9876d03e617cc3a1818518fd02be0d9837480d7008c01484cd29ca145c14e849b015e08c45a08ab1182636dc39a873924421f146c1830500d508c628b86c10462287c27e808e846304ec0f987430e8a1c344028d4b0d1e21a2057c51704a2157c3f2873708ee02bc09d823084a3145c128813b06d619ea24dd4e5166610466028aa31b6e1cd491083f3a542333a14ec0230052007c26694e50a2e0a741f98b41143e2c242368805027e1a3c3e7849a87e700a40118517003e0a7409d84cd29ca0fcc5588cdd0c1e045ca4783630e861d843a08ca70e6e0ba433686bd175d09e608a827887e704ec1b583f310d20ace347924e853b1334a728b331a7e2a8c1b58ccf022e210c2d381390ec21d0c64c82e90e6e19fc35e8ba084a3145c50f880526a9007e2aa84e5036622d401181df003e07fc128860f27ea304a128c6ef03e64fd4608401f916a008c0ef94e5003e07fc2aa84e50d160d5c6c1874310461cdc18b831505ea0d0c09d851704a220146a4401f916a1554272801f082207fe55886ef155d007e1a1836d01da089c00f88f703fe503c323864d017e4e3c3cf82b32266006c1948601053a15f43124411898e145c3df84d10dde166465242318cf60d5c345867b06d608c20efc7e91a7d04461a1928280bf05b40b780310222017c0ef92de80533dec01440f3827e04ec57f40758a760df2033c13f0d1e3eba014c067034e019c0148023036601d47a188fd0e2a04ec0bb84c7107e539428b80f31a1232dc35f833d06c639d433d87a70e861d143a487c30e5e1c3415c8c4304420c24236874f09821e2434882d3082204660b78119257d03ce377836b031232d203ac02900ce) (ReplayFast.packedGroup 6 0x2d621d3c1bb074e02120f3c0eb20a902160f38d451816021467f8cd5036606b45548b39093b00c47bb41e7974e021467f837103cd126e5b3829316ed125e1b581430d1e4b9c9ba42ad899e0462120c37301d205ec2a88667080e090411f40cb8196137a042c0851a56302c24b82ad167214bc24d8cd505de069c5548d4506be1b04149885703050ab666a8497010a34ac2978c0b1a8a15040bb835f0d820cbc17792a10be61d0c9108c9f0ee61e3c14980c90e0608cc156884d0cda51920c1c359065e0e040c18790893717cc64f4497810a116c695418382ea04541498182860f071c35a42418a2212ac97e423f8aa205ec20380eb20aa1444325916c83071dcc39b818703060aac15784e1047e08d4120413581da193a06bd48d18dd032e0628407019610ea042c40f18160cbc09a8aa91b6e02b439a873b0e6e1dec3b28791092e035c6a286c106be3354177805f174e317407483730606327c33f85f31ad60bdc27a8085060e0694314812f27f24eca181c175065e045418140d79b6e1cdc3c8873b0eca1cd43bd80ad065e035c6b78cd501ca34dc34382ef027e0b8c4208c9f174e19fc17b8306892f302c5548db70e6e1e4439a922116720d746c18d3701ae35147bb8cd481af180c66a80d718b904d609a8477834e2ce209ac53306ba04d46a28cd51eee1d0c6dd85f30ee619b44578c9e826b103c7a193571b76327c03681350cda147408d87411a6d1176262950888871e3c273948088730bc491a80c880970d4c299936300950c1e1488307069a127c36b4435955a366c50e43038a4a02b4a7487390eea1c3c175829305560c0c6d9422984524cea219c27106a235543d7838f062a10cc94a85590dad10ce27b860d0c3e1b4c455866a845f2cf466c8c0f28fe36da008c011045d109e4668e74884b185432e441385aa196a1fccefd08c2397a159d4a30cb90a96149871684f321dc315426f9d8a092a135c4f926a5092e1ad82eb052609ac02f4231a8061cd20c2d1d723fe0f8c7f24137a46e03e4751412d89aa1a8c3e840db811e01d400481b30309023e7bd802880eb00a4004802300ea04dc69284c71536061406d83771ade1a1c0968331011e331a096c51b098e32b409f812d18f21c9c5f08d4b27da52120c2c62119e104de06d8d67005104b66f587390e5e05bc1fc8cac81b7454403ac07500520dc40048023035a145406d8537098e04b40f38231030a04da118c37103ce17cc27a86e90d0e2dcc5608363249d06160968b73022e05bc5798363030a1d8206dca97165214ec26680db030b0ba41c840db9652168c6614075835a00a41b8868b004600240148075098e529c0c2813f01b605bc93c8c9082df0bb40b74185804600240148075294e31b45388b030b32331c7588c2a82df09e46f5407586e21a2c03a4137826e2862096c13f02762c0a03acd2719862a5c5948075191d047693c802881b749e454d4029801200a406d8d3282330cdc176950881b700a400480db0de633c206dc1ad005200240118d251656331c1b58188813707cc018c69b290900a628a80310012026c014853306a61b6433680231a52036c0d485f319ea325408d944d0f961c442c08cca81b700c40048b2f0052026c29985f30495026e00480311a6a1bd467a81b3005100c6014809b1e8600a40d38029013614cc1a986d90cda002401884c701b62bcc581944d06321e0c3e540db827607cc1b580db056631b206dc1850e8500c637980290012008c018409b8de600a400481b311c500c60d98cec805300a400480230de634a454f84c70662023c66540298a2a00c429b80290012026c0d688e319ea29fc7a58be1195a521409f868f015f02bc39a409b806200a400481ad19ea31e404d87350ef60c64656409b8a7229fa018c0290012008c0d68cec8053145400480230aaa00c40148b11165e09143778b2c805300c401484c70012008c2aa813b01360914656846d19ea0d8c3478d8a813700c4014802329ca00244718113013634d445d87430e6e36bc54f409b83e61bbc3a48cc9106a237a018c029001200c4597812d15e61cd43bd8319160500c601194e5001204dc00480290062131c01194e50136325408a95051995026e0f987430e6e1954a42811c806300c454f86ef153900c609d84c7006234d464a809b199500c61b586ef29e6324a014c02329ca00246948a9716521bbc69384cd022e330c42195050e86323c39b8f4b290a2fe2004c0db034e036c01180290012046401880b3a6ae36ec2d586770a9e16542bf80b2806300a4004802301b61bd411884c70a2e2cfc1ae94dd084a04ec3a2845d0e5e1c3440082ef0a1205bc018874f09821a4495f42319a7a2ccc7a18c990c5e333a06dc0230052002408c86f504620ddc2b68d6f0d0e09bc29b84c701b60a9439385f31ad617ac0e385af0826140c92382ef027e3ebc3ea87330f0605bc172808103de085c5184413898e14dc39a87cd114e03ac221849c854b131c37a8aaf19b60cc404740db8a6e35bc3438517054a036c5338869027e1e643c087d31f5d036e26383770a2e0cc492d87af114e039406d841198e230c425c8bd8854b2abc6528cdb06b2016a137c0230052002408c82311ade1a1c2b683770dea34f45518331199e0394177826f0e4e35ac26685eb0bf218a40408ba105ee39c2137caa30a2e)) (q (ReplayFast.packedGroup 6 0x17cc6dd852f00e9062e0bb81390fb2065c12f825b26d5060e9d9924282e721cc23a40cb8a62032a0b8c35d0df904660998118827b508c3594133826623840c2413387b60f9c1f48fce82533f94a5283d51fad04667e68fe281af055486a405b8b564f2431540118022188c008805b1e96035c5d3410780ce421c9ba4103817e078206bc05b002219fc17b84651bc623c414b80c3017e0492042c5cf004d016e008805b04e248b430c857480b70214008805b044e06ec0bd81d901d20dcc249827f0ba6075c08381a509ea159a042c05b0022030c0fa822704da013c40181eb0022200c2998df70ace07f407683950505016e008865519fe004402d8655193d016e0088655002210cc02d832d1d360d440428d450d8209c46958c5d19aa2ce455481270236149414980eb247e05d441e88530e6a19b43c286d704b6097412c904f208e4cf411e408584ea016e00880c303ea36ec15b8533034e05e41c783790d0a087c23b8177065a3a6c02d86c10a82218466a405b802214cc1c78d4480230214008834d1e5e004404280d700b600440428be50cfe35ac7a183890c0a18445eb8a45181e491c39a87cd00ce300c1c286b505ee2d3202dc011010a016c06bc7790489016e02d808500223d0c6b583a701ae33bc6628a99248e0bbc39a87370f9a1e44033805f1a46313c8b180e9101e2e5a06bc3a700b6040c056833b01ae0d9400885f30a26045c0c587350f9a019c19d8085002217cc27a84f71ad61844302867f0232458c1c286b50d660ba417b84bf09ae542409784bd2966161c5c18db30b76127a08cc085002217cc27a8d6b0bee0d347a18cf71112315c5cf80e906e60bdc0b881a508fa0a640b940678a7a019a081c0d7074e00447a18a83010a00447a1805b1ad61844302867f02062a841c286b505ee28ba081c2ef0a7a1a3c09f8faf0faa1c343cb87831066017c7ae937514a607bc2f740d7810a00442f984f909ea35ac2fb8f43196229d44449353185d016e04280110be6144c6b585f707123d0c33f8d2f19b22ab4056833b022e062c39a873b24421d9406b81ad1a06090c1778c61175603a41b982f700b61aec25f950881af0e247a18aad19b22cf4a248139045e34ec158819680b704bc09f929d1a75012e32181f0806714bc30b86d50cee3cbc185861d09ba071c92980268023021400881ad297e012c5e58bd715ae2fec176829302720d8c28e8033148a18d408c945d27f5016625f9456809700440d6804b0066016402d8a6515ee1274651405b810a00440d6804b00660164a5f834701ae016c08194850e6a48847bb8ae7281e2b12081c34714a6503c51740d7955a2cf4697813906c6523c28e82ad1a7618d468d883b175501661a3942d072212d417480d714ca0cec02c40d7945e2b14a478b9e80b70a4c19a83650d8251a411086dd06121d0c3878f77290a2872025c085002252fc66281ad160e31bc08d803314ea049c6db80ad0e6a48843f78cd903e6333415c9221171a034c2a08cc5185e09f465d82b3073642cc803825f0032242c8564033836600460258bcb002229145f2817517ae0a4c1ac82f1065a14848b287350ef606ec02d8c0f0d82064c3c28c03043e00cc074837304fe4e8494e403397960cb452291650e6a05d41ac82930d821e143bd82f10a42214c41e866f0ce619b49ff88f917720894111825905be0b84099813d0d0e1a343598577097e1c1401985f880b717746b78c030d0e016a025c011010a012c63e8c6f14ca0bbc1978117290a1cd439c873724421cbc3c8805f183e17d46518f7715ee03a41b98059253a04bca848169097e133c0408c870cba100436d80fa80b3325ca358596809702140258011150604540ba8cb105260bb406b83350d96049c8b293ff0e6a072c08187ef1a060d9442b8785216e088411a86f9187a401441b80e901f21c6c82490b500b23e42081c6c11c36340c11c82130c223912025c0850022035c17883350d96049c08d810306b20a4c025817503060a2409485f509a203a4a4287350e761ce43da87750556072c1198239046e1e146ce86c109de375c07c86f71a5e356c41b87f10e36485a094c33527fe215c11c86c11c8a318430882128097021400880d702060a4c1ac811b024e0bc40ca83350252294c26880e906e610d454c86c10a3a064c550929d025e067c13787730f62012c2c082ab09e238f46ea866d047208dc4228429119e38aa137c72d0efa05b40b482e305be12fc26780810d0e07bc54786b30b7619741ff867d0cee161a0cfc29306b20bc41c0843910961e4c33686870e5e501c3594193863204fc26284f282530cd4110828900be385c3c8410385e229d48b287370f22017c15c8c2e81af00440dd404b866a1dcc9c3870280230214058819f1b7619b40088be517962f5c5fd832d05e20a4c08d851d055e1dc43bb92210f1a513460181a7109e2b5c7bb8c0e802302143f381a7010a067c0088c7d18de307c57b82ef00be04e43c7922101ae4fbc4278ca2802302140cf93570c0a36ec02583530a6605e436187ef06f200440c980f90cb6040ca878b828207067c178826f2a1e0bea008c2b702060ca4008812884df13841378ac489c30874270821484df05dc5c1849f16b209bc5bb44ed9eee4ff42c044e188c2196a268c52f0c2e187432c86d4896f185c32e449f8512) (q (ReplayFast.packedGroup 6 0x8fc448865a847f0d0411f4209891a1554104423fa5861972104c23f0cf248a416586b509b64d0c048820885071bbc5bd427f961a1bbc5854273853a067c17a88b506ce06cc13981fe84e309c466d42738a36360c3a187c30e9e4b5c91142718dde3372136c3971f51087e1a0868b062e45ea067c6c50a9e116202ec05d003e00cc03b80cf0aaa06ec1ad821f0dea023c7aa84c7161604fc177826d0d2e2882136cf550e46506c0868adb02da1cc402f40cf8aaa06ec0678367043f023c391810d026f1454079cd830e8a1cbc3a187c30e9e1a1c38593cb05d209ca067c5550376023c7aa871501e604dc3e780ce826f023c1a58f550e2a2c6428c87c309be04349e5866d157a0bdc32e86070c260c1a067cf331a95017600f803300ee04dc02e80ce8337024410e40cf81b609741b38d830e861cdc06786f50336491c557419b8dea09741b3826d1001033e12e8d830e86155426380db03761f0c12e81770a6e033c2988eb50a2a0434682846d09d6120c201923a826f007c019807700ba454412e83670696060406d81370dea09b4434413781b604ec26383671b061d240bb81810a6e137c08687611a0a21a45f386bf067a1d3c11082d30611017603b8630803f007c09b805d0d1609c4047411d966a1bbc59b405d826e017400f803300ee04740cd821f0a760d9c14e822b04fe1bbc4408cd284ff301c668822f8062210a115c8631549087e08e8b350dde0a7459b419b8366007a09bc01f00ba067c1a08d3d0dde34fc17a928280bb007c011821f04fa00cc0118367096a123c0d9853b00ba1bbc0ff888119b9017601181b306820d9c25a848f22c60bd429d8aaf033616c43a18737290a081460880a304560e1c2e98317026e01720cdc1b3155e101c29d8f1321d6034c1df819b0e861cdca42820501463044204822e843f007c03b821f004609f68b1823f8cba22c4095421f8046123c25a88b4803f087c0048077047e087c13e801f04fe1bd4693427f87121bcc694401f803e33b213ec023043f08fc10f848f04fa1bd437982751a8109f62478cfb10b209d631f87fd1aaa1a7413f421f84ea08fc0198f550aaa09f48b1821f0de64ef42a4825306620a0c0698f1325fa0b542028ebd094a234210fc27d1eaa4ef41cf85e90486458c14c80d31e2618ec10f42999eaa11cc141c3670a76113a13fc12b0ca509f6090839f0a62221c06288e884eb08fc03b8f5504ea2c4c37a8b3484eb3d549de871484e30c5c185917a84df146428d8a20847f00cc03b823f19f21bd40cf8d3c847f008c111848f050e0d5c12e823f0dea336c1368aaf0a76133417783fc84db14ec26682ef027236843b09221021a1e3c75a805f182108fe111848f04ba14ec14383571a0a32cc11f88811509097658b86f5167d08fe11186c50696032a11ac0c7049d07ae2a483c0806707ac019823f18461bbc11a423f847e07ac01994bf184108fe019837b03d601dc00f8c1c823b52fc08e403383d6306437986f5184230946118033011d07ae0f58077047e097413692790dde14ec0d9868b186a29641ab8880847f07ac03b825d04da04740cf927918ce0d0413793ef0e861cdc0d9868b062e45ec11f426f827230ca136c25d033e49e4476425d833e0a7427d41eb80ee07ac014848f021624520f5c1eb0aaa097437a81bb07122bac12e8c3305de04e429d808f069613343e3876884bb2b7c6138363277a30ec799874e83d730fc0cf81ea848b1a8c42783930c662434359423f94ae52145de4235984249e46124077835a01da066c009192101de03b80cd18fe08d40d3825d00e908d60d68077019a31fc0d68077019a00a425b88e4844f329c3778ca4844b52fc01441cb842a21d4a3a41c796da1bbc5b540b794d61bbc53440a1979e1bbc5e8407780ee072a04fc6810afd01de0d380750aa603ac9bc864906ee079c2038453081601dc04f80b729a9027e8b1890d014101de1bb81e7034e01d42a980eb26f2192420384530bba53540d6845b00fa102c6b386c502f601dc11f8e890d06027c27b92a30c1617ec38f82f701223cfc10c857f038e0b0c33540af815e48fa111c8d90a5e089a0e5c0cd039606b401481a7091e17a20e5c0cd039606b446c855101d600a4a0d937908e618ec91f8735105a1f3411286ef044603ac2a893790c5a239c67d4225835a23642a880eb25fa0eb4684822510b2130409f8cb683e30dbc34540cd819a07c4610808f04ba09120f8c0cd046a1bd40f88009192508d6122837706b6033413681a70a5e211c99c832b0066299c28d8287193208d4208426d848a033437a8ca504bb154c075933484b702c465442458052033437986f5194e12dc6544243818e186ca5a86aa844f17cc46c410b8de61bd463340a18a9a03ac97e83bf087e0282066c227019a0d3499c81f0819b09141218d670215028606380eb019a0282085c0c706ee0dec2aa856d1ade3b442e7843f02161c82121cd67048509160d3807484870dec2aa81a7293e1bd40a38cdb1a7a2abc11ac2ef027e131ca8442338512291a113c1cb044d08be4658026844f0dec46c80db0aaa03ac2a8928f25fa224420286bb04921ad414a826304350896075928f0c76088e8b1821f825619720fec2f703ba4aa20f8c07526b200a20f5c6f518c5078637986f51951075e37a8ca48397123c014419f8cfe) (ReplayFast.packedGroup 6 0x15341b980e9034a337409784cd02dd026e03a8028811f00cc04780750445023e004801f0d8600cc14f8075005214bc20381eb0a92230c05d925f07324a1428a811b099a07d4542822d0e721f1424384830cda11ac96a86d880eb002400f845b0045002602e803306ea007c004845b1a49007e019805d0aaa139403a8603011e007c071408f8066155402e8075028e0974317826e80eb094437a8d3c806700cc03a84d1013501d6019807500ba023c011807781da20e2019c075018a008c01986f30dea01dc25b8c6680ef01d402e801f018a008c03b84b7021501de03b8033018a008ca0d8075096e0d6c41f80cd043d01de019835b00ea017400f80c50046506c37986f50162096c41f828901921e3c91081a70e2a210c66f4033818a008c03a80770066245461380b10e320a4c1769467149d01de02e801f018a008ca0d80f300ee064c5778a5d18d208bc5e1419381e601d40e080c50046506c0c9407781e601d40e080c50046506c03b8193896e120441f821f09c60a4c1108175045a1cd43c286c10d7e3422079c0750382017400f80c50046506c058810b090220fc0d3871502ee210c1558742819b146c25c40c580ba026c03a84b7011d026e03a8028811f216442a40758fde4ef402e800900ea1bd40474075801201d2047c2751a4d01d613a8cec80bb01740eb81ad06da1a2c07980c5011e01d453380cd044e188c04d4075811e03140eb81ad01e6064c03a9165291e1cd40e38cdc8447088c01441d7811e03140798189026e075c116873524422364014852f0d86017411994dd04821db2119c08f018a04dc13941d78dfe31fa0c4cab10de62a12079d25b00b9038e0eb8c7e80eb0a0c584405d81c601740628075006601dc079409b994e2be404d8bcc81e7329c57c8c7106d2062203ac0f304660d1c07180c5011e064c26380750a5e520c2c441939562064c434423381c601740628227018a023c07181ff0a3613ec0798599035a22d2071c05d018a038c63880e300ee017407980c5011e299c57c88430e861cdc5b4942d065648fa071c0c5011e08cc0718c31050618bc50740e3811e0ab42468233029a03cc062808f0a6e09fca1682b11612038c43442b185060a4c1b0832b155e287c176813f0d7e062ca4542838a360a0a13fca310a3609fa071ccdb06ce04ec071427f8b322b1a119c1ad01e7017407980c5011e09fc37982330a360ab40148c650dfe188c1ad84b90c790abe1448170855b116c03a4283898e02ca119c05d14aa2ac4533835b065a01d41788623046603240b8878f143e1dec6b788690d0e53fa13fc05d018a023c139cc7f150a131c28d827281e7031404780f30a360174263827f194a02cc66d427f898e146c37a8c7f04e702cc659426f8aaa13943af8cda81e72a1437a8aae818b0314139808f018a03cca5f807481e7023c079941b00e903ce15c80f2838f48840f940f3850603cc062808f03c2131c137851501c2071c059859916a109be263826f04fe282c0598afd0dde2bea0f0c2f90cba196c0e585d303c10a0e0d680c484530a0c5be41e1a552072ca2181ed001e499a070ca350dde28ca062c0c5096e0382085c1e111c90316079808f00ea087c09b941b107e242491f87350e6e48843c880c50de61bd4a6e891f0e2a017c791810a818b03cc047821f098e146c09b80752836242491f87390f8a239405980c48097190c02580ed29b5050e73a814302ee0cb42c782eb05260a62079c27501c3023c03a40c5847e32d2059c13f02dd023e0d9808f01c236ec3368353018a02cc01481a709be1db408682290a2a1d02059c0b301c1023e07080b1011d038607981b3098e031402e8537034e097409d80e1194a046c68287c91949038628c86f5187e31fc08d867101c103ce15480c500ba023c0d9941b107e03cc12d930102160bc41448171034e1c52155c2ab1a12310436e8cb485571afc3778c4328fa32da079c2a9018a01740d988e50a2a046c0d38715045203ca154c275011d0a763509252818b496c0d9829d0556031415442ab805206cc11180b105561bbc09b8c82855704dc6404223844631fa062c29d0052031426381a7036614dc05881f50eda0434a828cb2853b00a406281a7036604dc12d82f1053a0aa615c88d884b71bd4379825b0dfd0a7601484c70a6e02c40fa876d021a0aa20e0c1c118860d8465b4133897e04ca11fc51f0f1508a61ae823e83d7039c0f5405d853e017200fc29f003d00262078008817302e4114429986c21f62129c54f08a107460e88004847f0dac1b38c42847b0a4c9638e74846708cc52a419fa70a174c8754137833e023c266813682a3190c3fd4137833e3d5411f829f00ba044c1298723021a3ac438a8151047a1bd4379835d026e0a7211ec29f00ba08fc0898723021a3ac47aa871502a223f428a80f306d60d8c65b41518a763d542469163047a1bd4379815119bd08f629d81131eaa155414c83630272210c3b0874505d21cbc124816b0102196c32e821b1ce208f214ecf551d62350214cc345196e1904657419f833e0a7c02e827324b62362139c1b304a70a7c02e823f0226454211fc29f00ba08fc77a8028847f0a7c02e8f23035a4f34111421f84a61bcc2f4420987a647d206dc57d0af21aa202ec05d033e036c17a8341003e00cc03b8273043e06cc34583150412))))) (q (q (q (ReplayFast.packedGroup 6 0x10142048403147a0d7410f82bd0a562924a4f86bf0de2292c3208245146e28ec51c813905260bbc0c584628813100c51e835d0811102e178811b0a1110162018a3d06ba1014204ca4329ba1d3c3a286870e1a1ff452580671475101626a821e80b7224402d44038372087a1fec5790c4d09b629490e482cf0ff4136816702ca3e321fecfa121fe058c84743f3948e456c54d43c182760fca1d3ce491c6503468b980d0873f113432d439780221392068c0d106990e2e37085c3072e1a542b9856b10220e2a1cbc5c3102a1f6c40387f9071615a42ef41cf8b3e0a240e78590847b08f405d81af15f10e5629f813b10fd02ee05d8a67072a31fc1ae8397193220246c14397847a13541ca8c7f0176299c923873524420e5c6538f7718e10e5e1ca8c7f0176299c92387352442537464c833106ba31c409c82ef032e542406984cf0d4612446444395837208f2004c00909350046004801087230024467438f80123b721c4c00924590de6004946886eb0024a24436f801250521b6c0091d350d4e0048c5e86a300246a1434d801234b21a3c00915550d160048466866b002453a430b801231ba184c00919750c1e0048cb0860b002466b430180123362175c0091a210b860048b308587002455042b7801233da158c0091a6d0ab60048d388557002469d42a980122c82147c00914390a0e0048b0684ff002457b427380122c52138c009167109be0048d0084bb0024677425b80123392128c00919fd09060048c7c847b002464f423380123282117c009194508b60048c0c845700245f242298012302a113c009173d08960048b76844700245d4421f801229120ffc009150507d60048aac83d7002454741e580122a620f0c00914c9077e0048baa83af002451741cd80122e9a0e3c009171d0706004845e834b00245294193801231720c4c009187906160048d2a8297002455441458012335209bc009167504ce0048d18823b0024681411980122cf2085c0091a8903a60048d4681cf002463040e38012303a070c0091a2d03360048d1a8197002464340c98012311a062c00917e102ee00481b5193d02a651194dd154d01f686290d307964332027cd1d2a02339a018c0091a0200c402784d519f5013e0048d010192002409d853f006212fc0708ce91a0206d4543804f0e861d143e1872f0e1a01f42368521022e120c1e6816a80fb12fc2368498809f07cca4480ca806302a40278cfb01c200c403e40a98012013c67d8d01035e04ec58c407d801203345438d010a8a013c67d81af1632045c05480bb268601f471c840701d233ca05dc009009e34040d780e1019a2a1c08b80a91632151467d80c51cce39a484b8e6b01d233cc29484070876144408280ba818b002408b8b191a02151467d92f3029638ec71b8e39021203a49d78cf280fb4d0c073909700fa114a054d11d01c64342027c0091a02038467481af036a2c6454380c5099e045c085811919e60e6c81790c7015a02a4093804f2546443409c8cb4809f0a7c0708ce919e60e6c267804f22ba07343a892cb051e467208cc00902163404062926e8217038467480c501f201d2062c0091a02150c0708ce9099e03142b240f38e4a014444f40e9822e1484262846d0a7e05dc18240e3a6864bca070cd05001234042a280e109f24d4c62084f7019a2a1c2b181af16320d9c08b80e319f6240c1dc87bd22724c1c06988bf025e18b434381971a121d242a092b881c7002468085130e9e1d04343866d0741038600487b31a01033600481b51a01032e0a28d08818b0024680852925a20e642968a8719e60f141d292f72946011c1278be9015a40f47c383eb018903260d78b18818b475497b9036804f1b1c3648026816f48e46d740b186163ff2050c0091a8e2ab466c80991945026e03983c2806b00d42ce81e480670024019408f80124b3a03ac119026601d40c283df23bd01d61f5843c80d70024562405d80125072019d42b167900c62618ce88053151428840238de22d0200ac2eb0029007e0bb823c802b0cb49e3400781ee001a004c009003e00a4018803305f2008c09b805d044e0d1c311852f0ede023c01480090066008c0188137003e017411380150c4601aa02ec009006604dc014802305f201741a386230a5e1dbc03a808f843a204c180925e80eb00a400480330046017400a8623026e01ae1a3876f05f2072c2ec85d30b65017600481b3035a00c400f88b503fe08b439a9221108609c2019c031006604dc5b44033801206b40d98031146218dc5634031801200a40118031026e506c03b81e0806300240148023036652fc00f8137006602dca0d80a1035a00c402e86ef18e6210c57d405d98ea210c57e4033801200a401181b3003e52fc070822d0e6a48840d688ef108608a2014c01f0012017401981df068e04dc64c8029036614bc55186d9045a19b439c87750582333a019c01f00120894004801f00ba06cc1158137006632743778c9a806708b439a92210066539408e92a119a61bbc6684033835a002200fc2a9001212d402e81371932017400484b5055206cc551822d0e6a48840d6806b16650026019808f00ea002409b86fe8013002400f86c3013602c41a980ca8163023c019807505e2007c04d86230c7a1bcc0048189045a1cd439b92210f22017c63280b10eda368466e40b18a36) (ReplayFast.packedGroup 6 0xccc19e822a80b30044182808704de0bbc02c8137002a023c15681a71ace03a405a823305262374a1440b5860a0d6415c8353044603ac071840e811f0164081408780b200440d6813680cf492c1604059802a0164008830500ce08cc176829302720d8c93c80e91eee1d143bf82df03de088c00882f9042a06cc0e4884d068d019e00882230682004418282f303d20e1c0d980e9062e0d1c7bb87430e6e0044a42822d1cbe03e491b4059832a00540088031060a0bbc02c8067010e496c1a980c3045a0cbc14481710169021e008822280cf0044182803105de0d640748f7724421e3c033838106620cbc232808f010e088a033c01100620c140748f770e8a1c3409c82ef032a0384116828906a60924085814500ce0ab20a2c2f7220200448b181450d6a1aec25f84d7094a101409983d921f5042e17b814d22c6042c0a2c6810386196a085c6b509521aea070c011032a0924061c087037501660088031002a01640088233081602d69de82ac80b300440188233060a03a408d854109121a1ca82805909d9005600a80b5053e0e2200ac3970402094400a827101860e5a00ac0b5065a05141ac82ed052600540c586bf06a1030e0a2825106b202d40088351028e35bc15881a70d0e04fc0a585270c6902d611e80b5039a05140d682710366052c1a0835105e60e1c1b8810b016f150444140b5847a0824008835104a2038415884e5028a04fc17780b705220c540b680b50aae1a040618271029a484c88286870d9a060c88140c384520514158813f05de0d646b7868705c6496c3bf81930f26017a05ac14504a20bbc07082b10022139405b8291062a05b418e830d027e030c05a416d828a15b4373889904e102d618e8011039a358c05a80c7246d030e1a8868111923c3c06186bb021a052c25f8816816f02dc0088458816f004412880e1056213943628145027e0bbc0c9816d0f1e4884a6e827102f60ddc2b68d6f1da2173c2ff82290512069c05b416d8326051407082b1027e0d4412882ef00be07341148de30692075433682c7021a131428f858d27950386128814505de00441cb80e10c060734143839303260c5418b805f04523c5c0ea9237243e031c05a40e1872e152c1a882510666051417783590d7e1e3c3c8879324421cdc397804904e204e40cb80d324b6064ca08829122c61a8c923814b069603840b6810d25f615fc37240e1897e133c24880e0841308f417b81cc8403496c0c941e78092359c15b853d0239078e02482b6825304a41eb820908423f620e2c45107ba0f4488441518a56004208ad19723260e4483640298a52101c0144103809204da077c6f1155d03963788a9481a332f45488ce706b2223205cc2ef05e20c2a045c08b03120da408e408b86be0d6c0734077869e0a8202ec419218d0126024801101d606b422d80e501720d44182823300ba0e0c149832d08e2069c1a38175022a01dc1a680d10a4a0c0c39a87390462214c116877b0f0a1dd41a9841304b20b04237869f05be19b4335812f062a079a03bc07701160d4c125822c81cb06b422d80e507060dba05cc049002206b422d8147034e0e0c050c6f1014101262ee8011035a051c07580491eb202e4071c2f71dfa397c038890a817301247ac820122c602e41df86a5050902e605c834901d611a40e281e3049a040c18b885c81172064121404981c606b422d80110092051c791842a809306b4008814701c606b422d801100920544215404981c603ac0d6845b0022012407d808b08560dcc077885c8093038c0d6845b034e03ac008842b06e64f0c32193d9063a0c3c17b80488857118c07340e3834e06b422d836f01c61bc4207c011068e0c14215840e81c70dbc0fa830101c610ae177842a88e31b0435f80e888d7023c11544678de204ca232c1ff03ea1bc41a344638de20d4a22fc6f10199116e22f801104a2116c15c91630cb60b54124865d05ee510a209c4250825117e0d381ff00220c1c01886a70481116e6b3825088b3496c272423182ea0bb414982311bd510ee26a83b486cf30dc53e8b0f022e0d9c6718a7d0a7e04eca7a442187ae0f447f643d7825208241f383cf1fb508261f583e9041102de05b826f03fe0adc1b6c33f08b902de1b680b7111a0d1a094c129294a0fb41eb91ec831f047c98f409d887610840c7809c88a712941f78b4488a3447c88c83c7221d113e251949a88870c1c083811c887f2a7c54b810714e102de1998381016e052a21ec14d254a11c4274402380462cfa21dc42108760f7c1e38fda88773f3c1e991cc830b061421d81b919e10b1626a82c4887710fc0c2843b165610f40c284d51016349221fc185087a10ec5958cc702720bbc21f8331022e491ca848739099e1cbc68681690102508221fc185035e34942628cc705de04fc0c28b2b0a7e1da408b843d836a2a6a21dc1af030910e608d823c86a300441a8443583160052219c2f7262510a617b86b88823528c462440f802208b2205c4c508151026602840915b2103c10f81b50451103e1148181066e08f49a68c11072a0dac1b38c1324b62eea204c1af04510cde10f8337180a523c5ec4337a2ca1cd419b840902722f62204d22127de304c3018bd917760a4c17692a109ce504210fc21f080606bc50644058a820dac8a281988807100c52340158272005422184628807)) (q (ReplayFast.packedGroup 6 0x6402f80c30a82017c0da802b245e48fc39a9221254201ba061c1af0de22c92027c6df00be0dec02782c5269a06bc6898c8908162c8a02fc103019a005402f93bd05d5017e08180cd00be496c064405f8206033400a806f05de030c1548d6f04261a1c08480cb10e21dfc3c9842500be0312084c103019a00541098377053a095c0fe81c681870044099833300de0bbc35f837b032a05c40a182890196071c06180c48207004423340e9835e00ac29080e9020606e45878c370b320b146714103a69a040a074d34d01d2040e0dc8c7681d300ac8b28735244206e4587925b19d63ddc03740d197e600645fa40b3816600ac0da80cc8167345406680d11a424d3464684c50a4202cc03740d1819a03440dc8cea81cb04fc177845c81a3345406685c706ba0e52047c4f709fd01f61d194a3011d01960258abb027e2b0a025c13b02722dd200cc0190cb500d620a801080330064008402d8236045c0f040198a564e5426c82c523624d3429580d10e3236ec84f802d0db2049c195803526e20064025802b0a0e06bc0a684d9097e4d340d780e50a4a061c39c872f157e424c84c90890f0e05aa00cd30f00e600643d0404b806a13640688719213e528c162809d035e063c01a84d901a21c6484f94a3013a06bc9a691b11b76049c01682c5020601940748157116604ec0258ab501ee0bec08a406580ca01f201ac643006903a607490cf078e4322074c3d101d1040e0e28102806b034484f84d90e32528c9a68dbb024e0b148d88109021602742838145006a3dfc2e99267003203ea01ac09d042e072ca3a86af0d0604dc84a9091213200d48454145835e209209bcf971f1a3e3c3ee8f9e8217207c9878217001e51d2084c0d1213e184429586d90656136438c94a30bee4d346dd8127005a12fc16291b10c5a020423081cb05d21abc2f182d50536417c084810b026e05142fc8a6c828b068c10f8a4d14e20a241cd811b216504de60b8a5b178231b44448c688217042c0d18a6b020e298a085c1a3087e0e6c08d90cb215a0b7484841098bf200aa081d11f22160f2c88b40e987ba430a072cce1190a2c742058d0a81a319dc33e82d4817f427c00840bb80de0d6c12b854700560ed49178dcb05de03441448d1d16462e445f986bf0272062c148829301760bdc0ea83491e2e0b1c479810d017e429c1ca94c50102344c349924481a301bc177837b01a101ee336883c805701ec50b80e5152607ac0748a950a8e00ac53e8103152246c420193b105122942074c06f01ca2a4c0f5934d14be03a453e82f100f6285c29582a5057a2a32081c1eb020606e453e410380f6285c0728a9303d64d3452f832d05e205c41628a8c81d745848a640e581ca29f4074c1b903d5039603780e515221b2c91786bf00f6285c0f5885b14a203a49de8a8c81d304e40bb82ef29ba05c40a184c505320a2452f8509052228fc514810d069210ca03dc1af03d501be0748cab00de01ec18481af160206d40748cab076a12fc9a682c518d6141c16d8cb880f703a46558309035e01ea074c1b9061101be65f8cbd00de03a46b38b0081d30c24037885b24564ef43fe8355197101ee03d8cc0811f19f484f407b8612023c635934d00f5023e58083090de232fc162840b197101ee3788cbe804b03ac0129421021601ec93380eb004a023c09480751e8e12ac07480492616050408183a526de267a081c1f91e8a3d5c1f48d8481d303ac0478075035e4c2c6e583a4811f042c03d879f01d200940f7812f020606bc09781ef004a03a403d810b0f3e023c9338f4702120ae468f4109820635dc15c82f7197a0ba408482df0efa1e0439b874927de04dc0a34109852608f2081c2e900920aa4066830906ea4fbc3a282f70efe4e64065408f821601ec3cf80e902060be40474103804a040c2a6937d00f6042c08180250a9a04243cf81ef025e0ba4343814505ca1df439b85650a2614ac6f582f70302141c8b98c8a828b01ec08581030f3e03a466081450a5632fc37882f919550516012854d0ac9040e084807b01d200940f7812f05d2040c34384af028a052c5808cc127de1d0c39b85650a5636bc65f414b85d20b943be87810e6e1d2409b8363032e034c83541378aca14ac6d78b24821301ec074802503de04bc174810902061a1c25781450762285c54a813714dd051e0da8a16828b0aa40668309026f150475392a0821300942a680e90212023c0d58a95026e29f2047c08f00b104de0d585650a561bc4549410983520422085c0250bb2175c0cf4109836207aa081c12f05d2052408484b30a6a150c15480cd06120dd495087450efe0b7c14980cb05ea0044233825a81d701ec107820704aa00949bf937a81d300942ee854b00f6052408486030d250096012829524b6009412a881f080203a49ca8dcb0d064ba4a6f80db0d6503a6012829501c70ae400a4025804a0ffc071812f05d203a408180151a264a441da80eb0a5a347417b8a910bb61172081c07b01d6082c32d8eb111fd03ae03d82070cca51bc9b940e9804a0ffc071807b2516016404782f9040e196c00a402580f6083c82f9011090a053410385cd02fa042401281af07ee004400a81d90cae0c9422081a105cd038e1e28129041e1732070d1651052226a05ac5250f861cdc91f8117098a11b417f84170f11023e22f825a810f) (q (ReplayFast.packedGroup 6 0x3bf4954821d08c216e48e281cf22ad007e0088101043e007c00a838d08c9040619a80590202007c0dd4101803e07fc05b81a50512005436584650ada01741098639020207840fe81d682030b0c6b78687003e22540ff401f803e038c0d2401f829e078400883470202060410f86bf066a007c0d6828e803f0a4c110836102ee007ca2382c30e8601747bb81f4829f1a2c17a81ad051e0d040808335062a0dc40fa80151eee1d0c0a7827d05862374213414f9046087c008834703ca370433682c903ae19740ee8278820304040518014820306b40d1828f06f200441a386bf066a0784149833905da053c0d28361036207d40808f7703ae1d0c3a282f90e061dfc16f81ef04ce168483641b1a866075a0a7c1b103ea053c1c441b1866a02dc14783630346078417682931eee1d143bf82df03de0a043218014835347048da81352375068e19a8139051d06866b38014817302e418382ed0481067e5b782ed16c1065683f816320e9064e816903902c640da05ec21b043a207c05e4191811e150c17394a282e31fcc0b8417f803a0b749b041118d6a036c76a4099813233e2064c0c90ed601d2058c4d3077241a2051c11303e206e40c8864500d60bd4089868b0366064432280a30c120c5478b80858d761ae4042865a814706e402c81110162028c11281d703be05fc6af419186861a2c0dc805903660bd418a8357022207c4089865d0cb612fc316889105961ad4086868707520e3c0c891730e6a488441681190dc64fbc29e82e083230a3c92782c283170ea435c41838ba253520c0c33f067a087a08cc2ab02325224073417d80220922042c663010905ee0a0813523b505c61e285e082df0f140e0416d878a0d120b4c3c50739059e1e285e480570f94015416387c200aa0aec3df0055052e1ee802a8107020c015414987d200aa0a3c3d9005505161ea802a82870f4c015414187a200aa09ec3cf005504de1e6802a826b0f2c0154133879200aa096c3c7005504ae1f6802a82530fac015412387ce00aa00fc363003d045697b841082174d34008410380a24e2a080c361031503b617882ef16bd02664508d3c80a72ccc02e8aa3199e014c67c405d81da152c26a83b101da17746a884d50132152c3518127025215943e885292616042c9de810329be00ac99881850872017407c84cf02010176091811500ba4362094c43b01d9048e86890c507c63e6208ac3e907b63e52085c0ed0d46135435981f70bba026425a87d126160beca6f810981221002082c3db0055040e07684d50d461aca076d3bd002902669de8099002902f68b0806e81331a8c26a8d5122c6027c359405380a60cc400a82ef027206541518697174212fc26786a3025a00ac21e849080a7496c00a82ef02720d8c92381170a421ce439781690102019c11e934d05ee397c0298c6316b60cc41778015027202641518117047a3164853916305ee35440408e710afd014e0c0801500a60a242048b4f066e13543518429047901fe267802a80a70bbc1b1888c80430a542da805301da00841d584bb086e03ea010c5b501da12ec07d8021000216d4029814122c24e3c105810304f609dc1f784bb00fe032415a81ed048e23d405e8122804300042da8053028245840818449004204149b784ab0c9504162da80ed097603ea010c5b500a605048b080ed020609ec13b84bb00fe000405b80fb24ca05241948021048e0642081c3ef0cae040c00a40ed81da0a52067c4ab095a0b9a064c0c9019d040e9749394819303240b340e9873e01ba068c0130036024a067c1670a0205640ae8f92819b1944066815902c63e9a066d0d1212a05747cc407580ea100401540cb962e04ec67c40c982ae057c0ad8f9a818b489400e40c38b5a4ada013c6130256009ca2d40bb864e02ec80b8239206902ee11b823b22cd019e0b7806728ba18d205bc1af01c502ce06d8ef0813b0ffc094802a80f70ef49c5406f87f60274015405f873600aa027c29306ba0bc419684348057013c03d80b719d600ac67183930c7e339a015c0c3091a01ec02780bb19d202dc675805f005601bc0598b0f1cea1d0c39b8db717be4c641b340c380f6013c670804f00f6096c294848d00be00ac05d8ce90a4e0cfc05b8ceb0a8e1b1408b84c5247e1cd439c92210f8a030c11f817b06ee31dc06782691da2155c94882a708ea16bc0828592818701ec0278b0f04b602dc6758547291204d461b40bb809e01ec12d805f01d102de027807b00de0d9405b8ce30d1e02cc3a78b0e816f013c03d825b016e06bc58740b780f6013c2a0806f00be00ac05b888319d102de03d804f058a096a059c04f00f606bc12d407b8372017c01581ad00de0164154807b016e033203dd2790029017e0da804f0366096a027c04f0186017c915806f036a00ac177888c809f01ec061804f00be02ec06280b3189a348426a8289066606d45fb851f0056491c32e873f0bee0ea4415813c818b017c05d807b018606d4015922f00de0324625809901ca306c0628c448193017c037807b017606d4917802b05120e34068809901ca2f145f780c589aa091205dc07b00be347419981b50056017c0278d1f00de030c62480e5035e344c26a80ba80f7030c02f8019269a312411e828917e606d4037921500f600aa061d25b009e347c02f80b30a8609ac15e404f809e) (ReplayFast.packedGroup 6 0xa2a10fcf871f6203047f6413f827e04e450d421d9a7a2cfc2848030843701e42e28446842b43240948f948427039c204417b82f6084c0a5812d23f1084e8e8814123c9083e8cd919f028246620ffc1ff21a5082e0a0910e84133e9c7d1814b1f55071e7fb81c71fa5081e8d08135233505ee904817b23e108168f9920b026a4772100d189026a460a0ffd0cd026a43120fec14b22b907de0fb918483f3477c8ba90850073106c01c41f7829617044109076814b064c8ff91a720fa02948c541b9a3fe469c83e931b231504ce817814b207902be09980ae828b03dc0c4413d81ee06e2099c13302460512099c133027a04148e641338266475a0f5c1eb236907b68db814b238507ae8e08163237d04ce09991ec828b02bc0a28163239107a60b793271b85079e08081190565008610d80210439079609b91ae83c7017c0c240af815e47548e5814123bd02be05791eb026a47fa057c12d029647d2004c0af0011077e13680088323064400440b1816200220ddc885001106e68348008811f023c00441b5a5a600220d9c7d1001100a6014800880fb01f400441af858a00220d6c893001103ce07980088357227400441a790fa00220d0c89f0011067e9488008831320bc004417d874200220bbd395001105d61dd800882d7373c004411d9bf6002208cd0ed0011044e6e580088223371c004410da42a0022080c5430011039e26a800881c7134c00440e18a8a002205cc547001102de0d580088167159400440a38ac60022050c5290011022e2b08008810f06e4004406b801214a4035882f097603e46b9406b80d601e407b8087010b02140458feb02963fe2045c02b02ba482a043c009080e14a4043808b01463dbc9058f710292028490840a38012101c294812b02523d449028f530143128ca71408b8012021c7f58ff902463fcc26a94e2810f002420385290026021c7f58ff91b2636540918029089e3fca043c009080e14a40438f6f24163dc40148149089e4842043c009080e14a409581291ea248147a9844f005102168f38fd502524772035c06b23f647cc09480f71fc101ae03580f700b101ae905814301ee3fe202cc141028e3faa027c1af001101260da800880671364004402da21e479c24a91cc804f442c88b8135223d008e864910f02b2477a00fc023162d00563d98008802349bc004c015004e49e432d801f0c5a004401682e905ea0124035822503be002424b8226805b004401680a306821a2c18a801f11220442008c65d002210b401682f51171004632e85eb002200b405182f50d1618ac22085af121d007e013803305ee016432e81b303d20d04089868b003e510c32d8877062a18b444886b505960e1408691730e6e20c43a18049071e04649f7828326ea0b82019c0271ef600b60d9801f00b219742fb802d22e61cd491080e1009208bc1858f7704fd009e7bd817d0092022c01381bb1ed60052013c08b00b200cc183811d002a197432d88b10bee18b4001804f0a62009c22182b6804f101c2a48026809f01241398541003e0df4213824104fa0ada019c0e3002a022c0278059010e012400880330de211ac04280e7055e0aaa027c0a100b20044238804900661bc413e804e8143079402c408b80b20794050808b00b200442388049002a00cc378846b057219740bb80e70496196c458858b03da07f416a40a1802a016412e808b045617f4183808700220ae432e865b1162162c16a81fd017202cc120408b80b200440508307002a0ae432e88b10bee022c05c8241033e02ce149816a8143016400a82b91162022c05081e500b2004423886f1009f07b402780e681430124008803281170bdc4604049835a078c02c81ad0342012404286f1002a196c05082f7035a02dc316808b07f208aa045c1ad060e02dc0c481a10092021400a8059034e007c19f817501161afc11080b303ce1b8c6d782d30e7902ce02c81a7003e14144184049802a028417b8059034e007c19f81a1016e06b40458049097e004432d865d10ee18b4a2180b30de2039c4468101051211aa059c2f703d617e48b18081083e086a024c1ad034201240be82f70141021608e82ef060101260d080a1002a0124059808483c706840be40a1802a359c02c81a7003e06b4050830704820474a0087350ef60c640f140a180b2069c00880a083eb11b4262885e83e30014091810522bd021643b808482d719c444d88270eea514a09bc137020a058c8d44137a336048c8cf40b5898a148408b846d0a7a05d409d836b03e653cc3a787410e861d1434487370f861cbc3868205090605ac24c80b50b4a00ec09b81690e0e19d20f6c22f0de209020f5c30705460ada0cfc32d067209ba076c0ed033d079618386f10601078612f93a483bb083c80c41d98bce4c6a0d2c1a503b247dc096920683b3052c09a91ee834b478c8e7814123b105fe2e5817e81af035c0d241d5825207520ebc129241d075686b8155224d073e6ec8e3e839b3e740a08f96839707340e5815d02963f1a0e6d1b51f8600ac8e041cb9f7e04a48dc41c9a23e057488740af827614fc19d80af290a1a1c39a82a724421d520e3c14b00563fa20e2d20702ba3fd20e1c14b00563f9a0e0c3ef074906c608b8a68834b48048f794ed2241068e1598438830340f4907841d23fd053e7f1888b1fdd040614f81d505ee)))) (q (q (ReplayFast.packedGroup 6 0x43c489180cf2249016e01980e70086207c00590f921de443c060826300e6445498782d70716444a021c00b0066029c021837f00b5010e0058033015a009c03780a702ae01e402180f7036a103422a80af0216021c0738049009e4d0c06580930c1618fc45888910cba1ad46f1858b0d51009e013812d0256442206dc10b1b76049a056c0e701ad002e019800b015a0c6ca5887250346015205dc1051f4902de05d91190252445a056c00b028a02b2057c049024d02b605780b7001600cc056857101e502de0058149026102be005803322c2039c05782cd015a1a0c99740af816e00cc0a1805125b6531414b80af01d502de005803301ce028c05b812102624e2c056857d1d7a036c0c68252829306740c441478276007a0a1c03322c20c7c188875d058e1d7419183110066458400185f7049a197421c82131c2208e470c400b828e002c01981430016039c01987d701420f0c98785850af205ac00b8da7088e0c8435a414781ce00cc3eb8147261e17140b541478066002c0a1d2270d69002e07380330fae207c2459161010e114c2ea8219001e4e2c90c81a10afa4d142c9800b009a03b43548e1f04ea10e209bc81b02673e540a58f9c8097072c060808500960b6455d412d829604b488c413181ce053208dc11b036102d65578d49016a2cfa095c20b004d02ce08080e3016502b602a80ad103605540b0814321f5048e24a81059f5605047d340ad80aa02b440d81571f5605047d240719fb6177c3fa9275254e00f405686b11fbd01560388055219e050c869405580e2015409490cc820710bca5140f5886203d40da40dd81aa03740738683074a068407a818881bb129c06cd4d503061f5c2bc816b2716004c6f040d581aa01bc25380d7809e053206ac04f01ce063a03cc07903fd033e16b838a819b03346c2814b1ae90336094815d1e31030610481c9005604a488540bb8286051c88f40af862600a2056cfc31f8205047e340a7814e06a202dc05b041e04b40a591a2815712547eb409580e60252053c0a7025a052c8de40a7a37205048d940a58a22214418882ce812b4c3c32d40838f7605b203fc07f01063f747f381411fe9020e0418129028647da041d207028e47ba03fc07f0386071203fc0a700fe3d94041811303be101c05084a30099020e03f8f65010601fc8f14083810601fc05380950fae481c0a481d70146128a04ac7d709f2020c03f83bf02ee53b439290db02aa44a203fc07f01073f4400080e71b12029c02687d680ff04a403f8001012a1f5c0538082812b04a409583ad014e128404a8f490051025639283a30af2035a041cf49009b0444014804d271615f42bc88ad08e901fe09491d8808f052c0a091112236011c0e0407980f205040a590c280f3433c09690c880e307347cc402f87ea00ba035c07100d608140a5814123a501ae02c806b0635016603880591fc204a48f94071a3f601c47fc8143241501c603891fb00f2479c096820480f3011c90c407180fe484490580ab014603e432e9041083a4d740c2405b840e46a202ac14702823e6201cc0bb03a202b4096814102863e2418d9030804701c4437400180460004017c047063603e40d04023800200bc07d802302ed00be03f809d005e3eec07a8001089a3fc402a881f00710156080800101ea00bc02a81191b0235fc0c28191029d01560f3800080733edc8b08261043d00be0178055013a013c000805b0072027402a844d0002040408c94ae80b700040f380790001015604e804f000200bc094805b00aa01e6a6a811f0af24e2a02ac4ab01ea01e402a80011eae111c01486eb0302061202dc02f01ea000407981d4807301e41e181d50af2040a017c08301ea02742268001234e40dc9018039231600bc90085ad00b6040c066405b81ea01e402a804f000248047a0839910f24864067811e807303cc06690d1004a05848df402381424bda000c00100ea008c01c8105024603dc83c4039804601d400080f70329008e03a8001051a01d400080f7210a052c83b4001804601fc03a809503ca097c07c81330002062c060803923bd000604a807f03ca01d4057807302ea023c011805b000246440f6837f208a477c01481e2812b008c03f807503de034c07c80a480c319840bf402380c2008c04a81050246461a04ad18302c64632011c075012a048c08280d5015e432401185d902ca07748dc40d5808621ac8dc815f221e0124951409580ea012406a809510d607ac0af804301b2058c951911e81b3010c951910a81ab02bc0b2825503d50256862816321a5018605780d9231601d4106881f23fe018488e84b1240a16f407c8005234e47fc8ea85a901aa064a030c00523aa16a401f81bd00c203e404a8193255a025c3a687530e0a4e8c09840d981b2052c03a918f03ca08348ba803901f240f201cc5a9046e00e206cc0af230a01d414a919d23be08348ae82570182054a02dc075015e03e407b807301b203840d6865d0cb64c3c321805b0ffe46440fb81f1026e03740c981f902c60ecc83f918d0e9a018e031809703c107e68eb918320ea097c06040dd820a048c83c91872062018c04b825f046e088406e41f7814a04cc0c581e5046e07dc0c5814b0b5207e20f2c1e5029646720c5c1fd22e9016e35d818b00b507de0fb91de81b301d407c801081a3034406c422184ca) (q (ReplayFast.packedGroup 6 0xeac08482fa801f04e40338003036e0e5464e82f71749001e001865b0c5a021c00c800f000e32dc5868a7b0996080c1ca8cd2800f1bc457f8a6d06d615040089221105a07cc0cc887b000e32ba008c7351b5d003e0018031161629e466f84cb066222a42a09221105a07cc0cc887b000e3342005c0190cba196c220858b25d61aa42d5817c801300c45898a81110632ba003c12f0d0e06ca001c0090cb600cc00586b10006039c0048007012a003c00986af010a207c226818300220302009c59d0b36071c09491da802316f40088013002f16f42ef92c50039004e7da814b1f650046094802b233641d48c193290fc1003e019800300161abc0738009000e0254042881f0d62003c8c391e50b961984008844d030641e4060919f24fe04ec0bf40118cb60022007c0330006002c35780e70012001c04a8085103e1ac432d80e9261e060c02b80c1001e46a48c6920920fe0b7412f866102fe04ec6ff400f82ba071c7dc8fbd1f1619842e582dd04be07ec3ac875b261a1f6c06f813b0d31001e0018033001601bc00880790d6205ec23f800b000600cc037801100f202b401380ff001e1abc8e691e7005a172403480f701f241e48188097006e0edc3d28701037a002c019800300de039c02780070262084403280268023002c01980af05ee0124068400f8066002c001806f001e050410381350b7e1ac40bd859b0bbe1fd43f992750fda004c100886b041a004486240138066002c357820501ce00746ef8027262a41d2007c00b0d62000c019817b0b3601bc35780e7001e052c10291a10b7a177c3fa87f324ea1fb40099189003a377c013931520f5004e435820d219a004601e8004801f01bc8e9820f0b7a166c2ef87f50fe649d43f6800f004603dc8c08ddf20e5003e02080452056112c8ac400380161abc0198009002e000c02c801122c21ac4007801b028216f47ef8fad0b3601c4009401b8012000c005800f0066005c357805900321ac417480e7097e3fdc7ed801b01ba048c5d180490d9e17e4516401b8066005c03d800b05ee1abc019805901ce0144017805502460124459400f8066005c007801380520152007c03302aa02b401c4003802200cc0058009002e006435886af01ce1f5c06c801b0fae000c094808b0026073c00740138f3639ba001c81f002603843eb80a122c2003c28581790a1e000c6ac8d8f014a1b3408d40139b2235846b48d5d10ca3654062803c801f028402682e72432040c009800f089d006e050803301ce01446d392190af2006c1e140118066002400b80110053014403d401ba68a4d7200bc0c30cb9004601980e70022015471a8e3301461f5c00d804c8023002432e8033243200bc00b8011074e35ea00bcd7d02aa3992008c033243200bc007801329461bac081800b0d5e039c00880491166005c2278028805f039c341401780d600e40aa80aa802300cc90c800f0026528c37585ad0206002c35886af01ce0bdc06e808b05ce005c227858500d600e43cf81551f6a3fa47eb812300c1002600586b10066002436181510992042c05f80db0622004403e84390037486400780130b5a4adc08180550116113c173401180161ac400480db017e0434085803301ce004400d802f087201e2017c09b008601b200dc01b087204ca00dc08102ba10e410a40118012013c098800b0d62036c08580e70872017c84a4009809e00cc004801101ce00bc051801a805f026c02188fa803700242fb803301ce00440179219010e000c045813100161abc06080930d8a3a1c987844d088a006c07d851108ea21cc0638ffa805f00cc0738013001e526c1e1930f0af2160c1fe88fb02d6043c050925f01e2086a008c009002200cc037921900a21bac08186db01ce022c017804f0066002c037805100aa458435886af01ce047c01c804705ea0f0445940478872024ca5087de807302dc05d402f802601dc0b9927080230024061804f0066039c0a6805f004d0026008802f00160024358803301ce05ec0d2804f0d9a053459f8d3d0276009a008c00900de004407a8110802300cc037916100fe4bdc024811504260fcc01c81848013002c01980e7001201cc04d804301f246446aa824f042606140e880870092013c04c814d016a051c2fe80472251002601980e7103e0044004803300fe002c35882e901ce12fc025812900b6071a025c03300fe002c35880e703be06140438049083247943668d3d006207d45574011806601fc00586b105d2039c25f801103be012c05e81e323ad02f601591db00b71b340438049009e087408b8aae8097078c7e540118066039c40f8009a2c21f5c07380870092013c11a821704262b1c5d08a3100121ca2005c03301ce002c00880bd01aa030403781cb02ae056c09b8049009e4d0c5a2804a808701cc98780f702d5004607c800b0022028c07380ad0086016c053c04f00bf0f0466781391665010e027805f015a016c01980e70086002c0538e8b0baa072c1e1815b02ae006c33480e10092196c9a18445112d029e04a804b817a012a049c1470131017e056805b0066039c021800b01264c3c039805e812700cc056805b00160b4402fc1cb019a056c6be405b801600cc06080330086039c039930f04c6016c40f805f21fa052c880405f9d0e00cc049814b21e644b489582d70dc2017c6654093a23e) (ReplayFast.packedGroup 5 0x3600192470e6a488405393ee8007021c02780110006003401a801e801b0044006800f0662013c02e8b3301ca2c22007c04f010e002c0038b16801b0124027800b000e287a002c2f70029000600180170002024404680f901ee04f41f88005001a409c8e091b920e2106c01d81e902de45543dc92550e3a05a496687aa801b000404680f901ee04f4009800507e20124089800f0032007400d802123ae47fc83f918d223e00ec0df825f02b2003486980fd0249008620d816d20f2461c03187b6803700040249039206240f4806815902da402c3dc801b024e49d480e829f007e16a40e9401d800204f41f88e5301ad00668d490250836467a002c00502ce0002002c001000a020c3fb4005800204f404480f70122005c002906f003217643cf400581ee0014009d3c50239001600e800101f20124009918b22fa407c8788159215e006c00292e124fa059a00dc2bb024d004e00e8001027a0fc407b80f90122170400d80130042466c8d386ad08f246b2010c5c103b23ffc83a907d03b611e400292f92101004e07b80010042076483a90530026420a010c0492336469c23c8127057e46b200dc01b21ee469c0ac90b4803b000409e83f101ee012404692a3004a00742e0801b2336469c23d90b4803b460c00e918a8037006c000802123aa06e42ce87ed02e100860ec9183003b11ec857401ba0ea41f423d904c8033005c8ca81d922fd005600180010122005200bc0110032006c001801d02260ba4043872900060004048801725a2100200ec003009e000417480870172067c0d384f9035648a40a680c9012203dc22b809f01d9006e0018034803306bc008805d05d2000c00080190212004402e80870e5100660438003020204649688729002f000c0cd8000802b01d4010809c8027167400b40118006001c000400f8016001c0c2400b80060002004c087009e007c1ae80150a26061c39a922129ba065c04c80d30161001e7bd80070006197400485ad1ca5002632d804f0cba06ec00c801125d5001e0708049009e000c08c800b0032021c212865b0c5a001c00880090062003c6a08ab308460392007c00f154a109c510400f8662003c1d78f76801f041c59a4009884a0044003865b0c5a021c00c800f0de200240838b12801315042138008801f10940088003036e0ba4a0d80870026003c67e8b1b151204ec1b640138a4e148c54f400f8666109400880070cba17dc0078aa7027e288c054853f0e861d14411870d0da219b40be86871f5d003e19984cb084a00440038003036e0ba400782a3166d004600181b7283621dc32d865d010e023c1d4817d1d1e06cc2e8930b121a))) (q (ReplayFast.packedGroup 2 0x1451840018002005c0048003010e013c08b80cb19f214fc22e84c505fa1d82000c0010016038ca104009801e017400580b302a200341988003022e002409c8cdc801f005c00683310006003c69f813b08b9003e00b8331010e0124027805f08ba014a006c6df0662000c005800d035e1bc408b87c10011) (q (ReplayFast.packedGroup 1 0x1240438a85001a2ac400181af01dd000e0248001010e2a14002823d0012000a006c005047a00040248087150a000c02e800988162a8a002c0010092) (ReplayFast.packedGroup 0 0x580070002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36463 : (runProg 6 (evenMask 217) (s36463,get4 s36463 0) p36463).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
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
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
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
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5922 := (m.poolC false [39] [12, 60] 0 1 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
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
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6101 := (m.poolC false [6, 9] [12] 0 0 (by decide))
  have Z6103 := (m.poolC false [6, 9] [60] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [12] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [60] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6171 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 23] [12] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [12] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6197 := (m.poolC false [9, 34] [12] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6201 := (m.poolC false [9, 39] [12] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6207 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6209 := (m.poolC false [9, 51] [12] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6215 := (m.poolC false [9, 53] [60] 0 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6267 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h20 h42 h56 h64 h72 h76 h80 h88 h91 h103 h104 h106 h116 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s36463 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3813,Z6901,(R u1 Z3 1)⟩,⟨(R Z983 u91 91),(R Z4720 u56 56),(R Z7798 u104 104),(R Z983 u91 91)⟩,⟨(R (R Z1870 u104 104) u116 116),Z5480,(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R Z2757 u56 56),Z6152,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z141,Z4195,(R Z7149 u104 104),Z141⟩,⟨(R Z1196 u88 88),Z5142,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u42 Z2157 42),Z5606,(R u42 Z2157 42),(R u42 Z2157 42)⟩,⟨(R u124 Z2987 124),(R Z6354 u88 88),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4354 u56 56),(R Z7347 u116 116),(R u65 Z434 65)⟩,⟨(R u29 Z1473 29),(R Z5248 u91 91),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2319 109),Z5745,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3320,Z6520,Z3320,Z3320⟩⟩,⟨⟨Z671,Z4531,Z7588,Z671⟩,⟨(R Z1627 u16 16),(R Z5367 u20 20),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2510 113),Z6004,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3578,Z6684,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3868,(R Z6973 u88 88),(R u65 Z28 65)⟩,⟨(R u29 Z1044 29),Z5071,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1943,(R Z5517 u56 56),Z1943,Z1943⟩,⟨Z2779,Z6191,Z2779,Z2779⟩⟩,⟨⟨Z244,Z4231,(R Z7203 u88 88),Z244⟩,⟨Z1316,Z5178,Z1316,Z1316⟩,⟨Z2217,Z5645,Z2217,Z2217⟩,⟨(R u124 Z3030 124),Z6408,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z502,Z4402,(R Z7372 u104 104),Z502⟩,⟨(R u93 Z1495 93),Z5272,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 (R u42 Z2336 42) 45),Z5788,(R u45 (R u42 Z2336 42) 45),(R u45 (R u42 Z2336 42) 45)⟩,⟨Z3382,Z6556,Z3382,Z3382⟩⟩,⟨⟨(R u80 Z757 80),Z4555,(R (R Z7652 u88 88) u104 104),(R u80 Z757 80)⟩,⟨Z1751,(R (R Z5404 u20 20) u56 56),Z1751,Z1751⟩,⟨(R u49 Z2528 49),Z6038,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3641,Z6768,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4128 u20 20),(R Z7025 u116 116),(R u65 Z62 65)⟩,⟨Z1117,Z5093,Z1117,Z1117⟩,⟨Z1975,Z5540,Z1975,Z1975⟩,⟨Z2822,(R Z6212 u116 116),Z2822,Z2822⟩⟩,⟨⟨(R u72 Z286 72),(R Z4258 u20 20),Z7246,(R u72 Z286 72)⟩,⟨Z1350,(R Z5199 u20 20),Z1350,Z1350⟩,⟨(R u42 Z2243 42),(R Z5671 u91 91),(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6444,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z524,Z4451,(R Z7502 u88 88),Z524⟩,⟨(R u93 Z1527 93),(R Z5309 u56 56),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2398 45),Z5862,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3460,(R Z6604 u104 104),Z3460,Z3460⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4600,(R (R Z7706 u104 104) u116 116),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u103 Z1809 103),(R Z5431 u91 91),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2579 49),Z6076,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3707,Z6830,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4166,Z7088,(R u1 Z99 1)⟩,⟨Z1155,Z5118,Z1155,Z1155⟩,⟨(R (R Z2052 u8 8) u39 39),Z5580,(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨(R u49 Z2895 49),Z6260,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R (R Z325 u8 8) u39 39),(R Z4310 u20 20),(R Z7308 u88 88),(R (R Z325 u8 8) u39 39)⟩,⟨Z1382,Z5225,Z1382,Z1382⟩,⟨(R u45 Z2300 45),Z5708,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u64 Z3216 64),(R Z6480 u88 88),(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨(R u12 Z579 12),(R Z4494 u91 91),(R Z7531 u104 104),(R u12 Z579 12)⟩,⟨(R u29 Z1564 29),(R Z5341 u20 20),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u80 Z2468 80),Z5968,(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3527,Z6648,Z3527,Z3527⟩⟩,⟨⟨Z926,Z4690,Z7749,Z926⟩,⟨Z1832,Z5455,Z1832,Z1832⟩,⟨(R (R Z2651 u20 20) u56 56),Z6115,(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩,⟨Z3756,Z6854,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3823,(R Z6909 u104 104),(R u1 Z8 1)⟩,⟨(R Z988 u91 91),Z4732,(R (R Z7805 u104 104) u116 116),(R Z988 u91 91)⟩,⟨(R u109 Z1905 109),Z5498,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2764,Z6164,Z2764,Z2764⟩⟩,⟨⟨(R u72 Z174 72),(R Z4206 u91 91),Z7174,(R u72 Z174 72)⟩,⟨Z1203,Z5147,Z1203,Z1203⟩,⟨(R u42 Z2161 42),(R Z5613 u56 56),(R u42 Z2161 42),(R u42 Z2161 42)⟩,⟨Z3011,Z6368,Z3011,Z3011⟩⟩,⟨⟨(R u65 Z447 65),Z4364,Z7353,(R u65 Z447 65)⟩,⟨(R u29 Z1483 29),(R (R Z5254 u56 56) u91 91),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2323 109),Z5752,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3327,Z6528,Z3327,Z3327⟩⟩,⟨⟨(R Z695 u16 16),Z4536,(R Z7597 u104 104),(R Z695 u16 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5372 u20 20),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2514 113),Z6012,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3594,(R Z6725 u116 116),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3878,Z6987,(R u65 Z32 65)⟩,⟨(R u93 Z1076 93),(R Z5078 u20 20),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1948,(R Z5522 u91 91),Z1948,Z1948⟩,⟨Z2783,Z6196,Z2783,Z2783⟩⟩,⟨⟨Z265,Z4236,(R Z7209 u116 116),Z265⟩,⟨Z1327,(R Z5183 u56 56),Z1327,Z1327⟩,⟨Z2225,Z5652,Z2225,Z2225⟩,⟨(R Z3051 u91 91),Z6416,(R Z3051 u91 91),(R Z3051 u91 91)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4418,(R Z7383 u116 116),(R (R Z509 u76 76) u106 106)⟩,⟨(R u93 Z1499 93),Z5279,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2357 109),Z5806,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3390,(R Z6570 u104 104),Z3390,Z3390⟩⟩,⟨⟨(R u80 Z806 80),Z4570,(R (R (R Z7661 u88 88) u104 104) u116 116),(R u80 Z806 80)⟩,⟨(R Z1762 u106 106),(R Z5410 u20 20),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2532 49),Z6052,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3647,Z6772,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4136,(R Z7041 u88 88),(R u65 Z66 65)⟩,⟨Z1140,Z5100,Z1140,Z1140⟩,⟨(R u103 Z2020 103),(R Z5547 u56 56),(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R u103 Z2830 103),Z6218,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z290,(R Z4270 u20 20),(R Z7251 u116 116),Z290⟩,⟨Z1355,(R Z5206 u20 20),Z1355,Z1355⟩,⟨(R u12 Z2251 12),(R Z5678 u91 91),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6454 u88 88),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R (R Z559 u76 76) u91 91),Z4463,(R (R Z7506 u88 88) u116 116),(R (R Z559 u76 76) u91 91)⟩,⟨(R u93 Z1531 93),(R Z5317 u20 20),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z5871 u56 56),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3465,(R Z6612 u104 104),Z3465,Z3465⟩⟩,⟨⟨Z883,Z4614,(R Z7733 u104 104),Z883⟩,⟨Z1820,Z5437,Z1820,Z1820⟩,⟨(R u49 Z2589 49),Z6084,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3713,Z6839,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4172,Z7092,(R u1 Z103 1)⟩,⟨Z1161,Z5125,Z1161,Z1161⟩,⟨(R (R Z2056 u8 8) u56 56),(R Z5587 u91 91),(R (R Z2056 u8 8) u56 56),(R (R Z2056 u8 8) u56 56)⟩,⟨(R u113 Z2933 113),Z6267,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u72 Z334 72),Z4318,(R Z7314 u116 116),(R u72 Z334 72)⟩,⟨Z1413,(R Z5231 u56 56),Z1413,Z1413⟩,⟨(R u45 Z2305 45),Z5715,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R Z3260 u128 128),(R Z6488 u88 88),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),(R (R Z4499 u56 56) u91 91),(R Z7539 u104 104),(R (R u12 Z586 12) u16 16)⟩,⟨(R u29 Z1568 29),(R (R Z5348 u20 20) u56 56),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2491 49),Z5980,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3545,(R Z6660 u116 116),Z3545,Z3545⟩⟩,⟨⟨Z932,(R Z4695 u56 56),Z7761,Z932⟩,⟨Z1836,Z5462,Z1836,Z1836⟩,⟨(R u49 Z2682 49),Z6128,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3763,(R Z6860 u104 104),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3848,(R Z6947 u88 88),(R u65 Z20 65)⟩,⟨Z1029,Z5060,(R Z7821 u116 116),Z1029⟩,⟨Z1925,(R Z5504 u56 56),Z1925,Z1925⟩,⟨Z2771,Z6178,Z2771,Z2771⟩⟩,⟨⟨(R u72 Z186 72),Z4211,Z7178,(R u72 Z186 72)⟩,⟨Z1254,(R Z5153 u56 56),Z1254,Z1254⟩,⟨Z2198,(R Z5621 u56 56),Z2198,Z2198⟩,⟨Z3019,(R Z6372 u104 104),Z3019,Z3019⟩⟩,⟨⟨(R u42 (R u12 Z463 12) 42),Z4370,Z7357,(R u42 (R u12 Z463 12) 42)⟩,⟨(R u93 Z1487 93),Z5259,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2328 109),Z5774,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3339,(R Z6540 u104 104),Z3339,Z3339⟩⟩,⟨⟨(R u80 Z711 80),(R Z4540 u56 56),Z7625,(R u80 Z711 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5378 u20 20) u56 56),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2518 113),Z6020,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3615,(R Z6752 u88 88),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3882,(R Z6995 u116 116),(R u1 Z37 1)⟩,⟨Z1095,(R (R Z5084 u20 20) u56 56),Z1095,Z1095⟩,⟨Z1957,(R (R Z5528 u56 56) u91 91),Z1957,Z1957⟩,⟨(R (R Z2810 u39 39) u56 56),(R Z6201 u104 104),(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩,⟨⟨(R Z269 u8 8),Z4246,(R Z7227 u88 88),(R Z269 u8 8)⟩,⟨Z1333,(R Z5189 u56 56),Z1333,Z1333⟩,⟨Z2235,(R Z5658 u91 91),Z2235,Z2235⟩,⟨(R u124 Z3094 124),(R Z6426 u116 116),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R u12 Z513 12),Z4426,(R Z7489 u88 88),(R u12 Z513 12)⟩,⟨(R u29 Z1503 29),Z5298,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2364 109),(R Z5812 u56 56),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3437,(R Z6580 u116 116),Z3437,Z3437⟩⟩,⟨⟨(R u80 Z813 80),(R Z4575 u56 56),(R Z7680 u88 88),(R u80 Z813 80)⟩,⟨(R Z1787 u39 39),(R Z5417 u20 20),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2556 113),Z6060,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3672,Z6799,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4144 u91 91),Z7054,(R u65 Z70 65)⟩,⟨(R Z1145 u88 88),Z5105,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R (R u103 Z2024 103) u104 104),(R Z5555 u56 56),(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨Z2835,Z6244,Z2835,Z2835⟩⟩,⟨⟨Z298,(R Z4290 u20 20),(R Z7265 u104 104),Z298⟩,⟨Z1359,Z5211,Z1359,Z1359⟩,⟨(R u12 Z2260 12),(R Z5696 u91 91),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3183,(R (R Z6462 u88 88) u104 104),Z3183,Z3183⟩⟩,⟨⟨(R (R Z563 u76 76) u91 91),(R Z4471 u91 91),Z7513,(R (R Z563 u76 76) u91 91)⟩,⟨(R u93 Z1535 93),(R (R Z5328 u20 20) u91 91),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z5954,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3491,(R Z6622 u104 104),Z3491,Z3491⟩⟩,⟨⟨(R Z906 u20 20),Z4620,Z7738,(R Z906 u20 20)⟩,⟨Z1824,Z5442,Z1824,Z1824⟩,⟨(R u113 Z2613 113),Z6092,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3719,Z6843,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4182,(R Z7122 u116 116),(R u65 Z117 65)⟩,⟨Z1172,(R Z5129 u91 91),Z1172,Z1172⟩,⟨(R u109 Z2122 109),(R (R Z5594 u56 56) u91 91),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u42 Z2965 42),Z6274,(R u42 Z2965 42),(R u42 Z2965 42)⟩⟩,⟨⟨(R u103 Z346 103),Z4328,(R Z7324 u104 104),(R u103 Z346 103)⟩,⟨(R u12 Z1425 12),Z5237,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u45 Z2310 45),(R Z5721 u56 56),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u64 Z3268 64),(R Z6502 u104 104),(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),(R Z4510 u91 91),(R Z7543 u104 104),(R (R u12 Z591 12) u16 16)⟩,⟨(R u93 Z1583 93),(R (R Z5353 u20 20) u91 91),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2498 49),Z5988,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3563,(R Z6668 u116 116),Z3563,Z3563⟩⟩,⟨⟨Z953,Z4704,(R Z7773 u104 104),Z953⟩,⟨Z1848,Z5468,Z1848,Z1848⟩,⟨(R u113 Z2719 113),Z6136,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3774,Z6865,Z3774,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3855,(R Z6951 u104 104),(R u65 Z24 65)⟩,⟨(R Z1039 u116 116),Z5064,Z7846,(R Z1039 u116 116)⟩,⟨Z1936,Z5510,Z1936,Z1936⟩,⟨Z2775,(R Z6186 u88 88),Z2775,Z2775⟩⟩,⟨⟨(R u1 Z206 1),Z4216,(R Z7182 u116 116),(R u1 Z206 1)⟩,⟨(R u93 Z1287 93),Z5160,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2211,(R Z5639 u56 56),Z2211,Z2211⟩,⟨(R Z3023 u60 60),Z6386,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u42 (R u12 Z474 12) 42),Z4382,(R Z7364 u116 116),(R u42 (R u12 Z474 12) 42)⟩,⟨(R u93 Z1491 93),Z5266,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2332 45),Z5781,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3357,(R Z6548 u116 116),Z3357,Z3357⟩⟩,⟨⟨(R Z747 u16 16),Z4550,(R Z7643 u88 88),(R Z747 u16 16)⟩,⟨Z1712,(R (R Z5386 u20 20) u56 56),Z1712,Z1712⟩,⟨(R u49 Z2523 49),Z6032,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3620,(R Z6756 u104 104),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4122,(R (R Z7010 u104 104) u116 116),(R u1 Z41 1)⟩,⟨Z1108,Z5089,Z1108,Z1108⟩,⟨(R Z1971 u104 104),Z5533,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2818,Z6207,Z2818,Z2818⟩⟩,⟨⟨(R u72 Z276 72),Z4251,Z7239,(R u72 Z276 72)⟩,⟨Z1345,(R Z5195 u20 20),Z1345,Z1345⟩,⟨Z2239,(R Z5666 u91 91),Z2239,Z2239⟩,⟨(R (R u124 (R Z3103 u116 116) 124) u128 128),Z6434,(R (R u124 (R Z3103 u116 116) 124) u128 128),(R (R u124 (R Z3103 u116 116) 124) u128 128)⟩⟩,⟨⟨(R u12 Z518 12),Z4434,Z7494,(R u12 Z518 12)⟩,⟨(R u29 Z1507 29),(R Z5303 u56 56),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2385 45),Z5855,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3454,Z6588,Z3454,Z3454⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z4586,(R Z7691 u116 116),(R u80 (R u72 Z823 72) 80)⟩,⟨(R u103 Z1796 103),Z5426,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2575,Z6068,Z2575,Z2575⟩,⟨Z3690,(R Z6812 u116 116),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4151,Z7084,(R u1 Z89 1)⟩,⟨Z1149,Z5114,Z1149,Z1149⟩,⟨(R (R u103 Z2028 103) u104 104),(R Z5573 u56 56),(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨(R (R (R Z2890 u88 88) u104 104) u128 128),Z6252,(R (R (R Z2890 u88 88) u104 104) u128 128),(R (R (R Z2890 u88 88) u104 104) u128 128)⟩⟩,⟨⟨(R Z321 u8 8),(R (R Z4300 u20 20) u56 56),Z7273,(R Z321 u8 8)⟩,⟨Z1370,(R Z5218 u56 56),Z1370,Z1370⟩,⟨(R u124 Z2285 124),(R Z5701 u91 91),(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨(R Z3207 u128 128),(R (R Z6470 u88 88) u116 116),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u12 Z569 12),(R Z4480 u91 91),Z7522,(R u12 Z569 12)⟩,⟨(R u29 Z1554 29),(R Z5335 u20 20),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u64 Z2443 64),Z5962,(R u64 Z2443 64),(R u64 Z2443 64)⟩,⟨Z3501,Z6634,Z3501,Z3501⟩⟩,⟨⟨Z922,(R Z4680 u56 56),(R Z7743 u104 104),Z922⟩,⟨Z1828,(R (R Z5450 u56 56) u91 91),Z1828,Z1828⟩,⟨(R u113 Z2617 113),Z6106,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3735,Z6849,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4187,(R Z7131 u116 116),(R u65 Z127 65)⟩,⟨Z1190,(R Z5136 u91 91),Z1190,Z1190⟩,⟨(R u42 Z2150 42),Z5599,(R u42 Z2150 42),(R u42 Z2150 42)⟩,⟨(R u124 Z2976 124),Z6282,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z4349,Z7343,(R u80 (R u72 Z390 72) 80)⟩,⟨(R u124 Z1457 124),(R Z5243 u56 56),(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u109 Z2315 109),(R Z5739 u56 56),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u64 (R (R Z3290 u56 56) u60 60) 64),(R Z6510 u116 116),(R u64 (R (R Z3290 u56 56) u60 60) 64),(R u64 (R (R Z3290 u56 56) u60 60) 64)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4516,(R Z7554 u116 116),(R u109 (R u93 Z654 93) 109)⟩,⟨(R Z1604 u91 91),(R (R (R Z5359 u20 20) u56 56) u91 91),(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨(R u113 Z2506 113),Z5996,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3570,Z6680,Z3570,Z3570⟩⟩,⟨⟨(R Z960 u20 20),(R Z4714 u56 56),(R Z7784 u116 116),(R Z960 u20 20)⟩,⟨(R Z1866 u104 104),Z5475,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2742,Z6144,Z2742,Z2742⟩,⟨Z3797,(R Z6872 u116 116),Z3797,Z3797⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3816,Z6903,(R u1 Z4 1)⟩,⟨(R Z984 u91 91),Z4729,(R Z7799 u104 104),(R Z984 u91 91)⟩,⟨Z1871,Z5494,Z1871,Z1871⟩,⟨(R Z2760 u56 56),Z6154,(R Z2760 u56 56),(R Z2760 u56 56)⟩⟩,⟨⟨(R u12 Z150 12),Z4198,(R Z7150 u104 104),(R u12 Z150 12)⟩,⟨(R Z1197 u88 88),Z5143,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u42 Z2158 42),Z5607,(R u42 Z2158 42),(R u42 Z2158 42)⟩,⟨Z2990,Z6358,Z2990,Z2990⟩⟩,⟨⟨(R u65 Z440 65),(R Z4355 u56 56),Z7348,(R u65 Z440 65)⟩,⟨(R u29 Z1474 29),(R Z5249 u91 91),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2320 109),Z5746,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3321,Z6522,Z3321,Z3321⟩⟩,⟨⟨(R Z692 u16 16),Z4532,(R Z7589 u104 104),(R Z692 u16 16)⟩,⟨(R u80 Z1638 80),(R Z5368 u20 20),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u113 Z2511 113),(R Z6006 u116 116),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3579,Z6692,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3874,(R (R Z6974 u88 88) u104 104),(R u65 Z29 65)⟩,⟨(R u29 Z1056 29),Z5072,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1945,Z5519,Z1945,Z1945⟩,⟨Z2780,Z6192,Z2780,Z2780⟩⟩,⟨⟨Z247,Z4232,Z7204,Z247⟩,⟨Z1321,(R Z5179 u56 56),Z1321,Z1321⟩,⟨Z2220,Z5646,Z2220,Z2220⟩,⟨(R u124 Z3031 124),Z6410,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R Z506 u76 76),Z4403,(R Z7373 u104 104),(R Z506 u76 76)⟩,⟨(R u93 Z1496 93),(R Z5273 u56 56),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2337 45),Z5802,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3384,Z6558,Z3384,Z3384⟩⟩,⟨⟨(R u80 Z758 80),Z4556,(R (R Z7654 u88 88) u116 116),(R u80 Z758 80)⟩,⟨(R Z1759 u106 106),(R Z5406 u20 20),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u49 Z2529 49),Z6040,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3642,Z6769,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4130,Z7029,(R u65 Z63 65)⟩,⟨Z1119,Z5096,Z1119,Z1119⟩,⟨(R Z1976 u104 104),Z5541,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u103 Z2823 103),Z6214,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u72 Z287 72),(R Z4260 u20 20),Z7248,(R u72 Z287 72)⟩,⟨Z1351,(R Z5202 u20 20),Z1351,Z1351⟩,⟨(R u42 Z2244 42),(R Z5674 u91 91),(R u42 Z2244 42),(R u42 Z2244 42)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z6450 u88 88),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z531,Z4452,(R Z7503 u88 88),Z531⟩,⟨(R u93 Z1528 93),Z5312,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2409 109),(R Z5864 u56 56),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3462,(R (R Z6606 u104 104) u116 116),Z3462,Z3462⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4602,(R Z7712 u116 116),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1815,Z5432,Z1815,Z1815⟩,⟨(R u49 Z2586 49),(R Z6078 u116 116),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3708,(R Z6831 u104 104),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4167,(R Z7089 u116 116),(R u1 Z100 1)⟩,⟨Z1156,Z5121,Z1156,Z1156⟩,⟨(R (R (R Z2053 u8 8) u39 39) u56 56),(R Z5582 u56 56),(R (R (R Z2053 u8 8) u39 39) u56 56),(R (R (R Z2053 u8 8) u39 39) u56 56)⟩,⟨(R u113 Z2921 113),(R Z6262 u104 104),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u72 Z328 72),(R Z4312 u20 20),Z7310,(R u72 Z328 72)⟩,⟨Z1383,Z5226,Z1383,Z1383⟩,⟨(R u45 Z2302 45),Z5711,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3237,(R Z6482 u88 88),Z3237,Z3237⟩⟩,⟨⟨(R u12 Z580 12),(R Z4495 u91 91),Z7532,(R u12 Z580 12)⟩,⟨(R u29 Z1565 29),(R Z5342 u20 20),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u80 Z2474 80),Z5974,(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3528,(R Z6654 u116 116),Z3528,Z3528⟩⟩,⟨⟨Z927,Z4691,(R Z7754 u116 116),Z927⟩,⟨Z1833,Z5458,Z1833,Z1833⟩,⟨(R (R Z2652 u20 20) u60 60),Z6118,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩,⟨Z3758,(R Z6856 u104 104),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3825,(R Z6911 u116 116),(R u1 Z11 1)⟩,⟨Z1017,(R Z5057 u20 20),(R (R Z7806 u104 104) u116 116),Z1017⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z5499 u56 56),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2768,Z6170,Z2768,Z2768⟩⟩,⟨⟨(R u72 Z179 72),(R Z4207 u91 91),Z7175,(R u72 Z179 72)⟩,⟨(R (R (R Z1224 u8 8) u20 20) u56 56),Z5148,(R (R (R Z1224 u8 8) u20 20) u56 56),(R (R (R Z1224 u8 8) u20 20) u56 56)⟩,⟨(R u42 Z2162 42),Z5615,(R u42 Z2162 42),(R u42 Z2162 42)⟩,⟨Z3015,(R Z6369 u104 104),Z3015,Z3015⟩⟩,⟨⟨Z455,Z4366,(R Z7354 u104 104),Z455⟩,⟨(R u93 Z1484 93),(R Z5256 u91 91),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2324 109),Z5755,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3328,Z6534,Z3328,Z3328⟩⟩,⟨⟨Z696,(R Z4537 u56 56),(R Z7605 u104 104),Z696⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5373 u20 20),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2515 113),Z6014,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3595,(R Z6742 u116 116),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3879,Z6992,(R u65 Z34 65)⟩,⟨(R u93 Z1077 93),(R Z5079 u20 20),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1949,(R Z5523 u91 91),Z1949,Z1949⟩,⟨Z2785,Z6197,Z2785,Z2785⟩⟩,⟨⟨Z266,(R Z4238 u56 56),Z7216,Z266⟩,⟨Z1328,Z5185,Z1328,Z1328⟩,⟨Z2230,(R Z5653 u91 91),Z2230,Z2230⟩,⟨(R u124 Z3081 124),(R Z6418 u104 104),(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨(R Z510 u106 106),Z4420,(R Z7384 u116 116),(R Z510 u106 106)⟩,⟨Z1500,(R Z5281 u56 56),Z1500,Z1500⟩,⟨(R u109 Z2358 109),(R Z5807 u56 56),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3432,(R Z6572 u104 104),Z3432,Z3432⟩⟩,⟨⟨(R u80 Z807 80),Z4571,(R (R Z7662 u88 88) u104 104),(R u80 Z807 80)⟩,⟨(R Z1763 u106 106),(R Z5411 u20 20),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2553 113),(R Z6054 u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3649,(R Z6773 u116 116),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4138,Z7042,(R u65 Z67 65)⟩,⟨(R Z1142 u88 88),Z5101,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u103 Z2021 103),Z5549,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2831,Z6220,Z2831,Z2831⟩⟩,⟨⟨Z291,(R Z4272 u20 20),Z7255,Z291⟩,⟨Z1356,(R Z5207 u20 20),Z1356,Z1356⟩,⟨(R u42 Z2253 42),(R Z5679 u91 91),(R u42 Z2253 42),(R u42 Z2253 42)⟩,⟨Z3158,(R Z6456 u88 88),Z3158,Z3158⟩⟩,⟨⟨(R Z560 u76 76),Z4466,(R Z7507 u88 88),(R Z560 u76 76)⟩,⟨(R u93 Z1532 93),(R Z5318 u20 20),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2420 109),(R Z5907 u88 88),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3467,(R Z6614 u104 104),Z3467,Z3467⟩⟩,⟨⟨Z900,Z4615,Z7734,Z900⟩,⟨Z1821,Z5438,Z1821,Z1821⟩,⟨(R u49 Z2590 49),Z6086,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3715,(R Z6840 u104 104),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4174 u56 56),Z7093,(R u1 Z104 1)⟩,⟨Z1165,Z5126,Z1165,Z1165⟩,⟨Z2083,(R Z5588 u91 91),Z2083,Z2083⟩,⟨Z2942,Z6268,Z2942,Z2942⟩⟩,⟨⟨(R u103 (R u72 Z335 72) 103),(R Z4322 u91 91),Z7316,(R u103 (R u72 Z335 72) 103)⟩,⟨Z1414,Z5233,Z1414,Z1414⟩,⟨(R u45 Z2306 45),Z5716,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R Z3261 u128 128),Z6494,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),(R (R Z4500 u56 56) u91 91),(R (R Z7540 u104 104) u116 116),(R (R u12 Z587 12) u16 16)⟩,⟨(R u29 Z1569 29),(R Z5350 u20 20),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2492 49),(R Z5982 u88 88),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3547,(R Z6662 u116 116),Z3547,Z3547⟩⟩,⟨⟨Z933,(R Z4696 u56 56),(R Z7769 u104 104),Z933⟩,⟨Z1837,Z5463,Z1837,Z1837⟩,⟨(R u113 Z2708 113),Z6130,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3764,(R Z6861 u104 104),Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3850,Z6948,(R u65 Z21 65)⟩,⟨(R Z1036 u88 88),(R Z5061 u91 91),Z7825,(R Z1036 u88 88)⟩,⟨Z1928,(R Z5505 u56 56),Z1928,Z1928⟩,⟨Z2772,Z6182,Z2772,Z2772⟩⟩,⟨⟨(R Z191 u76 76),Z4212,Z7179,(R Z191 u76 76)⟩,⟨(R u29 Z1255 29),Z5155,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2199,Z5623,Z2199,Z2199⟩,⟨(R Z3020 u60 60),Z6374,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R u42 Z466 42),(R Z4374 u91 91),Z7358,(R u42 Z466 42)⟩,⟨(R u93 Z1488 93),Z5262,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2329,(R Z5775 u56 56),Z2329,Z2329⟩,⟨Z3351,Z6542,Z3351,Z3351⟩⟩,⟨⟨Z722,Z4546,(R Z7634 u88 88),Z722⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5380 u20 20),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2519 113),Z6022,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3616,Z6753,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3883,(R Z7001 u104 104),(R u1 Z38 1)⟩,⟨Z1096,(R Z5086 u20 20),Z1096,Z1096⟩,⟨Z1967,(R Z5530 u91 91),Z1967,Z1967⟩,⟨Z2815,(R Z6202 u104 104),Z2815,Z2815⟩⟩,⟨⟨(R Z270 u8 8),Z4247,(R Z7228 u88 88),(R Z270 u8 8)⟩,⟨Z1336,Z5192,Z1336,Z1336⟩,⟨Z2236,(R (R Z5659 u56 56) u91 91),Z2236,Z2236⟩,⟨(R (R u124 (R Z3099 u116 116) 124) u128 128),(R Z6428 u116 116),(R (R u124 (R Z3099 u116 116) 124) u128 128),(R (R u124 (R Z3099 u116 116) 124) u128 128)⟩⟩,⟨⟨(R u12 Z515 12),Z4427,Z7491,(R u12 Z515 12)⟩,⟨(R u29 Z1504 29),(R Z5299 u56 56),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2365 109),(R Z5813 u56 56),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3439,Z6582,Z3439,Z3439⟩⟩,⟨⟨(R u80 (R u72 Z817 72) 80),(R Z4576 u56 56),Z7688,(R u80 (R u72 Z817 72) 80)⟩,⟨(R Z1788 u39 39),(R Z5419 u91 91),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2557 113),Z6062,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3674,Z6808,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4146,(R Z7060 u104 104),(R u65 Z71 65)⟩,⟨Z1146,Z5110,Z1146,Z1146⟩,⟨(R (R u103 Z2025 103) u104 104),Z5557,(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨(R (R (R Z2887 u104 104) u116 116) u128 128),(R Z6246 u88 88),(R (R (R Z2887 u104 104) u116 116) u128 128),(R (R (R Z2887 u104 104) u116 116) u128 128)⟩⟩,⟨⟨Z300,(R Z4294 u20 20),(R (R Z7266 u104 104) u116 116),Z300⟩,⟨Z1364,Z5213,Z1364,Z1364⟩,⟨Z2273,(R Z5697 u91 91),Z2273,Z2273⟩,⟨Z3201,(R (R Z6464 u88 88) u104 104),Z3201,Z3201⟩⟩,⟨⟨(R Z564 u91 91),(R Z4474 u91 91),(R Z7514 u104 104),(R Z564 u91 91)⟩,⟨(R u93 Z1536 93),(R Z5330 u20 20),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2424 109),Z5956,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3495,(R Z6624 u104 104),Z3495,Z3495⟩⟩,⟨⟨(R Z907 u20 20),Z4675,Z7739,(R Z907 u20 20)⟩,⟨Z1825,(R Z5443 u91 91),Z1825,Z1825⟩,⟨(R u113 Z2614 113),Z6096,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3722,Z6845,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4183,Z7128,(R u65 Z118 65)⟩,⟨Z1173,(R Z5132 u91 91),Z1173,Z1173⟩,⟨(R u109 Z2128 109),(R Z5596 u91 91),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u42 Z2966 42),Z6276,(R u42 Z2966 42),(R u42 Z2966 42)⟩⟩,⟨⟨(R u72 Z380 72),Z4332,(R Z7326 u116 116),(R u72 Z380 72)⟩,⟨Z1450,Z5238,Z1450,Z1450⟩,⟨(R u45 Z2312 45),Z5723,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u64 Z3274 64),(R Z6504 u104 104),(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩,⟨⟨Z618,(R Z4512 u91 91),(R Z7544 u104 104),Z618⟩,⟨(R u93 Z1593 93),(R (R Z5354 u20 20) u91 91),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2499 49),Z5990,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3564,Z6674,Z3564,Z3564⟩⟩,⟨⟨(R Z957 u20 20),Z4706,(R Z7774 u104 104),(R Z957 u20 20)⟩,⟨Z1853,(R Z5469 u56 56),Z1853,Z1853⟩,⟨(R u113 Z2720 113),(R Z6138 u104 104),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3793,Z6867,Z3793,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3857,Z6952,(R u65 Z25 65)⟩,⟨(R (R Z1040 u88 88) u116 116),Z5067,(R (R Z1040 u88 88) u116 116),(R (R Z1040 u88 88) u116 116)⟩,⟨Z1937,Z5511,Z1937,Z1937⟩,⟨Z2776,(R Z6187 u88 88),Z2776,Z2776⟩⟩,⟨⟨(R u65 Z221 65),Z4218,Z7185,(R u65 Z221 65)⟩,⟨(R u93 Z1299 93),(R Z5161 u56 56),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2212,Z5641,Z2212,Z2212⟩,⟨(R Z3024 u60 60),(R Z6402 u88 88),(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨(R u42 (R u12 Z475 12) 42),Z4386,Z7365,(R u42 (R u12 Z475 12) 42)⟩,⟨(R u93 Z1492 93),Z5267,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2333 45),Z5782,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3359,Z6550,Z3359,Z3359⟩⟩,⟨⟨(R Z748 u16 16),Z4551,(R (R Z7644 u88 88) u104 104),(R Z748 u16 16)⟩,⟨(R u42 Z1723 42),(R Z5388 u20 20),(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨(R u49 Z2524 49),Z6034,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3633,Z6757,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4123,(R Z7011 u104 104),(R u1 Z42 1)⟩,⟨Z1111,(R Z5090 u91 91),Z1111,Z1111⟩,⟨(R Z1972 u104 104),Z5536,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u103 Z2819 103),Z6208,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R u72 Z277 72),Z4252,(R Z7240 u104 104),(R u72 Z277 72)⟩,⟨Z1347,(R (R Z5196 u20 20) u91 91),Z1347,Z1347⟩,⟨Z2240,(R Z5667 u91 91),Z2240,Z2240⟩,⟨(R (R u124 (R Z3104 u116 116) 124) u128 128),Z6436,(R (R u124 (R Z3104 u116 116) 124) u128 128),(R (R u124 (R Z3104 u116 116) 124) u128 128)⟩⟩,⟨⟨(R u12 Z519 12),Z4446,(R Z7495 u116 116),(R u12 Z519 12)⟩,⟨(R u29 Z1508 29),Z5305,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2386 45),Z5856,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3455,Z6592,Z3455,Z3455⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),Z4587,(R Z7697 u104 104),(R u80 (R Z826 u76 76) 80)⟩,⟨(R u103 Z1797 103),(R Z5427 u56 56),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u49 Z2576 49),(R Z6070 u104 104),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3691,(R Z6822 u88 88),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4152,Z7085,(R u1 Z90 1)⟩,⟨Z1151,(R Z5115 u91 91),Z1151,Z1151⟩,⟨(R u103 Z2029 103),Z5576,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R (R (R (R Z2891 u88 88) u104 104) u116 116) u128 128),Z6254,(R (R (R (R Z2891 u88 88) u104 104) u116 116) u128 128),(R (R (R (R Z2891 u88 88) u104 104) u116 116) u128 128)⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),(R Z4306 u20 20),(R Z7278 u116 116),(R (R Z322 u8 8) u39 39)⟩,⟨Z1374,Z5220,Z1374,Z1374⟩,⟨(R (R Z2290 u76 76) u106 106),(R (R Z5703 u56 56) u91 91),(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨(R Z3208 u128 128),(R (R Z6472 u88 88) u116 116),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u12 Z573 12),(R Z4490 u91 91),(R Z7523 u104 104),(R u12 Z573 12)⟩,⟨(R u29 Z1555 29),(R (R Z5336 u20 20) u56 56),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u64 Z2449 64),Z5963,(R u64 Z2449 64),(R u64 Z2449 64)⟩,⟨Z3503,Z6636,Z3503,Z3503⟩⟩,⟨⟨Z923,Z4686,(R Z7745 u104 104),Z923⟩,⟨Z1829,(R Z5452 u91 91),Z1829,Z1829⟩,⟨(R Z2626 u116 116),Z6108,(R Z2626 u116 116),(R Z2626 u116 116)⟩,⟨Z3737,(R Z6850 u116 116),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4188,(R Z7137 u104 104),(R u65 Z128 65)⟩,⟨Z1192,(R Z5137 u91 91),Z1192,Z1192⟩,⟨(R u42 Z2151 42),Z5602,(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨Z2979,Z6284,Z2979,Z2979⟩⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),Z4350,Z7344,(R (R (R u72 Z402 72) u88 88) u104 104)⟩,⟨(R (R Z1460 u76 76) u91 91),Z5245,(R (R Z1460 u76 76) u91 91),(R (R Z1460 u76 76) u91 91)⟩,⟨(R u109 Z2316 109),Z5741,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3317,(R Z6512 u116 116),Z3317,Z3317⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4519,Z7559,(R u109 (R u93 Z660 93) 109)⟩,⟨Z1606,(R (R Z5361 u20 20) u91 91),Z1606,Z1606⟩,⟨(R u113 Z2507 113),(R Z5998 u104 104),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3572,Z6681,Z3572,Z3572⟩⟩,⟨⟨Z962,(R Z4715 u56 56),(R Z7785 u116 116),Z962⟩,⟨(R (R Z1867 u104 104) u116 116),Z5476,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨Z2743,(R Z6146 u116 116),Z2743,Z2743⟩,⟨Z3799,Z6876,Z3799,Z3799⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3818,(R Z6905 u88 88),(R u1 Z5 1)⟩,⟨Z985,Z4730,(R Z7801 u104 104),Z985⟩,⟨(R u45 Z1880 45),(R Z5495 u56 56),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨Z2762,Z6156,Z2762,Z2762⟩⟩,⟨⟨(R (R Z164 u8 8) u20 20),Z4202,(R Z7152 u116 116),(R (R Z164 u8 8) u20 20)⟩,⟨(R Z1198 u88 88),(R Z5144 u56 56),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u42 Z2159 42),Z5608,(R u42 Z2159 42),(R u42 Z2159 42)⟩,⟨(R Z2997 u106 106),Z6362,(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4356 u56 56),Z7350,(R u65 Z441 65)⟩,⟨(R u29 Z1476 29),(R Z5252 u91 91),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2321 109),(R Z5748 u56 56),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3325,Z6524,Z3325,Z3325⟩⟩,⟨⟨(R Z693 u16 16),Z4534,Z7590,(R Z693 u16 16)⟩,⟨(R u80 Z1644 80),(R (R Z5369 u20 20) u56 56),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u113 Z2512 113),(R Z6008 u116 116),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3589,Z6696,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3875,(R (R Z6976 u88 88) u116 116),(R u65 Z30 65)⟩,⟨(R u29 Z1057 29),(R Z5075 u20 20),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1946,Z5520,Z1946,Z1946⟩,⟨Z2781,Z6193,Z2781,Z2781⟩⟩,⟨⟨Z255,Z4234,Z7206,Z255⟩,⟨Z1322,Z5181,Z1322,Z1322⟩,⟨Z2223,(R Z5648 u56 56),Z2223,Z2223⟩,⟨(R u124 Z3033 124),Z6412,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4404,(R Z7375 u104 104),(R (R Z507 u76 76) u106 106)⟩,⟨(R u93 Z1497 93),Z5275,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2338 45),(R Z5803 u56 56),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3385,Z6560,Z3385,Z3385⟩⟩,⟨⟨Z776,Z4566,(R Z7655 u88 88),Z776⟩,⟨(R Z1760 u106 106),(R Z5407 u20 20),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u49 Z2530 49),Z6046,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3644,Z6770,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4131,Z7039,(R u65 Z64 65)⟩,⟨Z1120,Z5097,Z1120,Z1120⟩,⟨(R u103 Z2015 103),Z5545,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u103 Z2827 103),Z6215,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u72 Z288 72),(R Z4262 u20 20),(R Z7249 u104 104),(R u72 Z288 72)⟩,⟨Z1353,(R Z5203 u20 20),Z1353,Z1353⟩,⟨(R u42 (R u12 Z2246 12) 42),(R Z5675 u91 91),(R u42 (R u12 Z2246 12) 42),(R u42 (R u12 Z2246 12) 42)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z6451 u88 88),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z551,(R Z4456 u56 56),(R (R Z7504 u88 88) u104 104),Z551⟩,⟨(R u93 Z1529 93),(R Z5313 u20 20),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z5865 u56 56),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3463,(R (R Z6608 u104 104) u116 116),Z3463,Z3463⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4603,(R Z7719 u116 116),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1818,Z5433,Z1818,Z1818⟩,⟨(R u49 Z2587 49),(R Z6080 u116 116),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3710,Z6832,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4170,Z7090,(R u1 Z101 1)⟩,⟨Z1158,Z5122,Z1158,Z1158⟩,⟨(R (R (R Z2054 u8 8) u39 39) u56 56),(R Z5583 u56 56),(R (R (R Z2054 u8 8) u39 39) u56 56),(R (R (R Z2054 u8 8) u39 39) u56 56)⟩,⟨(R u113 Z2927 113),(R Z6264 u104 104),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u103 (R u72 Z330 72) 103),Z4314,Z7311,(R u103 (R u72 Z330 72) 103)⟩,⟨Z1384,Z5229,Z1384,Z1384⟩,⟨(R u45 Z2303 45),Z5712,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R Z3258 u128 128),(R Z6484 u88 88),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u12 Z581 12),(R Z4496 u91 91),(R Z7533 u116 116),(R u12 Z581 12)⟩,⟨(R u29 Z1566 29),(R Z5343 u20 20),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R (R Z2482 u104 104) u128 128),Z5976,(R (R Z2482 u104 104) u128 128),(R (R Z2482 u104 104) u128 128)⟩,⟨Z3531,(R Z6656 u116 116),Z3531,Z3531⟩⟩,⟨⟨Z930,Z4692,(R Z7756 u116 116),Z930⟩,⟨Z1834,Z5459,Z1834,Z1834⟩,⟨(R (R (R Z2653 u20 20) u56 56) u60 60),Z6120,(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R (R Z2653 u20 20) u56 56) u60 60)⟩,⟨Z3759,(R (R Z6857 u104 104) u116 116),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3830,(R Z6926 u116 116),(R u1 Z18 1)⟩,⟨Z1018,Z5058,(R Z7810 u104 104),Z1018⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5501,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2769,Z6171,Z2769,Z2769⟩⟩,⟨⟨(R u72 Z180 72),(R Z4208 u91 91),(R Z7176 u88 88),(R u72 Z180 72)⟩,⟨(R (R (R Z1226 u8 8) u20 20) u56 56),Z5151,(R (R (R Z1226 u8 8) u20 20) u56 56),(R (R (R Z1226 u8 8) u20 20) u56 56)⟩,⟨Z2189,Z5616,Z2189,Z2189⟩,⟨Z3017,(R Z6370 u104 104),Z3017,Z3017⟩⟩,⟨⟨Z459,Z4367,Z7355,Z459⟩,⟨(R u93 Z1485 93),(R Z5257 u91 91),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2325 109),(R Z5757 u56 56),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3333,Z6536,Z3333,Z3333⟩⟩,⟨⟨(R u80 Z708 80),(R Z4538 u56 56),(R (R Z7606 u104 104) u116 116),(R u80 Z708 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5376 u20 20),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2516 113),Z6016,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3613,Z6748,Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z35,Z3880,(R Z6993 u104 104),Z35⟩,⟨(R u93 Z1082 93),(R Z5082 u20 20),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1950,(R Z5526 u91 91),Z1950,Z1950⟩,⟨Z2787,Z6198,Z2787,Z2787⟩⟩,⟨⟨Z267,(R Z4239 u56 56),Z7217,Z267⟩,⟨Z1329,Z5186,Z1329,Z1329⟩,⟨Z2233,(R Z5654 u91 91),Z2233,Z2233⟩,⟨(R u124 Z3082 124),(R Z6420 u104 104),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R Z4422 u91 91),(R Z7386 u116 116),(R (R Z511 u76 76) u106 106)⟩,⟨(R u29 Z1501 29),Z5283,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2359 109),Z5809,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3433,Z6576,Z3433,Z3433⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z4572,(R (R Z7664 u88 88) u104 104),(R u80 (R u72 Z811 72) 80)⟩,⟨Z1765,(R (R Z5413 u20 20) u56 56),Z1765,Z1765⟩,⟨(R u113 Z2554 113),(R Z6056 u88 88),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3651,Z6797,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4142 u91 91),(R Z7045 u104 104),(R u65 Z68 65)⟩,⟨(R Z1143 u88 88),(R Z5103 u91 91),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u103 Z2022 103),Z5550,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u103 Z2832 103),Z6224,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z292,(R Z4276 u20 20),(R Z7257 u104 104),Z292⟩,⟨Z1357,Z5208,Z1357,Z1357⟩,⟨(R u42 (R u12 Z2255 12) 42),(R Z5693 u91 91),(R u42 (R u12 Z2255 12) 42),(R u42 (R u12 Z2255 12) 42)⟩,⟨(R u64 Z3169 64),(R Z6458 u88 88),(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨(R (R Z561 u76 76) u91 91),Z4467,(R Z7508 u88 88),(R (R Z561 u76 76) u91 91)⟩,⟨(R u93 Z1533 93),(R Z5322 u20 20),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2421 109),(R Z5922 u104 104),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3488,(R Z6616 u104 104),Z3488,Z3488⟩⟩,⟨⟨(R Z904 u20 20),Z4618,(R Z7735 u116 116),(R Z904 u20 20)⟩,⟨Z1822,(R Z5439 u56 56),Z1822,Z1822⟩,⟨(R u49 Z2591 49),Z6088,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3716,Z6841,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4175 u56 56),(R Z7107 u88 88),(R u65 Z115 65)⟩,⟨Z1167,(R Z5127 u91 91),Z1167,Z1167⟩,⟨(R u45 (R u42 Z2084 42) 45),(R Z5589 u91 91),(R u45 (R u42 Z2084 42) 45),(R u45 (R u42 Z2084 42) 45)⟩,⟨Z2946,(R Z6270 u116 116),Z2946,Z2946⟩⟩,⟨⟨(R u103 (R u72 Z336 72) 103),Z4326,Z7317,(R u103 (R u72 Z336 72) 103)⟩,⟨(R u12 Z1416 12),Z5234,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u45 Z2308 45),Z5719,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3263,Z6496,Z3263,Z3263⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),(R Z4506 u91 91),(R Z7541 u104 104),(R (R u12 Z588 12) u16 16)⟩,⟨(R u93 Z1581 93),(R Z5351 u20 20),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2496 49),(R Z5984 u88 88),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3550,(R Z6664 u116 116),Z3550,Z3550⟩⟩,⟨⟨Z934,Z4702,(R (R Z7770 u104 104) u116 116),Z934⟩,⟨Z1838,Z5464,Z1838,Z1838⟩,⟨(R u113 Z2713 113),Z6132,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3765,(R Z6863 u116 116),Z3765,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3853,Z6949,(R u65 Z22 65)⟩,⟨(R (R Z1037 u88 88) u116 116),Z5062,(R Z7835 u116 116),(R (R Z1037 u88 88) u116 116)⟩,⟨Z1930,Z5508,Z1930,Z1930⟩,⟨Z2773,Z6184,Z2773,Z2773⟩⟩,⟨⟨Z194,Z4214,(R Z7180 u104 104),Z194⟩,⟨Z1278,Z5156,Z1278,Z1278⟩,⟨Z2209,Z5624,Z2209,Z2209⟩,⟨(R Z3021 u60 60),(R Z6378 u116 116),(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨(R u12 Z471 12),(R Z4376 u91 91),Z7360,(R u12 Z471 12)⟩,⟨(R u93 Z1489 93),Z5263,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 (R u42 Z2330 42) 45),Z5778,(R u45 (R u42 Z2330 42) 45),(R u45 (R u42 Z2330 42) 45)⟩,⟨Z3352,Z6544,Z3352,Z3352⟩⟩,⟨⟨Z724,Z4547,(R (R Z7635 u88 88) u104 104),Z724⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5381 u20 20),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2521 113),Z6024,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3618,Z6754,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3885,Z7004,(R u1 Z39 1)⟩,⟨Z1101,(R Z5087 u20 20),Z1101,Z1101⟩,⟨Z1968,(R Z5531 u91 91),Z1968,Z1968⟩,⟨(R u103 Z2816 103),(R Z6204 u104 104),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R Z271 u8 8),Z4248,(R (R Z7230 u88 88) u104 104),(R Z271 u8 8)⟩,⟨Z1341,(R Z5193 u20 20),Z1341,Z1341⟩,⟨Z2237,(R Z5661 u91 91),Z2237,Z2237⟩,⟨(R (R u124 (R Z3100 u116 116) 124) u128 128),Z6430,(R (R u124 (R Z3100 u116 116) 124) u128 128),(R (R u124 (R Z3100 u116 116) 124) u128 128)⟩⟩,⟨⟨(R u12 Z516 12),Z4428,Z7492,(R u12 Z516 12)⟩,⟨(R u29 Z1505 29),Z5301,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2382,Z5816,Z2382,Z2382⟩,⟨Z3451,Z6584,Z3451,Z3451⟩⟩,⟨⟨(R u80 (R u72 Z818 72) 80),Z4582,(R Z7689 u104 104),(R u80 (R u72 Z818 72) 80)⟩,⟨Z1789,Z5420,Z1789,Z1789⟩,⟨(R u113 Z2558 113),Z6064,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3675,(R Z6810 u104 104),Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z87,Z4147,Z7082,Z87⟩,⟨(R Z1147 u88 88),(R Z5111 u56 56),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R (R u103 Z2026 103) u104 104),Z5558,(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨(R (R (R Z2888 u88 88) u116 116) u128 128),(R Z6248 u88 88),(R (R (R Z2888 u88 88) u116 116) u128 128),(R (R (R Z2888 u88 88) u116 116) u128 128)⟩⟩,⟨⟨Z314,(R Z4296 u20 20),(R Z7267 u104 104),Z314⟩,⟨Z1368,Z5216,Z1368,Z1368⟩,⟨(R u124 Z2274 124),(R (R Z5698 u56 56) u91 91),(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R Z3205 u128 128),(R Z6466 u88 88),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u12 Z567 12),(R Z4476 u91 91),(R Z7516 u116 116),(R u12 Z567 12)⟩,⟨Z1552,(R Z5331 u20 20),Z1552,Z1552⟩,⟨Z2435,Z5958,Z2435,Z2435⟩,⟨Z3496,(R Z6630 u116 116),Z3496,Z3496⟩⟩,⟨⟨Z920,(R Z4678 u56 56),(R Z7741 u104 104),Z920⟩,⟨Z1826,(R Z5448 u91 91),Z1826,Z1826⟩,⟨(R u113 Z2615 113),Z6101,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3724,Z6846,Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4184,(R Z7129 u104 104),(R u65 Z125 65)⟩,⟨Z1174,(R Z5133 u91 91),Z1174,Z1174⟩,⟨(R Z2133 u106 106),(R Z5597 u91 91),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R Z2968 u60 60),Z6278,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z4334,(R Z7332 u88 88),(R u80 (R u72 Z381 72) 80)⟩,⟨(R u124 Z1452 124),Z5241,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u109 Z2313 109),Z5724,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u64 Z3280 64),Z6506,(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4514,(R Z7546 u116 116),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1594 93),(R (R Z5357 u20 20) u91 91),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2503 49),Z5992,(R u49 Z2503 49),(R u49 Z2503 49)⟩,⟨Z3566,Z6676,Z3566,Z3566⟩⟩,⟨⟨(R Z958 u20 20),Z4707,(R Z7776 u116 116),(R Z958 u20 20)⟩,⟨Z1859,Z5471,Z1859,Z1859⟩,⟨Z2731,(R Z6140 u104 104),Z2731,Z2731⟩,⟨Z3794,(R Z6869 u116 116),Z3794,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3861,(R Z6953 u116 116),(R u65 Z26 65)⟩,⟨(R (R Z1041 u88 88) u116 116),Z5068,(R (R Z1041 u88 88) u116 116),(R (R Z1041 u88 88) u116 116)⟩,⟨Z1940,Z5512,Z1940,Z1940⟩,⟨Z2777,(R Z6188 u88 88),Z2777,Z2777⟩⟩,⟨⟨(R u65 Z226 65),Z4220,Z7186,(R u65 Z226 65)⟩,⟨(R Z1304 u91 91),Z5163,(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨Z2214,Z5642,Z2214,Z2214⟩,⟨(R u124 Z3026 124),(R Z6404 u88 88),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R u42 Z478 42),Z4388,(R Z7370 u104 104),(R u42 Z478 42)⟩,⟨(R u93 Z1493 93),Z5268,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 (R u42 Z2334 42) 45),(R Z5784 u56 56),(R u45 (R u42 Z2334 42) 45),(R u45 (R u42 Z2334 42) 45)⟩,⟨Z3373,Z6552,Z3373,Z3373⟩⟩,⟨⟨(R u80 Z755 80),Z4552,(R Z7645 u88 88),(R u80 Z755 80)⟩,⟨Z1735,(R Z5389 u20 20),Z1735,Z1735⟩,⟨(R u49 Z2525 49),Z6035,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3635,(R Z6758 u116 116),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4124,(R Z7016 u116 116),(R u1 Z43 1)⟩,⟨Z1112,Z5091,Z1112,Z1112⟩,⟨(R Z1973 u104 104),Z5537,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2820,(R Z6209 u116 116),Z2820,Z2820⟩⟩,⟨⟨Z281,(R Z4254 u20 20),Z7241,Z281⟩,⟨Z1348,(R Z5197 u20 20),Z1348,Z1348⟩,⟨Z2241,(R (R Z5668 u56 56) u91 91),Z2241,Z2241⟩,⟨Z3105,Z6438,Z3105,Z3105⟩⟩,⟨⟨(R u12 Z520 12),Z4448,Z7499,(R u12 Z520 12)⟩,⟨(R u29 Z1509 29),Z5306,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2394 45),(R Z5858 u56 56),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3456,Z6596,Z3456,Z3456⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4588,(R Z7699 u116 116),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1799,Z5429,Z1799,Z1799⟩,⟨(R u49 Z2577 49),(R Z6072 u104 104),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3694,(R (R Z6823 u88 88) u116 116),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4155,Z7086,(R u1 Z91 1)⟩,⟨Z1152,Z5116,Z1152,Z1152⟩,⟨Z2041,(R Z5577 u56 56),Z2041,Z2041⟩,⟨(R (R (R (R Z2892 u88 88) u104 104) u116 116) u128 128),Z6256,(R (R (R (R Z2892 u88 88) u104 104) u116 116) u128 128),(R (R (R (R Z2892 u88 88) u104 104) u116 116) u128 128)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),(R Z4307 u20 20),Z7285,(R (R Z323 u8 8) u39 39)⟩,⟨Z1380,Z5221,Z1380,Z1380⟩,⟨(R u45 Z2298 45),(R (R Z5704 u56 56) u91 91),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3209,(R Z6474 u88 88),Z3209,Z3209⟩⟩,⟨⟨(R u12 Z574 12),(R Z4491 u91 91),Z7524,(R u12 Z574 12)⟩,⟨(R u29 Z1556 29),(R Z5339 u20 20),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u64 Z2452 64),Z5964,(R u64 Z2452 64),(R u64 Z2452 64)⟩,⟨Z3505,Z6638,Z3505,Z3505⟩⟩,⟨⟨Z924,Z4687,(R Z7746 u104 104),Z924⟩,⟨Z1830,(R Z5453 u91 91),Z1830,Z1830⟩,⟨(R (R Z2649 u56 56) u60 60),Z6113,(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩,⟨Z3738,Z6851,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4190 u20 20),(R Z7145 u104 104),(R u65 Z129 65)⟩,⟨Z1193,Z5138,Z1193,Z1193⟩,⟨(R u42 Z2152 42),Z5603,(R u42 Z2152 42),(R u42 Z2152 42)⟩,⟨(R u124 Z2983 124),Z6288,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨Z406,Z4351,(R Z7345 u104 104),Z406⟩,⟨(R u29 Z1468 29),Z5246,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2317 109),Z5742,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3318,Z6514,Z3318,Z3318⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4520,(R (R Z7570 u88 88) u104 104),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u64 Z1621 64),(R (R Z5362 u20 20) u91 91),(R u64 Z1621 64),(R u64 Z1621 64)⟩,⟨(R u113 Z2508 113),(R Z6000 u104 104),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3574,Z6682,Z3574,Z3574⟩⟩,⟨⟨Z969,(R Z4716 u56 56),Z7789,Z969⟩,⟨(R Z1868 u116 116),(R Z5477 u56 56),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨Z2754,(R Z6148 u116 116),Z2754,Z2754⟩,⟨Z3800,Z6887,Z3800,Z3800⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3821,Z6907,(R u1 Z6 1)⟩,⟨(R Z986 u91 91),Z4731,(R (R Z7803 u104 104) u116 116),(R Z986 u91 91)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5497,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2763,Z6160,Z2763,Z2763⟩⟩,⟨⟨(R u72 Z173 72),Z4204,Z7165,(R u72 Z173 72)⟩,⟨(R Z1199 u88 88),Z5146,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u42 Z2160 42),Z5612,(R u42 Z2160 42),(R u42 Z2160 42)⟩,⟨Z2999,Z6366,Z2999,Z2999⟩⟩,⟨⟨(R u65 Z446 65),Z4362,Z7351,(R u65 Z446 65)⟩,⟨(R u29 Z1477 29),(R Z5253 u91 91),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2322 109),(R Z5749 u56 56),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3326,Z6526,Z3326,Z3326⟩⟩,⟨⟨(R Z694 u16 16),Z4535,(R Z7591 u116 116),(R Z694 u16 16)⟩,⟨(R (R Z1654 u88 88) u128 128),(R Z5371 u20 20),(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u113 Z2513 113),Z6010,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3591,Z6724,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3876,(R Z6986 u116 116),(R u65 Z31 65)⟩,⟨(R u93 Z1070 93),(R (R Z5076 u20 20) u91 91),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1947,(R Z5521 u91 91),Z1947,Z1947⟩,⟨Z2782,Z6194,Z2782,Z2782⟩⟩,⟨⟨Z256,Z4235,(R Z7207 u104 104),Z256⟩,⟨Z1323,Z5182,Z1323,Z1323⟩,⟨Z2224,(R Z5649 u56 56),Z2224,Z2224⟩,⟨Z3042,Z6414,Z3042,Z3042⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z4414,(R Z7377 u116 116),(R (R Z508 u76 76) u106 106)⟩,⟨(R u93 Z1498 93),Z5276,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2339 45),Z5805,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3388,Z6564,Z3388,Z3388⟩⟩,⟨⟨(R u80 (R u72 Z805 72) 80),Z4568,(R (R Z7660 u88 88) u104 104),(R u80 (R u72 Z805 72) 80)⟩,⟨Z1761,(R (R Z5408 u20 20) u56 56),Z1761,Z1761⟩,⟨(R u49 Z2531 49),Z6050,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3645,(R Z6771 u104 104),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4134,Z7040,(R u65 Z65 65)⟩,⟨Z1138,(R Z5098 u56 56),Z1138,Z1138⟩,⟨(R u103 Z2016 103),Z5546,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u103 Z2829 103),Z6216,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u72 Z289 72),(R (R Z4266 u20 20) u91 91),Z7250,(R u72 Z289 72)⟩,⟨Z1354,(R (R Z5204 u20 20) u56 56),Z1354,Z1354⟩,⟨(R u12 Z2249 12),(R (R Z5676 u56 56) u91 91),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6452 u88 88),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z556,Z4462,(R Z7505 u88 88),Z556⟩,⟨(R u93 Z1530 93),(R Z5314 u20 20),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2411 109),Z5868,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3464,(R Z6610 u104 104),Z3464,Z3464⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4604,Z7725,(R u113 (R u65 Z876 65) 113)⟩,⟨Z1819,Z5434,Z1819,Z1819⟩,⟨(R u49 Z2588 49),Z6082,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3712,(R Z6833 u116 116),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4171,Z7091,(R u1 Z102 1)⟩,⟨Z1160,(R Z5123 u56 56),Z1160,Z1160⟩,⟨(R (R (R Z2055 u8 8) u39 39) u56 56),Z5586,(R (R (R Z2055 u8 8) u39 39) u56 56),(R (R (R Z2055 u8 8) u39 39) u56 56)⟩,⟨(R u113 Z2928 113),Z6266,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u103 (R u72 Z333 72) 103),Z4316,(R Z7312 u104 104),(R u103 (R u72 Z333 72) 103)⟩,⟨Z1385,Z5230,Z1385,Z1385⟩,⟨(R u45 Z2304 45),(R Z5713 u56 56),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R Z3259 u128 128),(R Z6486 u88 88),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u12 Z585 12),(R (R Z4498 u56 56) u91 91),Z7534,(R u12 Z585 12)⟩,⟨(R u29 Z1567 29),(R Z5347 u20 20),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2490 49),Z5978,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3540,(R Z6658 u116 116),Z3540,Z3540⟩⟩,⟨⟨Z931,(R Z4694 u56 56),(R Z7757 u116 116),Z931⟩,⟨Z1835,(R Z5460 u56 56),Z1835,Z1835⟩,⟨(R (R (R Z2654 u20 20) u56 56) u60 60),(R Z6124 u88 88),(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R (R Z2654 u20 20) u56 56) u60 60)⟩,⟨Z3760,(R Z6858 u104 104),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3843,Z6946,(R u65 Z19 65)⟩,⟨Z1023,Z5059,(R Z7818 u116 116),Z1023⟩,⟨Z1924,Z5502,Z1924,Z1924⟩,⟨Z2770,Z6172,Z2770,Z2770⟩⟩,⟨⟨Z183,Z4210,Z7177,Z183⟩,⟨(R (R (R Z1227 u8 8) u20 20) u56 56),Z5152,(R (R (R Z1227 u8 8) u20 20) u56 56),(R (R (R Z1227 u8 8) u20 20) u56 56)⟩,⟨Z2197,Z5619,Z2197,Z2197⟩,⟨Z3018,(R Z6371 u104 104),Z3018,Z3018⟩⟩,⟨⟨(R u12 Z460 12),Z4368,(R Z7356 u116 116),(R u12 Z460 12)⟩,⟨(R u93 Z1486 93),Z5258,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2326 109),Z5760,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3337,(R Z6538 u104 104),Z3337,Z3337⟩⟩,⟨⟨(R u80 Z710 80),(R Z4539 u56 56),(R Z7612 u116 116),(R u80 Z710 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5377 u20 20),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2517 113),Z6018,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3614,Z6751,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3881,Z6994,(R u1 Z36 1)⟩,⟨Z1091,(R Z5083 u20 20),Z1091,Z1091⟩,⟨Z1956,(R Z5527 u91 91),Z1956,Z1956⟩,⟨(R (R Z2808 u39 39) u56 56),Z6200,(R (R Z2808 u39 39) u56 56),(R (R Z2808 u39 39) u56 56)⟩⟩,⟨⟨(R Z268 u8 8),(R Z4240 u56 56),(R Z7219 u104 104),(R Z268 u8 8)⟩,⟨Z1330,(R Z5188 u56 56),Z1330,Z1330⟩,⟨Z2234,(R Z5657 u91 91),Z2234,Z2234⟩,⟨(R u124 Z3088 124),Z6424,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨Z512,(R Z4424 u91 91),Z7390,Z512⟩,⟨(R u29 Z1502 29),Z5284,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2363 109),Z5810,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3434,(R Z6578 u116 116),Z3434,Z3434⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),(R Z4574 u56 56),(R (R Z7667 u88 88) u116 116),(R u80 (R u72 Z812 72) 80)⟩,⟨(R Z1786 u39 39),(R (R Z5414 u20 20) u56 56),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2555 113),Z6058,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3671,(R Z6798 u104 104),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4143 u91 91),Z7049,(R u65 Z69 65)⟩,⟨(R Z1144 u88 88),Z5104,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u103 Z2023 103),Z5554,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u103 Z2833 103),Z6238,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z293,(R Z4280 u20 20),(R Z7259 u116 116),Z293⟩,⟨Z1358,Z5209,Z1358,Z1358⟩,⟨(R u42 (R u12 Z2257 12) 42),(R (R Z5694 u56 56) u91 91),(R u42 (R u12 Z2257 12) 42),(R u42 (R u12 Z2257 12) 42)⟩,⟨(R u64 Z3171 64),(R Z6460 u88 88),(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩,⟨⟨(R (R Z562 u76 76) u91 91),(R Z4470 u91 91),(R Z7509 u88 88),(R (R Z562 u76 76) u91 91)⟩,⟨(R u93 Z1534 93),(R (R Z5323 u20 20) u56 56),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z5935,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3489,(R Z6620 u104 104),Z3489,Z3489⟩⟩,⟨⟨(R Z905 u20 20),Z4619,Z7736,(R Z905 u20 20)⟩,⟨Z1823,Z5441,Z1823,Z1823⟩,⟨(R u113 Z2612 113),Z6090,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3718,(R Z6842 u116 116),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4176 u56 56),(R Z7120 u104 104),(R u65 Z116 65)⟩,⟨Z1171,(R Z5128 u91 91),Z1171,Z1171⟩,⟨(R u109 Z2121 109),(R Z5593 u91 91),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u42 Z2956 42),(R Z6272 u116 116),(R u42 Z2956 42),(R u42 Z2956 42)⟩⟩,⟨⟨(R u103 Z342 103),Z4327,Z7322,(R u103 Z342 103)⟩,⟨(R u12 Z1419 12),Z5236,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u45 Z2309 45),Z5720,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u64 Z3267 64),Z6500,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),(R Z4508 u91 91),(R Z7542 u104 104),(R (R u12 Z590 12) u16 16)⟩,⟨(R u93 Z1582 93),(R (R Z5352 u20 20) u91 91),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2497 49),Z5986,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3555,(R Z6666 u116 116),Z3555,Z3555⟩⟩,⟨⟨Z936,Z4703,(R Z7771 u104 104),Z936⟩,⟨Z1846,Z5467,Z1846,Z1846⟩,⟨(R u113 Z2714 113),Z6134,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3773,Z6864,Z3773,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3854,Z6950,(R u65 Z23 65)⟩,⟨(R (R Z1038 u88 88) u116 116),Z5063,Z7844,(R (R Z1038 u88 88) u116 116)⟩,⟨Z1931,(R Z5509 u91 91),Z1931,Z1931⟩,⟨Z2774,(R Z6185 u88 88),Z2774,Z2774⟩⟩,⟨⟨(R u1 Z195 1),Z4215,Z7181,(R u1 Z195 1)⟩,⟨(R u93 Z1286 93),Z5159,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2210,Z5638,Z2210,Z2210⟩,⟨(R Z3022 u60 60),Z6382,(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨(R u42 (R u12 Z472 12) 42),Z4378,(R Z7362 u104 104),(R u42 (R u12 Z472 12) 42)⟩,⟨(R u93 Z1490 93),(R Z5264 u56 56),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2331 45),(R Z5779 u56 56),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3353,(R Z6546 u116 116),Z3353,Z3353⟩⟩,⟨⟨(R Z745 u16 16),Z4548,(R (R Z7637 u88 88) u116 116),(R Z745 u16 16)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5385 u20 20),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2522,Z6030,Z2522,Z2522⟩,⟨Z3619,Z6755,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3892,(R Z7009 u104 104),(R u1 Z40 1)⟩,⟨Z1107,Z5088,Z1107,Z1107⟩,⟨Z1969,Z5532,Z1969,Z1969⟩,⟨Z2817,Z6206,Z2817,Z2817⟩⟩,⟨⟨(R u72 Z275 72),Z4250,(R (R Z7232 u88 88) u116 116),(R u72 Z275 72)⟩,⟨Z1343,(R Z5194 u20 20),Z1343,Z1343⟩,⟨Z2238,(R Z5662 u91 91),Z2238,Z2238⟩,⟨(R u124 (R Z3102 u116 116) 124),Z6432,(R u124 (R Z3102 u116 116) 124),(R u124 (R Z3102 u116 116) 124)⟩⟩,⟨⟨(R u12 Z517 12),Z4430,(R Z7493 u104 104),(R u12 Z517 12)⟩,⟨(R u29 Z1506 29),Z5302,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2383 45),(R Z5853 u56 56),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3452,Z6586,Z3452,Z3452⟩⟩,⟨⟨(R u80 Z819 80),Z4584,Z7690,(R u80 Z819 80)⟩,⟨(R Z1791 u39 39),Z5422,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R Z2574 u116 116),Z6066,(R Z2574 u116 116),(R Z2574 u116 116)⟩,⟨Z3689,Z6811,Z3689,Z3689⟩⟩⟩,⟨⟨⟨Z88,Z4148,(R Z7083 u88 88),Z88⟩,⟨Z1148,Z5113,Z1148,Z1148⟩,⟨(R (R u103 Z2027 103) u104 104),Z5572,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨(R (R (R Z2889 u88 88) u104 104) u116 116),Z6250,(R (R (R Z2889 u88 88) u104 104) u116 116),(R (R (R Z2889 u88 88) u104 104) u116 116)⟩⟩,⟨⟨Z317,(R (R Z4298 u20 20) u56 56),(R Z7272 u116 116),Z317⟩,⟨Z1369,Z5217,Z1369,Z1369⟩,⟨(R u124 Z2276 124),(R Z5700 u91 91),(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R Z3206 u128 128),(R Z6468 u88 88),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u12 Z568 12),(R Z4478 u91 91),Z7518,(R u12 Z568 12)⟩,⟨Z1553,(R Z5334 u20 20),Z1553,Z1553⟩,⟨(R u64 Z2441 64),Z5960,(R u64 Z2441 64),(R u64 Z2441 64)⟩,⟨Z3498,(R Z6632 u116 116),Z3498,Z3498⟩⟩,⟨⟨Z921,(R Z4679 u56 56),(R (R Z7742 u104 104) u116 116),Z921⟩,⟨Z1827,(R Z5449 u91 91),Z1827,Z1827⟩,⟨(R u113 Z2616 113),Z6103,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3733,(R Z6848 u104 104),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4186,Z7130,(R u65 Z126 65)⟩,⟨Z1187,(R (R Z5134 u56 56) u91 91),Z1187,Z1187⟩,⟨(R u42 Z2144 42),Z5598,(R u42 Z2144 42),(R u42 Z2144 42)⟩,⟨(R u124 Z2973 124),Z6280,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z4336,(R (R Z7335 u88 88) u104 104),(R u80 (R u72 Z384 72) 80)⟩,⟨(R u124 Z1454 124),Z5242,(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R u109 Z2314 109),Z5738,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u64 (R (R Z3285 u56 56) u60 60) 64),Z6508,(R u64 (R (R Z3285 u56 56) u60 60) 64),(R u64 (R (R Z3285 u56 56) u60 60) 64)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4515,(R Z7553 u116 116),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1595 93),(R (R Z5358 u20 20) u91 91),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2505 49),Z5994,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3569,Z6678,Z3569,Z3569⟩⟩,⟨⟨(R Z959 u20 20),Z4708,(R Z7782 u116 116),(R Z959 u20 20)⟩,⟨(R (R Z1865 u104 104) u116 116),Z5472,(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨Z2734,Z6142,Z2734,Z2734⟩,⟨Z3795,(R Z6871 u116 116),Z3795,Z3795⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3866,(R Z6963 u104 104),(R u65 Z27 65)⟩,⟨Z1042,(R Z5069 u56 56),Z1042,Z1042⟩,⟨Z1941,Z5516,Z1941,Z1941⟩,⟨Z2778,Z6190,Z2778,Z2778⟩⟩,⟨⟨(R u65 Z232 65),Z4230,Z7202,(R u65 Z232 65)⟩,⟨Z1307,Z5164,Z1307,Z1307⟩,⟨Z2215,(R Z5643 u56 56),Z2215,Z2215⟩,⟨(R u124 Z3028 124),Z6406,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z491,Z4399,(R (R Z7371 u104 104) u116 116),Z491⟩,⟨(R u93 Z1494 93),Z5271,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 (R u42 Z2335 42) 45),(R Z5785 u56 56),(R u45 (R u42 Z2335 42) 45),(R u45 (R u42 Z2335 42) 45)⟩,⟨Z3375,Z6554,Z3375,Z3375⟩⟩,⟨⟨(R u80 Z756 80),Z4553,(R (R Z7646 u88 88) u116 116),(R u80 Z756 80)⟩,⟨Z1750,(R Z5403 u20 20),Z1750,Z1750⟩,⟨(R u49 Z2526 49),Z6036,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3639,Z6762,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4126 u20 20),Z7017,(R u1 Z45 1)⟩,⟨Z1114,Z5092,Z1114,Z1114⟩,⟨(R Z1974 u104 104),(R Z5538 u56 56),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u103 Z2821 103),(R Z6210 u116 116),(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R u72 Z285 72),(R Z4256 u20 20),(R Z7242 u116 116),(R u72 Z285 72)⟩,⟨Z1349,(R Z5198 u20 20),Z1349,Z1349⟩,⟨Z2242,(R Z5670 u91 91),Z2242,Z2242⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6440,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u12 Z522 12),Z4450,(R Z7501 u88 88),(R u12 Z522 12)⟩,⟨(R u29 Z1510 29),(R Z5308 u56 56),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2395 45),(R Z5859 u56 56),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3458,(R Z6602 u104 104),Z3458,Z3458⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4599,(R Z7705 u104 104),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u103 Z1808 103),Z5430,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2578 49),Z6074,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3696,Z6829,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4156,(R Z7087 u104 104),(R u1 Z92 1)⟩,⟨Z1154,Z5117,Z1154,Z1154⟩,⟨(R (R Z2051 u39 39) u56 56),Z5579,(R (R Z2051 u39 39) u56 56),(R (R Z2051 u39 39) u56 56)⟩,⟨Z2893,Z6258,Z2893,Z2893⟩⟩,⟨⟨(R (R Z324 u8 8) u39 39),(R Z4308 u20 20),Z7307,(R (R Z324 u8 8) u39 39)⟩,⟨Z1381,Z5224,Z1381,Z1381⟩,⟨(R u45 Z2299 45),(R Z5707 u91 91),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3211,(R Z6476 u88 88),Z3211,Z3211⟩⟩,⟨⟨(R u12 Z575 12),(R Z4492 u91 91),(R Z7525 u116 116),(R u12 Z575 12)⟩,⟨(R u29 Z1557 29),(R (R Z5340 u20 20) u91 91),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R Z2457 u16 16),Z5966,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3506,Z6640,Z3506,Z3506⟩⟩,⟨⟨Z925,Z4688,(R Z7748 u116 116),Z925⟩,⟨Z1831,Z5454,Z1831,Z1831⟩,⟨(R (R (R Z2650 u20 20) u56 56) u60 60),Z6114,(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R (R Z2650 u20 20) u56 56) u60 60)⟩,⟨Z3741,Z6853,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4194,(R (R Z7146 u104 104) u116 116),(R u65 Z130 65)⟩,⟨(R Z1195 u88 88),Z5139,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u42 Z2156 42),(R Z5604 u56 56),(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨(R u124 Z2985 124),Z6350,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R u1 Z408 1),Z4352,Z7346,(R u1 Z408 1)⟩,⟨(R u29 Z1472 29),(R Z5247 u91 91),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2318 109),(R Z5743 u56 56),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3319,Z6516,Z3319,Z3319⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4530,(R Z7580 u104 104),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u64 Z1624 64),(R Z5363 u20 20),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u113 Z2509 113),Z6002,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3575,Z6683,Z3575,Z3575⟩⟩,⟨⟨Z972,(R Z4719 u56 56),(R (R Z7797 u104 104) u116 116),Z972⟩,⟨(R (R Z1869 u104 104) u116 116),Z5479,(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨(R Z2755 u56 56),Z6150,(R Z2755 u56 56),(R Z2755 u56 56)⟩,⟨Z3811,(R Z6893 u104 104),Z3811,Z3811⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36463 ok36463)
