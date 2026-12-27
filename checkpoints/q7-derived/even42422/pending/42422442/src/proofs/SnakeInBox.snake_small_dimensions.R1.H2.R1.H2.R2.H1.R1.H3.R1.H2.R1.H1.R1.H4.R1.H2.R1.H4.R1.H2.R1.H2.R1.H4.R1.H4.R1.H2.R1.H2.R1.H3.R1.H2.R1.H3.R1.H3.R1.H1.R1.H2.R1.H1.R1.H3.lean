import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s24201 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1135019264605519939) (lf 57349) (lf 57349)) (node (lf 3020201997) (lf 1135024762163740712) (lf 3020201997) (lf 3020201997)) (node (lf 43435743043599) (lf 9003056024455457079316) (lf 43435743043599) (lf 43435743043599)) (lf 9445872513900345131196)) (node (node (lf 1138699) (lf 100067101294636) (lf 1138699) (lf 1138699)) (node (lf 9002857884217955877012) (lf 698136016694919176) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 8120967253) (lf 7231952430489609371686) (lf 8120967253) (lf 8120967253)) (lf 3326231)) (node (node (lf 10537312389) (lf 138552156323916) (lf 10537312389) (lf 10537312389)) (node (lf 2056363) (lf 1044925283906158628) (lf 2056363) (lf 2056363)) (node (lf 1941701) (lf 1153049061915164752) (lf 1941701) (lf 1941701)) (lf 3359055)) (node (node (lf 8191210140077751713934) (lf 7084324430306089467934) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 14295801989) (lf 9002749773083725561864) (lf 14295801989) (lf 14295801989)) (lf 13724936103172250435636) (lf 639011))) (node (node (node (lf 2483101701) (lf 1144052852273938499) (lf 2483101701) (lf 2483101701)) (node (lf 25841409253391) (lf 7896107278036934131756) (lf 25841409253391) (lf 25841409253391)) (node (lf 12396644407632502292552) (lf 9002839852772854530070) (lf 12396644407632502292552) (lf 12396644407632502292552)) (lf 9408965512754617893054)) (node (node (lf 9887797121271134789642) (lf 11677581358) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 135801968418967) (lf 1130537656016338952) (lf 135801968418967) (lf 135801968418967)) (node (lf 1826971) (lf 1153049059096592422) (lf 1826971) (lf 1826971)) (lf 3260709)) (node (node (lf 47832447049751) (lf 139652339056726) (lf 47832447049751) (lf 47832447049751)) (node (lf 12685058221) (lf 1062950677531951160) (lf 12685058221) (lf 12685058221)) (lf 8121032777) (lf 3408225)) (node (node (lf 29140078370853) (lf 7527136360068471586846) (lf 29140078370853) (lf 29140078370853)) (node (lf 7047028805) (lf 1153029265873731592) (lf 7047028805) (lf 7047028805)) (lf 69826975260727) (lf 864776894858919964))) (node (node (node (lf 11074183301) (lf 139648446742556) (lf 11074183301) (lf 11074183301)) (node (lf 368681) (lf 7822320306140008218676) (lf 368681) (lf 368681)) (node (lf 7852433429) (lf 1153055655092715542) (lf 7852433429) (lf 7852433429)) (lf 1157563659344150720)) (node (node (lf 25840603750411) (lf 138550545711156) (lf 25840603750411) (lf 25840603750411)) (node (lf 66524816023605) (lf 738675560569667598) (lf 66524816023605) (lf 66524816023605)) (node (lf 1826911) (lf 9003074058645175894072) (lf 1826911) (lf 1826911)) (lf 3211577)) (node (node (lf 7896026205551422750854) (lf 900805692213231644) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 8523341855) (lf 140750642962500) (lf 8523341855) (lf 8523341855)) (lf 15906480301) (lf 3195253)) (node (node (lf 100617059360903) (lf 900814488306286632) (lf 100617059360903) (lf 100617059360903)) (node (lf 5302231115) (lf 675618014128947214) (lf 5302231115) (lf 5302231115)) (lf 8121147449) (lf 100059182333987))) (node (node (node (lf 10134560903) (lf 11543085096) (lf 10134560903) (lf 10134560903)) (node (lf 64325255864341) (lf 9298113881832055013440) (lf 64325255864341) (lf 64325255864341)) (node (lf 65426781003847) (lf 8560172045895129923620) (lf 65426781003847) (lf 65426781003847)) (lf 3211529)) (node (node (lf 1543675923) (lf 123158187999296) (lf 1543675923) (lf 1543675923)) (node (lf 516157) (lf 738675561106538518) (lf 516157) (lf 516157)) (node (lf 17114587295) (lf 1062963868517138502) (lf 17114587295) (lf 17114587295)) (lf 3260741)) (node (node (lf 1302683) (lf 954848888547295260) (lf 1302683) (lf 1302683)) (node (lf 565315) (lf 140754334580840) (lf 565315) (lf 565315)) (lf 909421) (lf 3383707)) (node (node (lf 7046766629) (lf 109956397858856) (lf 7046766629) (lf 7046766629)) (node (lf 114912724033677) (lf 1153003977911222292) (lf 114912724033677) (lf 114912724033677)) (lf 1153058410315186360) (lf 1135006070465912884)))) (node (node (node (node (lf 548871) (lf 136347495546947) (lf 548871) (lf 548871)) (node (lf 95119232770189) (lf 9371756731943835041836) (lf 95119232770189) (lf 95119232770189)) (node (lf 100949364644900102929465414) (lf 7674584207470803320854) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 2089087)) (node (node (lf 9597722763) (lf 11543363628) (lf 9597722763) (lf 9597722763)) (node (lf 65424767508519) (lf 747682759421771784) (lf 65424767508519) (lf 65424767508519)) (node (lf 1549304248285167688) (lf 8707691956389057855526) (lf 1549304248285167688) (lf 1549304248285167688)) (lf 3473693)) (node (node (lf 14295408773) (lf 15033172046) (lf 14295408773) (lf 14295408773)) (node (lf 4362575917) (lf 1107975678689460260) (lf 4362575917) (lf 4362575917)) (node (lf 1613989) (lf 1153055658985029712) (lf 1613989) (lf 1613989)) (lf 3178841)) (node (node (lf 1581215) (lf 9150359766565317345310) (lf 1581215) (lf 1581215)) (node (lf 98531217821732469624815622) (lf 7674593206973476683784) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 16712114389) (lf 14362001443))) (node (node (node (lf 4630618117) (lf 95667980976156) (lf 4630618117) (lf 4630618117)) (node (lf 131403384938639) (lf 7822338316140471222316) (lf 131403384938639) (lf 131403384938639)) (node (lf 15034097868) (lf 1044917583901933590) (lf 15034097868) (lf 15034097868)) (lf 141304358969569)) (node (node (lf 112711552835723) (lf 136351119769646) (lf 112711552835723) (lf 112711552835723)) (node (lf 9076653869361651925142) (lf 698139315498287116) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1663131) (lf 8560172056890246201400) (lf 1663131) (lf 1663131)) (lf 3227943)) (node (node (lf 10671546515) (lf 138555109113976) (lf 10671546515) (lf 10671546515)) (node (lf 16980091053) (lf 107762541969476) (lf 16980091053) (lf 16980091053)) (lf 16712016073) (lf 3539297)) (node (node (lf 10773132748219717271556) (lf 9298023791147809767454) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 5436416009) (lf 8560226073697495678984) (lf 5436416009) (lf 5436416009)) (lf 140204444672215) (lf 1116978477548462108))) (node (node (node (lf 1105927) (lf 98966650126366) (lf 1105927) (lf 1105927)) (node (lf 1466419) (lf 9298023804341949300790) (lf 1466419) (lf 1466419)) (node (lf 990909030104334484) (lf 747687702794911780) (lf 990909030104334484) (lf 990909030104334484)) (lf 3219847)) (node (node (lf 9961448981879698046982) (lf 12214452278) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 11511308769138242388008) (lf 1062934733740933134) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 6510338079) (lf 1153055657374416952) (lf 6510338079) (lf 6510338079)) (lf 3440955)) (node (node (lf 1237129) (lf 7822194192156302082076) (lf 1237129) (lf 1237129)) (node (lf 12819292335) (lf 129752774836294) (lf 12819292335) (lf 12819292335)) (lf 8523735147) (lf 3424633)) (node (node (lf 2751782949) (lf 1116987273641295912) (lf 2751782949) (lf 2751782949)) (node (lf 13691871370) (lf 7674593210272011567118) (lf 13691871370) (lf 13691871370)) (lf 8121032761) (lf 954857684640038947))) (node (node (node (lf 11208417415) (lf 12885426216) (lf 11208417415) (lf 11208417415)) (node (lf 93091568025196665124454420) (lf 9150539933640156676168) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 122060220809366) (lf 1098968476817080356) (lf 122060220809366) (lf 122060220809366)) (lf 3326217)) (node (node (lf 14161436819) (lf 112163608428616) (lf 14161436819) (lf 14161436819)) (node (lf 1564861) (lf 1130504671606538262) (lf 1564861) (lf 1564861)) (node (lf 17248821471) (lf 1071984262045827142) (lf 17248821471) (lf 17248821471)) (lf 3211591)) (node (node (lf 10478020865789331144716) (lf 9298275991627431346204) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1613893) (lf 1108015258624950299) (lf 1613893) (lf 1613893)) (lf 893033) (lf 3506559)) (node (node (lf 3825541129) (lf 1135017065582231592) (lf 3825541129) (lf 3825541129)) (node (lf 130305886822541) (lf 8707601874500905631764) (lf 130305886822541) (lf 130305886822541)) (lf 1040507) (lf 1135007169977540662)))) (node (node (node (node (lf 1204357) (lf 1117009263874179139) (lf 1204357) (lf 1204357)) (node (lf 1062944631225090188) (lf 7379562415175108132908) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 53331750412365) (lf 747680006213517334) (lf 53331750412365) (lf 53331750412365)) (lf 115457101795695841518534718)) (node (node (lf 13624270987) (lf 136350985551916) (lf 13624270987) (lf 13624270987)) (node (lf 93694038668630720082395158) (lf 85221278531592) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1827037) (lf 1153029267886997542) (lf 1827037) (lf 1827037)) (lf 3408159)) (node (node (lf 117110136348821) (lf 117661971955796) (lf 117110136348821) (lf 117110136348821)) (node (lf 4094074909) (lf 1044926383417786406) (lf 4094074909) (lf 4094074909)) (node (lf 7047274535) (lf 9076897092324469669996) (lf 7047274535) (lf 7047274535)) (lf 3342681)) (node (node (lf 15101075613) (lf 7527055295275178770462) (lf 15101075613) (lf 15101075613)) (node (lf 57729259987013) (lf 7231952413996934955016) (lf 57729259987013) (lf 57729259987013)) (lf 16980549813) (lf 16643981379))) (node (node (node (lf 78582687194285503361908741) (lf 109961632350236) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 1071961176664260750) (lf 9298113870836938735660) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 5839167571) (lf 9076734915458884042774) (lf 5839167571) (lf 5839167571)) (lf 141304224751809)) (node (node (lf 112711552966797) (lf 105565196386356) (lf 112711552966797) (lf 112711552966797)) (node (lf 1515577) (lf 828747552983023628) (lf 1515577) (lf 1515577)) (node (lf 16980386013) (lf 1098979471933358136) (lf 16980386013) (lf 16980386013)) (lf 3162411)) (node (node (lf 12282224791) (lf 6346391615862070296604) (lf 12282224791) (lf 12282224791)) (node (lf 4362592303) (lf 1044942876092203076) (lf 4362592303) (lf 4362592303)) (lf 8389501035) (lf 3178857)) (node (node (lf 12148056197) (lf 1144001175227056158) (lf 12148056197) (lf 12148056197)) (node (lf 128106595131529) (lf 1153051256106614792) (lf 128106595131529) (lf 128106595131529)) (lf 139654621749462) (lf 819741998096760862))) (node (node (node (lf 4764803079) (lf 112160789856286) (lf 4764803079) (lf 4764803079)) (node (lf 12282388627) (lf 7822320312737077985344) (lf 12282388627) (lf 12282388627)) (node (lf 1098999269653250196) (lf 1153012775078117412) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 3326211)) (node (node (lf 96217938911371) (lf 136351656640566) (lf 96217938911371) (lf 96217938911371)) (node (lf 12953526455) (lf 882790749048438804) (lf 12953526455) (lf 12953526455)) (node (lf 8523604047) (lf 8560226106682844512324) (lf 8523604047) (lf 8523604047)) (lf 3408193)) (node (node (lf 1515669) (lf 783712102304301084) (lf 1515669) (lf 1515669)) (node (lf 17114325167) (lf 17180876870) (lf 17114325167) (lf 17114325167)) (lf 7449731119) (lf 3375485)) (node (node (lf 3825541159) (lf 1116991671687872552) (lf 3825541159) (lf 3825541159)) (node (lf 59928820162573) (lf 1153035863346249742) (lf 59928820162573) (lf 59928820162573)) (lf 136905775554745) (lf 95662746656814))) (node (node (node (lf 1188989884648439812) (lf 14227767336) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 103916265447589) (lf 9371909876321398472788) (lf 103916265447589) (lf 103916265447589)) (node (lf 1108007568553951382) (lf 9002947946860493013028) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3326221)) (node (node (lf 29139004465157) (lf 136352864600136) (lf 29139004465157) (lf 29139004465157)) (node (lf 2056381) (lf 1071941933532561430) (lf 2056381) (lf 2056381)) (node (lf 843843) (lf 1108015258624950342) (lf 843843) (lf 843843)) (lf 3342663)) (node (node (lf 10537312397) (lf 864777994169024542) (lf 10537312397) (lf 10537312397)) (node (lf 11953868503918561476612) (lf 1099009161364930670) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 7986913395) (lf 548904)) (node (node (lf 1400875) (lf 1135019264605519912) (lf 1400875) (lf 1400875)) (node (lf 8707854109071898132620) (lf 8560117993903508357140) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 2089211) (lf 105558351306816)))) (node (node (node (node (lf 80273610948740) (lf 1135024762163740739) (lf 80273610948740) (lf 80273610948740)) (node (lf 1433647) (lf 7896071249239915102252) (lf 1433647) (lf 1433647)) (node (lf 6510223439) (lf 828744799506333718) (lf 6510223439) (lf 6510223439)) (lf 9445881521099734106334)) (node (node (lf 24740957888517) (lf 100067235512366) (lf 24740957888517) (lf 24740957888517)) (node (lf 135802505339063) (lf 1062934733338279944) (lf 135802505339063) (lf 135802505339063)) (node (lf 1810587) (lf 8560226090190170095654) (lf 1810587) (lf 1810587)) (lf 3522847)) (node (node (lf 47830836371475) (lf 139652204838996) (lf 47830836371475) (lf 47830836371475)) (node (lf 8389107741) (lf 882806692436803640) (lf 8389107741) (lf 8389107741)) (lf 7986798631) (lf 3490139)) (node (node (lf 319523) (lf 7527082316872943042590) (lf 319523) (lf 319523)) (node (lf 7047028807) (lf 1153022668803866632) (lf 7047028807) (lf 7047028807)) (lf 2023543) (lf 774704902311346204))) (node (node (node (lf 13221568645) (lf 117658213859356) (lf 13221568645) (lf 13221568645)) (node (lf 4362461225) (lf 9298276000423524368428) (lf 4362461225) (lf 4362461225)) (node (lf 1744981) (lf 1153049058022850582) (lf 1744981) (lf 1744981)) (lf 1157564759124410560)) (node (node (lf 918828892453707914) (lf 116560312827956) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 35737953558569) (lf 1044920335097200652) (lf 35737953558569) (lf 35737953558569)) (node (lf 16980353229) (lf 9002947957855609290808) (lf 16980353229) (lf 16980353229)) (lf 3424565)) (node (node (lf 14429905047) (lf 9297870667660967264284) (lf 14429905047) (lf 14429905047)) (node (lf 4228309023) (lf 1098986071620747332) (lf 4228309023) (lf 4228309023)) (lf 7315497005) (lf 3285391)) (node (node (lf 56628003282983) (lf 9150548917749667250206) (lf 56628003282983) (lf 56628003282983)) (node (lf 127556839309448) (lf 7674728317161321299980) (lf 127556839309448) (lf 127556839309448)) (lf 139654554370230) (lf 963857187447791646))) (node (node (node (lf 2617434119) (lf 123155906297886) (lf 2617434119) (lf 2617434119)) (node (lf 64324987412517) (lf 9371846814931498893376) (lf 64324987412517) (lf 64324987412517)) (node (lf 6376054855) (lf 8560118002699601379364) (lf 6376054855) (lf 6376054855)) (lf 3514795)) (node (node (lf 95667109314694) (lf 112163071557696) (lf 95667109314694) (lf 95667109314694)) (node (lf 136902151184565) (lf 1130531059751780372) (lf 136902151184565) (lf 136902151184565)) (node (lf 17114603743) (lf 1153051260133146692) (lf 17114603743) (lf 17114603743)) (lf 3547567)) (node (node (lf 1269787) (lf 9297978754052024352796) (lf 1269787) (lf 1269787)) (node (lf 17248559295) (lf 1062977065811017832) (lf 17248559295) (lf 17248559295)) (lf 1958062) (lf 3473789)) (node (node (lf 57728185999399) (lf 900825483422728232) (lf 57728185999399) (lf 57728185999399)) (node (lf 12249124497688531386380) (lf 6124994653782087483412) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 141303956283625) (lf 864790088998453300))) (node (node (node (lf 1188989886728839172) (lf 16912449576) (lf 1188989886728839172) (lf 1188989886728839172)) (node (lf 6936804533563976614036) (lf 137998775836694) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 6510272585) (lf 1153049058962374692) (lf 6510272585) (lf 6510272585)) (lf 3277077)) (node (node (lf 10537312403) (lf 116561923440716) (lf 10537312403) (lf 10537312403)) (node (lf 1466539) (lf 828752501791981604) (lf 1466539) (lf 1466539)) (node (lf 2007273) (lf 140753998102598) (lf 2007273) (lf 2007273)) (lf 3391821)) (node (node (lf 10551960982613777399830) (lf 1134993975837786142) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 117111478853765) (lf 6789140484234552836104) (lf 117111478853765) (lf 117111478853765)) (lf 68727597867061) (lf 13422362659)) (node (node (lf 11611234443) (lf 963886874261880872) (lf 11611234443) (lf 11611234443)) (node (lf 61028331806791) (lf 1044916484390305812) (lf 61028331806791) (lf 61028331806791)) (lf 1711436586065690684) (lf 1135012667535679552))))) (node (node (node (node (node (lf 90117) (lf 1144026463994478659) (lf 90117) (lf 90117)) (node (lf 7315234853) (lf 1135030259721961512) (lf 7315234853) (lf 7315234853)) (node (lf 61029271330887) (lf 1153049057888632852) (lf 61029271330887) (lf 61029271330887)) (lf 9445872513900345000124)) (node (node (lf 1006739467) (lf 105564659515436) (lf 1006739467) (lf 1006739467)) (node (lf 9002857885867424645268) (lf 698139315229851656) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 8120967241) (lf 828753595599355942) (lf 8120967241) (lf 8120967241)) (lf 3375389)) (node (node (lf 12147990677) (lf 139651667968076) (lf 12147990677) (lf 12147990677)) (node (lf 9224227824150015983770) (lf 1062939682415673380) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1941669) (lf 9076861048134287851600) (lf 1941669) (lf 1941669)) (lf 3457359)) (node (node (lf 1302685) (lf 7527046288075924013086) (lf 1302685) (lf 1302685)) (node (lf 954875284611965060) (lf 1153011673687425032) (lf 954875284611965060) (lf 954875284611965060)) (lf 16980582645) (lf 639043))) (node (node (node (lf 4630585349) (lf 86871887822876) (lf 4630585349) (lf 4630585349)) (node (lf 61026049810447) (lf 9298059827641410191404) (lf 61026049810447) (lf 61026049810447)) (node (lf 123709085556937) (lf 1153022669743390742) (lf 123709085556937) (lf 123709085556937)) (lf 141304359002361)) (node (node (lf 9887797121271134789636) (lf 116559910174766) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 135801968320663) (lf 1107970729612066824) (lf 135801968320663) (lf 135801968320663)) (node (lf 1728715) (lf 9076861025044543668262) (lf 1728715) (lf 1728715)) (lf 3309861)) (node (node (lf 10256777031044682629126) (lf 136354475212896) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12685058205) (lf 1071957876786708536) (lf 12685058205) (lf 12685058205)) (lf 8121032745) (lf 3473761)) (node (node (lf 88253503491431971867082756) (lf 864777995108745246) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4899512329) (lf 936823494653034504) (lf 4899512329) (lf 4899512329)) (lf 69826975162423) (lf 85767142006812))) (node (node (node (lf 13221666949) (lf 10603528222) (lf 13221666949) (lf 13221666949)) (node (lf 532525) (lf 9150539922645040398388) (lf 532525) (lf 532525)) (node (lf 64327135043605) (lf 1153056754604359702) (lf 64327135043605) (lf 64327135043605)) (lf 3162371)) (node (node (lf 43432789794827) (lf 139650057355316) (lf 43432789794827) (lf 43432789794827)) (node (lf 66524279119913) (lf 882790748645785614) (lf 66524279119913) (lf 66524279119913)) (node (lf 6510338135) (lf 9076861034940148318264) (lf 6510338135) (lf 6510338135)) (lf 3277113)) (node (node (lf 1237141) (lf 1116978477548240924) (lf 1237141) (lf 1237141)) (node (lf 12953575607) (lf 114359611818054) (lf 12953575607) (lf 12953575607)) (lf 139104127393965) (lf 3277173)) (node (node (lf 12215238823) (lf 918828887084204072) (lf 12215238823) (lf 12215238823)) (node (lf 5302214667) (lf 9076473702282449567758) (lf 5302214667) (lf 5302214667)) (lf 8121131113) (lf 105557411561507))) (node (node (node (lf 11208302727) (lf 11677319208) (lf 11208302727) (lf 11208302727)) (node (lf 64324987297813) (lf 9371900858127027437632) (lf 64324987297813) (lf 64324987297813)) (node (lf 47834326425623) (lf 1153029267752779812) (lf 47834326425623) (lf 47834326425623)) (lf 3227913)) (node (node (lf 14161191059) (lf 136352327729216) (lf 14161191059) (lf 14161191059)) (node (lf 499739) (lf 747682760361295894) (lf 499739) (lf 499739)) (node (lf 1843297) (lf 1071971067906097222) (lf 1843297) (lf 1843297)) (lf 3293509)) (node (node (lf 1269907) (lf 1116978477548552220) (lf 1269907) (lf 1269907)) (node (lf 581699) (lf 1071986464089030764) (lf 581699) (lf 581699)) (lf 909417) (lf 3408255)) (node (node (lf 31338833158153) (lf 954873077803057192) (lf 31338833158153) (lf 31338833158153)) (node (lf 121510062301325) (lf 738671707447132180) (lf 121510062301325) (lf 121510062301325)) (lf 1153058410180968632) (lf 1144013269854871604)))) (node (node (node (node (lf 77978150488493595035746308) (lf 138546787237955) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 130303739076749) (lf 7084369473998944649260) (lf 130303739076749) (lf 130303739076749)) (node (lf 100948774286038799349235726) (lf 8560027923010472411158) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 14093884496544902529118)) (node (node (lf 11476770955) (lf 116559775957036) (lf 11476770955) (lf 11476770955)) (node (lf 65424767508503) (lf 828747552714588168) (lf 65424767508503) (lf 65424767508503)) (node (lf 1549304248956272712) (lf 9002839861568947552294) (lf 1549304248956272712) (lf 1549304248956272712)) (lf 3490077)) (node (node (lf 14295670933) (lf 16643981390) (lf 14295670933) (lf 14295670933)) (node (lf 4362575901) (lf 140748495478820) (lf 4362575901) (lf 4362575901)) (node (lf 7449944167) (lf 9076861061328427384936) (lf 7449944167) (lf 7449944167)) (lf 3211609)) (node (node (lf 1843359) (lf 9297933719155262193694) (lf 1843359) (lf 1843359)) (node (lf 1646665) (lf 8560036922513145774088) (lf 1646665) (lf 1646665)) (lf 16712114357) (lf 14362001475))) (node (node (node (lf 2483200005) (lf 98966515908636) (lf 2483200005) (lf 2483200005)) (node (lf 855780147877691534) (lf 9371864818334892130348) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 15034097864) (lf 1098960780235685910) (lf 15034097864) (lf 15034097864)) (lf 141304358969537)) (node (node (lf 95118293049477) (lf 138550143057966) (lf 95118293049477) (lf 95118293049477)) (node (lf 9076626847213796245654) (lf 698140415009931276) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9224371956932425629850) (lf 1153029269094957112) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3260711)) (node (node (lf 12282159251) (lf 139654620758136) (lf 12282159251) (lf 12282159251)) (node (lf 16980091037) (lf 107760394485828) (lf 16980091037) (lf 16980091037)) (lf 16644907208) (lf 3162467)) (node (node (lf 10773132750418740527108) (lf 9371810767442782191646) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 7047028745) (lf 1153035862943596552) (lf 7047028745) (lf 7047028745)) (lf 140204444672183) (lf 1134992876326379548))) (node (node (node (lf 1006706695) (lf 100066161770526) (lf 1006706695) (lf 1006706695)) (node (lf 3691421747) (lf 9298113876334496874550) (lf 3691421747) (lf 3691421747)) (node (lf 1098999269653364884) (lf 7674593222366639472676) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 3227907)) (node (node (lf 9961593105863866925062) (lf 116560447045686) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 106115288719541) (lf 1130485979774369812) (lf 106115288719541) (lf 106115288719541)) (node (lf 6376054863) (lf 936856480001867844) (lf 6376054863) (lf 6376054863)) (lf 3522875)) (node (node (lf 1515671) (lf 7895981168451274506268) (lf 1515671) (lf 1515671)) (node (lf 12819292319) (lf 138004547862598) (lf 12819292319) (lf 12819292319)) (lf 8523735143) (lf 3449251)) (node (node (lf 31338833174565) (lf 900818886352863272) (lf 31338833174565) (lf 31338833174565)) (node (lf 1679437) (lf 1153012773601722382) (lf 1679437) (lf 1679437)) (lf 13872496543863466164280) (lf 963864884029186092))) (node (node (node (lf 747680011046158471) (lf 13422362664) (lf 747680011046158471) (lf 747680011046158471)) (node (lf 93091568025198314593222676) (lf 9298113886230101524552) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1108007568553951382) (lf 140748494782500) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3178765)) (node (node (lf 7748434236364146507923) (lf 13422411848) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1548467) (lf 1130511268676403222) (lf 1548467) (lf 1548467)) (node (lf 17248821457) (lf 1099005860212703302) (lf 17248821457) (lf 17248821457)) (lf 3227975)) (node (node (lf 1279038238836817932) (lf 9372080982320913285148) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 11953868503918762827842) (lf 1108015261108060268) (lf 11953868503918762827842) (lf 11953868503918762827842)) (lf 893009) (lf 3539327)) (node (node (lf 7046897705) (lf 954875276826345512) (lf 7046897705) (lf 7046897705)) (node (lf 8707854109071898132676) (lf 747678906701889556) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 1007731) (lf 900825483422728227)))) (node (node (node (node (lf 1138823) (lf 1135023662652096579) (lf 1138823) (lf 1138823)) (node (lf 1062952877763674252) (lf 7527136367765052981292) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 5436465229) (lf 7674593214670058078230) (lf 5436465229) (lf 5436465229)) (lf 141304358953199)) (node (node (lf 7453250302387237781643) (lf 138550008840236) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 93696104730989123407855654) (lf 936833943771676680) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1810643) (lf 1044926379994955814) (lf 1810643) (lf 1810643)) (lf 3440927)) (node (node (lf 117110136283269) (lf 123159530176596) (lf 117110136283269) (lf 117110136283269)) (node (lf 8389107765) (lf 1130531060959739942) (lf 8389107765) (lf 8389107765)) (node (lf 7449927751) (lf 1153055660864077932) (lf 7449927751) (lf 7449927751)) (lf 3359067)) (node (node (lf 1843393) (lf 9297942726354516951070) (lf 1843393) (lf 1843393)) (node (lf 40136939708425) (lf 7674674271766769500168) (lf 40136939708425) (lf 40136939708425)) (lf 139104664330421) (lf 16912449603))) (node (node (node (lf 9463472261) (lf 112160655638556) (lf 9463472261) (lf 9463472261)) (node (lf 1071961176664227982) (lf 9371900847131911159852) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14430150867) (lf 1153035863883120662) (lf 14430150867) (lf 14430150867)) (lf 141304224555201)) (node (node (lf 774704907278172292) (lf 109963242962996) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 35737953558581) (lf 882790748511567884) (lf 35737953558581) (lf 35737953558581)) (node (lf 14832804045) (lf 1107986671322316856) (lf 14832804045) (lf 14832804045)) (lf 3244331)) (node (node (lf 14429708439) (lf 6420178592157042720796) (lf 14429708439) (lf 14429708439)) (node (lf 4362592287) (lf 1130531062973005892) (lf 4362592287) (lf 4362592287)) (lf 68726792478797) (lf 3211625)) (node (node (lf 98967590576260) (lf 7896161313535881281566) (lf 98967590576260) (lf 98967590576260)) (node (lf 128107132035209) (lf 1153055654153191432) (lf 128107132035209) (lf 128107132035209)) (lf 139654621749430) (lf 864777994370547742))) (node (node (node (lf 1543626759) (lf 10603839518) (lf 1543626759) (lf 1543626759)) (node (lf 100067639189650) (lf 7896107289032050409536) (lf 100067639189650) (lf 100067639189650)) (node (lf 1761367) (lf 7231952429390097743908) (lf 1761367) (lf 1761367)) (lf 3375365)) (node (node (lf 96217938911367) (lf 138550679928886) (lf 96217938911367) (lf 96217938911367)) (node (lf 136902151184567) (lf 1130511268542185492) (lf 136902151184567) (lf 136902151184567)) (node (lf 6375989279) (lf 1153035866970128452) (lf 6375989279) (lf 6375989279)) (lf 3440961)) (node (node (lf 12416360585) (lf 7822203199355556839452) (lf 12416360585) (lf 12416360585)) (node (lf 17114325151) (lf 1130531063778312272) (lf 17114325151) (lf 17114325151)) (lf 69826438291535) (lf 3391869)) (node (node (lf 2751782921) (lf 900819985864507432) (lf 2751782921) (lf 2751782921)) (node (lf 59928551661581) (lf 9076861011850404134926) (lf 59928551661581) (lf 59928551661581)) (lf 141303956300009) (lf 1116988373153112110))) (node (node (node (lf 9740205152082650513412) (lf 14362001448) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 101716973625493) (lf 9372062998708729348180) (lf 101716973625493) (lf 101716973625493)) (node (lf 6510272597) (lf 9076734923155465437220) (lf 6510272597) (lf 6510272597)) (lf 3162383)) (node (node (lf 46731190509573) (lf 138551887888456) (lf 46731190509573) (lf 46731190509573)) (node (lf 1564851) (lf 1130537656955863062) (lf 1564851) (lf 1564851)) (node (lf 843811) (lf 140753326932038) (lf 843811) (lf 843811)) (lf 3244363)) (node (node (lf 103914386137229) (lf 918821190502776862) (lf 103914386137229) (lf 103914386137229)) (node (lf 117111747322053) (lf 1108019659154571380) (lf 117111747322053) (lf 117111747322053)) (lf 2007157) (lf 11543273516)) (node (node (lf 3154485291) (lf 1144026463994478632) (lf 3154485291) (lf 3154485291)) (node (lf 8707854107422429315212) (lf 9002839851673342902292) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 2072701) (lf 954868679756505152)))) (node (node (node (node (lf 1089541) (lf 1144031961552699459) (lf 1089541) (lf 1089541)) (node (lf 3154436111) (lf 8265006130714777223212) (lf 3154436111) (lf 3154436111)) (node (lf 5436448841) (lf 7674674279463350894614) (lf 5436448841) (lf 5436448841)) (lf 9445881521099734106302)) (node (node (lf 42333143932933) (lf 105564793733166) (lf 42333143932933) (lf 42333143932933)) (node (lf 101717107859607) (lf 1130533257969762312) (lf 101717107859607) (lf 101717107859607)) (node (lf 1827027) (lf 8781587019075087368230) (lf 1827027) (lf 1827027)) (lf 3178789)) (node (node (lf 47832446984211) (lf 123159664394326) (lf 47832446984211) (lf 47832446984211)) (node (lf 12953559221) (lf 1130511270958104632) (lf 12953559221) (lf 12953559221)) (lf 6912794663) (lf 3539291)) (node (node (lf 352291) (lf 7896017198347805163550) (lf 352291) (lf 352291)) (node (lf 4899528713) (lf 882780298453483528) (lf 4899528713) (lf 4899528713)) (lf 69827109511255) (lf 783712101566103580))) (node (node (node (lf 10000375941) (lf 123155772080156) (lf 10000375941) (lf 10000375941)) (node (lf 385065) (lf 7896107279136445759534) (lf 385065) (lf 385065)) (node (lf 46734814781461) (lf 9076861016248450646038) (lf 46734814781461) (lf 46734814781461)) (lf 9482770506747171569856)) (node (node (lf 7527046286980775231620) (lf 117659824472116) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 66524816023607) (lf 1062934733606715404) (lf 66524816023607) (lf 66524816023607)) (node (lf 14832738461) (lf 1153035866164822072) (lf 14832738461) (lf 14832738461)) (lf 3408183)) (node (node (lf 118208171532435) (lf 774704900767809564) (lf 118208171532435) (lf 118208171532435)) (node (lf 8523341879) (lf 1130537660042870852) (lf 8523341879) (lf 8523341879)) (lf 68726792233005) (lf 3375473)) (node (node (lf 56628540153895) (lf 9298275992726942973982) (lf 56628540153895) (lf 56628540153895)) (node (lf 127557309112456) (lf 1044912086343794700) (lf 127557309112456) (lf 127557309112456)) (lf 2039929) (lf 1116979577060089886))) (node (node (node (lf 4764917767) (lf 136350046027806) (lf 4764917767) (lf 4764917767)) (node (lf 64324987412501) (lf 954868679756595264) (lf 64324987412501) (lf 64324987412501)) (node (lf 7986667591) (lf 9002839860469435924516) (lf 7986667591) (lf 7986667591)) (lf 3547567)) (node (node (lf 95668115988618) (lf 12885540928) (lf 95668115988618) (lf 95668115988618)) (node (lf 16711622837) (lf 1062934734143586324) (lf 16711622837) (lf 16711622837)) (node (lf 15101321375) (lf 1153055658179723332) (lf 15101321375) (lf 15101321375)) (lf 3178821)) (node (node (lf 237595) (lf 7379562406379015110684) (lf 237595) (lf 237595)) (node (lf 17248559293) (lf 1071984265065775208) (lf 17248559293) (lf 17248559293)) (lf 17047609518) (lf 3506557)) (node (node (lf 57727112241161) (lf 105558351282216) (lf 57727112241161) (lf 57727112241161)) (node (lf 130306155323595) (lf 675621312663830548) (lf 130306155323595) (lf 130306155323595)) (lf 141303956185273) (lf 918833285130903604))) (node (node (node (lf 13490004103) (lf 17046683688) (lf 13490004103) (lf 13490004103)) (node (lf 9002857885867424759972) (lf 90170356359204) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 8120967255) (lf 9076861023945032040484) (lf 8120967255) (lf 8120967255)) (lf 3162391)) (node (node (lf 12147925139) (lf 117661435084876) (lf 12147925139) (lf 12147925139)) (node (lf 1466523) (lf 882795697320525860) (lf 1466523) (lf 1466523)) (node (lf 1908933) (lf 8707908152260916215888) (lf 1908933) (lf 1908933)) (lf 3457357)) (node (node (lf 10551960982613777399822) (lf 1144001175226744862) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 13490495621) (lf 7231862342004387381256) (lf 13490495621) (lf 13490495621)) (lf 66528305913909) (lf 13422362691)) (node (node (lf 11745452171) (lf 1117009263874179112) (lf 11745452171) (lf 11745452171)) (node (lf 44535523106831) (lf 1098959680724058132) (lf 44535523106831) (lf 44535523106831)) (lf 141304224719085) (lf 1144019866924638272))))) (node (node (node (node (node (lf 155653) (lf 116553870327875) (lf 155653) (lf 155653)) (node (lf 7315234829) (lf 1144052852273938472) (lf 7315234829) (lf 7315234829)) (node (lf 52232104501263) (lf 9076861015148939018260) (lf 52232104501263) (lf 52232104501263)) (lf 9445872513899808129212)) (node (node (lf 2885787659) (lf 109962706092076) (lf 2885787659) (lf 2885787659)) (node (lf 1499191) (lf 698140414741495816) (lf 1499191) (lf 1499191)) (node (lf 12691900407449786155080) (lf 7674674288259443916838) (lf 12691900407449786155080) (lf 12691900407449786155080)) (lf 3391773)) (node (node (lf 14295474325) (lf 14227767374) (lf 14295474325) (lf 14295474325)) (node (lf 1548349) (lf 1071946881670430756) (lf 1548349) (lf 1548349)) (node (lf 2007237) (lf 1153051260938453072) (lf 2007237) (lf 2007237)) (lf 3490127)) (node (node (lf 12953313437) (lf 774706002561171486) (lf 12953313437) (lf 12953313437)) (node (lf 98530627489893313900199942) (lf 6789149491433807593480) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 139104933028053) (lf 14227767331))) (node (node (node (lf 1409392645) (lf 10469310492) (lf 1409392645) (lf 1409392645)) (node (lf 96218744414351) (lf 9371846803936382615596) (lf 96218744414351) (lf 96218744414351)) (node (lf 123159329734856) (lf 1153029266813255702) (lf 123159329734856) (lf 123159329734856)) (lf 141304359002337)) (node (node (lf 95118293049483) (lf 117659421818926) (lf 95118293049483) (lf 95118293049483)) (node (lf 7010591510958326464662) (lf 140747891343368) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 2056403) (lf 1153052357631524902) (lf 2056403) (lf 2056403)) (lf 3162407)) (node (node (lf 10256777044238822162438) (lf 138553498501216) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 16980091061) (lf 1130537659237564472) (lf 16980091061) (lf 16980091061)) (lf 66527500509225) (lf 3490145)) (node (node (lf 10773132750418941878306) (lf 7822284265248361283614) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 57729259970569) (lf 1044909887320539144) (lf 57729259970569) (lf 57729259970569)) (lf 69826975031351) (lf 954848888547205148))) (node (node (node (lf 13221798021) (lf 94568603549726) (lf 13221798021) (lf 13221798021)) (node (lf 532521) (lf 7379562420672666271798) (lf 532521) (lf 532521)) (node (lf 134704470204565) (lf 6789149506826970382372) (lf 134704470204565) (lf 134704470204565)) (lf 3187075)) (node (node (lf 43432789794823) (lf 105565330604086) (lf 43432789794823) (lf 43432789794823)) (node (lf 66524816023593) (lf 85221681184782) (lf 66524816023593) (lf 66524816023593)) (node (lf 6510338127) (lf 1153051259327840312) (lf 6510338127) (lf 6510338127)) (lf 3359035)) (node (node (lf 10134659209) (lf 7084324429206577840156) (lf 10134659209) (lf 10134659209)) (node (lf 12953575599) (lf 127553751547974) (lf 12953575599) (lf 12953575599)) (lf 138554371571884) (lf 3252619)) (node (node (lf 11678310534) (lf 954857684640038952) (lf 11678310534) (lf 11678310534)) (node (lf 99740291179273090748661770) (lf 1153003977508569102) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 66528306077753) (lf 116553870016547))) (node (node (node (lf 10134610055) (lf 12080021544) (lf 10134610055) (lf 10134610055)) (node (lf 93089501971846011145191444) (lf 9298122889031309770816) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 65426780905495) (lf 936838887815823396) (lf 65426780905495) (lf 65426780905495)) (lf 3260681)) (node (node (lf 12013723795) (lf 138551351017536) (lf 12013723795) (lf 12013723795)) (node (lf 516147) (lf 1130494776001740822) (lf 516147) (lf 516147)) (node (lf 193520556818512) (lf 1107999865461932102) (lf 193520556818512) (lf 193520556818512)) (lf 3342661)) (node (node (lf 1269899) (lf 1134992876326469660) (lf 1269899) (lf 1269899)) (node (lf 614467) (lf 1130534364192292972) (lf 614467) (lf 614467)) (lf 909393) (lf 3441023)) (node (node (lf 57728185999397) (lf 963880277192015912) (lf 57728185999397) (lf 57728185999397)) (node (lf 130306155323533) (lf 7674584206371291693076) (lf 130306155323533) (lf 130306155323533)) (lf 2056315) (lf 918834384642531382)))) (node (node (node (node (lf 1106053) (lf 139646433083459) (lf 1106053) (lf 1106053)) (node (lf 846771849111306380) (lf 7379517379178834346028) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 100949364644900102929465358) (lf 8707601875600417259542) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 14093884496544902398014)) (node (node (lf 13624254603) (lf 117659287601196) (lf 13624254603) (lf 13624254603)) (node (lf 65424633258007) (lf 882790748243132424) (lf 65424633258007) (lf 65424633258007)) (node (lf 1549304248956256328) (lf 1153022670817132582) (lf 1549304248956256328) (lf 1549304248956256328)) (lf 3522845)) (node (node (lf 99516339626117) (lf 16912449614) (lf 99516339626117) (lf 99516339626117)) (node (lf 8389140541) (lf 1130511269750145062) (lf 8389140541) (lf 8389140541)) (node (lf 7986815079) (lf 1153055660595642472) (lf 7986815079) (lf 7986815079)) (lf 3277145)) (node (node (lf 1581213) (lf 9371720695450234617886) (lf 1581213) (lf 1581213)) (node (lf 44535120453701) (lf 9002758780282980319240) (lf 44535120453701) (lf 44535120453701)) (lf 136905641074869) (lf 15033172003))) (node (node (node (lf 4630683653) (lf 100066027552796) (lf 4630683653) (lf 4630683653)) (node (lf 1071961176664260774) (lf 1144008871808450604) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 123159329734856) (lf 140747555258390) (lf 123159329734856) (lf 123159329734856)) (lf 141304358772929)) (node (node (lf 112710479093893) (lf 139649654702126) (lf 112710479093893) (lf 112710479093893)) (node (lf 9076653869361651826838) (lf 738675560435449868) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101305045) (lf 1044936275599605816) (lf 15101305045) (lf 15101305045)) (lf 3309863)) (node (node (lf 14429642899) (lf 139654889193596) (lf 14429642899) (lf 14429642899)) (node (lf 9298023808193998979228) (lf 138001863196740) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 7449976939) (lf 3228003)) (node (node (lf 99517413499013) (lf 900806792127774750) (lf 99517413499013) (lf 99517413499013)) (node (lf 128107132035269) (lf 1153049057083326472) (lf 128107132035269) (lf 128107132035269)) (lf 136905775308983) (lf 1144000075715338268))) (node (node (node (lf 1543577607) (lf 105563719991326) (lf 1543577607) (lf 1543577607)) (node (lf 12282405043) (lf 7527172407557188288576) (lf 12282405043) (lf 12282405043)) (node (lf 1098995421161226388) (lf 8560036937906308562980) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3260675)) (node (node (lf 9961593105864873598986) (lf 117659958689846) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 12416639157) (lf 738675560972320788) (lf 12416639157) (lf 12416639157)) (node (lf 8523604055) (lf 1044942872669372484) (lf 8523604055) (lf 8523604055)) (lf 3350935)) (node (node (lf 12416376969) (lf 9371720694350722990108) (lf 12416376969) (lf 12416376969)) (node (lf 17114325175) (lf 130852286480454) (lf 17114325175) (lf 17114325175)) (lf 8523735119) (lf 3187075)) (node (node (lf 22542605918217) (lf 918833285130780712) (lf 22542605918217) (lf 22542605918217)) (node (lf 59928820162629) (lf 1107963581578133518) (lf 59928820162629) (lf 59928820162629)) (lf 141303956300021) (lf 1116987273641484332))) (node (node (node (lf 1122313) (lf 13690830888) (lf 1122313) (lf 1122313)) (node (lf 101716973740197) (lf 9150548947436481200212) (lf 101716973740197) (lf 101716973740197)) (node (lf 135254360342678) (lf 8560226089090658467876) (lf 135254360342678) (lf 135254360342678)) (lf 3195149)) (node (node (lf 1220629) (lf 116561655005256) (lf 1220629) (lf 1220629)) (node (lf 1548459) (lf 1130531059885998102) (lf 1548459) (lf 1548459)) (node (lf 1153045214564942032) (lf 1108013059601662022) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3260743)) (node (node (lf 1279055281468424212) (lf 774706000279437342) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 11953832472922519257092) (lf 1108015258960576620) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 860241) (lf 10603749406)) (node (node (lf 7046766601) (lf 963882476215304232) (lf 7046766601) (lf 7046766601)) (node (lf 8117504253868195217548) (lf 8560036929110215540756) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 1007723) (lf 900825483422752832)))) (node (node (node (node (lf 1204359) (lf 1144030862041055299) (lf 1204359) (lf 1204359)) (node (lf 8707709974640019669132) (lf 864785691690139692) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 53331750412361) (lf 8560036930209727168534) (lf 53331750412361) (lf 53331750412361)) (lf 141304358953151)) (node (node (lf 1155085) (lf 139649520484396) (lf 1155085) (lf 1155085)) (node (lf 93696104730989123407855638) (lf 1044920334828765192) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1810635) (lf 1098969576328708134) (lf 1810635) (lf 1810635)) (lf 3473695)) (node (node (lf 7822230220957683957892) (lf 136353669906516) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4094009373) (lf 1062940781927301158) (lf 4094009373) (lf 4094009373)) (node (lf 7449927719) (lf 1153056760375722092) (lf 7449927719) (lf 7449927719)) (lf 3391835)) (node (node (lf 123158188507292) (lf 9371729702649489375262) (lf 123158188507292) (lf 123158188507292)) (node (lf 5436416071) (lf 8560117987306438590472) (lf 5436416071) (lf 5436416071)) (lf 16443416757) (lf 17046683715))) (node (node (node (lf 10000343173) (lf 10469621788) (lf 10000343173) (lf 10000343173)) (node (lf 4362461229) (lf 9150548925446248644652) (lf 4362461229) (lf 4362461229)) (node (lf 14295916691) (lf 9003056025554968707094) (lf 14295916691) (lf 14295916691)) (lf 141303956119745)) (node (node (lf 918820095354028164) (lf 112162266251316) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 31339772813353) (lf 85221546967052) (lf 31339772813353) (lf 31339772813353)) (node (lf 16980353237) (lf 140749836959800) (lf 16980353237) (lf 16980353237)) (lf 3309867)) (node (node (lf 12282159239) (lf 7084261378811794538524) (lf 12282159239) (lf 12282159239)) (node (lf 8523358271) (lf 1062957274601717828) (lf 8523358271) (lf 8523358271)) (lf 8389501005) (lf 3260777)) (node (node (lf 1368103) (lf 9150539910550412492830) (lf 1368103) (lf 1368103)) (node (lf 127557309112516) (lf 8707601870102859120652) (lf 127557309112516) (lf 127557309112516)) (lf 1144050661371592886) (lf 86866653634590))) (node (node (node (lf 2617368583) (lf 116558836432926) (lf 2617368583) (lf 2617368583)) (node (lf 1482805) (lf 8265042170506912530496) (lf 1482805) (lf 1482805)) (node (lf 5839151175) (lf 828752496087728164) (lf 5839151175) (lf 5839151175)) (lf 3449251)) (node (node (lf 783713206178758790) (lf 139650191573046) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 16711622839) (lf 85222083837972) (lf 16711622839) (lf 16711622839)) (node (lf 8523603999) (lf 1153049061109858372) (lf 8523603999) (lf 8523603999)) (lf 3506497)) (node (node (lf 1515657) (lf 9371729701549977747484) (lf 1515657) (lf 1515657)) (node (lf 1581121) (lf 1062963871671484496) (lf 1581121) (lf 1581121)) (lf 69826438094895) (lf 3416479)) (node (node (lf 7046766631) (lf 954863182198259752) (lf 7046766631) (lf 7046766631)) (node (lf 12249124497688531386436) (lf 1153052356020912142) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 141303956299961) (lf 1135002771931029550))) (node (node (node (lf 9740205152082650513412) (lf 15033172008) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 134702591025301) (lf 9372062999808240975958) (lf 134702591025301) (lf 134702591025301)) (node (lf 5839167561) (lf 1153035864822644772) (lf 5839167561) (lf 5839167561)) (lf 3244303)) (node (node (lf 46732801187861) (lf 139651399532616) (lf 46732801187861) (lf 46732801187861)) (node (lf 1564843) (lf 1130538756467507222) (lf 1564843) (lf 1564843)) (node (lf 13060808272824844697634) (lf 1108019656671526982) (lf 13060808272824844697634) (lf 13060808272824844697634)) (lf 3342667)) (node (node (lf 8117414155484147122316) (lf 954849988058611742) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 13758963909) (lf 140753864188020) (lf 13758963909) (lf 13758963909)) (lf 68727329415221) (lf 12885426211)) (node (node (lf 90068884478223274941366282) (lf 116553870327848) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8707854109071898083468) (lf 1153022669609173012) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 14020088513050675347516) (lf 963875879145463872)))) (node (node (node (node (lf 872488965) (lf 1135043453861691459) (lf 872488965) (lf 872488965)) (node (lf 7449468967) (lf 9371810775139363586092) (lf 7449468967) (lf 7449468967)) (node (lf 6510223437) (lf 8560117995003019984918) (lf 6510223437) (lf 6510223437)) (lf 9445881521099733975230)) (node (node (lf 42334217805837) (lf 109962840309806) (lf 42334217805837) (lf 42334217805837)) (node (lf 135802102669479) (lf 1071941932593037320) (lf 135802102669479) (lf 135802102669479)) (node (lf 1827019) (lf 8781695105466144456742) (lf 1827019) (lf 1827019)) (lf 3195173)) (node (node (lf 30238650327047) (lf 136353804124246) (lf 30238650327047) (lf 30238650327047)) (node (lf 12953559213) (lf 101165472202808) (lf 12953559213) (lf 12953559213)) (lf 108203214782563847118569510) (lf 3318163)) (node (node (lf 417827) (lf 9150404802561591132190) (lf 417827) (lf 417827)) (node (lf 57729259986953) (lf 7674728314962298044424) (lf 57729259986953) (lf 57729259986953)) (lf 69827109511223) (lf 810733699330375708))) (node (node (node (lf 11074117765) (lf 136349911810076) (lf 11074117765) (lf 11074117765)) (node (lf 532527) (lf 7822239241346715402292) (lf 532527) (lf 532527)) (node (lf 7852433477) (lf 1153052356557783062) (lf 7852433477) (lf 7852433477)) (lf 1157564759124213952)) (node (node (lf 918828892453707908) (lf 123157382692916) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 66524279136297) (lf 1071941932861472780) (lf 66524279136297) (lf 66524279136297)) (node (lf 16980353181) (lf 9003056044246666379320) (lf 16980353181) (lf 16980353181)) (lf 3424567)) (node (node (lf 118209782210711) (lf 819740897712603164) (lf 118209782210711) (lf 118209782210711)) (node (lf 4228243487) (lf 1107993270875504708) (lf 4228243487) (lf 4228243487)) (lf 16980484301) (lf 3457393)) (node (node (lf 88859811084653856798556166) (lf 9372062969021915398174) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1044949476249731208) (lf 8560226075896518934540) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 8121147509) (lf 1134993975838007326))) (node (node (node (lf 4765048839) (lf 138549069316126) (lf 4765048839) (lf 4765048839)) (node (lf 31339638464533) (lf 963875879145553984) (lf 31339638464533) (lf 31339638464533)) (node (lf 5839052823) (lf 1153022670682914852) (lf 5839052823) (lf 5839052823)) (lf 3383707)) (node (node (lf 95668115988614) (lf 116561118134336) (lf 95668115988614) (lf 95668115988614)) (node (lf 16711688377) (lf 1130533258775068692) (lf 16711688377) (lf 16711688377)) (node (lf 17114587351) (lf 1153056757691367492) (lf 17114587351) (lf 17114587351)) (lf 3195205)) (node (node (lf 253979) (lf 9298023790048298139676) (lf 253979) (lf 253979)) (node (lf 17248559289) (lf 1130537662458789992) (lf 17248559289) (lf 17248559289)) (lf 7449976937) (lf 3539325)) (node (node (lf 3825541157) (lf 1116998268757737512) (lf 3825541157) (lf 3825541157)) (node (lf 114912724082829) (lf 8559964871516177481748) (lf 114912724082829) (lf 114912724082829)) (lf 1153058410315284664) (lf 98961281540148))) (node (node (node (lf 13490004101) (lf 95669054717996) (lf 13490004101) (lf 13490004101)) (node (lf 9002857885867424759956) (lf 129752774959212) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 8120885321) (lf 1153051257985663012) (lf 8120885321) (lf 8120885321)) (lf 3211543)) (node (node (lf 14295408787) (lf 123158993305676) (lf 14295408787) (lf 14295408787)) (node (lf 2056371) (lf 90170355925028) (lf 2056371) (lf 2056371)) (node (lf 1908901) (lf 8781695128555888640080) (lf 1908901) (lf 1908901)) (lf 3490125)) (node (node (lf 10671546511) (lf 6420241643651337650206) (lf 10671546511) (lf 10671546511)) (node (lf 14295867589) (lf 7674584199774221926408) (lf 14295867589) (lf 14295867589)) (lf 68727329169461) (lf 13690830883)) (node (node (lf 95669055742090) (lf 1135023662652096552) (lf 95669055742090) (lf 95669055742090)) (node (lf 61028331806735) (lf 140747421040660) (lf 61028331806735) (lf 61028331806735)) (lf 141304224719037) (lf 1135017065582231619))))) (node (node (node (node (node (lf 90119) (lf 117653516173379) (lf 90119) (lf 90119)) (node (lf 59926403915789) (lf 7822230229749414133804) (lf 59926403915789) (lf 59926403915789)) (node (lf 61028197523471) (lf 738672806958759958) (lf 61028197523471) (lf 61028197523471)) (lf 9335178535360133824700)) (node (node (lf 2885804043) (lf 112161729380396) (lf 2885804043) (lf 2885804043)) (node (lf 31339772698647) (lf 738675560167014408) (lf 31339772698647) (lf 31339772698647)) (node (lf 1549291054145634376) (lf 8560118003799113007142) (lf 1549291054145634376) (lf 1549291054145634376)) (lf 3440925)) (node (node (lf 12147925125) (lf 14362001486) (lf 12147925125) (lf 12147925125)) (node (lf 4362575925) (lf 1098968479434702884) (lf 4362575925) (lf 4362575925)) (node (lf 2007205) (lf 1153052360450097232) (lf 2007205) (lf 2007205)) (lf 3178833)) (node (node (lf 15100797085) (lf 7822194193255813709854) (lf 15100797085) (lf 15100797085)) (node (lf 98531217785703672605851654) (lf 7231871349203642138632) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 139104933028021) (lf 14227767363))) (node (node (node (lf 2483134469) (lf 94568469331996) (lf 2483134469) (lf 2483134469)) (node (lf 131403384971407) (lf 918828887218683948) (lf 131403384971407) (lf 131403384971407)) (node (lf 14027423944) (lf 936831191234428950) (lf 14027423944) (lf 14027423944)) (lf 141304359002305)) (node (node (lf 112710479093899) (lf 123156980039726) (lf 112710479093899) (lf 112710479093899)) (node (lf 9076653869361651925158) (lf 698136016963354636) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1728667) (lf 882806686732550200) (lf 1728667) (lf 1728667)) (lf 3211559)) (node (node (lf 84023517546408279781031942) (lf 139653010145376) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12684992669) (lf 1130538758749208632) (lf 12684992669) (lf 12684992669)) (lf 13282196222757367775272) (lf 3514795)) (node (node (lf 10773096719422698307588) (lf 7896071241543333707806) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 7047094345) (lf 140746615734280) (lf 7047094345) (lf 7047094345)) (lf 113038991888536552793096246) (lf 963856087936163868))) (node (node (node (lf 7231862348606289805445) (lf 95668115193886) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1369129474180087848) (lf 7822284278442500816950) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 1098999269653364932) (lf 7231871364596804927524) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 3195139)) (node (node (lf 43433863667727) (lf 112162400469046) (lf 43433863667727) (lf 43433863667727)) (node (lf 11511308765289750364200) (lf 1044920335231418382) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 8523620447) (lf 1153052358839484472) (lf 8523620447) (lf 8523620447)) (lf 3391803)) (node (node (lf 12416376981) (lf 774704903049543708) (lf 12416376981) (lf 12416376981)) (node (lf 17114341567) (lf 138004279394374) (lf 17114341567) (lf 17114341567)) (lf 1957999) (lf 3277175)) (node (node (lf 12215181446) (lf 963864884028997672) (lf 12215181446) (lf 12215181446)) (node (lf 13758980235) (lf 7674584203072756809742) (lf 13758980235) (lf 13758980235)) (lf 8121131065) (lf 139646432993320))) (node (node (node (lf 11208351879) (lf 12214255656) (lf 11208351879) (lf 11208351879)) (node (lf 93091568025198314593337364) (lf 7896161336625625464904) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 135254830145746) (lf 1044925280483328036) (lf 135254830145746) (lf 135254830145746)) (lf 3293449)) (node (node (lf 14161207443) (lf 139650862661696) (lf 14161207443) (lf 14161207443)) (node (lf 94905178124558540946620442) (lf 828747553654112278) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 15101321425) (lf 140751447654470) (lf 15101321425) (lf 15101321425)) (lf 3162439)) (node (node (lf 1286173) (lf 9298113862040845713436) (lf 1286173) (lf 1286173)) (node (lf 680003) (lf 1099008061853302892) (lf 680003) (lf 680003)) (lf 7315726417) (lf 3473791)) (node (node (lf 57727112224777) (lf 1117002666804314152) (lf 57727112224777) (lf 57727112224777)) (node (lf 121509793800333) (lf 8560027921910960783380) (lf 121509793800333) (lf 121509793800333)) (lf 1024123) (lf 1116992771199623222)))) (node (node (node (node (lf 1138821) (lf 963886874261880899) (lf 1138821) (lf 1138821)) (node (lf 1062952877763674276) (lf 7822239236948668891180) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1712209) (lf 1153011674626949142) (lf 1712209) (lf 1712209)) (lf 14093884496544365527102)) (node (node (lf 11476787339) (lf 123156845821996) (lf 11476787339) (lf 11476787339)) (node (lf 65424633159703) (lf 1130511267736879112) (lf 65424633159703) (lf 65424633159703)) (node (lf 12765696389844098957338) (lf 882796791127900198) (lf 12765696389844098957338) (lf 12765696389844098957338)) (lf 3359007)) (node (node (lf 117108525670533) (lf 17046683726) (lf 117108525670533) (lf 117108525670533)) (node (lf 4094074925) (lf 91269867552806) (lf 4094074925) (lf 4094074925)) (node (lf 7047274567) (lf 9076870070726705397868) (lf 7047274567) (lf 7047274567)) (lf 3293529)) (node (node (lf 1843357) (lf 7084333437505344225310) (lf 1843357) (lf 1843357)) (node (lf 4899528773) (lf 1153012773199069192) (lf 4899528773) (lf 4899528773)) (lf 16980549845) (lf 15033172035))) (node (node (node (lf 4630814725) (lf 105563585773596) (lf 4630814725) (lf 4630814725)) (node (lf 1071952929991475342) (lf 9150539918246993887276) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1728595) (lf 8560226081394077073430) (lf 1728595) (lf 1728595)) (lf 141304224751841)) (node (node (lf 112711552835717) (lf 100067638165556) (lf 112711552835717) (lf 112711552835717)) (node (lf 9076653868811560468630) (lf 747682759690207244) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101305037) (lf 1071957873766481976) (lf 15101305037) (lf 15101305037)) (lf 3326247)) (node (node (lf 10671546503) (lf 711654505716105244) (lf 10671546503) (lf 10671546503)) (node (lf 4362592311) (lf 936856485035114564) (lf 4362592311) (lf 4362592311)) (lf 1941613) (lf 3424615)) (node (node (lf 12148121765) (lf 1116979577060179998) (lf 12148121765) (lf 12148121765)) (node (lf 114912455598217) (lf 9076861008551869251592) (lf 114912455598217) (lf 114912455598217)) (lf 140204310192311) (lf 783713201077731358))) (node (node (node (lf 2617319431) (lf 109961766567966) (lf 2617319431) (lf 2617319431)) (node (lf 12148170899) (lf 900825483825446976) (lf 12148170899) (lf 12148170899)) (node (lf 9003002017000365523092) (lf 9002758795676143108132) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3285391)) (node (node (lf 9961593105864873598982) (lf 123157516910646) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 136901614297269) (lf 828747553519894548) (lf 136901614297269) (lf 136901614297269)) (node (lf 6376054815) (lf 140750642266180) (lf 6376054815) (lf 6376054815)) (lf 3375425)) (node (node (lf 1220745) (lf 6715398554930970476572) (lf 1220745) (lf 1220745)) (node (lf 12819226783) (lf 134150821412934) (lf 12819226783) (lf 12819226783)) (lf 8523735087) (lf 3219847)) (node (node (lf 57727112241189) (lf 954862082686615592) (lf 57727112241189) (lf 57727112241189)) (node (lf 44535388872717) (lf 8781587005880947834894) (lf 44535388872717) (lf 44535388872717)) (lf 136905775554793) (lf 1144008871808360492))) (node (node (node (lf 1188972292462395396) (lf 639016) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 99517816152213) (lf 9298122900026426048596) (lf 99517816152213) (lf 99517816152213)) (node (lf 135254830145686) (lf 8781587017975575740452) (lf 135254830145686) (lf 135254830145686)) (lf 3244301)) (node (node (lf 46731190509587) (lf 117661166649416) (lf 46731190509587) (lf 46731190509587)) (node (lf 1548443) (lf 1062934734277804054) (lf 1548443) (lf 1548443)) (node (lf 942183) (lf 140753058463814) (lf 942183) (lf 942183)) (lf 3293511)) (node (node (lf 1279055281468424204) (lf 783713199668396062) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 11953868501719538221060) (lf 140753327317100) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 1657385143260479568) (lf 327715)) (node (node (lf 57728185999369) (lf 1008918473160097832) (lf 57728185999369) (lf 57728185999369)) (node (lf 8707800064226900869260) (lf 828743699994705940) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 2072827) (lf 918839882200670272)))) (node (node (node (node (lf 1204363) (lf 1117010363385823299) (lf 1204363) (lf 1204363)) (node (lf 1062952877763625100) (lf 7822284272944942678060) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 5436465225) (lf 8707610882799672016918) (lf 5436465225) (lf 5436465225)) (lf 141304358887615)) (node (node (lf 42333143932939) (lf 98967723868206) (lf 42333143932939) (lf 42333143932939)) (node (lf 135802102669491) (lf 1130531058946473992) (lf 135802102669491) (lf 135802102669491)) (node (lf 2056413) (lf 140748629000230) (lf 2056413) (lf 2056413)) (lf 3490079)) (node (node (lf 1237015) (lf 138552693194836) (lf 1237015) (lf 1237015)) (node (lf 8389107757) (lf 1071947981182058534) (lf 8389107757) (lf 8389107757)) (node (lf 7986798663) (lf 1153055660998295662) (lf 7986798663) (lf 7986798663)) (lf 3473755)) (node (node (lf 303139) (lf 7379508364282998194206) (lf 303139) (lf 303139)) (node (lf 44535120453641) (lf 9002839845076273135624) (lf 44535120453641) (lf 44535120453641)) (lf 1135043461982617780) (lf 711654507528044572))) (node (node (node (lf 11074084997) (lf 116558702215196) (lf 11074084997) (lf 11074084997)) (node (lf 385069) (lf 9371909854331165917228) (lf 385069) (lf 385069)) (node (lf 14430134419) (lf 9076843001849941131286) (lf 14430134419) (lf 14430134419)) (lf 1157564759124410592)) (node (node (lf 918828891447050372) (lf 12080234548) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 66524279136309) (lf 936833944040112140) (lf 66524279136309) (lf 66524279136309)) (node (lf 14832803997) (lf 8560226100085774745656) (lf 14832803997) (lf 14832803997)) (lf 3244337)) (node (node (lf 14429642887) (lf 9150296715071022415900) (lf 14429642887) (lf 14429642887)) (node (lf 4228309039) (lf 1071964473856475204) (lf 4228309039) (lf 4228309039)) (lf 8389500973) (lf 3309929)) (node (node (lf 30239724216359) (lf 9371900839435329765406) (lf 30239724216359) (lf 30239724216359)) (node (lf 114362699776136) (lf 882782497476739084) (lf 114362699776136) (lf 114362699776136)) (lf 136356019486902) (lf 954849988058832926))) (node (node (node (lf 4764852231) (lf 117658348077086) (lf 4764852231) (lf 4764852231)) (node (lf 29140480991253) (lf 9298059838636526469184) (lf 29140480991253) (lf 29140480991253)) (node (lf 5839151127) (lf 7674674287159932289060) (lf 5839151127) (lf 5839151127)) (lf 3482023)) (node (node (lf 86871016292486) (lf 109964048269376) (lf 86871016292486) (lf 86871016292486)) (node (lf 12953526453) (lf 1044920335634071572) (lf 12953526453) (lf 12953526453)) (node (lf 15101321431) (lf 9076861041537218084932) (lf 15101321431) (lf 15101321431)) (lf 3522881)) (node (node (lf 101165137297544) (lf 9150404801462079504412) (lf 101165137297544) (lf 101165137297544)) (node (lf 1441187619047702584) (lf 1130533262801600592) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 2081007) (lf 3441021)) (node (node (lf 31338833174537) (lf 1144014369366392872) (lf 31338833174537) (lf 31338833174537)) (node (lf 12248998395249496195084) (lf 6051207677487115059220) (lf 12248998395249496195084) (lf 12248998395249496195084)) (lf 136905775456441) (lf 819754092724666420))) (node (node (node (lf 1188989886728839174) (lf 16643981352) (lf 1188989886728839174) (lf 1188989886728839174)) (node (lf 134702322458773) (lf 85221547401228) (lf 134702322458773) (lf 134702322458773)) (node (lf 8120885333) (lf 9003056033251550101540) (lf 8120885333) (lf 8120885333)) (lf 3293455)) (node (node (lf 10182981059645083369476) (lf 13690847308) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1564827) (lf 747687708499165220) (lf 1564827) (lf 1564827)) (node (lf 1941737) (lf 140753863868486) (lf 1941737) (lf 1941737)) (lf 3375437)) (node (node (lf 1302559) (lf 1116979577059868702) (lf 1302559) (lf 1302559)) (node (lf 14295834821) (lf 1153003977105915912) (lf 14295834821) (lf 14295834821)) (lf 68727597867093) (lf 12885450816)) (node (node (lf 11745468587) (lf 117653516173352) (lf 11745468587) (lf 11745468587)) (node (lf 44535523139599) (lf 882786895523250196) (lf 44535523139599) (lf 44535523139599)) (lf 1711436586065756220) (lf 1116998268757762112)))) (node (node (node (node (lf 1409359877) (lf 1144050653250650179) (lf 1409359877) (lf 1409359877)) (node (lf 7449468943) (lf 7527172396562072010796) (lf 7449468943) (lf 7449468943)) (node (lf 6510223433) (lf 8707691947592964833302) (lf 6510223433) (lf 6510223433)) (lf 9445881521099197104318)) (node (node (lf 9887797121270128132100) (lf 112161863598126) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 135802102669463) (lf 1098963530357309448) (lf 135802102669463) (lf 135802102669463)) (node (lf 2056415) (lf 9003056034351061729318) (lf 2056415) (lf 2056415)) (lf 3227941)) (node (node (lf 47830836371463) (lf 138552827412566) (lf 47830836371463) (lf 47830836371463)) (node (lf 16980123837) (lf 1130531062167699512) (lf 16980123837) (lf 16980123837)) (lf 1908841) (lf 3375457)) (node (node (lf 1351717) (lf 7379562407478526738462) (lf 1351717) (lf 1351717)) (node (lf 5436416069) (lf 8560172030501967134728) (lf 5436416069) (lf 5436416069)) (lf 66528440148023) (lf 819740898585133084))) (node (node (node (lf 13221601413) (lf 138548935098396) (lf 13221601413) (lf 13221601413)) (node (lf 4362444841) (lf 7379562419573154644020) (lf 4362444841) (lf 4362444841)) (node (lf 5704818709) (lf 9076897045045469675542) (lf 5704818709) (lf 5704818709)) (lf 1157564758855778496)) (node (node (lf 1171471) (lf 136351522422836) (lf 1171471) (lf 1171471)) (node (lf 35737953542185) (lf 1098963530625744908) (lf 35737953542185) (lf 35737953542185)) (node (lf 9298167940976408625308) (lf 1153049060304551992) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 3178809)) (node (node (lf 118209782145159) (lf 864776894657396764) (lf 118209782145159) (lf 118209782145159)) (node (lf 8523341871) (lf 1130538759554515012) (lf 8523341871) (lf 8523341871)) (lf 16980484269) (lf 3482023)) (node (node (lf 88859811120682653817520134) (lf 810742494416699432) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1663051) (lf 9076861010750892507148) (lf 1663051) (lf 1663051)) (lf 8121147497) (lf 1144001175226966046))) (node (node (node (lf 9597689991) (lf 139648580960286) (lf 9597689991) (lf 9597689991)) (node (lf 64325255864357) (lf 1135012667535769664) (lf 64325255864357) (lf 64325255864357)) (node (lf 7986667543) (lf 7674728330355460833316) (lf 7986667543) (lf 7986667543)) (lf 3178761)) (node (node (lf 783713206178758790) (lf 117660629778496) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1116998273120780468) (lf 1130537656821645332) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 14967038111) (lf 1044949469739221062) (lf 14967038111) (lf 14967038111)) (lf 3227973)) (node (node (lf 1286299) (lf 9298059818845317169180) (lf 1286299) (lf 1286299)) (node (lf 1153027620231151800) (lf 1130538761970434152) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 7449976913) (lf 3359103)) (node (node (lf 2751766537) (lf 918844280247222312) (lf 2751766537) (lf 2751766537)) (node (lf 112713566560397) (lf 9002686729286012026900) (lf 112713566560397) (lf 112713566560397)) (lf 1121531563521933496) (lf 963869282075697204))) (node (node (node (lf 109960357789828) (lf 98967589650476) (lf 109960357789828) (lf 109960357789828)) (node (lf 9002839869819446395028) (lf 698134917183275016) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 6510256201) (lf 1153052357497307172) (lf 6510256201) (lf 6510256201)) (lf 3277079)) (node (node (lf 117110136283283) (lf 136353133035596) (lf 117110136283283) (lf 117110136283283)) (node (lf 1400987) (lf 137999715713060) (lf 1400987) (lf 1400987)) (node (lf 2007277) (lf 9003056057440805912656) (lf 2007277) (lf 2007277)) (lf 3539277)) (node (node (lf 12819095695) (lf 6715389548831227346974) (lf 12819095695) (lf 12819095695)) (node (lf 117111747289221) (lf 8560027915313891016712) (lf 117111747289221) (lf 117111747289221)) (lf 13724918087124272185396) (lf 13690830915)) (node (node (lf 1417261) (lf 1144030862041055272) (lf 1417261) (lf 1417261)) (node (lf 61028197556295) (lf 1153035863748902932) (lf 61028197556295) (lf 61028197556295)) (lf 9445872513900345131228) (lf 963882476215304259))))))
set_option maxRecDepth 524288 in
private def p24201 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x31941b1805b1c0e312c28d8e31850e11741c486ef0e3a1ab40e886669c2f0be41154e0798ca016c1b184fb038e317c142845d1c2e381a717c149181138b6176822a9c2f00b421f80e106de049436d874d0cf51b7614381be80f3388470b819900f1123636e843f0e9e1c2c2464e2b8a5638a627d83b69c4f0384092428f86c60a3c6fe86671c2f385c37743e78dba1d3c330807487bf0f9c1ef84aa9c4b05c401d80b49c3b1d3432f80769c1b0144710429f9c1a0a7a28cc5170a31383663281e918ae38340e98c4a8a3301441b1845d0a320e22706c05106c60a6c0e38c09050a0a746398dfd08ca146637386ed0e9a1ce432f867f00e200140924289802e02ea03cc519051101de03b800100f1382e14e81c69bb705445f24dc99b921b72638c17302291a960118e0e853f0a7c63646678332146c0df446f83320a1c0df8e0b0d490a7e632805108de31c462b829f1896071c14e8666853f319402883630a36376c7068c7118ae0a7c2dd80511c3a01da711c21b037931c62e384f918e13836604845d1c19387628d83630cd21b34378838908a616da6edcc6500a2199e6398ddb1c4111be6328e1d1896146c0cc805106c601dc33486670d9a1c7437886ad1c420e240df81bd18e6114c142821d18de11bc2dc4e1d98ca014403b86690d9a1bc47108c731c3a3024151c2a3038d38861b1851708b60e2270ecc6500a201dc33486cd0de20d8c6fe8e1d18e5387e14281c69c3b21dc70dc5d318e938666b586e89c2f1c743564e15893a0faa709c527070e36ec3984e11843a06f2707c361087a0dba706cddb0711382e3a6865f00ed11be3098c7488db11b424d846e9c1310cc2354e07829e2f92702c43f06dd37fe6ff81249c0700ec0b88de29c030d8c1c481231bff0a0c3764dfd8a2e11941c44dfb9bda014439b8075055b1c7433342ab85560bcc1564db5832e36d26fac1991be937e635486758e8a19d26fbcdcf00e937d62888059037d17462e885b68d5706640708287037e049435582838e7219fa13fc28305d609fa6f9c13309be11aa6f8c105096e112a6cdc5ab1b3537be21184af07e937b6287852685330224059429785320a5c1814cff86920a92103cded040e37b465b42078b8e33fa0d3c197004e081c0d34ded8b92170c65c40d5811203526f5c3451af537a606c81f901120852365c76b05ce1b6436546bd8e961af26f3c6130b653796107821703f202d26f1c089016937860b2815f01691d063a787409bbf022406b4ddd83f200626edcdc500ed371e0288dc685130a240df4dd9843215626ebc51b070f0d8c1c34dd586c601741c447438d421ce43a14dd3849a0c0a6e8c2ef05fe08326e7c0dd0cbd373610d88a09b97372c46085771171372e2bc857b122d1a76039869d1b931d3c33046b78e8a1ada383cdbb0e0d371e1b1838700e63716373874d0cbd365e00a8d969b8707dc1154dc1883221ba6dfc00b0d361d343214dbd832e358c0d5474986160d5a32ac6550e910db61b0836c9b771d343734db9832e069a2fac5e70be936de2ac81f7060536d612e802b035136ce1d085269b63164c30143d787820f5a6d7c13309be060205ec4e106a6187a05cc0b9001e02f26d6c4b306e60fb26d5c5f109ba16bc30e4da982ba0cf4063817a9b4f17a42cd860a8a770c5c29d85f88c5b18b418f8da5896236826d1c5ef096a1614303416d82b611040b64605897218126d0c5ef0c0613fc3024649801619243234d9f89ca183c6c3c75f0e3d002600480011b0d36761a8862085370a6c0e345e185aa17826cdc34d0c35366627181949b2f005c06b4d89801200046c44d9589660fc2153c24d054d1c366c586c08c9f193c38684888c4317c431046c38e721b0a6c9c0450031364618d81949b1f362c39946e38e3a1b8a6c6c70b1b171d3c34e409382ca024a6c4c5271aae0dba6c3c4891ab60dba6c2c7351b071ce43864d7f84c2290a347cd7f0d1d36062a382309a63102c34ac6570d291c0e69887028e031c046bfc7610e3d35f607e8109003135ee0fb82309af312cc224465d898a102c32e87009aef35942724d75895e108c1f64d738dbe19be3a2866e9ae31d8438046798e7219e26b7c4b1064a35b62f786049ad71d3c36e4d698d0a1c8232bc6570e05197632e8d678e3e13926b2c7530e41358e371871d0d45358625c83f29abf0c746a44d5d8912356e36e874f0e15356635c874b0d0d186e2f8861a9aaf1b743a787329aab05840b280d68bef15e418985f69aa719643ad4d51812a14bc6a44d4f82260dfc228473d8cae1cf269cc3151a7135363af87509a9717a4268854d0c1534fe1888d3e9a9307dc1094d47878e12aa6a2c5ef0652150c3034d438bce17da6a0c05f00fe003c06b4d3f8bce15e42fb4d3d8dae0d5a358c6d10d0b1d5434246458c8a1ac40fa4d3b81da15cc2254d398a6e17e269bc24d1a6b07dc19083029a67056c0b646d78ea61b4206ec74d0d49036e06d801301b9196e32d86d68e57191439584f49a631cfc3b34d2f8866112a3a9c7550ea534b602f80d69a4f17a46934d2b8d9e34a63b0868e9a4f134c0ae854d0682183c0bd8d258ed21a5e39386968ebf1d843af4d23812a084a690c321041d1a2e3af87610d9d196632c868a9a3f224404e88fe9a3b106426284e49a37056c185816c9a330574264833302f1) (q (ReplayFast.packedGroup 6 0x68c5e98e3b1c7938fe6dc8d6306dd38f602f809500fe00e401b8cd718f608441008e3d1382077435d4e3d871e33c271dccf11876068c5e9845d08da21cc71d87731a1538ee04a83b10766335c68183ef079e23ea3b9c05f03aa328c717876f8ac6343a0d1c7731876053c60280e1004a053c60286bb0106014c0d18c7b0ede375e27e8d0a8edf07ac3b88dd70ede190a6ebc6db1a6e335c2b683af1a051dce3b98e349b7f0bd4109477382aa30ec070808300a6330c0d18c7b006e01fc0318cf1194607446eb41a3804a02540cf819703ba080412e82110ee636fc0d14e3980720ebc03f4e3798e61174327c64f0dd9386e0708083004a0d8c70d8c729c6b053c60246a18cf21a82719c039076201fa6ebc51b02aa05240a78cc31876375c60246bb82aa330a1fac51103b606f212bc6610cbe362c06e81a91b7206f40df830f04ae07cc19b86530d760a521f7c3ef092a0fd23aac51b00ba08741fc87549c6324744918473122938be11481c498e7016c63944f386860d7a067c05709e6087c71740cd849a09e2003c0cf000e0332709c50f1c25388e15f88be8e37074438d4d73810600a4102809f1ae60db270fc43f091138766c186ec9c1b12c42ff46dd80b21b72703c6c90d05123624686d88e9b12b4224405580aa1d32700c5cd16f903fe07f80ea9bfb17142934dfb843606f2325c64b01951d1e10d87469bf300b47074dd788ba2f1a6d8c6ed0506389a6d7c06300fd311645b890b0582236a39fc1c70032094407546758e7e31640ea8c448c9719d43254da78892128c1f64d9f810619226a7c5b70b620d2c69cc4e103012bfe1e380928ec32bf457f84aa8eab1d146d7474f8a5618a42ab474d9bae146c10d87448e970a142dc4747819637e40de47458de21abc0de473f83d6074462647398cf2002a397c5c9042d1cb602d8e008e4f0e746fd446f83ae11ba392c3991b3d14660278518851f0174147471d86c637f238dc05d1c6514ee2f3853a8e3317bc6d84717899a369a1ebc41107ad1c562598d4e82f705740bd41a5832e06920d5c1970355068e0cb81a28353065c0d4416f82b605ba0b4c15b02d105ae0ad816a86d70d841b5437186c20dc20bcc15d02f10e261b18388837b06640de46118bd21842306c5e90c19182e2f4860a8e27179c69c45f78bce17da2fcc5e70bf1183e2f4860e8db30e8462b46998db21a62346c6d90d191b1e39386c68e0b1c9c39246fd8e4e1c12366c7270df9194636686508ce31b3433846698d9a19a2387c71d0e1d1bbe38e86ee8cef1c7433b46fb8e7e1bea28ec74b0a391ae63a586b88d6b1d5435a46538eaa194a37cc7550df11b263b086c88deb1ce43a346b38e8a1aca326c7450c9919b63a7866c8c871d34321451d8e5e147227ac72d09e9123e38d848e8de71c5c24746c98e26123a363c719091d1ad638a848e878b1bd41e246b38de60f12173c6c905cd194e36382e683eb1ad40fa464d8d6607d2018c6530061002e326800a8c97192c00546438c86002a328c6510015375e28d805d07f60e1a279c05709e5199e02e86669b6b0e6c7064daf80ba375a6d5c1611b5d18162f786049b53134c6d44d5783ca36d2075c16301d518662f886188c3b17c430e461f8be2187a0bac15f02e9180e2f786028c0317bc30045ff8bde17fa0c0c1610301181e2f786069a8b0c646a142a380d20a8a14dc069053531961a68daa817b17c405e46e78972351203cc6e7029201e2604c1290031085e1d08d5680f3302403c805b18c9084610882ed042d34de1d08e0498af00b47024c4b869234da5f2c0631c151abe36686ae8dbb076436e40798dce053c03c46ab8926381a03cc07902aa1b9a33fc4dd1b3901e65f2807918ca143c62b867f1896076470e86aa8cff319403c839917ca143c1b186e700c63874604845d07121bb439c867f1c3e389a70ec1490dcd1aae604845d0d55355e0168db31aae381270dc6490dd11a0634081249c0b0d847024e1182ee0652639c36318e5174614e85d098db110c1b7c36106dd06fe0cc81be8dbb066428886dc96fb184c2d846e796fa31b422986e718c9376e0268c75053e389a373c07907560d8c28780510dce0e226cfc5c31bd931d600f807498db01e45be83ab03da147c63283bb13ca116c6364c7388ba0e22637c1991c2131b663980790ac631d46378c5f8c26155a373c079073a07b470e86e6978f016435546c58966112a33dc4c71b3d01e66328079071e317c27d8c6c8ce71d3433943858ec21b14173429f8cfe1ce43324079853e31b403c81550709191e070843f005a03da1c2cc6d070a0a7a28cc19903a6388a1c2c07902960e146258079009230245be8c650a360d8c22e83890dce1d3432f815117ca007c0e98074870b01e4024806900ce31946048b7d178e11746ed801f01c20e14038407998ca01e403180610092312c28d8c5718120d8c71844f38a26101c1c343858cbe1d3433d86690d9a1bc4330874f0c8e0d8c1c48123070a13cc061800a80f32df462b8c650a3201a409b81351896075c03c8c731c36315c5be81d700f216dc639451998ca30245be8c570a3231cc70d8e2a8a330a2c28c4e33850e199a228c5ad05551136226849308a101e602e80789c0f124423346818d021b34388429f98da0a7c5be81551c0d38be06586eb8cea1baa703ce2f18ae) (ReplayFast.packedGroup 6 0x2b8458484f908d62c1c22f85bd05aa28d24e1c9c31646077c0f68561160a13f45ad4b239d5e270c2b08b229d6f110c1318a0696472a7475d81dd02aa2c8a4e1c2ff1d5e0bbc1098eb713853aee54e80371609270e2b089c29d733ae40228039150d3ae6546803715f5270e2548499157a2a74102803907e6270c59b4eb79d5e006c75c8eb70ac22af45a680510736394275cc2ff05de084c2548163093205946c983f302ca058c6c98561157a2cdc10289c29d6f15845824eb5803612a42508499094e01bc028876093870f4c4e14ead9d6a3ab455d4eb5840208145814eb382ca058406f4e4582ca058406f82191c892ade1998356879b2adc1e883cd15652ade55b83d3165d2bde57b81c903be2a2257bcaf703a62a1a758c56916613abe0b1816500313ab61018aac8e3312d419287188c9f116c3278e209d5702740b74ea988fe12044784ea7882202740b7868907b13a9628084ff088d3a8e26f85ad027a11aa750c4c70bd2056c35a4e9f8866112263dc33b18f535a66b484e49d3b02b40ba49ab898e13244d54e9b88560fba748c5e71d213a6619586029d0712f47414e97820609fa74ac351046716a426e861c845f08cc17a822e9d2710c43644e919cd617e2745c5af1d153a3e082844894d715e42bd8a6a9d1312c47444e8d8a9e0c3a745c13905510c3e1a084d50c1d09ae18781a1058609aa71ac0ed1c693a263198d6c9d0f17a42ce824b0d9618326c0c0bf1b013a162d5861c98f7131c63d4e83865635b21ecc3c107b13a063178e7f8b0e180a73ec1c119fd39ee19a8e5b899a396a73cc3350c1939762688e5c9cef0c4c2be8d429ceb12c419486251b4139ce0fb8351046139c626983411cb939be28f82aa9cdb153c3074e6b8d8e1d6a734c4d51945399e22584a307e139962588602977f2efc1ea4e6387820f52730c10b08950a4e0da82928d271af43494e5f886a03aa72ec54d0c1d396e2cd860c9cb3140c1064e43863214bc2fc4e41886611a271ac57304f910361e0840c9c5f0d043068ddb9a4a05ea381c7030811375e0cf820c9b8b025429782129abb15543074d378ec61d4c2fb4d1585f2083a688c433088d342e17a820e8aef15dc6a14d038aee3512678cd4d1a851b36366876899af1b1c3b44cc38b4a1832651c33b18f716743064c3b8caa1d5a344c6fb0d112efe366875a87930f242554baf8eb21bec1ec4b6d8a02111a5b4c1170b320aa2201c04f0736146c03a8dc507110cde21f802d1aba0dba173ce4d04be1c3216fc51b037903560108e50800f33c420180070a3e328c28d8c3b01aa2ebc5df8c7b0042013c71a8b6916da01cc330865f055a362c06e8dbb0e6e36e40d48667037a31cc187824b066e07cc17386bd052a0adc726852705be3442638c4d90c3930ee06a8baf073633c2602c02307ce383a5dfcbbf19e12f4e00f8c751b9234da5dfcdd701aa2ebc71a85071a22142466b80230de7170c39343c3809e066401186490786103432b86f28e8b36ec639451f80ce38ba1cec01f07463812003c0071a161d140038d0b01aa2ebc5e9804b00460e7468884fd18f6077c03786611ad60e8c707439d800e0b7e27c8d0a800f001c5e9416b807631c2003c39d01aa2ebc0f680770cc235ac5df8007003e05ac7208c7a82d703545d7801f073a07b403b82ad0e6e19846c58d570352330c12a814b187605ac2dd8d1506ba0b7c1428e431bb505ae1ce80d5175e07b46f68cf0800f025406a8baf03da01dc32f86730cc2362c28f8c0502a205c466185c90ada345468184eb104a21d443b85df02d6141c3428c7b0e4200846dc84e51a3a08dc2648006977f0e7406a8baf03da01dc15687370cc2362c5df802718f6141c688872519e1390628485071c82335a1cec0d5073a2eba72bc08d079139561008860873b0e746784e53803a012c0394e5180ea19846c580268d431a840d44e3b87960db2687c737055a01da201ce3b01aa2ebc678839b0e8a343c678851301aa2ebc0288e3516d22db40118dc700e60ffc20183f90cc2197c6b58d8b1b760e2427e8c7b004e393e1b7836d086231be1ec86fb0de5145628a8c6e9c9b097c0d44e4b855a01ba724c10b04f9391e12682a88e1b1c3416346a18d4203da722c0731b9e06f2721c45d19e139066368d109c6b03545d78e3503be31ea71ac0d5175e07b46eb4de38c8619ac04f4027804e08046dc41bf80b20a1c0df4d8f805e0e440d48d8f1bd91dce126834905511dbe248846a8e5b042c69746bb825a03aa112c1e1074238fa06ac14901a9068e38682c881ab33c461d80d517a6068c5df803308da089435d8daf19451aee22e80530436146c3968d0b0ede1bc4357871b0d751dbe22e8389071e1d1627d8cd68e5b146c1cc81d50e8a0e22112c38b187611745e980530e5a342c28783890dd235ac1128d03075e335c36c8e34844b30ec22e822517a51cb661d845d17a60ecc681822587f6241a06ac1a3177e00cc61d805f00fe0e2c1128ca300b233c422e851b07121ba43788d6b0d5e1c6c6618153180a0384396817701aa08640de81c90ee631ec6858507076234446fc8cd6844b33c402f8e2f1a1e068c5df803300fe0e2c0448c3b00b6117428983890dd235ac3b78d0b076213f466b8c7b038a00bc1b68225079602dc6f18327041d38f622e8395071138ee3b78d0a8347))) (q (ReplayFast.packedGroup 6 0x9c1e68a8114fe080410c866284032a0454a8067151207540248a910a3606f435486b70ad22a640af81610402091c2b6835515262a9427581948cc7058406d43cd879a2a4207bc73901ed100e1fe88a0879b009c2018a8900d22a1425084a708d20f3422e8a7f05fe0bbc1098a99040a22321e6c02700d229fc1e68663040308042818a868cc71404546838f150a117425084a708d2288427b83b8880702fc01381b500d6100c0e8814b1515100e05f8027036a0bdc17f822b0a3629fc04180491bf61d1c35684070dde2a742018e21154614562ad86131549100e1cc838f152a13ec546401f803e0f3e22e8402803f007c0a88aa8804f0114280802680530f3c1d08028879f2ca41cc8b3080530e3c5a240278cc60bbc17f80271d5e00dc1068029079e00d428a8e55155114562538499006a112401b86650a2a0e8421f807d13c51996177815f05f6271449d80f50cca26fa1e7c035006e01b424c84a71d722b3422483ce8cc7009c7578037005207ac0f0815515f100a601386630cda2cc4014802705fe058c1778499094e05940a7844915ae10fc1208019111600dc10640298cda2ae401382ff02c60bbc0b28019006e00a24e1c5631579145628a8ab28ec312a42508499094e2ad410087608d3f086c431466f8c46180a331c16302ca00e400c451584022bea06fc16302ca00dc00c40cf80e6373c28a4029841a39545804027805219b401382ff05ee2d1433180290cda2a540138b5b157205940b0839b019e037c563466d89ee0112331cd5504611436286823d046e220a286c87d0486226a285c2cf04f9009e02284f7004d113e010801d1559009e022850100522ae454a8b31003a113c2818b01004e1a8c156850b1ca2394c0278ac7160e2c42285c3931689113e0ef850316010f3e21f8870879b0bbc17f8e5880530114014850107562a441c88a8c873b140455940cf8106101c0674029808a00a41ce850115190e760f6839d15660f342b18b3716820f3c32f8dbb1652143c6da872503562cf459c84531c010f3e7298d5515850f360f68d0e873b1404022422589fe2ce2014c0450052170c13b81ed044909de27f8a9e844b011401480770046170c3308d6b06de11dc112850f00dd089632f8dbb00de06ae0288388805300a40f682250cc20ab46b58737035636ca112c02903da01da014c22514fe2a2c014827703c207545438a89073a383c2838a9e873b382c551850d0db636ec14d8a8518e62a4213bc2770a1a14445518e0b151109de014816302be149c10b8733150635ac6c5836f1c1e009c21c8a9f150e09d40208114844b058c0af81eb044a149c10b87330e6e35ac6c582ad00ee29fc5418029004e0dbc7078a8708722a7c0208277022908960f5850b0a1a0f34330839d00ee08921e6cd6b03550e7603b8a9c8357143428581ab153a08965518c5f154906ae35284ff16e22dcc62f8b7480df13fc5a7404b83ae01d2022ceaf00360bbc17f8213095212640378abb008a0fcc59a804b153200dc01a8ead16062b6c0d5839d16aa0ecc5ac843f04490e761e7888683572d241c78884809701bc17782ff04263abc0228b351576006c1ce8b5903da0e9402581ab0ac62d8a0d5ceb30452198c58a404b80de0bbc17f82131d5e011459a801b157606ac5818041073a2d641d281ed15b62b240258bd2873b2cd40d5837b89fa2c0a0d5c1df004e1a8c1568b4900a20e4c0394045808a00e47568b0315320dec0ef8b4907362702037ceaf05de0bfc10984a9093201bc1ce8205035600e41f9844f0cda0f341d98eb08cdb08141e98886889f126401c84a907e6113c1ce466582aa09e2227c039040a109c1e6c3cd110d06ae17782ff04263abc037839d03560f4c54684fb0cd906ae0378eaf05de0bfc109839d089e2a44102801b0cca3ae45468043150606ac34f866f0d4e355454046a78106027a332c4a909320da41c783f3143d113e757806f05de0bfc109839d089e12a424c86a706d20f4c1f986648d4f2a341d6866d8ad22a52332ceaf00de0bbc17f8213073a0814443444f8ad62a4a0d5c205034e06ac0f08263152a13e454f439d94fe00e401b80351d5a15a455c84f915522ab455982ef09320bec2538abf0502113c75b406f80de2ad40378eaf0ad219b41cd801b00a201cc3308d6b1b1619940b181651b260104559839d155119b655c81df09fa2ab2332cead1b722ab2037c9c31d5e006c037866500a219b42b48ac71d6608641148b1103a6146c0de8e450d4e0e4c6c58b31034e0114580466d80a2006c2b4866d1662011458081df034e392c351466d87262c12332c5691689198e02785111c8901be33181df004e1a8c15689c31d5e006c0b2816100de39447298051009e2b143368b0e80df13e40ef80270d460ab400d866500a201ba332c2ef040a0bfc1098b4f033e0bbc24c82fb094e0e8c594804305022b5422582630882281a331c663040a01b417782ff042613f457b88608cc7270c75782ef05fe084c51a84fd038a08640e3851f03d20ac410282ef05f62b0475a80830cc613e433286b704f6272412382c1137d2c1e0b281610cdb08a406f46658b7607a4102801b050a3ad433086650cda1b0c04f83d315f6010c56682c704c22c2c2ec8b06946b081427e8a34960b0f4c6b94a35838e0bbc17f82130942129c57c829b1c16) (q (ReplayFast.packedGroup 6 0x11bc00f8ab0833304540b0801d00e6197c06e8dbb03322b8c35683f4837b2d1455c8b11003a146c039865f037a15620ccc50f18e5035606a8503000d03560138049022a001c17f82f7089e0dec03986611b160e3417d82190456070403480d51602394455c40d586c6009c0248115089e01cc32f86731b76143c1c480d515822ab457080830192046409087c10c8503560138049022a143c003815901aa15b453b8aa703320e721c6c7611b722bf21bdc39b168a0e942808b2885f704546e88863046e218213acb110ac62c5a12bcd770bf1045600384f7022a140c0f681df1601045627b8115152a140c0f08a86822b05240a780df04ae055406f81150942129c6d7807f00be11a413a81d1161e117417f82f704560ab611d88a484eb07445714115822a095e0b181650235045657384a1094e11a458e845d0a022b3c24c84a708922c6421f838f14cd037e0068033004d010e1f28de0800f0e345aa80df0716010c59a8007160600bc12b8a9907662d645a4850f022a0794590814d15de31cc3748d6b1c0a054c56d411581be0e345aa825715322d241d98b590a1e0e2c08a86db1ad636ec3998c731bda2bbc2e4814d1641045606f838d16aa095c54c8b4907662d640218b35000e2c0c017838b02c6057c1b78e0508722b6c01a811502a6095459085c91b1d095e5a4805100862cd40038b03005e037c1c5825703be01d212bc0df00da010c1dc8b35071619846b586a509f22d9a022ce051b9231d2003c007001a00f40224007800e13f45ac400781be058c0b280071532046e03d8018800f2d240f680510a1e010c59a802301be0e2c12b80950236394c6e3865f055a101c06e8dbb0e6e2d8c0d5852708a616ec28c8b15008a01a45b78aef16fa1c74003411b812a037c02180510a1e2cd4011836107160e3453e8159159201cc6e380270cc2197c032806701ba36ec5778b150356158c6fa84630996046c1e1425780a2010c59a802301be0e2c0af816502c22aec12b8ac9016a35541e5806706da036c58a86db037b08640de425780862cd406f838b071a29f40ac819980a2008c0398dc70cc2197c20284011ad636ec72781aa80870e345aa804307262aea021c0430a122c0a021c38d16aa037c1d78a99003a066456d8043071a2d5406f83af153200741d68b5903ce2d2412b86f316cd095e0cc8adb071a2d5406f83af15320eb45ac81e71692058c0af8445022a09d459085c90e4d06661c68b5501be0ebc54c83ad16b2079c5a480510a1e0e2c53e815918ea1c9c32f85c30b9216fc6dd8b6716422dac0d58c7308a6095c2e88b1481bf037c0cc82fb1592017c1bd43cf84c61a8217dc19901be0bec577806106f50bee1f38a99079e2d2408b8b1509420bdc17d84a702aa11a459082a508ba0a1c46643e7817e0f3c58a82ff05ee08ac0e9869e879f066406f806306f72d241cd8a988333066443541bd81ba06f20ccc3cf166a037c024838d16aa0dec54c805f00c601845648b1516922bbc1c9814f0332146c55d8e1b15b50f3e06f83cf00c62a641f3837b83da077c1bd8b5887cf037c1e780631532008c5a483e70092003417f82ef02be059403986611ad6362c333850f06da2d641e584fd1606083c6dc80bb1d59199e06f83cf16920f9c0318a9900460124039865f1b7601a46398aee879f0f9c06f86671532008c58a8a991692074c024851b079e2bbc0328ac91bee1462333cb1507ce037c17f84a105ee129c02f8061159208ac5a48aef08d2086c22e8a3a87cf0e3c5a440df808a037c5a44393807e0f846f040df87262d641c68b5509520f8459a8391071a2d5425483e1166a0f2c1c98b5905fe0bbc0af816507ce2a6401980b301be083a1f3c1ed00460f9c1b644a985fe0bbc0af8165016a02e401e820e87cf008c02883e687270e345aa866709522a645a484a105ee126425384fb166a0e4c6aa8ac9080e2d8c2ab852b085618a427c84fd0c3a2d9c58184470bae10f459081e313c5199e2548a99169213ec59a839311d512a602283cd806601fa1cbc02f0d3a36e21c6c38d079a2aec20782ff05de083c254815f0932059405c80b3007e0faa1c6c3cd1576103c25481630932059401e866716920e3458a82ff05ee0e5c56483fb045637321cbc05f15320e3458a8b490a3601241cb816103a601dc32f80dd037a1ab610c80da872f0e545a4438d82c6059435683971532018c6c98b35071a2d221cbc3970d5b1ab40338063159213f435b46ef876e278235bca9916b207b45a483fb081e0eec4f046ad879a2aec0b2803d081e126425481630ccf364c1f58de0879b02541e68ac90d6e1bbc3568a9903a61ab454c83cd1592103c04a8045003a013c039865f1b76037433081990952126404a83f102be05840328b4915de0d8c28d86670712048408d8973125e025c32446ef962a019c01346b78d5a0e5c54c46ad879a2b2404a805f00890f3620784a9093202541f882ff05de057c10983cd16910e5e1cb8b48879b0fec1e646a989aa05ea336cb4d15e20f3c58b4665863217e2331cd2b06ad0f3641a8889013a23da102cd1f1079080616b835e834f009c1e68a8100ce080417782ff0cc6084c3328a9914fe08145488a8900ca2a1425084a702c225b427e8a87034e1a6c06e8667024211a44e3466589fa2bda331c4f70401091e14388668403) (ReplayFast.packedGroup 6 0xc3c1a084d51bb50116118804504592b9e21984b306e6111a557c75f155e17a419c815d1a521d7c354828d017e0e140f8823095c719bc034822a851b0cec26a8199051a05e2337c1c7045507f619285870cdd023e04781fc95c3161c31182f6821b12ec191810c95b710dc2554a8d86962a32567c58d096e2b3a56bc7510bf128ee26a83411a521d7c51d4ad5869a3a12568c2790a0e09f228cc24d0a312b3e0888d2e959b14d42fa46118ed21842564c75f03312b1e36b8d44958b137c09e818095871ac41ab4ac1861605ba55fc4410b952af602f806304552aee09a8e7c9573342c1af4aa3864206b45514ab58c4e0d7a559c3210b2214fc3004ab183d207b40e98c86955f151c1874aad863234ca4f0c32113c1299e1a084d514ce0c3a555c4a7094211a2336c24d05490186030866c954b02545524a078632281a24cc4b709312aa6267834102d604845334aa781da055a552c659071927de18c89f6954700cc1064a9f835e012254ec22b1533018c0e34a958716149a549c5ab00e92a4621e8caa951b16b409e82a88cc312dc3304a8b87a217e24e1c24d13852a262598e66950f0c346a146218b5e1882542c58d1507042c13f4a81894611a253fc593089d29f62688d5c94f719143b54a77826e11b2533cd2502f128ee0cc8b6902f128d624984a307e51f06085824f0f8128860a480290329045619a8114943f0c3c6c086a8940f17e46a9838c93ef1d4c342832102e60e342fc82f91b89278608186a493870c840d7858b04f504563a8875d022a19124dfc12f181125b602f807e8d4b02c4352493b835e24be2c5827e8f8304a472f4761886637c23aac163049e34d2393c3190e4e34ca3a3c5290b16177a377c0d30ddd1ce60d6810704fd04360868e9c8e4f354c6a2471d835e08520e2c06903891bce13f8509089909be19082f904de0832377c0d1003119fe2d4867e8d6f093c00c46b389c204bc0c046ad89660dcc28584468d4b12ec0ba46a1845a1a74118469f8a120ee234ec067038d19ee0a580288ce70eec02f8de88cdb017c014426d84da0c0a333c4e106a61882330c11102e9197e2c6844e8c9b0cbc69e46458cb60d5a2f6c33302f5174625d85d08bd70c9c05882128ba30c9c058815102e916fe19380b11a9114661a583028a2b048426781788a17128c1f54499864204440588174891b14d42fc446f82161132227c373089911162f4867a804f0e44013404f862a3a9a025c04f0095110e1d0848c880f0e4470941bd8b1a06f2202c33f1cd90fd61a68e8a87d310cc74743e788220f621f2c4d51c5d0f1602d8e3c83eb066c0fa43c3833619121d2c19b0c990e761b286b2872f0d941e24393862a3aaa0ccc4d5033105ae19d816a80ab0c9402a438d863205ba1b6c02f06d90b7e02e82de86f70e8c35242fb863e3a2217bc4bd1d310a3e195853d0c0d09de1a08d290ebe09da144ce711b0e347213bc4d5033205e42cc811708d509d62828e9a844b1074272410f821e05d20dec24d0222142a0d4c4d50ea234a43af817b034f087c1874199868218320b9c3190d0a1d4c6998e351a8905ae2668cc282b313641a6861c822b1354694875f02f20a2c30640f789c20d4c31082d5026239bc01440df8106009407b40d5899217a4272867b0e3e151c6948deb017e05ea067cd870c1901d627083530c3901ce2c68e6080ab161c30040498642345413d4043861a15da01fc5430c0900a61a98d38804f008c28780750e4e198432f8d6b1b760dbc23b81aa80430084393401f807605cc144816a803b16143014007803a00a45488029003a001c54980271502069c08a81630942129c0b283fb072a0154544801f151a00fc00c8069150a11a422e89f6803f2a4c1ca83690ddd001e00e802915220074014801f152a001c0d38399008600fc0394027803a00a40d38007004e0034021801d0052009c5488065150a019c544851b0092045454983950eaa38f41478a9d0de22a8c35782df04321452013c01d0052009c0d340298052037c757402980f6045400f800710d6140401440bb829211aa039ca8d000e0f9408a815f008602e400d803b007a07fc5418a871c7e110c13b406f805e36e2022c0671bbd007600e801f89ee001a00ec01d07560074003850107462cc200ec01f003a001c0af8165168a0114580820b007a02ca022c05100de2cc4039803b15ae01440118115008901ce0378b31004604540af816500e60e5c33081ff1ad638ec05d406f800e00fc1f48de0804f05846ef401f803a007c00d80230ada009c003401f8ada01bc04a8115000e057c0b280d500a201cc3308d6b003e02ec10580cf004d007e1e5836d003d03560038043168501be01e803b007e025408a806f0cc201da037c115000e362c0378ad115f606a4131822480df35ac00380cf15aa31b403740cf86c204540ac80510a1e01cc6e3865f1b760e2406785eb0bda29ec0cb872a819f132c1b6856d0782393a013cde1003f0f941f48b2e803b009c06a8067003e09d408a802701aa019c00f800706f6033c0cc801d138506660138049022a01cc32f80dd07ea0874013811500ce019433640cf804e012455c8b1116b60074067401f800e0dec06a802700ce012408a81bd003e2ad4587801d00e6197c06e8dd907e9007e08a8027009203540338065037a143c0cc8aab155e)))) (q (q (ReplayFast.packedGroup 6 0xbc21e825f13d910b627d84fd0a52175c2e785d312f214dc29a8193085a23f44f5807919a634244e3802f087a27b66de837093d7107c47449c780f2342412f8cba92f3174c2eb84fd09ee068c3a1ccc503ba31f20d1c1930ba6173c2eb852909fa13dc27d89790e8621d40d1847f10d5068e2dd8355034614dc43a89c7139b0c7455c49c79382271423c84b31a22271a4b9cd6306e11d0e0c987430a6a0d542dd81a39a26331463e8cd904be00bc0d18e4c8e8727344ef89ef13d6107c23c89ed031216a4219897b12e61d0c4f949cd93e215f45018ea91399280e29a8a01887a33624f8c9f10a6a344a4f8c9df08fe27ba4bcc5cf09ee174c27d85291d4e064c74c89e913e2106c501847908fe28044fe81890b5210cc4bc8a0512f61d0e22384911c9516063a185809d4f14a42e784f70ba63a644f484fb03263a9c5014ea9863638bc1af4e15895e38542764ea788f211fc50089fd1d3b12cc6884e9b98d60e3c6314e99863e1802748c4ad1a5d3a3e263830d066a139438f87210e521d7c3a9865b1cf2350c1ab85990ae60ac42ef4e49849a0b347244e8b8b0e38ea744c623052534ae3188d2a8c370d4430d4e878486209a742c245104939f629e8e6f8b1e181a736c3411cb51b2e1838b5a83e717a40f986cb0809399e1888d3294ff042c53f41e7896e3a3a013c051004d00860f380209b030ca46c04a7d8b9a379a17fc33f14f906f619181bc85df0bfc003852f05de084a06ac34101a90a3e25e828e95870c347484a9f86162b0a198c4f9153d06a619881a89cc30c5c6a14e55862a05ba4bdc4c7099225ea729c5b90bbd2a1616d8a8495872b0c0b7429f81f60a7a728c4c70992217a29dcd530a75348e0b9838d05f2348a3a4c3330e91393e39084e48167004c00680b29c9709dc6b3468f8d1e1392722c5950895279672289e308e62792722c47f08f227e271fc4a3092a112a71ec3151a6538ee19286069be337c43b440cf819e139271ac4c71cf138be17982e904f538860e481df1711384e25e8606972b0cd42224b8b85f2093435046618646198207fc43501fd14660b0851894eb082c74b46bb9c26210a14fc4370d75048e14f81228cdb04e433649b589f213f413d49b3936a11ec24089b2936b26d423989b894e729cc23d848114e129ce53a847314e52e1619285910c0d2ac65588b8b03aa07ac5c24b8b95622e2c0e88b949c3712e41f540ff849e03fa35dc24f0d75384e422823f10992926524851514c9382e342839292db00dc03f468f8d1e05e2138c03712d909b6138826c9c0b05f40ab4e0182aa09fa6fdc50304fd019e099846880cb0194033866c9bef14544624df58d6e0c0a6f8c70509c923b67548915090623b26f0c4e31c6211ec24089109bb7019402f81569bb3211c42682391085010e021830d1a79374626483331b9f1394347817a9b9b21cc23d88769b930c2418688929b8f0cbc4654b59896a2d62301c4b50b1e180a58ac507199115ee2bd8b149b8b10146a6848c9b7335342fc4d93826a070415543e9820a05d2150c4b707d1039615080e496ab003c5aa40d7801e003406b4d8f84a60c0a6c0c53f0b0618026bbc3b9085535ce37785588d670d4c0e3869d0d65357618f84f909ee18026acc2d106bd039607282529aab092c14ac339052935462c68e488d4b0c9c352410f896e0c9c055810e9a730c440f84d378a5e17aa5a2c34916890b4e1a182d296d30c7c1a18b689a6b092c58a4d2b863e007268fc30d0bf1345618985f4807f0ca401f4d0f86520c0a63ac6c509460fca598cb311a650fce25983f318ea0fc258ac311162a2ca2685c0a90429036600b801501b1330e2d48e0898eb0dcc2154c6d8a820842604c5af1c112f4e057820c96fb10dc1294b7585ba0d7a588c3290a862c443734b43868a0c745a14aef866a2bba5b5cb6b0c1d158e68385631a01287e694875f143d2dce1838b6296e316143734b4f9a6635140768b4e96df2ca46a98e7696d70c643b1876b0c8b1a4c3224b698c620b4e169835e803b12d400e4b1581ea2c525b3c03301690aa612882a896c70cd45adc2c106ad1af6367875f1cb507c62ce81f0852712e45ad41f186760adc125815d09aa06641f28e870eca02fc0f886bd052608aa5adc53d0b0617fa310c34d0c41181629e860484cf03d42bd826696b316142ff4a938c462a4a5aac00d01b12b161a58ac4969f15cc697469386321a4a047c227011d03de2d580f6969b07041154b4983ee13f41074b459a521d7c51d82f9143d2d0e0fb8b210ec61a4450f4b418b5a2cf609c846c967313f41084b378abe17e259ac03702ad2cc61318d44965f16242f14b29862203d46994b23865e0d5a590c3190d0a1d4c5904a1f8682287a28ac3390a292c861c68d510bf12c7669b8e6896330cec72e42658d0e1ae413246938d0a1d4c69982611a890a5609084cf052a1a4c0bc4b17868a0d7a58acd5904cd2c46283820e84f307840ef8b94807b12741f6403b807a00ec13c4ac995921b3a587c3351cb92c2e13e804104f52c260b88ad0816f004c00680b6960f13541a08178960b0c942c984b50c0d2c0e0a78ad08d530d04354411386fe044c6bc4b0187160db257ec1d9171d2bee0fd80a715fd2be627e84f904fd2bde2198af186e635e2577ca7b0c1d0446191811115a10a4634982908463) (q (ReplayFast.packedGroup 6 0x1a8c17882fd13c60ee40a28ad3029a008c58d4027894a125c22380090a1e001427e86a3004e012402589e30772054c03787250b861cc410b8dbb18e60534565406f8a1e2b7c36c86db1b7631cc0a68af2809710f421f8aa102a62b7a024c009000a009c28786a3009210f421f8b2515422b7c2e481451b662bcc3a28730809300242528497088e143c00284fd0d460bc42f782fd13c61f144fe83b90092051413e89cf0a06012c592872f15bd012e28783630e4a170c2ba87330e62085c3958d6b0a662b72024c5f113fe143c2f2849f094a11a44fc845b08ba116422a8ae915e629e42e48dfd1b121ccc2038d6b06d60f0435a87631a95002600284fd0d46127c24b84a51666141c2238b5d087a278c1dc8009009205142348aed08ba27e2024cb1f16ba0bc417e8ad9004709f413089ce800b141c02484fd024e2ccc0028a9700460ee43518497094a111c5ae843d06f629a436d86e10dca36ec6c186691b6a01bc5af8aed05462c4c02585d5163d012627e8127166600141dc86a3092e17bc25285bb0a0e111c5ae8a6b0b8e10f42de8a41163e2d7c139804915b1049e28180050ad207b454d40058a0e13f43518497094a111c0028b3316ba002434d8b1f0b8e117419b814f15b1002621e86a3093e17bc252815315b2315c37086791b0605342348aed08ba387c323857914dd0016351850f000a2cec0938c7315e605340028008824f1a8c3748d6b18ae2b7c0a9800983d62c92002c00500121a8c28785c303aa2c3421e8e3680130014004814915ca07645744009829a075457240058b86143c2528497088e1a8c002800918e61bb437a8127087a2cfc2b885a7050a2a62093c6a31c6d00262528497088e00142e186a3024e053457a8aeb087a116c004864e824f129424b8447000a170c27e85df03d6127c2528467164e2c6c22d86e2800b143c3518be505460014639829c800b2a6414284a5093e0a8c2348be50b32170c20786a30be21ba43768d6b0506360c242805b0fda10f47078005024d1fb60f58b1a890b0a8c5f2829d83d62ba2093c45d14e212144f6812680932ccc6fc86db1b7617c42d885b308a60a740248b128fd727a44f1857d13951b8e21e8a6c8d471b8c351874189fa2d1a371c3990dc51a8e28486a28dc7142427e838f16651b0628182128d7f17c42d845338a660daa359c5c3167517562ea8b608d470e641d08b2c8d370524576461180c625b2300c41d0a6a095a2ebc5390a6e24022e7c3911bd9169e22d85170b4d155626a833f1b5215542c0c6970c2115fe2a784448a530c5c29b8256891313246e74371864a12c474042df8d0a1d4c0b68d44837f0aec59141a58afe1d0438541a3834a068c5d340dd84be0a1c16386c10d7e1d0406e81be85930b241cd83a919cd0b265d58395174d00be0178ce7073e333a101c25f037711044e741a5871e0e6c5d0402f872a00ba037c45d0911012628d8dd4805f334c1c78ce6803f174c2e785d709fa13dc27d801f009201bc3608d8b03763a6c0d2838f005e32d47268cf6834b32ac66d825f04060692037c01f09f613dc2e981bb00de012400f84fb09fa175c2e785d30b763a6c164838f005e32d467b8e4d0b0210f4351853506e10b266678cab19b6097c10181a50d36037416482c7047a0a1416f8a99192106fe2bf84ef037d01be024801f09f613dc27e85d70b9e174c2dd806f0a5218045d98b8317321606017843d04be160472646018ba613ec00f8529174101be0378bb107463362037c06f0a530e6c0d1c3a3199d01be29b853517062ecc5d0843d00de00bc4b94049834613ec27e85d3009207746314049809214a429b85350346007c2e785d3071e27bc4bc8cf68a53007c27d84f70ba606ee66c838f19e5068e4e6801e8093091402481a311c9012600f81a309ee173c2e98b591b0217fc25882450482285c23f8a1a803f068c27b84fd0a52173c2e980490376295c4ec8e8300aa2d646c086010526256c51f8a511422293407a81a1013a14e45f4801f176906ee02484fb09ee14a42e785d3048a27a45ac8d810526278c4e081bb13bd152e62d843d18a506ee29c86e2809314a42e985cf0bae13f427b84fb034601240dd836d848a21aa0ddca3f037616ac1b68a59149e155c2a68c7f04be345a1b6ca590fda1fac6558cc9198a31742ba85350a620db436d872b0a96155c66341bb8fda276451f87eb0b32291415a824b195633246628c5d140615d429a853114a229341b684b30db6111c3958433037616e45298c8d0d660a544cf4049940a2a1452886e30a6e01245084a058486091402489c094072a4466449cd8bae174c27d89cc940329ec73c49f3898e37c473c49cd939a32aa4f7c4fb09fa3a6a4e6c38f196910b65c8843d172d068e4f985d30b9e175c29484fd09ee068c21689cd1d32064c492841f13dd27ce2e985cf0bae14a427e84f7034610b44e68e9913e6064c49249f388fe11e448b891f150a16b446082b511a527c6076844c93df10ac65d49cd9d3227341208a2293db13242728d87033112562518495088d27ae26b8e408e87126c27646e39402344a059c0b3079910b62e985d709fa13dc0d1842d0e850dc63718370885b174c2eb842d0b9e14a427e84f709f6273429b8193110a14dc447847908fe27aa067c4c7019d27ae4458e9d1119271e259844692f3) (ReplayFast.packedGroup 6 0xd94262840a8e071e0c20c8702977f12d45634bb588321fc25d9c5050a022c6a3bdc77b082e1e0a552c33d15492ec618783fd0d512ebe7038aac94a31d4c3428aad14a235125cfc4d71c112e5e6be801906fe11225c8c5930dcd2e2e22f81988e0713441b183650e05206e40d87df03fa205a5b5c41308112a960638b6a892b093416683f4828b0dcc55285730d5a125429781451b592e0e15d804296ff15cc2fc852f0d592de61958a9096d70d8c1b284d31a6205ea381cb0f0a9a1c0a3e5c3930f952d960ae836706ca123c34c8178944712bc5114b638b8e2a1a5afc5af08d91dc65af82450ee12d863b18e7096bf064c3bb4b5d8a6a199210bc535042d2d5e26c862909d92d4e26f8e40969f2b146a741818dde06025a6c901082224325a5ccbf175a075c65041a79a521d7c0d34b4786ca0d9c35a4aa589661c9c6a280ed0eb62a946d345c1866a0c341ab85c10b8e33c471a49b789ca131c26489bd090226da55cc31f09722ae259fc45f08b6306259dc6e70c792cce3148618879f110401583ce966316a43334b2f83963282596ccbf191a073c62e4b27836e2f2a592c14f0cd90106284804108991816318831f0c092c8e25c86068c97014c041864a879f03841e74b1f803e2cba58dc32b1c252c5e1d18c0496270cd42638b6a8e7f04ac39f4b0d89ba16a431183510c392bae26e8aea96131a44694875315eb1c7c68f856b09c92bce3a9856b1a3d2bb6121886086f70e6c1bd4aeb82723022502c4b5140904ee26f813a95d30c7458b4127864a049a572c4b91cf90566314815895bf0c445984add86462c224e1c2f317150cc616789c284db13dc1984005800a09b256cc2db1aa12b4e1948da09597184c7044ac7863e2ae63138da0956b188c00e49dd968a1b3a4e4c9dd04862722550c585065604146d18a9b8a021132119c3470c5608ca54bca850a1211ba548c6251b4917162e28bd504363292547c5ef1a1d29ee1a88302834f069c3544a7982a21122538c0f5058216d2537c0c70aa2104c5e74a6d85720d5a50dc2d5143529ae2b284e494a315cc5284a69828611b2326c30d0c9a350a52cc6d1037d19e618682c10cf217da529cac706ad29460768e908cdb12f43364a45862e1802520c3170a6e107c12b45c5843e08745e541c98b8a077c0e48b8c947f12b42764a23884613b250dc13908a128162c28d2e94071374661470d84ba1c346ab49ff8c7e35b2152c2e9054927e61598d5493df0acc69a440d88261032396c5930e59175e20f841911d5082e49189270b3a233a0b8c5d7110e14d444940b583ee27bc0b880b5041613fc13f426f90a6104442841718636273a05ac1f7016a0c6c1a2817104de0bbc181417183ee05c44f7c1af1a4105c605a852f000e312c1a2817103ee150470182fd8456004c0e3427b86f62e6a13cc27904f607ac0f48b7e84f709e462c81ed16f109e60ee8278816b064c18d82fd000a09ec2f785f1068a0d7c2c586368027004c00680b48cc7198c0bc49ed849a0b3413e446b8a8617aa09dc437027611aa4f1c68b02a5277e2a185be939f07dc72c8d488b6b0c2c2da8152939b1a143a98b4e9397139437083d493831a143a98aad1a76350a08dc07d023500f6248803c82b316ac0ac45e18b5617824cfc7630ed21a1434b817b01bf2ab406f838c92f3196c4b9c2b31645008e24f85f1094a008a01dc34903ee0934625875502ca0bbc01d801900ca2d324b6c2ff1a4a36a23b9c2cd0ee521ae2c38e968fdb0c2c0df434b869604c41668e468fd718fc38c461989b218620a9c30b02a51f161a6861e8e9718c401f4675868619d23a2c4c7080915fe19f857e8deb0d1c37a474181da34ca33ac2cb1c8d078633a81dd03c2072464341f3867e07ca39aca1f1acd1cce710807889e70c6c279473186761112397cdb9061d1cae313803e8e4b0c9473f43019ad20e4a178c00506020bc410746f5863e2ad2027c539009d1b96186848c8d630c6c35846e38c4600fa370c6fb0e451b6e70587208daf0ca46b646bd88221392359c35304651ac616c835e8d47104c1e08bae8d37161c31882f687b3104c1ec468f820a1a9233cc6d7156d179619a85e48cdb0cac0ba44f3859613ca2d3c31b0b4d193e25c81fc8c8f161c192827c8bcb0c1c35e8b628bab092c15b859f0529171662781d3170116d63588d328b4f0934165827c8ae3045c2b4c59908d914ee3a88e768a670c6c16c834706bd149e31e85dc88df163423744978962136431284ec890b135c2344459868a370a223c39b07560e8c666440789ba12aa1bdc38f07322e7a19bc3a117490b9e26483390d1d05360a68aac854714ec1c9429d859a19b2139c19b033a194a10bcbbf0cc9075639086850ea62ab42208d44835713946b2866482a70cd41ab406789be019a0a6cd530cc9051604a8a06824f164c724406f862e14dc2fc404b8b8a0b9a002c509000901263908d1c804f0c6469e8664804711a42da4005804600143a040238ad200142818b4a800b140c013800516ae13f40114027804e17c42ab40278aca140c2b58b64804715a45a9400989fa0ed2002c5070012143c00284fd0d46125c2f785f1094a111c01386b31676149c39887351b761b0c6398aeb00461104569814507722a3c3f58db5035609541398b3f08a62c6c3a582c680472cec2528497088e))) (q (q (ReplayFast.packedGroup 6 0xd9e0b383610b52199c2a382f7051e0f843f8436182da318c14743058a8e0a3c1f0880a82db059c278836702da1e4c1b0816705ee188c55a8a931d121c6418287e50fde25cc3ed416d851e05b41e887210d0a1e743c943d1844a0a3a1b3c1fd051e056c1b383650bce0c641e8848f0efe1e2c26186c90d061c7c3a8838d15161392247c28f02da07f418c85e7051e056c1b383650d921dec341871f0ea203b41c684e51a8a17e404a840f0ae614bc54443d189e2059a1b0c6d50e0a1b443428167051e0f4424785a70c461acc34c84c306c2139234cc1670c461acc2dd82f707fa07f440787f51652346c3ef881b01da0b6c2c384b904fe06bc3c745a7851e3474405448f8d9e07f4147815b06ce0d942f386c9098a1e0a1e8c6d10d0a1b3c0b381fd051e056c1b3836509e21e743c985e70d9205b62618c0482cf059c14783d10f7211ec3dd85a702d90f460b382f70f660ff43df828f03fa123c34c87bb07a21eda34cc3fd02ce1efc26e85a90f6a0ff40b387bf051e0f842a385511b3a1eba2d3c16707fa1efc1b185e70f361ef2247c167051e1b543828d1d0f690f463f68aeb0f610bde0b3876c82db1ed40fe828f02b6131417b8d1c82cf0a3c26481fd02b60d9c1b283d102ce179c18c848f0d8e1a343ad8d4502da1e1a0b3c3d10dc2059c1478813090211cc40e87d510310f460b383d10bce1e4a1e8c167051e13240fe815b06ce0d943638b470eb61c8427285a707a215cc6a284191015169e0fe815b051e13241b28367091e1a340b380ed0ef6399c08587e087a307f414784c906ca0d9c0ad848f0d321b840b383d105c20c2c188831916ca1fe43f081170b4e1fa428a8be910310f4622681fd02b60d941b3828f09921b1c3ad816707a214bc332877110020dcc36287fd086611e440c477183fa056c1b28367051e1324363875b0a5e19945a3872102ce1dc21e8c1fd051e13241b2836702b6123c346816f012a38fc5a3872109ca103c363875b02ce36541e8866510021dc635e880a87a307f414784c906ca0d9c0ad848f0d1a05bc5a3872109ca0f443bf46e182ce0a3c26483fd03fa056c1b383651042179c18c877b091e1b1c5a380ed0d1a1d6c390816f1a8a17e42728095151615cc0b6852f081e200c544881482cf1b840b38433096a1dc42ffcea50bfd1dc60b386e1051e13241fe81fd0f3e1e5c3b8881f140a03b469987951ad11dc63cb87a106aa1dc42dd863e8f2f1e8419986e102ce1e7c3cb87a51a521b3c5ad81bf15d61e8a3d2c28f0dc213740b38d19022e39023d1c4b50e5a1f5a3cbc6e109ba188c0b3828f09921e5c272823d1ba21c7c3e98243017e34a41a887cd1a3235ec08b8aca8f431b840b3879f096a0a3c3bb8ac7176a1b840b384b508660a3c26481fd09ca1c843428d3301da163c225479587fa1e54147479f896a0ff40fe830b06221e7c313872d0fc51e7e25a872d0fb11e5e147841910111e5620c880c82cf1b840bb81fd02ce1dc40ca877704661e5a3bbc3fd0f290d86147841906c11c0e2c387768dc30a3c63186e10e061e42370c28f09920ff40fe815b06ce0d94370848f0d1a1e543cec58503fa188c55a8b59060a34cc0768a9a8dc31614695828f09920ff43ce87fb0dc22f9440146e187fa0a3c37085390a5e1f3c1948da28f3b0d8c3cdc62316a11dde19289ec8e0731cc14743fd86ce0d9414781fd1d421d8c3818691061e131c39084e50d520ff43c147038e061db60c4876c8e071ddc381828e8f3315943074797851e1e1c24087908c070c7c30145ff896a163c2ff478f83fa1f2c3ff477b83fa056c1b38365175d1c061858121099e198a15bc24b056e15ea30dc53f0c0d13c60998a02881716f46a1408d811a00620fec1fd051f1dc43c741fd851e1e8c20c828f07c234742a3854d0aa21c7c39087290f5a1e6c6b887530cb60d4420580bf09e21eac0fe87a9090211ec3d287a7096a2bac563872d0f3e1e843ce8307037d07f6147867f0f4e11cc3d284b51a56188c0fe87a1017a186c6cd879d0f2e16644fc879e89e30a3c037879887c31064380428f98ae1c0c3ca8af513960a3c5504361900e11cc40242f7968e1c82147c28f1022188c5d9836106c6333a147cbb305ee0a3c1b083630ef6332a17bc28f0ee210aa147c28f0c46160c17b428f86c60d841f0828f17662cac25e8ac708a61dc427887f303061edc264833316ca045c23685af0fee2a640aa814f191e329c5fb8287178e0b143f347f788520eda1f0c4dd086e04b4234428f89ba205c1f0846909460a3a1f0c137015a050c336428f8bde057c26e84bd09560a3c3fb8b2507c213e41dc4b258a7a141451a481780f602b459247f789f20eea056c0a7015a00623dbc8170f6d1fce3fb84810fe52a9627c84f716352a864108813090211cc40e881903061ef43eac80b08321c0455285470cfe1f524e5cc7d15ea2a843c946e186c20d9420e89ca87af1af437083d698fb314c3c88c7388f61e2a629c2a10a0a1d825f4c4dd1c811c0668e870117d12bd60c68c530eee13242f3815d06ca0d9c364875115e9205e24087ba9023204440b8481101d204623d84731021318e3c584730f0d315e0c6877698a7060c3b64c098c8201d2602c4c5100d2fa61b18365098a10225f2c6e704861f3a3cccd7b0f312f5618681be97970d4c6d5440b86c6) (ReplayFast.packedGroup 6 0x1aae07c81830f26166453b86ab0eed1e4e13a81990ed21dac382865b136e0abc39584810b8223723bbc32702060a7c3bb476f89261dba3c8c8bf1cee24522e8c9290afa22fa1f6c8dd0902238a157c917090224a213ac8550902216a10ac24d055d03e627180f90dce00fc352863f0b9a29a20d1c42b07d903e605881a30d4a138c08080f90f0e050c0a7846d00d61e4c10a863d0a821744058801f04ea178a10ac6a50a82053c05883270f2a07dc3c882148f2b2d040e147938d1e23b4352814f0f251e1e3c380188f2702c43c88c6c8347068c0c189df01b5068e27186a5028602fc3ca8183029e11b42cc863d0f2614240d188f507ca213a3c9c79301b51e563528183029e036c3c8879383ee02c4193820c8f2313f434f41ef83de2d2a3c7c5870dcd19ce28484fb0a0219ca0c0c34f03011e2e1da85d308d91e261be89c68f0f377457f4783802e10dc1e445719a521d7c583857103311dce09c87728eff0c1c4b94757826e1d5a3bdc1430eef05d4055c0a501550ff631f83fc8ee30944547476d856615f43264073886612cc0394757825a0062395c41d11fd1c9e2d4846c8e470acc4334343868635621edc3db085115ee172857a815702ac00c471d897a040c2c382db1d1629d433646e18c463602141c28300151b6e56487ec8d5b1ca418389788d330c440b746958c562dd233ec0131bbd19de2978a348cbb0dfc2264651812a03b463a464b8d0a348a1d2c3a509e907be0f78afc8c93108c356464389a22bba09dc13b0c9518ce09d899e81bf04ec06f400b8276002a316c13b0ca1182e09d864289eb04ec27a428182761922104c2090501154e2be8d148a2f12bc2118b56888b154c305851708110d8e04a83f286c3103c0a242e186261802156cb7f1a850a3e126817283670b2c0d942399a9a39820d5c4d30aa2031c6d48695081905b61a38b74823b05b442b818b0239064616d893a823b047448d84c5120d0476147816d10ae060c0c881ab023a06ac0c888391242241c68e854d0b4e10643908723088a237c342873d05c20cfc318816f114a247404a88730a4615bc29782411abe22320d5c839123e08e444689071a3a106439081ab0d0a14bc1c6809510e60ab412288de855b357c15642d985b202d211cc363123d064641c83610322247c01f88fb15a612d448882250e421a145948ab3117506461b08839032222940fb89071a3a106439081ab0d0a14bc1c68095047222ec190871c847320e44838d1d0e421d4c6a285730d0a0e3404a8aad01da10640d5852f0632180447d84e316de31d44884191832208e22b0c5611729169e20c846b8a9a2e52134c4190a5106460b6818910ad05b60b6819104d20476313811c84d306441b0826907fb14fc741426986c20644194816d152238441b08191065205b41a3872b0c5a189c48d887304d222945ba89070852247420c85231a0213dc5a4426986c205b40c8862707f906460c88269051f246c0c9811c84d3247c1b0816d0be2169c452835103ee0a3c41c815f064e0c0c124818d11be0c3430088fb01621a944f080ed020a22ec4888e770afa1d5c35c8dd704d10a3e1b0891f03fe1e2414788df06662c2468c817b120e014c68e80c3051a1c82147c3190b4e2294235836102da0c743158b21123a1c8430084e509020a3c47d45eb80a60304146c6850ea60a32235c36108d617ac45281f7120e063446f830d0832180412b8d3711f517ae235818d0473237c11c887288d70d840ff8789107211ac4528907083234740d5871f0e4214bc69486850ea60e3404a8d5f11be374468c80c501060a322d3c9070a930cf420c848f818e1222235c4e306c205b40bb819507fb08640bb831d068e0d7c439890701b60b4406388cd03862c9a1b3c6cf0ea22d8c1ab43659aca1af21b1c537062e095c20c8906851f103c20f828e82db24840b688a512da241a146c13b06322ab40b7848d01c200946f141fd868217a40ae8d290ebe0a341c241b3863609340b9816682db24840d9836103fa04741b3816c836724841b18365111901060d9850700810d960fe8243031a237a1b1c91f124207f41b188bb062604740fb8345143e1d44246836511f50d8e0fa811c860b0c34651868b037d07f60fe811d823a237a0fec83903fa247c1b183fd0c660c1448d43fd907222ec188834507c224740f888cd063e35621f0c31f07a318c45ba436383ea0d820fec3631686223410c878903f90d9e1a284d503ee11ac50f88fb0e3e08921b2c34503ee17ac50f852f15ad0d8e0c9891a86c322341208872860b0a2448342f78db608920fec13b05120c5403785370ea21d6c5038d290cb2026458386a903fa34ca147c8ef028a24420fec0e10c9507d616b80b4823b091443940cb89aa17a4199815d060e092c5778ab70cc615242a686cf023a34a41c286a9010e032c33b81f48323134c483416d8322246a092c13b0af2014c69f87270eb603840788659024a0e346cf867c82cf1a443b18199160e166408b86748277059c1478c730275059e3bb8167051e0d4c1b183650f0605b432e80bf1b5505b614784190f0504ee3c883fd02760bdc3fd82450f8d04ee0b3828f02da0d842d486670a8e04ec1f088048277059c1a983611b5616a4333813b06ce07f43598623060a2dbc2a3828f047a0f843e887dd0dde0b6c08381b1125d)) (q (ReplayFast.packedGroup 6 0xc841de8dab0ce61e2a2ecc76d08fe1d821dec4e30c7a161c3b682db05e638bc3238509029e11fc3b083bd0bb2174c3b747278e4e065236ac5950f111b2e3d4819481b32f2c05e80d916aa35ca2d6c9690902259a2bdc34f03ee0a7c16d81331b561bbc0838aa302ad0f5e25c8b8487ab258424089628093021c36a857b116220bc46d83110092237468e871f0e4234a434286f90ea6399c0b780ed012a2bdc46c83c1082216b44718d3f11ca0ca425a8e9f06d20f5429787a9109a35241eb45ad91b6236445880ed11ba13141888a050c022392024cb290d0a01222bdc08709c606543d480870d9616b43c1857b0f4a1c8439486850cb62ca43cb457b810e15ec36585ad0f0604cc68e87210e521a1432d8b290f0e24545b98b5f12311e0e41e8481106d16b604384e3032a1b2c043857b0f061e9439087290d0a196c594877f0b591e960438d1d0af51e0e41b87830b4e21023c1c2c9107e39dc6b28d1c8d971e0c45c86cb0f33120445f46cb810e15ec2d38727118515ee45b8835120a2dbc594890d0d061a143af86d10e421dfc464857b0f4a243c26383350f3213922bdc8b716521a14368890b188a15ec36547ab8b5e0aaa3d2c4dd0c462b52393c1330e4d1b5604384e30daa235c458882f11b6105426284e50e421e743428b2911ba399c076875306221e944728adf1a8627342b984b3089a109428480788c17182c33546d58bae021c2718e110daa1eac427848310b51eae36a813316a623b23d4c43300cd1e7e485848311d51b56043879f0f521b543d287ab098a139439087290d0a196c594877f0b5a21523d5c8eb08fe241236ac79f09c61b5426284e50e421ca432d81950efe1a1459485ad08663a8c46984f10d26054c46a45ad8b5a232a36ac853121a2dbc48284331d4623243bf86d50e0a13c427284c7121d1ea642488b7098a139438f875f0f520b2458788c28f5322cc46084df08fe22e427881331c12230c00f8e8e8f3f20ac4118835098a1394394865b0efe20b42d6c5ad0f3e2b123d3c9af090626b23d2c433096a0ca42c28b6d1b451e866ef86b3815e043a164c6230d6500be1648039005d1e7e0be846c8f3b238c24188d68ba3372c2e8477b8ef624622e8c5d112291e6e5b789288f2f23743c8c8b9122a168442a4137825a04dc3ab8ddd1a151e1e46e8837122a1fb4465478389c6021c0ca477b9082230c5b7892c8eef0c34185883e8edb24642bf88a28ec322742bf88f48e470ba46df461b82c62b6a2e6c5a90b9a2cea2c1c3290b06186a2ecc3290bb2186a109c823109221545b7885c821f1e1c0548018810f0c9c04384dd042610cc25b810f020a05d405286ab8eae11a2326c419083a23da109c0870426168e2d78b3c8a5b1324262885287af226c6d488da8427138c043821313c210a429683d70b461ddc03d861f9c520eea2d1c4dd0a3f124c23443d78206052c0a48af90775084e04384dd0be2138c29682130a7e2a9458d85050a0e0f5c21480b104210f5e25e815f0b460ef43c1807b01560842109c3d7010e060c27186410a3e084c26487908b7f17c40fb8a7a8b4702c42a183ee8b430ccc3654569864e0064055810102e914b61eb88ec8a4f0aec326451f909a1db442e440388061c8c4324403857e0ae445743fd9726074c64243d7810e0c9c1eb83fd026e04b43bd43fd8e4e021a1ebc5a909ba124c2334365883a236217ac2531b6d0a8629f821084270c9c05882130a8216fa109c4dd042a0bd42a08212842b156430f41158a3e0852043c08701f3239c065c24510f5021e07c8115098e0d941128115010e0a840c1871d066a131c0ff871f0ebe183c1d282191682169c42988b711920acc06543a58b4e153c45043658b4e23da150c08709c60ff2111c2a10902088c48542a1920a25b4451428b91a21204465422392da22a208ac11503fb21340c8c28911b5045607c88d9098e089438f875f1ae204544628ac5017e236c2a6840c822b2c6446d40878d5603e41938087096e043c56782a1030604143b0817506d239442b98095014a1d5c08a8223150e07f43ad81911205088e48083d7121907f654387510ebe15a471a411591ca22c446c88db06260d946a1408781f2021c49689031232060c7288115118639dc3ad81918e0a1af44874115810e239c496830d01f21aac0c18e5110be045419888d4822b239c1998903121e1af4394865b14da21ea043c6ab01f207fc0c181910f2e0cd4043890111820c1c08a8357057e21e20d4c96d1219045626386d50e0a1e72043c7970f4a0cd426384e3010e0b5408a85270ae62a1c3a8875b035234a43af8705168a1aa4307840309c90456428885306ca1e7a043c7970f4a1e843b6830d066a131c3cd87a7022a0a2c2d085a31a3e0d5c57786cf0a5a34a40fe86a90336088c04383a48f4f231c46588af11920d9473b476d90aa212c3b688488f4b16642d68e350ed6196c3d088c10f471dfc46947a1898e38d43b4870509ca2bcc3b1479f90aa39dc4244797898e23643cb875b0e0a1af446d419183221aaa3cdc4c7061a1e6c30088508323040c0c8479d8d7a24323cdc335098e0c342718b070cc61a441588753150e15cc293479791ba239473b88b08d57314c07c81831ca209d43c986ab0f231e5c49488ff12160d943c847978902237448b867911711e4e49584811231) (ReplayFast.packedGroup 6 0x1e00d803503ee138c00382d10272035c09b80af07b604fe26e86210b5e0f8a09bc2d1031204fc2a086c11bbe357a06bc0350036001c0c4834503ee138c06b81370c6e14fc6af8557008904de1688189063a04fc28586c081af006c01a8007031a07d40c4831d0466189c575852d0c9a13944e78721012a1a143c1838d0951001e01a801b09c6001c09b80d703ee0f6a06bc18d03ea06241a281f70c621b0405f80d7030a10cc0d3816509421aaa0d3c1890d82365c0fa8541068a07dc18e82f11b1d06163bd82131a4e287c48288b70a76243209bc01b006a06340c480eb83ee0c74075867d041903ae1a281f705fa1732003c01b046600d40c4834503ee138c00380af01ae03ac0b284a705de1d5c203804481d7006c0c48d97006a07d418e82530b7d001e00d8035063a001c09b85be800f006c01a81f50312001c6cb8252800f006c01a81f50c4e063400384dd1bd6184c1fe8e08800f006c01a834503ee0c7427184bf0b9a395c0c280eb000d061625283dc826f001c07582ee80d722b442f80c7121d01964548da9121500d600d8189063a01ac06d855b089200d42e28343038500d6035806500360c7427180350f2a18dc25a853f1cdd00d600d835d031a138c035806508660c7409b8637096a192c365814f006a112c2fd85071bca078457b852a826f006c0c4806b00ca0a6c39184491ca2175c2a5848909ca031c38f81a7121d01ae00d84dd068e085400d823300ca13745df8137063a0d7421e81851562052472040658036062403581c90dce01920e4c06b003606240e484490ab6036c2e241d183a232340e98b9883a307a422841c980d6006c1a384dd042901963ca806480d7006c0c6818900d6019400d8189089218c411d86b280d7006c1ac835d063a08cc26e8627026e1c9c47681c900f6052403e806b08d20aac253826d03c501ae00d84e306ba08cc09b872711da01ac0f08509076907364858905119220d415b88b6839307441ba8ab104da13e427e81c9039a372c48a472790ee120443844898a9612241a0833d11591ace43188790d6621ea373cc6503851b2e271863700360d7418e8ae503a3138c0e8464b9b821b2a21ec52b09fa10f427b837709f2083c2268ae703f238920c2c31d10c621dc43788791a3a152439088430ea606142fb882510ca390c32541d1885219340e846cb90c615fc43d46b390e220940bf8744891312242a5429b8c9a11242bf829a8a97211c2bf885e89531a64460447190ba3a34496445990922ca441142ab8b5e04e41554449908e0fd6450828911590a6e487885f0356240a011cae902960c741a181f5068a07dc23680231b2e0fd20ebcae9068a07dc18e84590536075c0fa83430cde00541fac25315560c0a17ac261088228f20e0c5b308d902be0fb83db08b20c7405782d103820fd412886b3139d02be2a08deb03ae07d41a281f7063a357c05780a90eae19bc00a8407094e0bd2203c4dd0c2611c21f1c229055503ae29784a880d7062406d842900d6053c0a4807b00fa043c21b846901d613741edcb110c6d01ae214818901b60d7418e806b0c6e1b9c1ed850704f10f6e27c86e680d701ac09bc5a3038501ae26e85f108522ac42a084fd087a0f6c1f180af0c36043c09b806a87bb17c420343db88520f6c1ee8210887b13dc59c40eb85f203ac6ee442d89ba188201ac039006a11221fec43301ca119a0f1c4371bba12920e8c3fd03d207420ebc54105e107360e681d703c6072c5c3843d1719078e5c0843d16f5075e0f181d7189e10f462341cd8a961b2c0e6842c8d97322c21e8c8083df2cb436581d903ca31420edcb4b03de2e640ed8c8c8e47162457346cb965e31e2360cdeb0466155a307c17f0c1d19ce25384a485bf0b7c34845cd83ee0c7410641d183a22e22228c1d1171d04fe0e0813f08a1142e0fb8ddf041b1b0410644a5894a2df418143a58a9e26c2111c8e3105e231446e82b71161021e189831112b901260d588da8037006c04384e30d95006e024801b07d90126111850b009105fe18c817e8447138c0438049044606541d285d88447006c111857b9136239c46c851f883a15fa285c08709c615ec0ca43bd89be04cc0c04223810e138c393417f85be1d8a091c4b50e590366249850a80e3042c57b406584ea088c3c9401b810e138c0ca8065009207dc1908133053e137c0c081ad17a6006a032c01b01b2048c271808700921b2c0ca83a500e21504166851f02fe01941de40718b3201c228fcac50b6501c6038828b05720aec43b43bd853e0c841de81af1bd10ef66d5810f015e1c8a1d2c2db0b9a162c0bbc01f0bc5048e27180870bb2065206cc4e3010e012400d81950e4e150406c83d70c81006e2718087032a04cc26f8e41003501c63c1879313c638d2026c9030822243a00dc3bd09c610a41d2864d09c6021c0ca804902660a7c26f8181020e006c0bb84530a3e2ffc61988ed01c20e2c03e8bab009a048c038451f8092021c271851e874b0ef404384e30092147c32686730ab61e4c1d28d068ce7138c04380d90329147e0ca813309be190429f85910a3e38ea2ecc13308d90ef6271808700920b6c0ca8133053e137c1de81f7069e06046d58107154638121dec4e30852138c04387270c9a156c2ec83bd1a0e0e944568551121d0ef6271808700921c9c32681950266))))) (q (q (q (ReplayFast.packedGroup 6 0x34406982271be9026e04d89f4859f19bc13e82f9161509f6224866e818f1d4c34280c70e01094e433816b10f5044e2c8827c818f0e3472a8892813727f40e489c480e710cc0894065823a008e0e2806500e6008c26480c7013508761e581710d0a1d4c38083930cca224a063c18d000e0894390868504a501ce0e2872d000e08dc4224065843a0714032854911ed019639681c5013608740c684e300ca1314167807300e218dc06d85d708562f44063879e859f001c16743a58a6e1cba167c2cf074a1524487865d0f59131604d821d038a0f6c09184c509020e92262c5491215019603281c4867f120441e4065957208cc003806508661b52032c2cf067e01941d2c5491209019616f848100c90cfe11b8796861f0c3c699421d8136071439684c510a2063403983db046621741d2821d10aa217c411833f0c1d0e962a883a4898b131442884c7000e09d409180710f662172262c85110be063455c885d0f6a001c2eb87a7098a1e2c2728721086612cc3a9853b0edd1ed600380710f1708dc3c547b3908a1ec62eb85288f5f001c41788e50546220a16fc31905bd1eb6486896d12591e96063890c8f2f28c42408a388f2b222c24088908f17262424089868f13090c4a5476f926201bc49c469b91b22914472465d82fe3a322e0c7510eb634a432c81790cba2ab22b5c537062e170204dc09b047a071204dc09b058e071221ec43d14990b1e2a4823b13b5026e0e2823d0e5a071411d8970810708f411b898080a71064429400b86160ccc2648225083a1c7c39087291ba234a4342865b048a346428a8ac106ae014c08c82c70106026c00541c5912e02de05b872d038a1dbc42388ad0ad61a6c18d81a70f121e2c0b3c28f02cd1e2e55488988f13069c18d8473031a1e2c4a98761849a2b622b5c69b0f2a15aa34dc7610d361e2426488ab10fa0f6c17b889e8f1306344aa828912a11a6e4c9897d132a1a6c1ed84c712660bdc4c8476f838a14cc05b456b915634ac45145338c5614ca2b2c5650ad61cba0e2c0b70f1214340e28795064217cc00384e30c7a1b0445141c5816e1e24396850d0ede071444d479588e6069a0e2c1a7038a2264264879396121452353c10702ad182e30586a681df03bc09d478b92aa2aa44a747898e5a366428680b70e3a22aa3c3c58d05b62b3c0de8323150a2ad427e8e52816f22a405b847b034d02de05b87618ec221f20f3c4331c89037e02980df1a6502de45588a908f602dc091811c816f1204451408d89ba17c42198071053e057c25b866103ce001c05b84ab06f202323b8c41d0ed91dbe4c7824512dd1db609082e68e5b1cb4365818911350f6e25c83da8ec3072445046e78cae1b9a3a2c1c9116d1cb60c486cb047621a2392c47311b919de1c68665012a19da167c237104d071616785ab03891c8e68e847312091c3668e88da8e0320fc03788268dcf115420446db883a27ca08ac353158a10b42d7813d022916f625c85430b7907e60fc8afe843f131c10f46cd846a2242365c23d048a218a361c41912191b0616d858d1c9216e62dc85dc8d7b106448742a989662e5a148c12b055106de12581b70a2a048414846b397520e645d142a585d60a92128c25101fa397a344c2bd0d1116f61928e8b13fd09ae2de826a87af14f41eb46ab93ba0d5a1a6c3c10b89002e361800a841f057426a830b066a17a40a98aef0da2153413984d506160cd40a98a9f01d616d4367809b01c234a409d817a835f0ca40fb81af041d099e1888266854f104c73141c5869a0a9c0e28e468d13148c55f467d81f6041c00c46638b12177232ec117154d05be25a83110652399c0b780ed012a112c2fd8d4886b310cc1ac464b863215f45948d53159906762b9819c8c430aec106419d88be172a0cdc19b033a0e122ffc54d0e5d17362188e6b0aed06b60d680188b8b132c74945c18a9e1cba2a5c32515210bf626a815d0bd20bf413b44ad895a112a29dc319138114b62f4843119ae396a022c0450b99027629c809d07261a241ec450b89d632da25fc59d0db512a6194853f09f2181a253c1f706921dc213dc44704f5129658386a91ce200d206fc0e101bd12862bc82c1026d123e3148e94891316a45994451822e2e7a187c4c70d061a14346875f0e421d741878b3709c911260fd8018851f0b3c147443d94220e4c4ad44118a2a282a011c41100450b4e31582d2855707ec155440b86120c1c50442ed85f20bb413e44078782236a1fec883072620ba1f1c16b13390d9e18683350b820d9c368875f0ea6102c71a43dd8a9a299a1edc6310e49049669f87511a522c1c09286a886b312d42ff42fd885e1b22178c309060e21fa177c30d0c010b2e587888885570d246e9429b8512251a13cc377089909b620e80d4816b0b2c05a42699ce21b341f3421f898a28b210ec4c5098e26c2109c213043e08745e44253906a0e4c444421b9082027444a4215898a1af2109cc9b04362f3a106c3390e01078e1ae827883af007c29541d3821219720e4c4c504d1044617c811081af172406b41c385b621aa043c307010d069e003811c830b0c644e641378616294a075c3330cc5035e0f2870c80970794025403b864200ea01ac0e10275008e19e848e8037240c2a7889e800f006c18e8035068a001c1af8189031a0d0c16e80eb0046075a057c4111065) (q (ReplayFast.packedGroup 6 0x42c0238107023a048416b86f30ae600140a08071099239843ad870509ca103c057883d12160a8c20a88ff028a23c2057c48302160544418883515ee02ba0a8c40f0c9a05142eb41218f3a1ebc57b88d880e32174411885b0546120c4288071109d041e0a0807b008e001423c847b1252216c41e88e311e20a8c08388ff11a20514090840f05cd050603d810b008e224c441882711220c6416b847b09061bcc08e88850ae601c46a1888711121d6c382821480f7011c017800504ea1e5447683ed00fa01ec08387831bc20a7c157828b06720d142648141122a0b7c0bd80bf04f90506240811583922412089c47308f628ba083c2d70636041c017411182060c8c12682cd15a1041e1268b02808f00bc0028047020e19840aa8add02220934179809b953a2af46ef404786aa00146cc402f805e0b5c023809b02460fb4023809b0246041e3c58726813700bc0238151023a138c3cb8b050b262a6a034c8c511ce220c11c8c7a808f00bc16b84e3000a06540a88069008e12dc0f34047805e0b5c1f6878b008d01a601782d7000a0b34158811d08f601a44d789bb03922622034c8e3098623446e48061824203aa023c02f05ae0014166810705ae052c6e684dd1c821762017c4e3000a01a402385ef005e019c0a180610382138c0028069008e17bc017806702160184089811c80d301a4023806109c6055c04d818d0cda18fc56e81d1049a045204dc4e3000a00bc0ca834506be138c0028195038e01a602385ef09c60014017806100d2042c03381411b8226dc38f875f10f6066443b859d09022752034c04700c2055c002809b00d2048c08b81411b8226dc173871f13ae34a4583414192ea12044bb406989c60014034409b89c600bc1268ad0808f138c002802f00c2026c1a28046822729cc4d9847b1552234204dc09b0225041e4bd886710d221dc43d830510f101a60178ad105e6093c034409b89c60014017809b0692138c0308046813709342718005005e06540818ad080cf093455d80370cf9018600284e300c21bd40ca8103097a019a030c107000a06c4085814306a2138c017835f1bc2026c030837b08d9026e04d848110ed01a60a08ad11bb601a470b41b1820e06c42718005005e0d441af81c795f201860f1869f00c106c62718dc110ee120404d847b023a10cc2ca8af90daa10a41034107820e044e00284e30c820654081815715f2045c08981db022b01a40e341139b82219c17386ba820f138c002802f0be20934039cabb006e19f456840678b2237ec5c2406189c6175c21581e8808f18dc1af403782ca0aaa017c3231b2100161a78073000a0b6c07b858b005e0344069867d04fe0bb401b84fd0bbe178c3098a99045900de00282db00e608a4017c58b01ee0b6c1a78029025e050c176866e800b060c039800500c205540c484e314420344017867d064a03440308ad10d6e00dc2c8827e805f138c0c48073000a01840aa80d10cfa011c0998115077a094c0198039006e019c54c87ad0ae613e427f8a35084a0784320802f0a4d011e0c4807309c630242db818900e600142718155049a041a002c18300e618ec353867b0c7600141eb80b9077a034c068867d0362011c033850109262e12002c0d301a219f403981130c761a9c34e83250be20d3c0b084e30ac6199c1138449000a0f5c05c84290c9a011c30f8733070227922b1c56300e51c56239847b13f51a9e0898229005204a40978325069e1644167463b89c606240398c09022618ec3d485b68c7706243d985d9813612044e445b988e604722b1c1130b6d149e4e989e913ce149c4ec422981a2034c33e8e048227093409882cd157600a470280d10cf9041e0988cff0452190405e40fb927a0aec49f40738306044c039824d031203ec0838a97059a2a3408e84730f6e026a083c2cd029e0d2c271863b020e09fc01b83bd0b61041e0a7824d059a04c467f834b09c616c45a783bd04a608a427c842b0bae158a07dc073049a0b340988abb022616e45468a97023a055c07d81070cfa060437781fb093a024c04a85d90e4516e603982cd026216e40ab810b1bc116e609986a7077901ce03981130b72062408987b48b731514271864d0852137e0b88d0480e7044c03981890e2a137c16d84e30c7a16e238ac0730b1a06242718715023a11cc43887b791ba08fc44547b589c618f238ac2db02660ef4083825302ae019c05980390926128c0d143bd853e0ef22ecc0c70e4101ce2ec80730e2a3782039c0730e4e06243d9c795047e0fb238ac7c102161c54362844d093614240c0814b15051eb6083815704a609c413f45d98b2a17623d3c11d0e6311ec23c88f080e71f0403983bc8bb337842d985d884a701f40ab41138bde0c94129824d059a2aec28c81fb0cfa044a129c7310312161c26f83d70c9a047426184e50e3e1c843af868504a609141fe44df85b6137c099829f0302041c59a827e8f3f138c3cbc47b1c611e2e11f879483d307a45c981ed196d0ff61fe88d883d307ac0f48ba88edf08fc448446b90de21a4235887a8e630624271863f0e321e541218701848221a232ec41f11e5183e398854d1309059e18d8166861f0c64187455191a607244644447848a0904441437b8c26270c4da4337864a2ad213dc27b088e0dec19b40558c460152262cc3308ba339a224c34f02c2) (ReplayFast.packedGroup 6 0x5da0dec18906a60b242d48b31065a37cc04780f70ce505de1a980f70cfe16a404786731be503d60bb80f50363062446e417781ea05d6121888a81eb029c07a817516521a1439081890e1905d60c48005116103d605380f502cf22540a0c23f10f503d62638103165203d434285b50e420afc089cdc109c9040e002824310fd02b600288c2814f0624743882e810705ac345877e80d3106445b405590fe0904432400b88322222002c00500aa002c396806880ab0c6c053802f0636095400280b700aa002c053806509861cb40898083031a2b6442e882304920c5c42f815b03e5020e12a800500ca11cc005872d10a901a604180b680ab002c0a0402f868e1a52005c0ad00d2095402a81030016029c002806508a600bc12a8065016e08d439240ad80d20954002806508e60154081800b014e114c445802f8b1a06f40174069831a015600281b104aa001405b80a700ca114c02a8069015a0c6c169406980aa095400280b7014e01942298069015b08f454b81d080d309340058255014e0014032845306362b6423981d51462059c4a4405582ee002c12a8005016e029c032845300aa11e4034810b0b1a08f4056844f142101a623984c308a607445188793141d015629980a68017029c12a800500ca1cb405b84e30016040c0c68ae10e060154239806902e9002e0e1800a80d308d40348a468017001408980b7001608f44a2400b84aa0014032811308a602dc0058127047a0742005c255000a019423c80a70016193c0ba8a7f141a2aa4512400b84aa001403284730226029c2dd8453015a05dc19b87c9001628a20bbc0a704aa00140328a9702eb114c0f381d48227029c16d86310b0e05dc2ee40a7814e095400280650e5a0432053c255000a019423d80a7016e1b3447140a782ea044c12a800500ca02dc0c6847b014e20f419e843909860c5449480ef0e2505d60e38255000a019405b8175046a076e23d88e282eb09540028174838f0b5c089859302161bca089c113038700140d8c237016d044e12a8005022601920bac0a700c90506002872d10890456229879e80ab1e1c02a410d88f6216a077c7510eb634a432c80ee81bf1a1406f40ef82f2037e69485e702ba05ec0cd80de805f132407784e5023a1c7c6948515005e090c440402f823a14542a881b0800b001454b802e81df193422785d6814f11ec448406f8ea601bc38988d280df01bc4ac40559a560652023c64d09c900160238055000a090c422404780aa011c002818d109901a6554847314c5015602a8243008e00bc02a810d014e0474034824301de2252086c1030646162c4f640ef95522202053c0550486011c017810301de0a7c16d84c9064622542b8871f09ca029c32640ad9416284c3b88a1880f71c9408e4055808e015408e818d0e49015602a802f053e011c03d82db02060c8c08a8141014f043425d8ad102ea0bcc17c80a7015a1d5c55e81568283132434d4115831a011a02ac055008d01ee25e81c30a063a2a02ac18d1105011e02a800500f6011c08a898c808f001403d8055008e078c0e3897f07ae260c20e860e80ab011c0f1805500f605040ed41e788e62aa450741d5946611cc51b41d1942e11cc50c4141808e078c264807b03aa05040e881e7008e01ec1eb84c90512089451341e787ae089451541d18666071c2c382db09921c7c3908d290d0a05ec0e8817883c701ec3ca41db853625320e8cd1b017e045c076864705da0bcc1158a9902ad050650e8289142901ee002814103a2076c03d41d18486011c1eb8047028200140e8805503b626ac17b89a083b7011c0e881d5868a18c435841d1800a050413a41c785b60c942f780670e0505061218141022a21040e0c2891069050608a81411232064614489048283011c08a814109920bdc0e0819111cd07061ed8903051223da0a0c115090224ac144890a822b011c01780558c460b6c2c3805509ee178a023c005008e04544c3800513160014498898503aa347208ac047104e011c08a8141111622540bf83411cba22220d8c41114310506023806991161e54239847f05b6047403488848277222c3ca8883024311cc119811c822b011c44940ef85b616a42c58af90bbd01ee1218934808f011c002885d000a011c0e48852808f01ec02380ef12d60a244b240ef808e026e0e4883480f7011c07782db013601ec4ae896708e611fc3c4806912bd03be02383d5039216b2038c0df160d011e023807101de0446496810785122432077c219022a0b7c0e485370f02243c503830f0d522c1c04c80ee80e3026c08382db00e211cc23f824314ca01a452b4107813601ee12182db00f611cc23f810700d2072452e41078392293a057c1c911b5026e119811d08e6023648281c9122d01ee0e48a5a80e3090c53040698b521d1a017c02f008e01a40858b050b26140c7004069808e00bc002806904ea1e542648071107a0bdc1eb88fe80e3011c002802f00d209d42648795090220dc17b83d711f101a62f7832500d201c2039c289160e04ec3544071820619b40aa8ad105e60be404d405f80be377a034c24d059a01ca023c02f008e01c4081811100f6063447288e30f3a055423d86f3023a15cc046806880f701c4023818d07d901c6002807b02160504083811d00e213240578929107e120c4798af712022d3418040af80f6))) (q (q (ReplayFast.packedGroup 6 0x10404d84831121026e02a800b1a56013c259804108f20474119821f0136139420a888881371c840c28892811b2c74092404f8082002c0c688268083002c0c6808d0992026c020804f062a193427281710e421d4c10e85f91201013e02a84b50082023404d84c90016063432684e50e3e1c843af86851caa0e4c47b8e71158e029a020c04f008201541b9808d01361324005818d02421b0c27287210d0a031c71e809501da04fc27f844e809f023404d831500aa0104264800b000a013c081813b051211ec45b811d15ee03b469986830d0e1a143af86b90e42066413581128277090443d404f811a0154027800b12160a24081892a813704ec005818d013504ee005818d027620fc0058bbf00a904ee09d800b011a06340e0413b801601ce0c68840809f0234039805500821324090804e822319dc29d404f80aa002c695811104660474020862b011a01cc0c6890d009e3474480871f0e420dcc6948685018e145471e809511a603b42f084f7027d0446039808d00aa01040058d2b02221324090c529015f103c0a2864c80e7002c02a818d1a56026c41f404180aa01cc020808d0016132417b88e9015e23d408187b111e5040e2598ac6817311ec08e40af851223aa039c0af00e6120c120887680e701540058d2b0172023402084c90cba139438f875f001a24b4238807281a720ac2fb883c817308cc23c811c8083002c0c68831008202be04684c914810106005818d008209044a04041801601540c68005015e02e4295804101a620940d08525058631e41ae8c5881a709044a140b9801601540c68d2b107d02be005818d0205023600682411085015602a800b06aa04ec02a808d013302bc44a408d80aa0034422405580160634006800b00aa215441b84c905ee23e40c889191572023202ac00b031a015400280990f3202e43c1409980160484002805501a605f4264877b03822dbc5948099121905f63a288c081a70014006805510ba208c5b7884880ab002c0c6817d00aa0cfc59486850e4234740694055800a01520bec00b031a002c002800d02fa068c239811d046613240d884e50016181432641b18e3e1c843af86851652210473888348347132441582f70c0a22d20bec4590d0a1c8468e885282eb06841618c5c82c326f41f189b8828f130c26489a6826b117c1f24131968a1d42095c32b156904262398854801704240058882825311e446b41098e02002e0848243001a2114264800a8213090c00688450666001443f82f10e52196c1ab82bf10c1002e00584e481a71204485400f95f6003a049c40f0126106406940fd99f633441e98bbc81eb04ac12840618ec61a4403040e585aa28ea069c14514bd034648b84a1122902e6240879a81331a0c34280991c9d02be1448888813334a43af8bb08127107c20c8a4e80e71c7c6948b070e421a1418a8e3d1caa02640708d2902ba17a41a0819b00e5023e16a813502ad01d64cb8479133501be694875f00c32e2c583402985660182007c2d51b260d241488018801b0624286818301ea01d4006800f09c610a43268545005213c432084de8053003432684e3085200a406980f501a235f403a811d00de023c03e89bf098a19042c48278811f0ddc1db406f8986003400784e302fa139426287210e52190432d80f708f201ba014c00f09c62f2c08e84c3005204c4006807501ea10a432684e50e421ca432d847900de0ddc057406f8d0a0014459843d0efe01bc5064075801a02e400784e10be203d40b084b5011e01d41bc809301a21bbc21a83c88127138407e8029137e07ec049858f1c7d01d607a87a9001e03d400684e30852193403a87a6815f05d4014408f81ea02bc06880d31afa023a057c0f5001e00a40a1808f8b1e113203ac4f10b0a188c08e807516b2140458f84c5028e1132006c18901ea060c3d4850d000a042400780f509c602bc196835309c217c40b080e5005203440698d7d02521624320850509fe02f46bc85b7011e04fc21a8297001a0a62057c4e1181216240e980af01fb03f40a18180827f28d46bc41298966112c226843506fe0602072c4b302c204bc09480e5027e0c0c25181fb1afa26fc1bf844d09f213fc1f983eb006635da0bac149076d04260ba850d001e00a407a80d301a235f408441778fda20920bac0f50286042209fc4b309560f1c15441098b1e02be1be844c801f03d400787a9023902b623d883c801f060c0c4800f0c9a130c27287210d0a0ff4122846a814f086c481400f8306003a034c841105620bc2f2883c801f0624007806903b6169c23d890a80d3059c473400f8312143427180f5098601a40c480ad0262094416a800d014e060424d8109001e220c2d38888801f0c5412188db015e3474472800f0e41042600286bd11ce102c487889509ca0724390892d001f1a142c28d3301da1b12006c4b3001e0034084837f0552055c251803300fa068a056c8d51192169c4624069831201a426180ad09ca1af4041870c815b1c7c394875f0cb605ac3bf88e680d30014056833b0b4a01a40674133986211746724103800a20aa07ac18301ea06c40ba80f581ea00142dc81891796040c24081bd11c5040e39680a70b7203d45e5800502ee0c2c099810316521a1c34286b90da21dfc09f835705ca099c3b78876827f0ac4160813f11a105de0c48b0d065a) (ReplayFast.packedGroup 6 0x22dc09d804100360f2c02981a908e60c4c4b685e9067a13240ae84050a9e15ac2bf87630eca1da43af8a670e5e107c22f845d08ae1d4c139811f023204d429885670d8e350c0608397073a15d414686690ce218b436f84f500060dac28e82210372194c03b825b04b200c2029c4c9080a1da42a78a670ec61a144b685e902ba15fc20784570d8e0efc00584b90a860fc404a80b10d3220d2020c00f0a92243a00dc4c900a6006c0e282e1113d006e2648053019a034c08e800f0082021c089801b0efa10145338763026a047c0c680c1051a20ca089c0530992147c066c00f12060b844614087847a0112029c0d3023a13240078053115a227c112806780de1c7a029c0b901a604740298067047a011469580870a3e11cc47c40879a5601ee00784731231019e007892b0a3e23fa029c00f125a147c48040458af6003e2f8807b001e00141a88755006e0114003832109c6019c02984e1010e0b6c2c587390dde060409782ce80a70514033807b001e014c2f8800506a21d5401b81a70986278432684e50e421d4c38f8d29019a03de46986e5118d019e02985f100f6003c00283510eaa00dc0d386e101ee060c08980a70e52196c03381a3048a05da07bc00f000a1b84029807b034e001c07b80a71722378207bc0050be20d443aa803701ed044e2a181ae81ef00140d3871f1a52019c066c5150309019e122886680a717c403d800f000a0d443aa8037008a001c0fb84e300ce1384029808705b6162c39c86ef15c60602043c5b71811014e0078005008a1b84029800480cf01142718087032900de19082cd006e019c12680cd157606b2043c00f000a01140d384c3000e0c8403d85f102be2784625808706ca139438f87211a521be40db85e71bee26844d185350c020f041f382e30b8a02540c889a4810f003c002807b0be2057c625804513c2069c37080a70e3e34a46fb884c801f021c007824510c9021e022800f116101ee365872d008a2134022812a801f01ec04381a101ee003c00586e1060e069c26184e3028e11cc17081130b12054412b84e50a5e1c8406f8685065e399c34c8651118d044e3918dc70225051e0d080f70016069c26186c309ca1ca432d87a2812708f4451400f834203dc0078835105a1ab468e4087808a002c00781a10dc206c40e08087038e002c0d384c309c60724259809304ae051c27241c98016069c26181bc838f002c39281a683830114007882e836301140d0800b0dc223920a3c7210a5e1a1429d869909460d8a095c2c7113501ee0a2800f8306002c007807b000e1a3c08e84c30256040432684e50e52196c1838ab7057e0b84436412b801e068409581c682030b84428400f81a604740d8800b08e6051c352810110aa01ec23984c30342070458485ab120a36a42f688a3017e003a0d8c1a1023a051c0d881c7838601ea0e0c47309860c1c01488ca828f002c261807b0382070c23981468387091443c41c18dc206820a3c2e111f101ee0c180d3008a051c03d81a10256002c34781bd91ca0b8446c407b81a6011403d41b7949226a20d8c6e30015068605c81a10347091443b41a1808a238a0c2c245108502e606980b882db1a3c0054145808a3662069c007001502be26184e506c21cc2029c00703b60472022c00b00a607d4005831d005e01140058007023a026e23d88be808b06240c6805309c60114313809b0c9a10a400586e1034e2ba46ae81551a022eac0f686030e290116022800b063a069c01780a70e421d4c005831d00a600bc12a80af1642034a057c00b034e0c74017847b1251029e261847b0e561392022c0450016069c18e802f02190116005831d00a600bc0d38347014e001c0228613028a11ec6f08731107a234449480af0ed905161688d9305221e842a08d5e808b07dc02240a78016014c574831d06860d1c0178007014e16dc30e40a78016069c248849b0016001c6f0873106e629e2029c053063e029c313816c814f0624053813b834e002a053c0a700a6189c271864d085235746808145027604320a2c47b115104ee2a4890b0a4621ba053c0530137189c01f80a680a706240c6800b00a6001c08e847b063a00bc45440538016068402988230a9220d2029c007023a130c09d805309ca1c840a2809b10910516003811d0986139439087531a8a15cc18c86851a661a4c0868adf04b6042431582dd028a317209dc319098618042a488f708f211ec23988eb121624141b9862b05ba11bc45b818502750686455890d0a9221720cfc7a51155064625b83e8830b16ac331417d8b122c7c2ee41458622067c28489f1028904ee45088c9027621ba0a2c2651ccd04fe3a8855282770ad419e81b6824b1d441564121844a2662089c7210e52037c342865b16521dfc525411196421d8a06fc3110e42191439440c781be1b42054c61308cd028e20e80ce8143131c39a409b85ae27da01dc2cd0075026618684c90aca158412b4067859a019a032c163094d01060ff804080ab0954032404f815207e2006c4d10889000e05180030141002e00680410016063402a88450992013c112821d0e41013e020804f110d015602a84b50132002a027c0c70992029c04d804f00aa12cc0208893110a040e0a28373081e139439086850ea60442063c00d00822112053c00b00aa12cc04cc00d00822b1c04c88448137)) (q (ReplayFast.packedGroup 6 0xc201bc003114e249c42c8555121100c62ad84290006229c47e885914de242200dc18f003500a62f385cc80370634007c00311c2000c12288748017000c4924007800611dc4914005914e000e0188037001604ec00283210006001c014811102d5001e271800f0016001400181f5006217cc31e8045006e0d9c003813b0642006c41e86c108e620da018c045008e00dc19a813b005205ac2d2876b019e196c0a982b91b8100a601b80450016001400181f7000e00a4018808e808f011401b800b000a000c0fb8007005200c409d81f50036003c271883f105a16f42d286db1065011601b800b000a000c0fa800f09c6011c2f9863d008a002c002800303ee001c0148031027607d4190800f118a05ac23d817f11c61b0446e4047806e002c002800303ee001c0148031027607d400784e311ca23142de833b0b4a028c46c40458016001400181f5010d00de00780cb006d010615c887a806f002c002800303ea003c473403186420cc428c86bf069500a60058005000607d402040238bde019401b400b8046013402380290006002c09d8007063a130c0188189008a2c845a180750e420184090404d8046011c09d8029118234ac04d4023806200a401188b0808f00a445c847302750116014801b105500c6014800f118500a602680550052014c023813b08f2002c0018045031201a45a1884f00c200c2034c10710b9011609d84c3008a01a419a8b1301be29aa034c1c700c2235a022c5bb00d20112023c0550052014c037813b0986002c001804716860624080404780aa00a4029806f0276130c0de833501be011a037c00b00de0624001890104da2172037c8e500d3169c4864061896604ec261810280a701840298029027611e426180550036003c3bd88f50966040a030c05500ed014e02a813b0986033403b4029827611e4005805500a600a40308073062601a40c48003068a07dc00d88311046035450f840f024901a600d882f0b4e20d2030c13b08e6006c41b405380aa01cc09d84c300360b84419404d80a60154001800b00c2013409d847b12522d0c09d81890219018600d80ad0275014e09d847b00d2014c02a813b00f601bc4948061015d01be053806100f501a6007801b00d204ea02ac055063e000c1a283d1014204ec23d80550006002c003800f00f6029404c85431abe062404a86990d061d7c03781608133015409d847b0016000c03d81f7068a062404c40a58276006c4ab8aa9031224da050c13b08f60154001800b03ee0d145b4818900f62c4404cc72b0142216a047c5a71191021e00d882e80ab01540058087011e020c09d84730b4e2412047c00b0106071a043c13b0016045425a8329001e138c31f853f1ad9020e25a858280f7003c4954077801e24b2039c01b107d01860ed83350bca037c4944029803600a2020c01b1b3100a600788408047169c45b401b8036002c09d8183031a008c0208073066a00a442489e10662212c2d2826f019d00a609d80411552002c0c1818d004601cc01480610ea601dc4f0833101ed01de04c88c080e722c4426833100cf2aa4462404180160634011813b0306003c461885f13c20cc40204029801606340118183001e1c744618849051222da011c029030604ec011808300ee01cc42581830276008c033802900ee05b4039808300c21d4c07b407380160c9c0c880a5020a12dc00181f700e501de09d81090276020c19a8307000611cc46582d50d560afc43840238052002c0c1813b0e4a008c426402980ce04ec26180030016060c0fb8327001e24b442f831308e6246425b818d020a064447380a500522354039c34901ea15a455e808e80cf063402a80730306015403385a710a5019e005800313be04ec02a84c30c9a019c2724073831a060c0fe4055801e03e200dc01b031a04ec261805302da11ec47188ff05de24a2029c1150275006e00d818d001e138c09d81150fd6026a00dc18d0276006c026832b030605b40c88095001e138c31f847b1d06216c48588ff0a5e09a200dc01b0275013600780b91255006e12a800f08e6006a001c72d0005011600588e511c62dc40e340318212069a011caa9064e06440528105118a03d4055808f023604a200dc8b9122a24642f288dc8007000c007885f1ca2211c28f840510a21da4382801b1092001402a847310aa2e4424c885d104602bc23c846f06e6213a00dc13b001e3944001884710be10143b187530a3e2144239885500362174189857f081e107c156884e8037000c007884710be11cc42a851f10a2002c5b8810c8007000c05b833d04aa008c02a80050642132401884390216006c554851f080a153c3b48a670d2e1c1408b811f02321aa407f80bf008a013424c804f0afe11ec20f805300e60b5c0ab811b0ef218cc4794073800a0c8400784e30c7a1b0411e88e280a720b43b0883c809b001419088c70ec2029a022c1271722231a00dc03102160154264800f008a24b400d847b08f224ac32f88f48037003c481860106320c3400d4045800a003c0938b9100832354026876c806300140ff82550046015405b84c900822aa428f84050a9e1d8c3b48a670d2e045c08f86a908e6030447c8785119600c448b8099051a23740c68836808301ec02a4031800a003c271878f0b7a16c433a401b80e60112001c003001e0fd2001c04112da) (ReplayFast.packedGroup 6 0x213426c88e711b62d8400184db109a051c26c88e70d5201cc26b811d11b6139c27484310bd2057426086b5020e0fdc67341478006236c26c88e709b6213434b87691ce101ce00184d909b601ca083c34108020ffc2328106828b006c417414382ca058c08d413b8926121209acc67016e3182098c45d08b630fa097c8690476226a095ccf9016e3372052c38b014902861c580a0813f0e2c04f412987160dba092c38b071104861c58386800f0e8c00341158742001a089c417000d04361d48006821311f400340f788ea001a07ac39b000d03c61cc8006819b0e5400340b98722001a05bc38f000d02d61d5800681570e9c00340a98a42001a03bc0f100ed029e31283588147152c001409b86e2000a04cc4cd0a59023e0cf885c811b0e7c0034087800612242478558810b33d4615846d08be047203dc423000501de614845f19d901d6430824310d101ce46d88e707ba2132038c41b000d01362588002806f0eec07b8006801f09ec00340038006003a003c03106da001c04740318326000a017c0cd0e91002e26a83411a521d7c583860d1cda045c2cc8b9f0239001e0c988d6800b124c3a14003831a02ac03d802f00ea043404c8007014e001412a800b063200c4039800300e100c605a8347016a001418d80a90401002e0028007016a02a4086802f00f6002c0188ab9014602e405480051566002a018c00b0e32026c04c80a7067201d4039800309aa18343b187650d0a195408a8315010a00fc0fa8030800b001c05380b5021a0264017807500f6021c18882b70136001401b800a800b01ec017810d015202d4002800700ea026405380870af22c74039834709ba187402685991a7e30ec0844037896a2b1c0398003006e0d140f84007800a114c05a80a9021a0264017807500f602ac63280730226021c04680f50015001608e80b50152043404c802f00f601dc0438113014e001c28a809b0d221c643428753001635142b986650a5e0e3404a80b70242357c0024113816a02a42794077823a02d4054810d013200bc03a807b04aa17540538125001615e469f87511a520b4403a80771b5200145748113010904960178075021a02642ea80a7016a02a407ac31f068502a605480b5821a0652054c02f00f6048400280b5010e049403d802f021a02a40538121000a02d404380f5023a026404380730c6e0b445a286831652026c219816f025102d609080050152029c05a8129810a090402640f5813201d409280731cda01343b482c30d2e0b44583845d022e01cc03b854d01ea317c657412580ea189c0058d3f0eb619641c6804d012a0904042835b139d02a6054812184760132038c0711cd102a60028345050a043404c802f00ea01ec0908637009a049404385d5056e090408e809b010a137421981f701521a82092c04d000a07d41208084824300141a2828500ea189c0398003155234e40cc811d010e1d8c3b2812303ea1a1432a809b010a0c5408acd330d120132089c087009a0b0c58a8174821b0624007402f801e062401780a30132044c0ca8099021a01cc1a0802f014601ec002834507c200d4005410d805e028c04c810d022706ac03b410d805e028c03d8005001e0b743158ae9017301dc04e8084805f02e4017862b032900be0ca80b9068e0b7403d802f1d122ba400580850d6214dc043810502fa026a082cb291aa6154a017c0b9000a08dc042831d005d02e604c807b015601cc0ca80b9000a0444005874b021902e60ca8073013201ec1a280b907b60b64005808506321c4c0d98751155e029a05cc19505ba01cc04c807b01722da40058105168614dc04240b9832a01cc053807b010e0c441a282dd013202e45748b75010a01dc18f854d074a002a05cc08706220d143188aaf00161d445a180b9010904462b58100821b08dc04241098a460b0c2e541078b021aa2082c1310cc902be21f80ae81ab1b943ac86fb0a6a104c73183c10eb619640ad8d1b08762b0a01ac31901aa00d2081c23d041d04062a78e8d14ce08c42f58762806b13542f48535063217fc01a40ff876e14aa07cc54106ea37ba07bc0f707520e9c1ca8ba481ef1acc1d5839b19bd03d659f8cb281e3116c22e8c3681bf322c0e7806481b712c425440d589aa3712069c5350d462d72067c5010706141459140cd94a21b42060c2c50181031e4f5814314090076317801c81830cd450040bd8c5202f201ac15b0a6a00d205fc18b108902e60058713017102de2978085016e14dc005831f164502e60c6807a816f05c417d80a30a720212038c7630ed20f9434287530d2e340c038403586322d740a68a070ea20094694819b02f200d40bd40b1955a1a343ae8b5c815b172405640af87421b646ad80a08007000c10540ad8006110a055c0030f19029e00188ce814b000c21040a3800623f2050c003090d027e001848a8137000c489409980062162047c00314a9021e00188bc810b000c447407b800620ea03bc003121101d6001892280e7000c493406f8682135452887630d2206640bc859908a101a60f281d9189d019664f8c77039632f2030c08916cd0156258862f09d9014e1a88c70809b000c43a4027861a179c3a48a9f026e009c36786d10a6214d43428aad01e2096c1c28085013e19ac11e83c2808f0ccc185874901d6031c3674045858a1b443a4403181b6)))) (q (q (ReplayFast.packedGroup 6 0x228c41488970c9622aa0d6c1ad015603c467141ad99d2033467e413589f2007c2ee408983ba07ac09a40038112000a034c069000506ae3248002805f00bc00140db81b6000a07ec0fd000506a66b78002834f27ac00141a3890a000a0d0c74d0005041e083800282d705ac001400b8016000a0cfc4ad0005065673280028327288c0014005800a000a0c8ca3f0005007600e8002818f031c00140bd817a000a07cc0f90005063e5bc800280ab0154001405380a6000a0c6c50b0005062e28b800283132ccc001417f96ae000a0acc159000505f624b800282e7385400141719cea000a0b7c4d7000505b626c800282a3136c00141418c5e000a09dc629000504e631a8002826f13b4001412789d6000a091c4e90005042e257800280cf019c47340df9b0a2a5205fc0a3121620f4494800d125501c603880a2801f0ee400740a582e2000a04bcc2308ba32d2048c0a50241022604880891ae901a621b848480cb090c021403f81be01a403240138006004c275803e8027004c04b8002802700fc0098b410006048c05f84270a56049c08585d0824f33dc0788d0c824705c4086c4fb000d042e29e8e0c807f04e401f80d382a2000a01fcb41007e14ac01b40cf821a03340468b9a819311046bf40c1995a13ec653403f8006055409c85a300262d040c5813b032600fc031861100fe00cc31c82a10153010c1208074807f350415286390c0e14fc2ab822f0a19009e199815d10f220940138864802704e400184d71c8200fc00180cf09f217f42fd84eb031e2d0409c8485006e128c0608e1b0a0e02a400983cc8127024c46e40a98422032410280a90145033e01f800303262d042cb84950c7103260b7816d019a2eea060c039019d00fe001803f0a0a13e4007403f818204e426b84690946063c064853d007e14140598d60819304e426b813b084e13b2060c13913d62d042cb817d09ae13b4213813909ae11a4166814f031e09342828ad109fe0c840598a34817f0b340a789ed04fe0ba4308829c812f135c09c8e40801b0c6424687590e7a1bec3a88d710ebe14d42f3815b078239c4209854d09a2034c6a5800d05fe103473186c90ade102404b80b908c2015c06486eb024900d61a08034814f232c457810511a5028e051803111b1028e122886c80df30b422f8cf8808f011c03788c3057e21ea037c24306622252023c30d06ae04dc02386d10afa230c147832102cd011e001891902b60c341ab86d114a204740b381ff0316217c2678027008d0116001806f0006063c420892d014e235402280a2814f0ccc1868003037e2e0c3688a5112310116001818f108219e44618321059a09340b9804510f5028e2dd8141008501be0c5885e8087000c44880a3023a00c44418043031e209c0bf806f1116029c44a8625112615dc5b7875d10fe196c24a87ed1101029e0a98845097e29c4440887f014e08f443e40a782a6211426a877310c21664060406f9122028c08e80311106000c0c7882702fe029c44a806f024621fc5b986cf0ebe0b2a037c8910146047401888830006063c413817f014e2254449806f017d029e00180a715d6224c4408a5114b1010e00180a3023a010c44588910062220c08588931b92063c0c58827108a01bc52888950da231940df88808087224401888830216224c051811d008622546328881065e2e0a021c335024e010a085c03101460474448801b104e042c44580031106062444a8c6511020adc2a5887e8313000c0c5884514e221fc6b7853d110e049c081410b9106000c38c887f0316029c422889502162dca051c0a30062220a051c89100060624051889302a62114267818f104e11dc0238127858a2182051c18910fe22440518881024e11dc44541538316000a051c891031221fc05188951cf61dac32d81530fda209a0a9c18d02a621120c6c891000618840c788268313224400182c1031e0624440859f04960a5405f4189904e224416083110006062c42284cf066612842f28893112a12c426c86250f8a13b42a3840f0b4203ac3678d71021201ec443888907821174204402f906a021c4858b83057600bc48240df81be316a0bac245025d03f629585570e9e007c07e400782ea03d40038cce830f061c5ce80f51995061e00380b71745060e471823d115103f630c80530ab102a605480fc830333ec0788ce082ff0c2c184882682fb124c09c849108d105c601b84eb016b05c407a8ba7016a33ba0bdc2e91c5904ce099845f08b6309a0bbc17708be116c5e04177979a11745e14175974202dc5d34171975a03c45d3416f81e204545db416d977204545de416b8c52014a0b0c6af0e21057e340809e82a7061c00141318a1e170c0984151800a12120a3c5c90a1e04c604f8e1d0249029638380a48217002c36740fd80e203f2042c1310109041e312803e80e7051400184db109a041c47284d911ce236c738876300e62374248849b0a75041e0858003020e18bc149410b8006135c08e88e3028e238c00184d7023a1274083810b0212108c6d6410b812a000c26b811d11c6042c0a3c47711b9042e471800309b6213426c88e70682135c08e8e5b0ec61a14083849b02122bc4076810b003622c4417831102d1041e46c800311b60f0426c88e70bd2136c426815d09ae0474260854d082639c43b187670dce1ad2039c00309b6) (q (ReplayFast.packedGroup 6 0x8b41a78d4080ff00c42234037800a00dc27d8018806f001427d807b000d0016002807b06ea0ed2002c03702aa022c031807f00720224002408b806e05540f04037806e01ec0524081806205d200cc3b7003101e61d981d6800f049c003402b87de00ac0b9406b8a56052430f4069858a388a02fc403118a21a415a88b080bb017416282b911a1017647182bd1189016e018802f0146104c02cc24510dd01560c081ad0aba337c22e8c2e80970c2c0754013809a35b2002c013000900fe11e8862806700ac27b817280570064016810b005605fc295402b803200cc08e81531b5e155c02f822f0a56052401581410272174c0998177003607fc04781131bb201ac45088350f020402015c01b0165006606781868027004c05b8ca8802702e406a4005995a04546534001805a05240d380050a12000402c803f09f605540a7845300262a641428b410a0a09fc00c8c6717c631a42e480c8803300645fc8ceb04ba017200cc5c901ae07945fd825f13a1004e6498beb189217246ab8d8d013d00160008059007e00b40a484fb029e004c28485051532312464a8c1119262fac0f283ce8003016401f802d0292069c27d8155029e114c000802b000a1424282827f01e2313464f825d088222e2002c453029e052401684fb007e0164000802b003201a4236801b00620ebc08d800501a602040258c99182a01542778513193a379c53e85bb193e027c130844103490156070805b00aa0f1437486ed1b06027c05082bb057a1f0c07d80f30501012e2e4850f013e1c246dd812500b6304c2b38c1680572f645f6805b028e03c200cc001029200b40d1849302aa00c40098a1b054a1eac1d7800501a614143038638800301640a4802d034e13ec034803902aa053c229850900c62a6403f8e3900320a145a080050102141413f802b0b92143c04f87091b760494000805b0096035c03c85671819012e5eb804b17bd00ae229802b18022f9c2e3825f117d00ae0158c0b18ee016c07085c702bd00ae12e802b186a01762e38441148500ae02d80e10055015602d805480b30524016806900b2046c040803f09f60da40aa814f08a601740608c8717e230742848a9901c2016c62c82850057389c0cb802b050501760a4802d007e069c0aa814f00ba320c5f78509153231545a0850504fe32c42e1844104c6290a02ec149005a01641d78005007e05540a784530a1e017454c82850a0a022c65c8c2117e60f1402d8db0811704c402d8c1b0ace307a02ec3af190a159c6444059807e00b427d815500262a6464180f1190d00fe01684fb02aa016401f805d019a03c40c68cbe80bb00fc02c851b00ba00b40aa814f08a60ebc09280050dda360c050808b08a6146c02e81250dda360c04f83af09f604c42828cc10ace081a045c4fb17e211042828cbc807f016428d805d029200b4229803f024a1bb43788d830d5e027c2e385c90e3613ec2828c34807f01640168149034e13ec0aa814f002603c4284850504fe00fc5ee8c0b186a09740e581ba807f09fc0da8287048e072c01f82f517cd01660168149034e13ec0aa814f0116016400985090a0a09fc05480af17f2319c67581cb079d02be14381d910cd02a65ed8c29180e30ac0ec820280b3022c016814909f6053c22980591852172428881d901be027a02cc4fb08a6016414380a917f203840af85c70a0a33aa054c5c90dba058404f408b829200b41b48155029e2fbc60c80c10a12141462a8cb1039e0f3a030c16f150101560708dff024900b60a7845301de01541da812700c2022c054843f005a02843858d6b025102a660184530b92027c387873717fa07ac2e7408b81de01541da812719aa01840778055076a049c22985c9013e1c246dd8ccf0292114c287812500b63092030c0ef00aa0ed40938155029e114c65f8bf5015e32aa02ac14901de068c249846d006205bc1d981370ba601542d1863901b602a202ac0ef0766052423681a3092605bc09b85d300aa13f4034811b094600141f5814f036e006c54c8de70b6605f430a80ff00c2022c54e81ae81ff00c410880a881df052423681d7017f034409380bb817e02ac05d40bf817e03340468ccc817f02fc66840d181a202dc08a8cee81ab03c465340d1999e03c466a40bf816e337a05dc0f1022a332a02ac05509f62be40aa80fe80ab053c7154005806200142a080550151029e08581651a8d001627f84f7000901160b788e70a9a0bf439d856e800b00c4002802f00aa06c410388e2805f028c20988da800b001402a82430a7e010a002c055006200bc05180d1003605bc31c80bf000a011413b8751048a1b9443c402f80363a1402a817d01a20ccc00d80a71216243433c802f116e125446440a781460344209817d00aa06c429780a7125213fc27b8206814f104c1e084d306160ccc0ae816f029a199456180d5042e03b42e0842f01de0da405d8255036e16bc05340d18062054c4268153030901560b7805502a600c400d80d103862392068c0870a5e0344503814d0cca1d44694875f033621343ba88e7022206e20cdc75f010e08f4122819b10be06f6587885283371d7c694831902b6179c199819b10f606e601284a481a33a1441740a78ba2029c4f7832f01a106de21981a08367055401b4027804e210a0d8c15509ee00da0d7c0a3039a06bc2098212835f) (ReplayFast.packedGroup 6 0x1a443b4009800a08f44548243008600242f7803b06aa001442d801b0002028c008883d1256040c02e88768023006c00280111215004e0048141002a004c27f8194802b0024194824515d90046004800502e20004051883d013a010a004c15300363a140c2824510f209140008005014614d43728a0701621d4469480090a2a04740cd8876801300040518035048a0ccc0028877008e219a002c15300363a140088355001200fc1858015002e00141ab4017802a0b14421401580221b2c2dd8001014612fc081803504860b14160804310ca219c01188788023032c004c5bb0486010c0b881c30b7600040518243008617c4372875d0cb609145ea823d0012210c33c88648013219c01d8862800b1b3c3af81bc8003013c0008025000a062c0324005800200940278005001213ec2828065027600da004c0bf02aa14ac09d8134800b013c1aa8025000202940eb850d02d614aa000c005004a000409d802b026a02fc2828036800300142958005014a006c001810b004a0014008801702a6141428085090012013c0838015029204dc000814f023a09fc2e88051010a184c0d6855f00a9005e00280be8013001429580090a5606ca008c005002214ac0088005002e009407e8188802f00140eb801180220056002800980120292008c005004a042c0bf852b06fa012a002c00506e601ec1da854109f206aa002c015004a013c1aa8019002210b400d8005020e07fc0a9829f00be009a00ac0190022009408e81531b2e39cc02b40118006006400a801102c6005c0c98025031601ec08385f10216184c30b80f900c2047402c813300b6038c074856d006613e403b403380660c841048df480b7000c00c810b004a17c403d819301f20184083818b0c2e058c1ef804b0ab21d5427c85d100b50166001816300f60162030c0030c3604b4030405b800600940c9861302c6062c03d85f1023a021402cc0e707be01ac0254019800600942f88059014e0dd403d811b003101661ba807b0a82036202bc0250316013c1aa809308ee060a028c051122e11dc49440518ba21ddc2fa875d0cb6015c028879080af208c41e85a1105501460828477117d009600d8153009e0614012805100ae0164002886e80b3013c1858001161e15341ee86430ec6045c15886850e82055a012c01b02a6013c0c2805102a6013c1aa803f023a013c1e58057004a016202bc00510490096185815d0bd22c3c6938763018609cc01240518196013a012c30b161e1d8c34280c504860f745608d33023200943054007822e04f4003404f80620014434404782b22104023892c805b1bf4016404b876a02ea020c04d0dad00fe01f83410666239a01fc84d066a217a001c031000500b60ad83c1004211543634003800605440c28072800700b4001833300e5000e039803f02de05b4001811d009e012c495804102da124402385831259012e027800302da00fc0b7811d0982127c24d862111aa00ec46184770b420b0448c86d10da6012c34286551a3621ec0768523033a067a020c8d500820832027c00302da059a01fc01b02da2104001c01b00e63a14039803f07ca13041a081990ed21a5c0bc800302de047408f85e9061605743b18273048a090c0b685b110de2bb409180c31b020a3443c4003822e05bc08e8123000500fe0398245068200fc34b87691cba21ba01fc16f023a0d04260845f02f1000e001845d00dd00f603f80748073053c22640378056178a019c5d1010900ae01581b3006600260938149001100ce01580a4805b05d401f812e8057176c0a5800880430f045b54009804203440158021001200b408e8079004204ac22d806e8057008405d8021001200b408e84c500e2042c019803d026d008600480030042000408e845d09f6339c0558cee804300240aa80211c72018c28484fb03dd00862848009000204740aa8039000636bc22e80210a0a33da010c00301ee042422e8097192e03746354009821a02d2001cc2d000630cc004807b004203d45bb4021804230e40018c3300f200aa010c0031866002403d8036801301445f0802116ee002461c80031866013c1d78c25015a055461140518042053c5bb4021801230e40368c2d001e141462085c300a200846074051801201b4284800e809f002461c803781e230b2004c003186600241d98426805700ac6164009800630cc2138b77001213e4620402b988611b422d811c8013000c6198c2d00a20eb46128b1703be13f4607400380b6000c0668c2c80070f2c004819302da05440018c39185a143c015811d08b600dc1fc8557187900de42983e5121d00ae02b802a8007000c27d8c24800702340018369081e0062001c05b07960da4207819302e630b40b681510aae000c2818c3d178a303c1fc851300ae2c0470c812080570fec048400982de064a003ca6710990016002800700f600dc0044007800a00ac1388509000e0062015c005005600dc00c80bb0102184407e822e806f1424002402b800a14240028081006e00ac003403781fa049c068402b8c2208ba002c005006e055404480631c66013c29584f7026a049c015404f806e00140448a9902a6018c719800300fa01ec0a7807f0a82013c08780d90e7d022601b8005006205d403f81f70112050c1d88153000608bc0bd822b0aae0bcc2df4003800634b2044c0fd045e))) (q (q (ReplayFast.packedGroup 4 0x13409b840f11c618240d4852f11b60f04022852310d1001e46d8003001213540ae80310bd2001400080a30782153473880070ec6004635a842f08d1003e0188005001e237400486090002028c00d8153105e213401f803511ca026c4588b290d061d7c72e88da801f00c40048609000a0004051801b02a620bc426803511ca0074063808305d60ba408e83fd00ce039434140098062002400288e7000a236c009811d0996000405188e3002223942f383c1005e006c417815b06322d7410b80290ea20da446e86c9085e003c0d040138002028c002801111ca179c46d83c1005e006c4178b5d042e1d44058836902b6000405183c1000a03b40db88dd08761b240a984d3109900460c7800511b6001441780050002028c04e81711105003e07680b08013001401888e70012006c00740098dc20022007c031000a003c44d80110ab202f2008c031000a000405180491099003e0018001014600c400288e50a6a20bc0048087023a04ec02988db003e004404a89cf064222c400988dd0322162421383770072003a009c5e702b60d3409f4011810e0474018800511b6132c00080a3078200bc18c85350bce056c1ec8c6f0dfe10bc218868d11ba05a42c480ed033d0026018803c800b004c0a98011000a24ac00080a310b6006c41e81030012) (ReplayFast.packedGroup 3 0x1da41e080310bd2001400d8153105e21340ad83dd08c61b1a001c003006200242f480050002028c00d8153105e21340ad84d511b60f0473883dd0ec6045c00840078062002400280010146003c471800711ba004c00d882f02a6213401a800b11ca1a0c37b871907fa22c40208e670a5e03b40db8369054e236a009c031000a0514004811d099a0014018800f11c6166c2f480010146236c2a68d4b005a1da2003c0050062003c47180090c120004051801b02a620bc01f815b000e04742038098800f00140188153109a003c00d84390026001c1114013800600c400280090002028c007801b105e054c426803511ca)) (q (ReplayFast.packedGroup 1 0x50400140018062001400d882f00120004051800d11b5000e0048031000a236c2a68003023a238c38b800900060474266854d0002028c3b386570042) (ReplayFast.packedGroup 0 0xe00c4002800111ca))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24201 : (runProg 6 (evenMask 217) (s24201,get4 s24201 0) p24201).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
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
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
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
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3329 := (m.bitC 1 0 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4269 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4285 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [12, 60] 1 0 (by decide))
  have Z5890 := (m.poolC false [10] [12, 60] 0 1 (by decide))
  have Z5899 := (m.poolC false [17] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h24 h44 h46 h56 h64 h72 h76 h80 h84 h99 h103 h108 h114 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u115 := (R u114 (R u113 Z2506 113) 114)
  have u117 := (R u114 (R u113 Z2507 113) 114)
  have u121 := (R u114 (R u113 Z2508 113) 114)
  have u97 := (R u114 (R u113 Z2509 113) 114)
  have u81 := (R u114 (R u113 Z2510 113) 114)
  have u50 := (R u114 Z2522 114)
  have good : Claims4 f s24201 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4615,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u24 Z1107 24),(R Z5406 u84 84),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1990,Z7280,Z1990,Z1990⟩,Z3206⟩,⟨⟨Z194,(R (R Z4801 u8 8) u72 72),Z194,Z194⟩,⟨Z1358,Z5958,Z1358,Z1358⟩,⟨(R u44 Z2254 44),Z7578,(R u44 Z2254 44),(R u44 Z2254 44)⟩,Z3430⟩,⟨⟨(R u76 Z496 76),(R (R Z4874 u8 8) u72 72),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R u93 Z1497 93),Z6378,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u114 (R u113 Z2554 113) 114),(R Z7807 u64 64),(R u114 (R u113 Z2554 113) 114),(R u114 (R u113 Z2554 113) 114)⟩,Z3680⟩,⟨⟨Z776,Z5211,Z776,Z776⟩,⟨(R u114 Z1758 114),Z6803,(R u114 Z1758 114),(R u114 Z1758 114)⟩,(R Z2972 u50 50),(R (R (R Z4017 u8 8) u72 72) u103 103)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4731,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1160,Z5467,Z1160,Z1160⟩,⟨(R Z2052 u8 8),Z7350,(R Z2052 u8 8),(R Z2052 u8 8)⟩,Z3263⟩,⟨⟨(R Z271 u8 8),(R (R (R Z4818 u8 8) u72 72) u103 103),(R Z271 u8 8),(R Z271 u8 8)⟩,⟨Z1402,Z6020,Z1402,Z1402⟩,⟨(R u109 Z2321 109),(R Z7622 u64 64),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3493⟩,⟨⟨Z531,(R (R Z4893 u8 8) u72 72),Z531,Z531⟩,⟨(R u93 Z1531 93),Z6514,(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u56 Z2645 56),Z3759⟩,⟨⟨Z894,Z5259,Z894,Z894⟩,⟨(R u44 Z1832 44),(R Z6847 u64 64),(R u44 Z1832 44),(R u44 Z1832 44)⟩,Z3012,Z4147⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4767 u8 8) u72 72),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u56 (R u24 Z1214 24) 56),Z5610,(R u56 (R u24 Z1214 24) 56),(R u56 (R u24 Z1214 24) 56)⟩,⟨(R u44 Z2152 44),(R Z7396 u64 64),(R u44 Z2152 44),(R u44 Z2152 44)⟩,(R Z3316 u120 120)⟩,⟨⟨Z314,(R (R Z4836 u8 8) u72 72),Z314,Z314⟩,⟨Z1426,Z6114,Z1426,Z1426⟩,⟨Z2382,Z7724,Z2382,Z2382⟩,Z3582⟩,⟨⟨Z564,(R Z5078 u84 84),Z564,Z564⟩,⟨(R u29 Z1569 29),(R Z6566 u64 64),(R u29 Z1569 29),(R u29 Z1569 29)⟩,(R u114 Z2779 114),Z3843⟩,⟨⟨Z979,(R Z5317 u84 84),Z979,Z979⟩,⟨(R u45 Z1873 45),(R Z7059 u99 99),(R u45 Z1873 45),(R u45 Z1873 45)⟩,(R u44 Z3062 44),(R Z4265 u84 84)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R Z4784 u8 8) u72 72) u84 84),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1323,Z5736,Z1323,Z1323⟩,⟨Z2203,Z7525,Z2203,Z2203⟩,Z3352⟩,⟨⟨(R u1 Z408 1),(R (R Z4854 u8 8) u72 72),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1468 29),Z6238,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2424 109),(R Z7771 u99 99),(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3637⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z5165 u103 103),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6672 u64 64),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u56 (R u24 Z2844 24) 56),Z3881⟩,⟨⟨(R u24 Z1002 24),(R (R Z5374 u84 84) u103 103),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1963,(R Z7187 u64 64),Z1963,Z1963⟩,(R Z3103 u108 108),Z4463⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4639 u103 103),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1127,Z5442,Z1127,Z1127⟩,⟨Z1998,Z7312,Z1998,Z1998⟩,Z3211⟩,⟨⟨(R u65 Z221 65),(R (R (R Z4805 u8 8) u72 72) u103 103),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1369,Z5978,Z1369,Z1369⟩,⟨(R u44 (R Z2266 u12 12) 44),Z7583,(R u44 (R Z2266 u12 12) 44),(R u44 (R Z2266 u12 12) 44)⟩,Z3455⟩,⟨⟨(R u76 Z500 76),(R (R (R Z4878 u8 8) u72 72) u103 103),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u29 Z1502 29),Z6394,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u114 (R u113 Z2558 113) 114),(R Z7816 u64 64),(R u114 (R u113 Z2558 113) 114),(R u114 (R u113 Z2558 113) 114)⟩,Z3725⟩,⟨⟨(R u80 (R u76 Z809 76) 80),Z5219,(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨Z1789,Z6810,Z1789,Z1789⟩,(R u114 Z2986 114),(R (R Z4025 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4754 u8 8) u72 72),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1193,Z5474,Z1193,Z1193⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),(R Z7364 u99 99),(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,Z3296⟩,⟨⟨Z283,(R (R Z4823 u8 8) u72 72),Z283,Z283⟩,⟨Z1409,Z6034,Z1409,Z1409⟩,⟨(R u109 Z2326 109),Z7691,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3501⟩,⟨⟨(R u76 Z539 76),(R (R Z4901 u8 8) u72 72),(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u93 Z1535 93),(R Z6534 u99 99),(R u93 Z1535 93),(R u93 Z1535 93)⟩,(R u114 Z2668 114),Z3764⟩,⟨⟨(R Z907 u50 50),Z5266,(R Z907 u50 50),(R Z907 u50 50)⟩,⟨(R u44 Z1836 44),Z6857,(R u44 Z1836 44),(R u44 Z1836 44)⟩,Z3031,Z4179⟩⟩,⟨⟨⟨Z88,(R (R Z4771 u8 8) u72 72),Z88,Z88⟩,⟨Z1254,Z5661,Z1254,Z1254⟩,⟨(R Z2184 u108 108),(R Z7492 u99 99),(R Z2184 u108 108),(R Z2184 u108 108)⟩,Z3320⟩,⟨⟨(R Z321 u8 8),(R (R (R Z4841 u8 8) u72 72) u103 103),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R Z1439 u12 12),Z6150,(R Z1439 u12 12),(R Z1439 u12 12)⟩,⟨(R u45 Z2386 45),(R Z7731 u64 64),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3593⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z5095,(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u93 Z1590 93),(R Z6582 u99 99),(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u56 Z2789 56),Z3860⟩,⟨⟨(R u24 Z990 24),(R Z5324 u84 84),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R (R (R Z1920 u97 97) u103 103) u117 117),Z7099,(R (R (R Z1920 u97 97) u103 103) u117 117),(R (R (R Z1920 u97 97) u103 103) u117 117)⟩,(R u44 Z3072 44),Z4341⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R Z4788 u8 8) u72 72) u84 84),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1332,Z5771,Z1332,Z1332⟩,⟨(R (R Z2237 u99 99) u108 108),(R Z7536 u99 99),(R (R Z2237 u99 99) u108 108),(R (R Z2237 u99 99) u108 108)⟩,Z3359⟩,⟨⟨(R u65 Z452 65),(R (R Z4859 u8 8) u72 72),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u93 Z1484 93),Z6252,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u80 Z2471 80),(R Z7783 u99 99),(R u80 Z2471 80),(R u80 Z2471 80)⟩,Z3644⟩,⟨⟨(R Z692 u16 16),Z5190,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1712,Z6681,Z1712,Z1712⟩,(R u56 (R u24 Z2853 24) 56),Z3885⟩,⟨⟨(R u24 Z1006 24),(R Z5380 u84 84),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1969,Z7210,Z1969,Z1969⟩,(R u45 (R u29 Z3121 29) 45),Z4507⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4663,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1144 u88 88),Z5454,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2032,(R Z7323 u99 99),Z2032,Z2032⟩,Z3237⟩,⟨⟨(R u65 Z233 65),(R (R Z4810 u8 8) u72 72),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1381,(R Z5994 u99 99),Z1381,Z1381⟩,⟨(R u109 Z2313 109),(R Z7596 u64 64),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3462⟩,⟨⟨Z504,(R (R Z4883 u8 8) u72 72),Z504,Z504⟩,⟨(R u29 Z1506 29),Z6426,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2579 49),Z7846,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3732⟩,⟨⟨(R u80 Z819 80),Z5226,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨Z1821,Z6829,Z1821,Z1821⟩,(R u114 Z2990 114),(R (R Z4039 u8 8) u72 72)⟩⟩,⟨⟨⟨Z61,(R (R Z4758 u8 8) u72 72),Z61,Z61⟩,⟨(R Z1198 u88 88),Z5492,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u45 Z2084 45),Z7375,(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z3303⟩,⟨⟨Z293,(R (R Z4827 u8 8) u72 72),Z293,Z293⟩,⟨Z1413,Z6058,Z1413,Z1413⟩,⟨(R u109 Z2358 109),(R Z7702 u99 99),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3517⟩,⟨⟨(R u76 Z544 76),Z5058,(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u29 Z1555 29),Z6546,(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u56 Z2736 56),Z3793⟩,⟨⟨(R u114 Z929 114),(R Z5291 u103 103),(R u114 Z929 114),(R u114 Z929 114)⟩,⟨Z1860,(R Z6877 u64 64),Z1860,Z1860⟩,(R (R Z3046 u115 115) u121 121),Z4207⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4775 u8 8) u72 72),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u93 Z1292 93),Z5710,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2188 u108 108),(R Z7500 u64 64),(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3327⟩,⟨⟨Z340,(R (R Z4846 u8 8) u72 72),Z340,Z340⟩,⟨(R u76 Z1445 76),Z6194,(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨(R u45 Z2396 45),Z7742,(R u45 Z2396 45),(R u45 Z2396 45)⟩,Z3615⟩,⟨⟨(R u80 (R u76 Z603 76) 80),(R Z5107 u103 103),(R u80 (R u76 Z603 76) 80),(R u80 (R u76 Z603 76) 80)⟩,⟨(R u93 Z1594 93),(R (R Z6599 u64 64) u99 99),(R u93 Z1594 93),(R u93 Z1594 93)⟩,(R u56 Z2797 56),Z3873⟩,⟨⟨(R u24 Z994 24),(R Z5349 u84 84),(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1940,(R Z7151 u64 64),Z1940,Z1940⟩,Z3082,(R Z4391 u103 103)⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),(R (R (R Z4792 u8 8) u72 72) u84 84),(R (R Z163 u8 8) u12 12),(R (R Z163 u8 8) u12 12)⟩,⟨Z1344,Z5842,Z1344,Z1344⟩,⟨(R Z2241 u99 99),Z7543,(R Z2241 u99 99),(R Z2241 u99 99)⟩,Z3380⟩,⟨⟨Z476,(R (R Z4865 u8 8) u72 72),Z476,Z476⟩,⟨(R u93 Z1488 93),Z6278,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u49 Z2497 49),(R Z7789 u99 99),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3651⟩,⟨⟨(R u80 Z708 80),(R Z5197 u84 84),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R Z1737 u50 50),Z6690,(R Z1737 u50 50),(R Z1737 u50 50)⟩,(R u49 Z2895 49),(R (R (R Z3987 u8 8) u72 72) u84 84)⟩,⟨⟨Z1042,(R Z5388 u84 84),Z1042,Z1042⟩,⟨Z1974,Z7242,Z1974,Z1974⟩,(R u109 (R u93 Z3147 93) 109),(R Z4523 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z4687,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z1148,Z5458,Z1148,Z1148⟩,⟨(R u56 Z2038 56),(R Z7344 u99 99),(R u56 Z2038 56),(R u56 Z2038 56)⟩,Z3258⟩,⟨⟨Z264,(R (R Z4814 u8 8) u72 72),Z264,Z264⟩,⟨Z1393,Z6010,Z1393,Z1393⟩,⟨(R u109 Z2317 109),Z7606,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3467⟩,⟨⟨Z525,(R (R Z4888 u8 8) u72 72),Z525,Z525⟩,⟨(R u29 Z1510 29),Z6494,(R u29 Z1510 29),(R u29 Z1510 29)⟩,(R u49 Z2590 49),Z3739⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5238,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u44 Z1826 44),(R Z6838 u64 64),(R u44 Z1826 44),(R u44 Z1826 44)⟩,Z2999,Z4131⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4762 u8 8) u72 72),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u24 Z1206 24),Z5506,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z2136,(R Z7387 u64 64),Z2136,Z2136⟩,(R Z3312 u120 120)⟩,⟨⟨(R Z297 u72 72),(R (R Z4831 u8 8) u72 72),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1418,Z6078,Z1418,Z1418⟩,⟨(R u109 Z2363 109),Z7709,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3566⟩,⟨⟨(R u76 Z548 76),Z5071,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u29 Z1565 29),Z6558,(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u56 Z2750 56),Z3823⟩,⟨⟨Z943,Z5300,Z943,Z943⟩,⟨(R (R Z1868 u99 99) u108 108),Z6993,(R (R Z1868 u99 99) u108 108),(R (R Z1868 u99 99) u108 108)⟩,(R (R Z3051 u115 115) u121 121),Z4231⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4779 u8 8) u72 72),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1316,Z5716,Z1316,Z1316⟩,⟨(R u44 Z2194 44),Z7516,(R u44 Z2194 44),(R u44 Z2194 44)⟩,Z3337⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z4850 u8 8) u72 72),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1452,Z6212,Z1452,Z1452⟩,⟨(R u109 Z2411 109),(R Z7762 u64 64),(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3620⟩,⟨⟨Z618,Z5136,Z618,Z618⟩,⟨(R u80 Z1642 80),Z6654,(R u80 Z1642 80),(R u80 Z1642 80)⟩,(R (R (R (R Z2836 u103 103) u115 115) u117 117) u120 120),Z3877⟩,⟨⟨Z998,(R Z5363 u84 84),Z998,Z998⟩,⟨(R Z1948 u46 46),Z7175,(R Z1948 u46 46),(R Z1948 u46 46)⟩,Z3089,Z4427⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u12 12),(R (R (R Z4797 u8 8) u72 72) u84 84),(R (R Z167 u8 8) u12 12),(R (R Z167 u8 8) u12 12)⟩,⟨Z1354,Z5890,Z1354,Z1354⟩,⟨(R u44 Z2247 44),(R Z7556 u64 64),(R u44 Z2247 44),(R u44 Z2247 44)⟩,Z3417⟩,⟨⟨(R u76 Z486 76),(R (R Z4869 u8 8) u72 72),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R u93 Z1493 93),Z6358,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u114 (R u113 Z2550 113) 114),(R (R Z7796 u64 64) u99 99),(R u114 (R u113 Z2550 113) 114),(R u114 (R u113 Z2550 113) 114)⟩,Z3672⟩,⟨⟨(R Z747 u16 16),(R Z5206 u84 84),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1753,Z6795,Z1753,Z1753⟩,Z2959,(R (R Z4009 u8 8) u72 72)⟩,⟨⟨(R u93 Z1076 93),(R Z5397 u84 84),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1983,(R Z7259 u99 99),Z1983,Z1983⟩,(R (R Z3182 u46 46) u64 64),Z4547⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4619,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u24 Z1108 24),(R Z5410 u84 84),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1994,(R Z7282 u64 64),Z1994,Z1994⟩,Z3207⟩,⟨⟨(R u1 Z195 1),(R (R Z4802 u8 8) u72 72),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1359,Z5962,Z1359,Z1359⟩,⟨(R u44 Z2259 44),(R Z7579 u99 99),(R u44 Z2259 44),(R u44 Z2259 44)⟩,Z3451⟩,⟨⟨(R u76 Z497 76),(R (R Z4875 u8 8) u72 72),(R u76 Z497 76),(R u76 Z497 76)⟩,⟨(R u93 Z1499 93),Z6382,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u114 (R u113 Z2555 113) 114),Z7810,(R u114 (R u113 Z2555 113) 114),(R u114 (R u113 Z2555 113) 114)⟩,Z3684⟩,⟨⟨(R u80 (R u76 Z804 76) 80),Z5213,(R u80 (R u76 Z804 76) 80),(R u80 (R u76 Z804 76) 80)⟩,⟨(R Z1760 u97 97),(R Z6805 u64 64),(R Z1760 u97 97),(R Z1760 u97 97)⟩,(R u114 Z2983 114),(R (R (R Z4019 u8 8) u72 72) u103 103)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4751 u8 8) u72 72),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1164,Z5471,Z1164,Z1164⟩,⟨Z2067,(R Z7352 u64 64),Z2067,Z2067⟩,Z3291⟩,⟨⟨(R Z273 u8 8),(R (R Z4819 u8 8) u72 72),(R Z273 u8 8),(R Z273 u8 8)⟩,⟨Z1406,Z6022,Z1406,Z1406⟩,⟨(R u109 Z2322 109),Z7625,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3495⟩,⟨⟨(R Z534 u12 12),(R (R Z4895 u8 8) u72 72),(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u93 Z1532 93),Z6518,(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u56 Z2646 56),Z3761⟩,⟨⟨Z904,(R Z5260 u103 103),Z904,Z904⟩,⟨(R u44 Z1833 44),(R Z6848 u99 99),(R u44 Z1833 44),(R u44 Z1833 44)⟩,Z3017,(R Z4159 u103 103)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4768 u8 8) u72 72) u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u56 (R u24 Z1216 24) 56),Z5635,(R u56 (R u24 Z1216 24) 56),(R u56 (R u24 Z1216 24) 56)⟩,⟨Z2156,(R Z7397 u64 64),Z2156,Z2156⟩,Z3317⟩,⟨⟨Z315,(R (R Z4837 u8 8) u72 72),Z315,Z315⟩,⟨Z1428,Z6130,Z1428,Z1428⟩,⟨(R u45 Z2383 45),Z7725,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3585⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R Z5085 u84 84),(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u93 Z1580 93),(R Z6570 u99 99),(R u93 Z1580 93),(R u93 Z1580 93)⟩,Z2780,Z3847⟩,⟨⟨(R (R (R Z984 u81 81) u84 84) u115 115),(R Z5318 u84 84),(R (R (R Z984 u81 81) u84 84) u115 115),(R (R (R Z984 u81 81) u84 84) u115 115)⟩,⟨(R u45 Z1886 45),Z7066,(R u45 Z1886 45),(R u45 Z1886 45)⟩,(R u44 Z3066 44),(R Z4269 u84 84)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R Z4785 u8 8) u72 72) u84 84),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1327,Z5737,Z1327,Z1327⟩,⟨Z2204,(R Z7530 u64 64),Z2204,Z2204⟩,Z3353⟩,⟨⟨(R u65 Z441 65),(R (R Z4856 u8 8) u72 72),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u29 Z1471 29),Z6242,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2435,(R Z7772 u99 99),Z2435,Z2435⟩,Z3639⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z5169 u103 103),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6674,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u56 (R u24 Z2847 24) 56),Z3882⟩,⟨⟨Z1003,(R Z5375 u84 84),Z1003,Z1003⟩,⟨Z1965,(R Z7206 u99 99),Z1965,Z1965⟩,(R Z3104 u108 108),Z4467⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4643 u103 103),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1140,Z5443,Z1140,Z1140⟩,⟨Z1999,Z7314,Z1999,Z1999⟩,(R Z3232 u64 64)⟩,⟨⟨(R u65 Z226 65),(R (R Z4806 u8 8) u72 72),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1370,Z5986,Z1370,Z1370⟩,⟨(R u44 (R Z2267 u12 12) 44),Z7585,(R u44 (R Z2267 u12 12) 44),(R u44 (R Z2267 u12 12) 44)⟩,Z3456⟩,⟨⟨(R u76 Z501 76),(R (R (R Z4880 u8 8) u72 72) u103 103),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u29 Z1503 29),(R Z6398 u64 64),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2576 49),Z7835,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3726⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z5220,(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨Z1818,Z6812,Z1818,Z1818⟩,(R u114 Z2987 114),(R (R Z4027 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4755 u8 8) u72 72),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1195 u88 88),Z5480,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),(R Z7367 u99 99),(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,Z3297⟩,⟨⟨Z290,(R (R Z4824 u8 8) u72 72),Z290,Z290⟩,⟨Z1410,Z6038,Z1410,Z1410⟩,⟨(R u109 Z2328 109),(R Z7696 u64 64),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3503⟩,⟨⟨(R u76 Z541 76),(R (R Z4902 u8 8) u72 72),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u93 Z1536 93),(R Z6535 u99 99),(R u93 Z1536 93),(R u93 Z1536 93)⟩,(R (R (R Z2679 u84 84) u115 115) u120 120),Z3765⟩,⟨⟨(R Z908 u50 50),Z5267,(R Z908 u50 50),(R Z908 u50 50)⟩,⟨(R u44 Z1838 44),(R Z6862 u64 64),(R u44 Z1838 44),(R u44 Z1838 44)⟩,Z3032,Z4183⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4772 u8 8) u72 72),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u29 Z1255 29),Z5691,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2185 u108 108),Z7493,(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3321⟩,⟨⟨(R Z323 u8 8),(R (R Z4842 u8 8) u72 72),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1440,Z6172,Z1440,Z1440⟩,⟨(R u45 Z2393 45),(R Z7733 u99 99),(R u45 Z2393 45),(R u45 Z2393 45)⟩,Z3596⟩,⟨⟨(R u80 (R u76 Z597 76) 80),Z5096,(R u80 (R u76 Z597 76) 80),(R u80 (R u76 Z597 76) 80)⟩,⟨(R u93 Z1591 93),(R Z6584 u99 99),(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u56 Z2792 56),Z3861⟩,⟨⟨Z991,(R Z5342 u84 84),Z991,Z991⟩,⟨Z1924,(R Z7106 u64 64),Z1924,Z1924⟩,(R Z3074 u64 64),Z4347⟩⟩,⟨⟨⟨(R Z139 u99 99),(R (R (R Z4789 u8 8) u72 72) u84 84),(R Z139 u99 99),(R Z139 u99 99)⟩,⟨Z1333,Z5772,Z1333,Z1333⟩,⟨(R Z2238 u108 108),(R (R Z7538 u64 64) u99 99),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3372⟩,⟨⟨Z455,(R (R (R Z4860 u8 8) u72 72) u103 103),Z455,Z455⟩,⟨(R u93 Z1485 93),Z6256,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u80 Z2481 80),(R Z7784 u99 99),(R u80 Z2481 80),(R u80 Z2481 80)⟩,Z3645⟩,⟨⟨(R (R Z693 u16 16) u46 46),Z5192,(R (R Z693 u16 16) u46 46),(R (R Z693 u16 16) u46 46)⟩,⟨(R Z1733 u50 50),Z6682,(R Z1733 u50 50),(R Z1733 u50 50)⟩,(R u56 (R u24 Z2856 24) 56),Z3886⟩,⟨⟨(R u24 Z1007 24),(R Z5383 u84 84),(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1971,(R Z7218 u99 99),Z1971,Z1971⟩,(R u45 (R u29 Z3124 29) 45),Z4513⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4667,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1145 u88 88),Z5455,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u56 Z2033 56),Z7324,(R u56 Z2033 56),(R u56 Z2033 56)⟩,Z3242⟩,⟨⟨Z244,(R (R Z4811 u8 8) u72 72),Z244,Z244⟩,⟨Z1382,Z5998,Z1382,Z1382⟩,⟨(R u109 Z2314 109),(R Z7599 u99 99),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3463⟩,⟨⟨Z505,(R (R Z4884 u8 8) u72 72),Z505,Z505⟩,⟨(R u29 Z1507 29),Z6428,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2587 49),(R Z7847 u64 64),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3733⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z5233,(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨Z1822,Z6831,Z1822,Z1822⟩,Z2991,(R (R Z4043 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4759 u8 8) u72 72),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1199 u88 88),Z5493,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u109 Z2110 109),(R Z7376 u64 64),(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z3306⟩,⟨⟨(R Z294 u72 72),(R (R Z4828 u8 8) u72 72),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1414,Z6062,Z1414,Z1414⟩,⟨(R u109 Z2360 109),(R Z7703 u99 99),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3521⟩,⟨⟨(R u76 Z545 76),Z5059,(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u29 Z1556 29),Z6548,(R u29 Z1556 29),(R u29 Z1556 29)⟩,Z2742,Z3794⟩,⟨⟨(R (R Z930 u81 81) u84 84),Z5292,(R (R Z930 u81 81) u84 84),(R (R Z930 u81 81) u84 84)⟩,⟨Z1863,(R Z6882 u64 64),Z1863,Z1863⟩,(R (R Z3047 u115 115) u121 121),Z4211⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R (R Z4776 u8 8) u72 72) u103 103),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R (R Z1304 u81 81) u121 121),Z5711,(R (R Z1304 u81 81) u121 121),(R (R Z1304 u81 81) u121 121)⟩,⟨Z2189,Z7512,Z2189,Z2189⟩,Z3329⟩,⟨⟨Z343,(R (R Z4847 u8 8) u72 72),Z343,Z343⟩,⟨Z1446,Z6196,Z1446,Z1446⟩,⟨(R u45 Z2397 45),(R Z7747 u64 64),(R u45 Z2397 45),(R u45 Z2397 45)⟩,Z3616⟩,⟨⟨(R u76 Z605 76),Z5108,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u93 Z1595 93),Z6608,(R u93 Z1595 93),(R u93 Z1595 93)⟩,Z2804,Z3874⟩,⟨⟨(R u24 Z995 24),(R Z5353 u84 84),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1943,Z7165,Z1943,Z1943⟩,Z3083,Z4411⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R (R Z4793 u8 8) u72 72) u84 84),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1347,Z5851,Z1347,Z1347⟩,⟨(R u44 Z2243 44),Z7544,(R u44 Z2243 44),(R u44 Z2243 44)⟩,Z3382⟩,⟨⟨Z477,(R (R Z4866 u8 8) u72 72),Z477,Z477⟩,⟨(R u93 Z1489 93),Z6284,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2498 49),(R (R Z7790 u64 64) u99 99),(R u49 Z2498 49),(R u49 Z2498 49)⟩,Z3665⟩,⟨⟨Z714,(R Z5199 u84 84),Z714,Z714⟩,⟨Z1749,Z6702,Z1749,Z1749⟩,Z2946,(R (R Z3991 u8 8) u72 72)⟩,⟨⟨(R u29 Z1044 29),(R Z5389 u84 84),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1975,Z7245,Z1975,Z1975⟩,Z3158,Z4527⟩⟩⟩,⟨⟨⟨⟨Z35,Z4691,Z35,Z35⟩,⟨(R u24 Z1154 24),Z5459,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u56 Z2042 56),Z7345,(R u56 Z2042 56),(R u56 Z2042 56)⟩,Z3259⟩,⟨⟨Z265,(R (R Z4815 u8 8) u72 72),Z265,Z265⟩,⟨Z1394,Z6012,Z1394,Z1394⟩,⟨(R u109 Z2318 109),Z7608,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3488⟩,⟨⟨Z528,(R (R Z4889 u8 8) u72 72),Z528,Z528⟩,⟨(R u93 Z1527 93),Z6496,(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u49 Z2591 49),Z3741⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5241,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u44 Z1827 44),(R Z6839 u99 99),(R u44 Z1827 44),(R u44 Z1827 44)⟩,Z3005,Z4135⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4763 u8 8) u72 72),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u56 (R u24 Z1208 24) 56),Z5545,(R u56 (R u24 Z1208 24) 56),(R u56 (R u24 Z1208 24) 56)⟩,⟨Z2145,Z7390,Z2145,Z2145⟩,Z3313⟩,⟨⟨Z298,(R (R Z4832 u8 8) u72 72),Z298,Z298⟩,⟨Z1420,Z6082,Z1420,Z1420⟩,⟨(R u109 Z2364 109),(R Z7711 u64 64),(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3574⟩,⟨⟨Z551,(R Z5073 u84 84),Z551,Z551⟩,⟨(R u29 Z1566 29),Z6560,(R u29 Z1566 29),(R u29 Z1566 29)⟩,Z2754,Z3826⟩,⟨⟨Z945,Z5310,Z945,Z945⟩,⟨(R (R Z1869 u99 99) u108 108),(R Z7003 u99 99),(R (R Z1869 u99 99) u108 108),(R (R Z1869 u99 99) u108 108)⟩,Z3052,Z4243⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4781 u8 8) u72 72),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1317,(R Z5725 u103 103),Z1317,Z1317⟩,⟨(R u44 Z2197 44),Z7519,(R u44 Z2197 44),(R u44 Z2197 44)⟩,Z3339⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R (R (R Z4851 u8 8) u72 72) u103 103),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R u76 Z1455 76),Z6214,(R u76 Z1455 76),(R u76 Z1455 76)⟩,⟨(R u109 Z2412 109),(R Z7767 u64 64),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3632⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5138,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u80 Z1648 80),Z6658,(R u80 Z1648 80),(R u80 Z1648 80)⟩,(R (R (R Z2837 u103 103) u117 117) u120 120),Z3878⟩,⟨⟨Z999,(R (R Z5365 u84 84) u103 103),Z999,Z999⟩,⟨Z1953,(R Z7179 u99 99),Z1953,Z1953⟩,Z3096,Z4435⟩⟩,⟨⟨⟨(R u76 Z176 76),(R (R (R Z4798 u8 8) u72 72) u84 84),(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1355,Z5899,Z1355,Z1355⟩,⟨(R u44 Z2248 44),Z7559,(R u44 Z2248 44),(R u44 Z2248 44)⟩,Z3422⟩,⟨⟨(R u76 Z488 76),(R (R Z4870 u8 8) u72 72),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u93 Z1494 93),Z6362,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u114 (R u113 Z2551 113) 114),Z7803,(R u114 (R u113 Z2551 113) 114),(R u114 (R u113 Z2551 113) 114)⟩,Z3675⟩,⟨⟨(R Z748 u16 16),(R Z5207 u84 84),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u114 Z1754 114),Z6796,(R u114 Z1754 114),(R u114 Z1754 114)⟩,Z2962,(R (R Z4011 u8 8) u72 72)⟩,⟨⟨(R u93 Z1082 93),(R Z5400 u84 84),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1984,(R Z7262 u99 99),Z1984,Z1984⟩,Z3195,Z4551⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4623 u103 103),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u24 Z1111 24),(R Z5417 u84 84),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1995,Z7285,Z1995,Z1995⟩,Z3208⟩,⟨⟨(R u1 Z200 1),(R (R Z4803 u8 8) u72 72),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1360,Z5966,Z1360,Z1360⟩,⟨(R u44 Z2263 44),Z7580,(R u44 Z2263 44),(R u44 Z2263 44)⟩,Z3452⟩,⟨⟨(R u76 Z498 76),(R (R (R Z4876 u8 8) u72 72) u103 103),(R u76 Z498 76),(R u76 Z498 76)⟩,⟨Z1500,Z6386,Z1500,Z1500⟩,⟨(R u114 (R u113 Z2556 113) 114),(R Z7811 u64 64),(R u114 (R u113 Z2556 113) 114),(R u114 (R u113 Z2556 113) 114)⟩,Z3686⟩,⟨⟨(R u80 Z806 80),(R Z5214 u103 103),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨Z1787,Z6807,Z1787,Z1787⟩,Z2984,(R (R Z4021 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4752 u8 8) u72 72) u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1186,Z5472,Z1186,Z1186⟩,⟨(R (R Z2078 u72 72) u103 103),(R Z7361 u64 64),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,Z3293⟩,⟨⟨Z281,(R (R Z4820 u8 8) u72 72),Z281,Z281⟩,⟨Z1407,(R Z6026 u64 64),Z1407,Z1407⟩,⟨(R u109 Z2323 109),(R Z7629 u64 64),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3498⟩,⟨⟨(R Z536 u12 12),(R (R Z4896 u8 8) u72 72),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 Z1533 93),Z6524,(R u93 Z1533 93),(R u93 Z1533 93)⟩,Z2648,Z3762⟩,⟨⟨(R Z905 u50 50),Z5261,(R Z905 u50 50),(R Z905 u50 50)⟩,⟨Z1834,(R Z6850 u99 99),Z1834,Z1834⟩,Z3018,Z4163⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4769 u8 8) u72 72),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u56 (R u24 Z1219 24) 56),Z5653,(R u56 (R u24 Z1219 24) 56),(R u56 (R u24 Z1219 24) 56)⟩,⟨Z2182,Z7490,Z2182,Z2182⟩,Z3318⟩,⟨⟨Z318,(R (R Z4838 u8 8) u72 72),Z318,Z318⟩,⟨Z1431,(R Z6134 u99 99),Z1431,Z1431⟩,⟨(R u45 Z2384 45),(R Z7726 u64 64),(R u45 Z2384 45),(R u45 Z2384 45)⟩,Z3589⟩,⟨⟨(R u76 Z593 76),Z5091,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u93 Z1581 93),(R Z6578 u99 99),(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R (R Z2784 u117 117) u120 120),Z3854⟩,⟨⟨(R (R (R Z985 u81 81) u84 84) u115 115),(R Z5320 u84 84),(R (R (R Z985 u81 81) u84 84) u115 115),(R (R (R Z985 u81 81) u84 84) u115 115)⟩,⟨Z1894,(R Z7067 u64 64),Z1894,Z1894⟩,Z3067,(R Z4285 u84 84)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R (R Z4786 u8 8) u72 72) u84 84),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1328,Z5741,Z1328,Z1328⟩,⟨Z2209,(R Z7531 u99 99),Z2209,Z2209⟩,Z3355⟩,⟨⟨(R u65 Z446 65),(R (R Z4857 u8 8) u72 72),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1473 29),Z6244,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),(R Z7774 u99 99),(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩,Z3641⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z5170 u103 103),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6676,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u56 (R u24 Z2850 24) 56),Z3883⟩,⟨⟨Z1004,(R Z5376 u84 84),Z1004,Z1004⟩,⟨Z1966,Z7207,Z1966,Z1966⟩,Z3105,Z4479⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4647 u103 103),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1142 u88 88),Z5444,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2001,Z7315,Z2001,Z2001⟩,(R Z3234 u64 64)⟩,⟨⟨(R u65 Z227 65),(R (R Z4807 u8 8) u72 72),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1376,Z5990,Z1376,Z1376⟩,⟨(R u44 (R Z2268 u12 12) 44),(R Z7587 u64 64),(R u44 (R Z2268 u12 12) 44),(R u44 (R Z2268 u12 12) 44)⟩,Z3458⟩,⟨⟨Z502,(R (R (R Z4881 u8 8) u72 72) u103 103),Z502,Z502⟩,⟨(R u29 Z1504 29),Z6412,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2577 49),(R Z7841 u64 64),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3729⟩,⟨⟨(R u80 (R u76 Z815 76) 80),Z5221,(R u80 (R u76 Z815 76) 80),(R u80 (R u76 Z815 76) 80)⟩,⟨Z1819,Z6815,Z1819,Z1819⟩,Z2988,(R (R Z4029 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4756 u8 8) u72 72),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1196 u88 88),(R Z5487 u103 103),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R (R Z2082 u72 72) u120 120),(R (R Z7369 u64 64) u99 99),(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,Z3300⟩,⟨⟨Z291,(R (R Z4825 u8 8) u72 72),Z291,Z291⟩,⟨Z1411,Z6046,Z1411,Z1411⟩,⟨(R u109 Z2356 109),(R Z7699 u99 99),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3505⟩,⟨⟨(R u76 Z542 76),(R (R Z4903 u8 8) u72 72),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨Z1552,(R Z6536 u99 99),Z1552,Z1552⟩,(R u49 Z2682 49),Z3769⟩,⟨⟨Z926,(R Z5269 u103 103),Z926,Z926⟩,⟨Z1856,(R Z6873 u64 64),Z1856,Z1856⟩,Z3035,Z4187⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4773 u8 8) u72 72),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u93 Z1281 93),Z5708,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2186 u108 108),Z7495,(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3323⟩,⟨⟨(R Z324 u8 8),(R (R Z4843 u8 8) u72 72),(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u76 Z1442 76),Z6178,(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u45 Z2394 45),(R Z7735 u99 99),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3613⟩,⟨⟨(R u76 Z599 76),Z5101,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u93 Z1592 93),(R Z6586 u99 99),(R u93 Z1592 93),(R u93 Z1592 93)⟩,(R u56 Z2795 56),Z3866⟩,⟨⟨Z992,(R Z5343 u84 84),Z992,Z992⟩,⟨Z1936,(R Z7143 u99 99),Z1936,Z1936⟩,Z3079,Z4359⟩⟩,⟨⟨⟨Z141,(R (R (R Z4790 u8 8) u72 72) u84 84),Z141,Z141⟩,⟨Z1335,Z5840,Z1335,Z1335⟩,⟨(R (R Z2239 u99 99) u108 108),Z7540,(R (R Z2239 u99 99) u108 108),(R (R Z2239 u99 99) u108 108)⟩,Z3373⟩,⟨⟨Z459,(R (R Z4861 u8 8) u72 72),Z459,Z459⟩,⟨(R u93 Z1486 93),Z6272,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R Z2482 u108 108),(R Z7785 u99 99),(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3647⟩,⟨⟨(R (R Z694 u16 16) u46 46),(R Z5193 u84 84),(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,⟨(R Z1735 u50 50),Z6683,(R Z1735 u50 50),(R Z1735 u50 50)⟩,(R u56 (R u24 Z2859 24) 56),(R (R Z3983 u8 8) u72 72)⟩,⟨⟨(R u24 Z1008 24),(R Z5384 u84 84),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1972,Z7221,Z1972,Z1972⟩,(R u45 (R u29 Z3125 29) 45),Z4515⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4671,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1146,(R Z5456 u103 103),Z1146,Z1146⟩,⟨Z2035,Z7326,Z2035,Z2035⟩,Z3244⟩,⟨⟨Z247,(R (R Z4812 u8 8) u72 72),Z247,Z247⟩,⟨Z1383,Z6006,Z1383,Z1383⟩,⟨(R u109 Z2315 109),(R Z7602 u99 99),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3464⟩,⟨⟨Z510,(R (R Z4886 u8 8) u72 72),Z510,Z510⟩,⟨(R u29 Z1508 29),Z6430,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2588 49),(R Z7848 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3735⟩,⟨⟨(R u80 (R Z827 u72 72) 80),Z5234,(R u80 (R Z827 u72 72) 80),(R u80 (R Z827 u72 72) 80)⟩,⟨(R u44 Z1823 44),Z6833,(R u44 Z1823 44),(R u44 Z1823 44)⟩,(R u114 Z2992 114),(R (R Z4047 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4760 u8 8) u72 72) u103 103),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u24 Z1203 24),Z5496,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u109 Z2116 109),Z7385,(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z3309⟩,⟨⟨(R Z295 u72 72),(R (R Z4829 u8 8) u72 72),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1415,(R Z6066 u99 99),Z1415,Z1415⟩,⟨(R u109 Z2361 109),(R (R Z7704 u64 64) u99 99),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3524⟩,⟨⟨(R u76 Z546 76),Z5062,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u29 Z1557 29),Z6550,(R u29 Z1557 29),(R u29 Z1557 29)⟩,(R u56 Z2748 56),Z3797⟩,⟨⟨Z936,Z5295,Z936,Z936⟩,⟨(R (R Z1865 u99 99) u108 108),Z6954,(R (R Z1865 u99 99) u108 108),(R (R Z1865 u99 99) u108 108)⟩,(R Z3048 u121 121),(R Z4223 u103 103)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4777 u8 8) u72 72),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1307,Z5712,Z1307,Z1307⟩,⟨(R u44 Z2191 44),(R Z7513 u99 99),(R u44 Z2191 44),(R u44 Z2191 44)⟩,Z3333⟩,⟨⟨(R Z347 u72 72),(R (R Z4848 u8 8) u72 72),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u76 Z1449 76),(R Z6198 u99 99),(R u76 Z1449 76),(R u76 Z1449 76)⟩,⟨(R u45 Z2398 45),(R Z7758 u64 64),(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3618⟩,⟨⟨(R u80 (R u76 Z608 76) 80),Z5114,(R u80 (R u76 Z608 76) 80),(R u80 (R u76 Z608 76) 80)⟩,⟨Z1606,Z6610,Z1606,Z1606⟩,Z2807,Z3875⟩,⟨⟨(R u24 Z996 24),(R Z5356 u84 84),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R Z1945 u46 46),(R Z7169 u64 64),(R Z1945 u46 46),(R Z1945 u46 46)⟩,Z3085,Z4415⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R (R Z4794 u8 8) u72 72) u84 84),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1349,Z5861,Z1349,Z1349⟩,⟨(R u44 Z2244 44),(R Z7545 u64 64),(R u44 Z2244 44),(R u44 Z2244 44)⟩,Z3385⟩,⟨⟨Z478,(R (R Z4867 u8 8) u72 72),Z478,Z478⟩,⟨(R u93 Z1490 93),Z6288,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R u49 Z2505 49) u50 50),(R Z7794 u99 99),(R (R u49 Z2505 49) u50 50),(R (R u49 Z2505 49) u50 50)⟩,Z3670⟩,⟨⟨Z722,(R Z5201 u84 84),Z722,Z722⟩,⟨(R u114 Z1750 114),(R Z6706 u64 64),(R u114 Z1750 114),(R u114 Z1750 114)⟩,Z2953,(R (R Z4005 u8 8) u72 72)⟩,⟨⟨Z1065,(R (R Z5390 u84 84) u103 103),Z1065,Z1065⟩,⟨Z1976,(R Z7247 u64 64),Z1976,Z1976⟩,(R Z3180 u64 64),Z4531⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4723,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u24 Z1155 24),Z5463,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u56 Z2044 56),Z7347,(R u56 Z2044 56),(R u56 Z2044 56)⟩,Z3260⟩,⟨⟨Z267,(R (R Z4816 u8 8) u72 72),Z267,Z267⟩,⟨Z1395,Z6014,Z1395,Z1395⟩,⟨(R u109 Z2319 109),Z7619,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3489⟩,⟨⟨Z529,(R (R Z4891 u8 8) u72 72),Z529,Z529⟩,⟨(R u93 Z1528 93),(R Z6498 u99 99),(R u93 Z1528 93),(R u93 Z1528 93)⟩,Z2600,Z3756⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5255,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1828,Z6840,Z1828,Z1828⟩,Z3006,Z4139⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4765 u8 8) u72 72),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u56 (R u24 Z1210 24) 56),Z5591,(R u56 (R u24 Z1210 24) 56),(R u56 (R u24 Z1210 24) 56)⟩,⟨(R u44 Z2150 44),(R Z7394 u64 64),(R u44 Z2150 44),(R u44 Z2150 44)⟩,(R Z3314 u120 120)⟩,⟨⟨(R Z299 u72 72),(R (R Z4833 u8 8) u72 72),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1422,Z6086,Z1422,Z1422⟩,⟨(R u109 Z2365 109),Z7720,(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3575⟩,⟨⟨Z557,(R Z5076 u84 84),Z557,Z557⟩,⟨(R u29 Z1567 29),Z6562,(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u114 Z2777 114),Z3829⟩,⟨⟨Z959,Z5311,Z959,Z959⟩,⟨(R Z1870 u108 108),Z7010,(R Z1870 u108 108),(R Z1870 u108 108)⟩,(R u44 Z3055 44),Z4247⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4782 u8 8) u72 72),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1321,(R Z5726 u103 103),Z1321,Z1321⟩,⟨(R u44 Z2198 44),(R Z7521 u64 64),(R u44 Z2198 44),(R u44 Z2198 44)⟩,Z3341⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R (R Z4852 u8 8) u72 72),(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨(R u76 Z1458 76),Z6216,(R u76 Z1458 76),(R u76 Z1458 76)⟩,⟨(R u109 Z2420 109),(R Z7768 u64 64),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3633⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5146,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u80 Z1651 80),Z6664,(R u80 Z1651 80),(R u80 Z1651 80)⟩,(R u56 Z2841 56),Z3879⟩,⟨⟨(R u24 Z1000 24),(R Z5370 u84 84),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1954,Z7182,Z1954,Z1954⟩,(R Z3101 u108 108),(R Z4439 u103 103)⟩⟩,⟨⟨⟨(R u76 Z182 76),(R (R Z4799 u8 8) u72 72),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1356,Z5935,Z1356,Z1356⟩,⟨(R u44 Z2250 44),(R Z7560 u64 64),(R u44 Z2250 44),(R u44 Z2250 44)⟩,Z3424⟩,⟨⟨(R u76 Z489 76),(R (R Z4871 u8 8) u72 72),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u93 Z1495 93),(R Z6366 u99 99),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u114 (R u113 Z2552 113) 114),Z7804,(R u114 (R u113 Z2552 113) 114),(R u114 (R u113 Z2552 113) 114)⟩,Z3677⟩,⟨⟨(R u80 Z755 80),Z5208,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u114 Z1755 114),Z6798,(R u114 Z1755 114),(R u114 Z1755 114)⟩,Z2965,(R (R Z4013 u8 8) u72 72)⟩,⟨⟨(R (R Z1091 u81 81) u117 117),(R Z5401 u84 84),(R (R Z1091 u81 81) u117 117),(R (R Z1091 u81 81) u117 117)⟩,⟨Z1987,(R (R Z7264 u64 64) u99 99),Z1987,Z1987⟩,Z3197,Z4583⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4627 u103 103),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1114,Z5436,Z1114,Z1114⟩,⟨Z1996,(R Z7311 u99 99),Z1996,Z1996⟩,Z3209⟩,⟨⟨(R u1 Z206 1),(R (R Z4804 u8 8) u72 72),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1368,Z5974,Z1368,Z1368⟩,⟨(R u44 (R Z2264 u12 12) 44),Z7582,(R u44 (R Z2264 u12 12) 44),(R u44 (R Z2264 u12 12) 44)⟩,Z3454⟩,⟨⟨(R u76 Z499 76),(R (R (R Z4877 u8 8) u72 72) u103 103),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u29 Z1501 29),Z6390,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u114 (R u113 Z2557 113) 114),(R Z7814 u64 64),(R u114 (R u113 Z2557 113) 114),(R u114 (R u113 Z2557 113) 114)⟩,Z3689⟩,⟨⟨(R u80 Z807 80),Z5215,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨Z1788,Z6808,Z1788,Z1788⟩,Z2985,(R (R Z4023 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4753 u8 8) u72 72),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1190,(R Z5473 u103 103),Z1190,Z1190⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),(R Z7362 u99 99),(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,Z3294⟩,⟨⟨Z282,(R (R Z4821 u8 8) u72 72),Z282,Z282⟩,⟨Z1408,Z6030,Z1408,Z1408⟩,⟨(R u109 Z2324 109),(R Z7688 u99 99),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3500⟩,⟨⟨Z538,(R (R Z4897 u8 8) u72 72),Z538,Z538⟩,⟨(R u93 Z1534 93),Z6528,(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R Z2652 u50 50),Z3763⟩,⟨⟨(R Z906 u50 50),Z5262,(R Z906 u50 50),(R Z906 u50 50)⟩,⟨(R u44 Z1835 44),(R (R Z6855 u64 64) u99 99),(R u44 Z1835 44),(R u44 Z1835 44)⟩,Z3023,Z4167⟩⟩,⟨⟨⟨Z87,(R (R Z4770 u8 8) u72 72),Z87,Z87⟩,⟨(R u24 (R Z1222 u8 8) 24),Z5656,(R u24 (R Z1222 u8 8) 24),(R u24 (R Z1222 u8 8) 24)⟩,⟨(R Z2183 u108 108),Z7491,(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3319⟩,⟨⟨Z320,(R (R Z4840 u8 8) u72 72),Z320,Z320⟩,⟨(R Z1437 u12 12),Z6146,(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨(R u45 Z2385 45),(R Z7729 u64 64),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3591⟩,⟨⟨(R u76 Z594 76),(R Z5094 u103 103),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u93 Z1583 93),(R Z6580 u99 99),(R u93 Z1583 93),(R u93 Z1583 93)⟩,Z2787,Z3855⟩,⟨⟨(R (R (R Z986 u81 81) u84 84) u115 115),(R Z5321 u84 84),(R (R (R Z986 u81 81) u84 84) u115 115),(R (R (R Z986 u81 81) u84 84) u115 115)⟩,⟨(R u109 Z1906 109),Z7087,(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u44 Z3068 44),(R Z4311 u84 84)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z4787 u8 8) u72 72) u84 84),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1330,Z5768,Z1330,Z1330⟩,⟨(R (R Z2236 u99 99) u108 108),(R Z7533 u99 99),(R (R Z2236 u99 99) u108 108),(R (R Z2236 u99 99) u108 108)⟩,Z3357⟩,⟨⟨(R u65 Z447 65),(R (R Z4858 u8 8) u72 72),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1483 29),Z6250,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u80 Z2470 80),(R (R Z7775 u64 64) u99 99),(R u80 Z2470 80),(R u80 Z2470 80)⟩,Z3642⟩,⟨⟨Z671,Z5176,Z671,Z671⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6678,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u56 Z2852 56),Z3884⟩,⟨⟨Z1005,(R Z5379 u84 84),Z1005,Z1005⟩,⟨Z1968,Z7209,Z1968,Z1968⟩,(R u45 (R u29 Z3115 29) 45),Z4503⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4651,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1143 u88 88),Z5447,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2030,(R Z7319 u64 64),Z2030,Z2030⟩,(R Z3235 u64 64)⟩,⟨⟨(R u65 Z232 65),(R (R Z4808 u8 8) u72 72),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1380,Z5992,Z1380,Z1380⟩,⟨(R (R u45 Z2312 45) u46 46),(R Z7588 u99 99),(R (R u45 Z2312 45) u46 46),(R (R u45 Z2312 45) u46 46)⟩,Z3460⟩,⟨⟨Z503,(R (R (R Z4882 u8 8) u72 72) u103 103),Z503,Z503⟩,⟨(R u29 Z1505 29),(R Z6414 u99 99),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2578 49),Z7844,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3730⟩,⟨⟨(R u80 (R u76 Z816 76) 80),Z5224,(R u80 (R u76 Z816 76) 80),(R u80 (R u76 Z816 76) 80)⟩,⟨(R u44 Z1820 44),(R Z6817 u64 64),(R u44 Z1820 44),(R u44 Z1820 44)⟩,(R u114 Z2989 114),(R (R Z4031 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4757 u8 8) u72 72),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1197 u88 88),Z5491,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2083,Z7371,Z2083,Z2083⟩,Z3302⟩,⟨⟨Z292,(R (R Z4826 u8 8) u72 72),Z292,Z292⟩,⟨Z1412,Z6050,Z1412,Z1412⟩,⟨(R u109 Z2357 109),(R Z7701 u99 99),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3506⟩,⟨⟨(R u76 Z543 76),(R Z5057 u84 84),(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u29 Z1554 29),Z6538,(R u29 Z1554 29),(R u29 Z1554 29)⟩,Z2734,Z3787⟩,⟨⟨(R u114 Z927 114),(R Z5289 u103 103),(R u114 Z927 114),(R u114 Z927 114)⟩,⟨Z1857,Z6876,Z1857,Z1857⟩,Z3044,Z4199⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4774 u8 8) u72 72),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u93 Z1286 93),(R Z5709 u103 103),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2187,Z7498,Z2187,Z2187⟩,Z3324⟩,⟨⟨(R Z325 u8 8),(R (R Z4844 u8 8) u72 72),(R Z325 u8 8),(R Z325 u8 8)⟩,⟨Z1443,Z6190,Z1443,Z1443⟩,⟨(R u45 Z2395 45),(R (R Z7740 u64 64) u99 99),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3614⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z5103,(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u93 Z1593 93),(R Z6590 u99 99),(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u56 Z2796 56),Z3868⟩,⟨⟨Z993,(R Z5345 u84 84),Z993,Z993⟩,⟨Z1937,Z7148,Z1937,Z1937⟩,Z3080,Z4367⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u12 12),(R (R (R (R Z4791 u8 8) u72 72) u84 84) u103 103),(R (R Z162 u8 8) u12 12),(R (R Z162 u8 8) u12 12)⟩,⟨Z1341,Z5841,Z1341,Z1341⟩,⟨(R (R Z2240 u99 99) u108 108),Z7542,(R (R Z2240 u99 99) u108 108),(R (R Z2240 u99 99) u108 108)⟩,Z3375⟩,⟨⟨Z466,(R (R Z4862 u8 8) u72 72),Z466,Z466⟩,⟨(R u93 Z1487 93),Z6274,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u49 Z2496 49),(R (R Z7786 u64 64) u99 99),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3649⟩,⟨⟨(R (R Z695 u16 16) u46 46),(R Z5194 u84 84),(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,⟨(R Z1736 u50 50),(R Z6686 u64 64),(R Z1736 u50 50),(R Z1736 u50 50)⟩,(R (R u56 Z2861 56) u64 64),(R (R (R Z3985 u8 8) u72 72) u84 84)⟩,⟨⟨Z1009,(R Z5385 u84 84),Z1009,Z1009⟩,⟨Z1973,(R Z7239 u99 99),Z1973,Z1973⟩,(R u109 (R u93 Z3141 93) 109),Z4519⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4683,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1147 u88 88),Z5457,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u56 Z2036 56),Z7327,(R u56 Z2036 56),(R u56 Z2036 56)⟩,Z3246⟩,⟨⟨Z256,(R (R Z4813 u8 8) u72 72),Z256,Z256⟩,⟨Z1390,Z6008,Z1390,Z1390⟩,⟨(R u109 Z2316 109),(R (R Z7604 u64 64) u99 99),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3465⟩,⟨⟨Z512,(R (R Z4887 u8 8) u72 72),Z512,Z512⟩,⟨(R u29 Z1509 29),Z6434,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2589 49),(R Z7850 u64 64),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3738⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5237,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1825,Z6836,Z1825,Z1825⟩,(R Z2995 u121 121),Z4123⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4761 u8 8) u72 72),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u56 (R u24 Z1205 24) 56),Z5498,(R u56 (R u24 Z1205 24) 56),(R u56 (R u24 Z1205 24) 56)⟩,⟨(R u109 Z2122 109),Z7386,(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R Z3311 u120 120)⟩,⟨⟨(R Z296 u72 72),(R (R (R Z4830 u8 8) u72 72) u103 103),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1417,Z6070,Z1417,Z1417⟩,⟨(R u109 Z2362 109),Z7706,(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3547⟩,⟨⟨(R u76 Z547 76),Z5070,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u29 Z1564 29),Z6554,(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u56 Z2749 56),Z3799⟩,⟨⟨Z941,Z5297,Z941,Z941⟩,⟨(R (R Z1866 u99 99) u108 108),(R Z6992 u99 99),(R (R Z1866 u99 99) u108 108),(R (R Z1866 u99 99) u108 108)⟩,(R (R Z3049 u115 115) u121 121),Z4227⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4778 u8 8) u72 72),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1315,Z5715,Z1315,Z1315⟩,⟨(R u44 Z2193 44),Z7514,(R u44 Z2193 44),(R u44 Z2193 44)⟩,Z3335⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R (R Z4849 u8 8) u72 72),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R u76 Z1451 76),Z6210,(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R u109 Z2409 109),Z7761,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3619⟩,⟨⟨(R (R u76 Z615 76) u108 108),Z5135,(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨(R (R Z1629 u16 16) u64 64),Z6612,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,(R (R (R (R Z2834 u103 103) u115 115) u117 117) u120 120),Z3876⟩,⟨⟨Z997,(R Z5362 u84 84),Z997,Z997⟩,⟨(R Z1946 u46 46),Z7174,(R Z1946 u46 46),(R Z1946 u46 46)⟩,Z3087,Z4423⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u12 12),(R (R (R Z4796 u8 8) u72 72) u84 84),(R (R Z166 u8 8) u12 12),(R (R Z166 u8 8) u12 12)⟩,⟨Z1353,Z5879,Z1353,Z1353⟩,⟨(R u44 Z2245 44),Z7554,(R u44 Z2245 44),(R u44 Z2245 44)⟩,Z3388⟩,⟨⟨(R Z483 u12 12),(R (R (R Z4868 u8 8) u72 72) u103 103),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u93 Z1491 93),Z6350,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u114 (R u113 Z2549 113) 114),(R (R Z7795 u64 64) u99 99),(R u114 (R u113 Z2549 113) 114),(R u114 (R u113 Z2549 113) 114)⟩,Z3671⟩,⟨⟨Z724,(R Z5205 u84 84),Z724,Z724⟩,⟨(R u114 Z1752 114),(R Z6778 u64 64),(R u114 Z1752 114),(R u114 Z1752 114)⟩,Z2958,(R (R Z4007 u8 8) u72 72)⟩,⟨⟨(R u93 Z1070 93),(R (R Z5391 u84 84) u103 103),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1981,(R Z7248 u99 99),Z1981,Z1981⟩,(R (R Z3181 u46 46) u64 64),Z4543⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4727,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u24 Z1158 24),Z5464,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u56 Z2047 56),Z7348,(R u56 Z2047 56),(R u56 Z2047 56)⟩,Z3261⟩,⟨⟨(R Z270 u8 8),(R (R Z4817 u8 8) u72 72),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1396,Z6018,Z1396,Z1396⟩,⟨(R u109 Z2320 109),Z7620,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3491⟩,⟨⟨Z530,(R (R Z4892 u8 8) u72 72),Z530,Z530⟩,⟨(R u93 Z1530 93),Z6512,(R u93 Z1530 93),(R u93 Z1530 93)⟩,Z2628,Z3758⟩,⟨⟨Z883,Z5258,Z883,Z883⟩,⟨(R u44 Z1829 44),Z6842,(R u44 Z1829 44),(R u44 Z1829 44)⟩,Z3009,Z4143⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4766 u8 8) u72 72),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u24 Z1212 24),Z5598,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R u44 Z2151 44),Z7395,(R u44 Z2151 44),(R u44 Z2151 44)⟩,(R Z3315 u120 120)⟩,⟨⟨Z300,(R (R Z4835 u8 8) u72 72),Z300,Z300⟩,⟨Z1424,Z6090,Z1424,Z1424⟩,⟨Z2381,(R Z7722 u64 64),Z2381,Z2381⟩,Z3581⟩,⟨⟨Z558,(R Z5077 u84 84),Z558,Z558⟩,⟨(R u29 Z1568 29),Z6564,(R u29 Z1568 29),(R u29 Z1568 29)⟩,(R u114 Z2778 114),Z3830⟩,⟨⟨Z960,(R Z5314 u84 84),Z960,Z960⟩,⟨Z1871,Z7029,Z1871,Z1871⟩,(R u44 Z3060 44),Z4251⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4783 u8 8) u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1322,(R Z5730 u103 103),Z1322,Z1322⟩,⟨(R u44 Z2199 44),Z7523,(R u44 Z2199 44),(R u44 Z2199 44)⟩,Z3351⟩,⟨⟨(R Z352 u103 103),(R (R Z4853 u8 8) u72 72),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R Z1461 u84 84),Z6224,(R Z1461 u84 84),(R Z1461 u84 84)⟩,⟨(R u109 Z2421 109),(R Z7770 u99 99),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3635⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5155,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R Z1654 u88 88),Z6668,(R Z1654 u88 88),(R Z1654 u88 88)⟩,(R u56 Z2843 56),Z3880⟩,⟨⟨(R u24 Z1001 24),(R Z5373 u84 84),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1957,Z7185,Z1957,Z1957⟩,(R Z3102 u108 108),Z4447⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),(R (R Z4800 u8 8) u72 72),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1357,Z5954,Z1357,Z1357⟩,⟨(R u44 Z2253 44),(R Z7563 u64 64),(R u44 Z2253 44),(R u44 Z2253 44)⟩,Z3427⟩,⟨⟨Z495,(R (R Z4873 u8 8) u72 72),Z495,Z495⟩,⟨(R u93 Z1496 93),(R Z6368 u99 99),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u114 (R u113 Z2553 113) 114),Z7805,(R u114 (R u113 Z2553 113) 114),(R u114 (R u113 Z2553 113) 114)⟩,Z3679⟩,⟨⟨(R u80 Z758 80),Z5210,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1756,Z6800,Z1756,Z1756⟩,(R Z2970 u50 50),(R (R Z4015 u8 8) u72 72)⟩,⟨⟨Z1095,(R Z5402 u84 84),Z1095,Z1095⟩,⟨Z1989,(R Z7271 u64 64),Z1989,Z1989⟩,Z3205,Z4599⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24201 ok24201)
