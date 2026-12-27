import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1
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
private def s35449 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473693) (lf 8781713156148537688168) (lf 57349)) (node (lf 15503581351) (lf 1116992774085738550) (lf 15503581351) (lf 15503581351)) (node (lf 8412670172896167502018) (lf 7822230230848925761582) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7852564549) (lf 114359611818054) (lf 7852564549) (lf 7852564549))) (node (node (lf 145136138895364) (lf 3490127) (lf 145136138895364) (lf 145136138895364)) (node (lf 855780147877691534) (lf 116558702215196) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 130305886871693) (lf 698140414741495816) (lf 130305886871693) (lf 130305886871693)) (node (lf 139104127393965) (lf 8560172030501967134728) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 82814444134824463330082835) (lf 11544059948) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 135801968418983) (lf 138550679928886) (lf 135801968418983) (lf 135801968418983)) (node (lf 134705007206597) (lf 1130533258372415502) (lf 134705007206597) (lf 134705007206597)) (node (lf 139104664461493) (lf 8560226080294565445652) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1515657) (lf 900827138461597726) (lf 1515657) (lf 1515657)) (node (lf 8389140541) (lf 9150485866255372320796) (lf 8389140541) (lf 8389140541)) (node (lf 14832804045) (lf 1071946881670430756) (lf 14832804045) (lf 14832804045)) (node (lf 14020088513050675347516) (lf 1153052357631524902) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 1204363) (lf 3211559) (lf 1204363) (lf 1204363)) (node (lf 15637880969) (lf 1135017070347386952) (lf 15637880969) (lf 15637880969)) (node (lf 5436416071) (lf 7896107282434980642868) (lf 5436416071) (lf 5436416071)) (node (lf 7047274567) (lf 1062963871671484496) (lf 7047274567) (lf 7047274567))) (node (node (lf 2885804043) (lf 3473761) (lf 2885804043) (lf 2885804043)) (node (lf 12148170899) (lf 123155906297886) (lf 12148170899) (lf 12148170899)) (node (lf 61028331806735) (lf 1130533257969762312) (lf 61028331806735) (lf 61028331806735)) (node (lf 131407344877742) (lf 6051171644292049518604) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 10537312389) (lf 13690830883) (lf 10537312389) (lf 10537312389)) (node (lf 1405189058262908980) (lf 136352864600136) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 47834326425623) (lf 137998641971220) (lf 47834326425623) (lf 47834326425623)) (node (lf 113038991888536552793096246) (lf 140747555258390) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 10537312397) (lf 900827139401121836) (lf 10537312397) (lf 10537312397)) (node (lf 16980091037) (lf 7527082316872943042590) (lf 16980091037) (lf 16980091037)) (node (lf 8523603999) (lf 1130517866820010022) (lf 8523603999) (lf 8523603999)) (node (lf 115457101795695841518534718) (lf 9076861034940148318264) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 4630814725) (lf 3309881) (lf 4630814725) (lf 4630814725)) (node (lf 1417261) (lf 138551552344142) (lf 1417261) (lf 1417261)) (node (lf 128107132035269) (lf 9150548930943806783542) (lf 128107132035269) (lf 128107132035269)) (node (lf 8121032777) (lf 1130538761970434152) (lf 8121032777) (lf 8121032777))) (node (node (lf 9887797121271134789642) (lf 3375473) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 93091568025196665124454420) (lf 11543756844) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 6510223439) (lf 1130493675819008012) (lf 6510223439) (lf 6510223439)) (node (lf 7986913395) (lf 1153055654421626892) (lf 7986913395) (lf 7986913395))) (node (node (lf 47830836371463) (lf 16644333688) (lf 47830836371463) (lf 47830836371463)) (node (lf 1515701) (lf 117661971955796) (lf 1515701) (lf 1515701)) (node (lf 8120885321) (lf 1130504671606538262) (lf 8120885321) (lf 8120885321)) (node (lf 8121147509) (lf 9076626836764408348708) (lf 8121147509) (lf 8121147509))) (node (node (lf 1843357) (lf 900827139535339566) (lf 1843357) (lf 1843357)) (node (lf 12819292319) (lf 954849990877544478) (lf 12819292319) (lf 12819292319)) (node (lf 843877) (lf 101165472202808) (lf 843877) (lf 843877)) (node (lf 3285391) (lf 9003056050843736145988) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2617319431) (lf 3342661) (lf 2617319431) (lf 2617319431)) (node (lf 1062952877763674252) (lf 123156242088032) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 13758980235) (lf 9298122893429356281928) (lf 13758980235) (lf 13758980235)) (node (lf 16040943819) (lf 140754334629998) (lf 16040943819) (lf 16040943819))) (node (node (lf 25840603750411) (lf 3473789) (lf 25840603750411) (lf 25840603750411)) (node (lf 31339772796951) (lf 112162266251316) (lf 31339772796951) (lf 31339772796951)) (node (lf 16309199059) (lf 1130538755796418572) (lf 16309199059) (lf 16309199059)) (node (lf 112434676557187077582258228) (lf 936826793187917838) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 100615985488019) (lf 85767142006812) (lf 100615985488019) (lf 100615985488019)) (node (lf 2056381) (lf 6420178592157042720796) (lf 2056381) (lf 2056381)) (node (lf 1810635) (lf 140747891458070) (lf 1810635) (lf 1810635)) (node (lf 141303956283577) (lf 9076734923155465437220) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 10773348927598900822020) (lf 918841538447507508) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 614467) (lf 7822239236948668891180) (lf 614467) (lf 614467)) (node (lf 1892547) (lf 107762541969476) (lf 1892547) (lf 1892547)) (node (lf 3178765) (lf 1099008059235991622) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 155655) (lf 3408159) (lf 9076870070726705397868) (lf 155655)) (node (lf 100617059360903) (lf 107214598553654) (lf 100617059360903) (lf 100617059360903)) (node (lf 8412670172895966150788) (lf 9150404811357684154414) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16443580645) (lf 129752774836294) (lf 16443580645) (lf 16443580645))) (node (node (lf 145140366778374) (lf 3211609) (lf 145140366778374) (lf 145140366778374)) (node (lf 1071961176664227982) (lf 138548935098396) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 130306155323533) (lf 1130494775062216712) (lf 130306155323533) (lf 130306155323533)) (node (lf 1135037413930401964) (lf 1062924286098456584) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 14161436819) (lf 12080930868) (lf 14161436819) (lf 14161436819)) (node (lf 7010591510958326464662) (lf 12885540928) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 990909030104334484) (lf 1107970730014720014) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 9298276040563618513076) (lf 6125057705276382412822) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 253979) (lf 954852741804097566) (lf 253979) (lf 253979)) (node (lf 4094009373) (lf 1116978477951549468) (lf 4094009373) (lf 4094009373)) (node (lf 14832738461) (lf 1107975678689460260) (lf 14832738461) (lf 14832738461)) (node (lf 141304224719037) (lf 7674728341350577111096) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 1597587) (lf 3326247) (lf 1597587) (lf 1597587)) (node (lf 127555698213000) (lf 954875282128011340) (lf 127555698213000) (lf 127555698213000)) (node (lf 4899528713) (lf 9150539922645040398388) (lf 4899528713) (lf 4899528713)) (node (lf 7986798663) (lf 1098992668690514000) (lf 7986798663) (lf 7986798663))) (node (node (lf 11476787339) (lf 3162467) (lf 11476787339) (lf 11476787339)) (node (lf 16308920467) (lf 95669054717996) (lf 16308920467) (lf 16308920467)) (node (lf 52232104501263) (lf 1130537656016338952) (lf 52232104501263) (lf 52232104501263)) (node (lf 131407344877742) (lf 7674584201973245181964) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 14295408773) (lf 639043) (lf 14295408773) (lf 14295408773)) (node (lf 12416639157) (lf 116561923440716) (lf 12416639157) (lf 12416639157)) (node (lf 135804653068439) (lf 1062934734143586324) (lf 135804653068439) (lf 135804653068439)) (node (lf 136905775440055) (lf 1153049058022850582) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 10551960982613777399830) (lf 107213927071788) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4362592287) (lf 7379562407478526738462) (lf 4362592287) (lf 4362592287)) (node (lf 123160269340830) (lf 1130533259983028262) (lf 123160269340830) (lf 123160269340830)) (node (lf 141303956119745) (lf 1153055657374416952) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 11074084997) (lf 3506491) (lf 11074084997) (lf 11074084997)) (node (lf 59926403964941) (lf 1117009266760155220) (lf 59926403964941) (lf 59926403964941)) (node (lf 127557309112516) (lf 9150485886046581620800) (lf 127557309112516) (lf 127557309112516)) (node (lf 15638257865) (lf 1099008061853302892) (lf 15638257865) (lf 15638257865))) (node (node (lf 112711552835723) (lf 3277173) (lf 112711552835723) (lf 112711552835723)) (node (lf 134702591025317) (lf 109962840309806) (lf 134702591025317) (lf 134702591025317)) (node (lf 6510223433) (lf 882790748511567884) (lf 6510223433) (lf 6510223433)) (node (lf 16577880275) (lf 8781325797102559870990) (lf 16577880275) (lf 16577880275))) (node (node (lf 10256777044239291965458) (lf 1032227) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 16711688377) (lf 14228111444) (lf 16711688377) (lf 16711688377)) (node (lf 8120967241) (lf 137998776188950) (lf 8120967241) (lf 8120967241)) (node (lf 8121131113) (lf 1153029267752779812) (lf 8121131113) (lf 8121131113))) (node (node (lf 303139) (lf 107214061289518) (lf 303139) (lf 303139)) (node (lf 4362592313) (lf 7379481350381815316524) (lf 4362592313) (lf 4362592313)) (node (lf 942183) (lf 1130531062167699512) (lf 942183) (lf 942183)) (node (lf 3375365) (lf 1153051260133146692) (lf 3375365) (lf 3375365)))) (node (node (node (lf 4764852231) (lf 3260743) (lf 4764852231) (lf 4764852231)) (node (lf 3154468903) (lf 136352529105016) (lf 3154468903) (lf 3154468903)) (node (lf 42336231399437) (lf 117656200593486) (lf 42336231399437) (lf 42336231399437)) (node (lf 68726792478765) (lf 1152998479547695112) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 9961448981879698046982) (lf 3383707) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 65424767508519) (lf 123157382692916) (lf 65424767508519) (lf 65424767508519)) (node (lf 16309182611) (lf 698140415144149006) (lf 16309182611) (lf 16309182611)) (node (lf 136905641320661) (lf 8781587005880947834894) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 118209782210711) (lf 963877533110681628) (lf 118209782210711) (lf 118209782210711)) (node (lf 2056383) (lf 6420241642551826022428) (lf 2056383) (lf 2056383)) (node (lf 1827019) (lf 828752501791981604) (lf 1827019) (lf 1827019)) (node (lf 1153058410315284664) (lf 1153055656032239652) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 12148056197) (lf 1008905283517022260) (lf 12148056197) (lf 12148056197)) (node (lf 1728707) (lf 7822284272944942678060) (lf 1728707) (lf 1728707)) (node (lf 1925283) (lf 1044942876092203076) (lf 1925283) (lf 1925283)) (node (lf 3162383) (lf 140753863868486) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 1138821) (lf 3522847) (lf 1153056760375722092) (lf 1138821)) (node (lf 11208532105) (lf 954873077803057187) (lf 11208532105) (lf 11208532105)) (node (lf 98531217785703672605851654) (lf 7896107279136445759534) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15906676933) (lf 134150821412934) (lf 15906676933) (lf 15906676933))) (node (node (lf 1122437) (lf 3359067) (lf 1122437) (lf 1122437)) (node (lf 532527) (lf 98966650126366) (lf 532527) (lf 532527)) (node (lf 8117504253868195217548) (lf 1130511267736879112) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8523735147) (lf 8707800026287440527368) (lf 8523735147) (lf 8523735147))) (node (node (lf 29139004465157) (lf 13087719478) (lf 29139004465157) (lf 29139004465157)) (node (lf 9076653869361651826838) (lf 136352327729216) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1098999269653250196) (lf 1130493676355878932) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 9298276040562678857908) (lf 8560027923010472411158) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 1269907) (lf 1116999920575774750) (lf 1269907) (lf 1269907)) (node (lf 12953559213) (lf 7084324430306089467934) (lf 12953559213) (lf 12953559213)) (node (lf 6510338127) (lf 140754334023716) (lf 6510338127) (lf 6510338127)) (node (lf 9445872513900345131196) (lf 1062950674377523256) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 1409359877) (lf 3244337) (lf 1409359877) (lf 1409359877)) (node (lf 90068884478223274941366282) (lf 1117004868713644108) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 44535120437257) (lf 9150449851752004452406) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040927463) (lf 140754334384208) (lf 16040927463) (lf 16040927463))) (node (node (lf 1155085) (lf 3424615) (lf 1155085) (lf 1155085)) (node (lf 64324987412517) (lf 109962706092076) (lf 64324987412517) (lf 64324987412517)) (node (lf 100949364644900102929465358) (lf 140747891343368) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 909417) (lf 882782497476739084) (lf 909417) (lf 909417))) (node (node (lf 117110136348821) (lf 14228676692) (lf 117110136348821) (lf 117110136348821)) (node (lf 12953526455) (lf 138552156323916) (lf 12953526455) (lf 12953526455)) (node (lf 135254360342678) (lf 1130537656821645332) (lf 135254360342678) (lf 135254360342678)) (node (lf 1117028513516142806) (lf 1153055655092715542) (lf 1117028513516142806) (lf 1117028513516142806))) (node (node (lf 12819095695) (lf 1008913530458210348) (lf 12819095695) (lf 12819095695)) (node (lf 8523341879) (lf 864777998329970718) (lf 8523341879) (lf 8523341879)) (node (lf 141302345490641) (lf 1130537658029604902) (lf 141302345490641) (lf 141302345490641)) (node (lf 141303889002688) (lf 1107993268392083524) (lf 141303889002688) (lf 141303889002688)))) (node (node (node (lf 13221601413) (lf 3408193) (lf 13221601413) (lf 13221601413)) (node (lf 59926403915789) (lf 116561319805012) (lf 59926403915789) (lf 59926403915789)) (node (lf 127557309112456) (lf 9150548936441364922432) (lf 127557309112456) (lf 127557309112456)) (node (lf 16712016073) (lf 1108015258960576620) (lf 16712016073) (lf 16712016073))) (node (node (lf 112711552966797) (lf 3424633) (lf 112711552966797) (lf 112711552966797)) (node (lf 6936804533563976614036) (lf 117659421818926) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 123159329734856) (lf 1130531059214909452) (lf 123159329734856) (lf 123159329734856)) (node (lf 2007157) (lf 7231862345302922264590) (lf 2007157) (lf 2007157))) (node (node (lf 12282159251) (lf 734173611149213724) (lf 12282159251) (lf 12282159251)) (node (lf 499763) (lf 14362329174) (lf 499763) (lf 499763)) (node (lf 1549304248956272712) (lf 1062934734277804054) (lf 1549304248956272712) (lf 1549304248956272712)) (node (lf 13872496543863466164280) (lf 1071946878650204196) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1351843) (lf 1135002774548742190) (lf 1351843) (lf 1351843)) (node (lf 141300197744825) (lf 810742496161595436) (lf 141300197744825) (lf 141300197744825)) (node (lf 106994141370981130044981282) (lf 1130534360702631992) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3547567) (lf 1044949469739221062) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9597689991) (lf 3342667) (lf 9597689991) (lf 9597689991)) (node (lf 25841409253391) (lf 94568469331996) (lf 25841409253391) (lf 25841409253391)) (node (lf 59928551661581) (lf 1117010363788755030) (lf 59928551661581) (lf 59928551661581)) (node (lf 7315497005) (lf 738665110377365512) (lf 7315497005) (lf 7315497005))) (node (node (lf 783713206178758790) (lf 3506559) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 93696104730989123407855654) (lf 105565330604086) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 5704933397) (lf 747682759824424974) (lf 5704933397) (lf 5704933397)) (node (lf 134706483601589) (lf 1153003977911222292) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 10134659209) (lf 89620667678748) (lf 10134659209) (lf 10134659209)) (node (lf 1400987) (lf 783712102304301084) (lf 1400987) (lf 1400987)) (node (lf 2056403) (lf 90170355925028) (lf 2056403) (lf 2056403)) (node (lf 1024123) (lf 1153029267886997542) (lf 1024123) (lf 1024123))) (node (node (lf 8412526040113556504708) (lf 98966986276916) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 97926090784102505085681668) (lf 900814488709169196) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1876069) (lf 1071964473856475204) (lf 1876069) (lf 1876069)) (node (lf 3195157) (lf 9003056057440805912656) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 1138823) (lf 3260709) (lf 1138823) (lf 1138823)) (node (lf 15637733513) (lf 963880284506996808) (lf 15637733513) (lf 15637733513)) (node (lf 44535120453701) (lf 1116988373556199470) (lf 44535120453701) (lf 44535120453701)) (node (lf 15369543845) (lf 17181139014) (lf 15369543845) (lf 15369543845))) (node (node (lf 1138699) (lf 3539291) (lf 1138699) (lf 1138699)) (node (lf 3691421747) (lf 112160789856286) (lf 3691421747) (lf 3691421747)) (node (lf 8707854109071898083468) (lf 1130517864806744072) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 61030076637231) (lf 9076861008551869251592) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 10537312403) (lf 13087801408) (lf 10537312403) (lf 10537312403)) (node (lf 66524279136309) (lf 13422411848) (lf 66524279136309) (lf 66524279136309)) (node (lf 7986667591) (lf 1130504671472320532) (lf 7986667591) (lf 7986667591)) (node (lf 69826975260727) (lf 1153012774138593302) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 10478020865789331144716) (lf 783720904101576748) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 12685058205) (lf 7527055295275178770462) (lf 12685058205) (lf 12685058205)) (node (lf 8523604055) (lf 1130511269750145062) (lf 8523604055) (lf 8523604055)) (node (lf 14093884496544902529118) (lf 9002947957855609290808) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 2483134469) (lf 3424567) (lf 2483134469) (lf 2483134469)) (node (lf 11745452171) (lf 112163273293900) (lf 11745452171) (lf 11745452171)) (node (lf 7047094345) (lf 9150485880549023481910) (lf 7047094345) (lf 7047094345)) (node (lf 16040911015) (lf 1130534363923857512) (lf 16040911015) (lf 16040911015))) (node (node (lf 42333143932933) (lf 3309929) (lf 42333143932933) (lf 42333143932933)) (node (lf 64325255864341) (lf 117659287601196) (lf 64325255864341) (lf 64325255864341)) (node (lf 53331750412365) (lf 698139315498287116) (lf 53331750412365) (lf 53331750412365)) (node (lf 893009) (lf 8560226075896518934540) (lf 893009) (lf 893009))) (node (node (lf 30238650327059) (lf 15033172003) (lf 30238650327059) (lf 30238650327059)) (node (lf 16711622839) (lf 15033172046) (lf 16711622839) (lf 16711622839)) (node (lf 5839167561) (lf 1130493676490096662) (lf 5839167561) (lf 5839167561)) (node (lf 1117028512710705334) (lf 7674593222366639472676) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 15100797085) (lf 94568939765804) (lf 15100797085) (lf 15100797085)) (node (lf 12953575607) (lf 963857187447881758) (lf 12953575607) (lf 12953575607)) (node (lf 15101305041) (lf 140748629696550) (lf 15101305041) (lf 15101305041)) (node (lf 3195139) (lf 8781587035567761784900) (lf 3195139) (lf 3195139)))) (node (node (node (lf 7231862348606289805445) (lf 3178821) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 130303739076749) (lf 1135024766928781398) (lf 130303739076749) (lf 130303739076749)) (node (lf 7181279307) (lf 109959619133512) (lf 7181279307) (lf 7181279307)) (node (lf 109412288176133265261412394) (lf 1130537662861443182) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 918828892453707914) (lf 3375485) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 9002857884217955877012) (lf 11677974574) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 123159329734856) (lf 1130534357749841932) (lf 123159329734856) (lf 123159329734856)) (node (lf 68727597867093) (lf 8781388847497343172622) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 14429708439) (lf 878297595318222876) (lf 14429708439) (lf 14429708439)) (node (lf 1564861) (lf 138555109113976) (lf 1564861) (lf 1564861)) (node (lf 614427) (lf 1130537656955863062) (lf 614427) (lf 614427)) (node (lf 141303956300009) (lf 8560226089090658467876) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 1351717) (lf 900818886352863267) (lf 1351717) (lf 1351717)) (node (lf 17248559289) (lf 810742499382820908) (lf 17248559289) (lf 17248559289)) (node (lf 1876163) (lf 1107986673805738040) (lf 1876163) (lf 1876163)) (node (lf 3227913) (lf 1107999865461932102) (lf 3227913) (lf 3227913)))) (node (node (node (lf 11208351879) (lf 3490125) (lf 11208351879) (lf 11208351879)) (node (lf 61026049777679) (lf 105563585773596) (lf 61026049777679) (lf 61026049777679)) (node (lf 114912724082885) (lf 130852286586990) (lf 114912724082885) (lf 114912724082885)) (node (lf 130307900154029) (lf 1153012773199069192) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 95668115988614) (lf 10940039198) (lf 95668115988614) (lf 95668115988614)) (node (lf 101717107859607) (lf 116560447045686) (lf 101717107859607) (lf 101717107859607)) (node (lf 7852433429) (lf 936833944174329870) (lf 7852433429) (lf 7852433429)) (node (lf 136905641205973) (lf 7674728321559367811092) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 12416376969) (lf 783715955963707422) (lf 12416376969) (lf 12416376969)) (node (lf 1548349) (lf 9150404801462079504412) (lf 1548349) (lf 1548349)) (node (lf 9224371956932425629850) (lf 1044925283906158628) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 2072827) (lf 8707800042780114944038) (lf 2072827) (lf 2072827))) (node (node (lf 10847144907794593103878) (lf 954863187500105782) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 117111747322053) (lf 963864884029276204) (lf 117111747322053) (lf 117111747322053)) (node (lf 7047258149) (lf 1107993270875504708) (lf 7047258149) (lf 7047258149)) (node (lf 3277079) (lf 1153051260938453072) (lf 3277079) (lf 3277079)))))) (node (node (node (node (node (lf 90117) (lf 3490077) (lf 9076861061328427384936) (lf 90117)) (node (lf 12282290311) (lf 1116999922186387510) (lf 12282290311) (lf 12282290311)) (node (lf 7822338331541218279556) (lf 7084369475098456277038) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7852564517) (lf 138002668585030) (lf 7852564517) (lf 7852564517))) (node (node (lf 1188989884648439812) (lf 3178833) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 1071961176664260774) (lf 117658213859356) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 121510062301381) (lf 738675560167014408) (lf 121510062301381) (lf 121510062301381)) (node (lf 1135037413930598604) (lf 1153029265873731592) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 10134659219) (lf 13087637548) (lf 10134659219) (lf 10134659219)) (node (lf 105015642742935) (lf 12214845494) (lf 105015642742935) (lf 105015642742935)) (node (lf 121510330671253) (lf 1071941932995690510) (lf 121510330671253) (lf 121510330671253)) (node (lf 139104664330421) (lf 1153035863748902932) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 101165137297544) (lf 918823944785068062) (lf 101165137297544) (lf 101165137297544)) (node (lf 4094074925) (lf 900805695837372444) (lf 4094074925) (lf 4094074925)) (node (lf 16980353237) (lf 1130534359360454692) (lf 16980353237) (lf 16980353237)) (node (lf 1711436586065756220) (lf 9076897053841562697766) (lf 1711436586065756220) (lf 1711436586065756220)))) (node (node (node (lf 1335435) (lf 3227943) (lf 1335435) (lf 1335435)) (node (lf 101166211170440) (lf 109962102554696) (lf 101166211170440) (lf 101166211170440)) (node (lf 57729796874311) (lf 9150485879449511854132) (lf 57729796874311) (lf 57729796874311)) (node (lf 7047274535) (lf 1130533262801600592) (lf 7047274535) (lf 7047274535))) (node (node (lf 9597722763) (lf 3490145) (lf 9597722763) (lf 9597722763)) (node (lf 16308936883) (lf 136350046027806) (lf 16308936883) (lf 16308936883)) (node (lf 61028197556295) (lf 1071941932593037320) (lf 61028197556295) (lf 61028197556295)) (node (lf 131407344877742) (lf 6051198665889813790732) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 12147990677) (lf 13691543628) (lf 12147990677) (lf 12147990677)) (node (lf 1405189058732695606) (lf 138551887888456) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 65426780905495) (lf 936833944576983060) (lf 65426780905495) (lf 65426780905495)) (node (lf 136905775538391) (lf 8560226081394077073430) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 8117414155484147122316) (lf 918828892922937388) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1564735) (lf 7896017198347805163550) (lf 1564735) (lf 1564735)) (node (lf 15101321431) (lf 1044926383417786406) (lf 15101321431) (lf 15101321431)) (node (lf 141304224751841) (lf 1153051259327840312) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 78582687194285503361908741) (lf 3359035) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 3020251173) (lf 13087260750) (lf 3020251173) (lf 3020251173)) (node (lf 114912455598217) (lf 963870384271835190) (lf 114912455598217) (lf 114912455598217)) (node (lf 13282196222757368004680) (lf 140754334580840) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 9887797121271134789636) (lf 3457393) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 99517816152213) (lf 98967723868206) (lf 99517816152213) (lf 99517816152213)) (node (lf 53331750395977) (lf 747682759690207244) (lf 53331750395977) (lf 53331750395977)) (node (lf 16577896691) (lf 6051198666989325418510) (lf 16577896691) (lf 16577896691))) (node (node (lf 47832447049751) (lf 16644595832) (lf 47832447049751) (lf 47832447049751)) (node (lf 16711622837) (lf 123159530176596) (lf 16711622837) (lf 16711622837)) (node (lf 6510256201) (lf 882790749182656534) (lf 6510256201) (lf 6510256201)) (node (lf 8121147497) (lf 1153022670682914852) (lf 8121147497) (lf 8121147497))) (node (node (lf 15101075613) (lf 918829992434565166) (lf 15101075613) (lf 15101075613)) (node (lf 12819226783) (lf 9150548917749667250206) (lf 12819226783) (lf 12819226783)) (node (lf 942181) (lf 138001057890360) (lf 942181) (lf 942181)) (node (lf 3293443) (lf 1153049061109858372) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4764803079) (lf 3162439) (lf 4764803079) (lf 4764803079)) (node (lf 8707709974640019669132) (lf 1135043456478969976) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15772246155) (lf 963880279876485192) (lf 15772246155) (lf 15772246155)) (node (lf 9224444023324234301610) (lf 140754334679156) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 43432789794827) (lf 3506557) (lf 43432789794827) (lf 43432789794827)) (node (lf 34638441930791) (lf 12080234548) (lf 34638441930791) (lf 34638441930791)) (node (lf 14295916691) (lf 140747891376140) (lf 14295916691) (lf 14295916691)) (node (lf 112434528969722038816768052) (lf 1044913185855422478) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 118208171532435) (lf 107212853329948) (lf 118208171532435) (lf 118208171532435)) (node (lf 1564851) (lf 7379409283991684235292) (lf 1564851) (lf 1564851)) (node (lf 2056413) (lf 140747555692566) (lf 2056413) (lf 2056413)) (node (lf 136905641238713) (lf 1153035864822644772) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 12148121765) (lf 954862087988478004) (lf 12148121765) (lf 12148121765)) (node (lf 680003) (lf 819749698637578284) (lf 680003) (lf 680003)) (node (lf 1892515) (lf 138001863196740) (lf 1892515) (lf 1892515)) (node (lf 3195149) (lf 1108015258624950342) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 155659) (lf 3440927) (lf 1153052362329145452) (lf 155659)) (node (lf 127005875364007) (lf 918844280247222307) (lf 127005875364007) (lf 127005875364007)) (node (lf 47834058006599) (lf 819750798149206062) (lf 47834058006599) (lf 47834058006599)) (node (lf 15638241477) (lf 138004547862598) (lf 15638241477) (lf 15638241477))) (node (node (lf 145140366778372) (lf 3277145) (lf 145140366778372) (lf 145140366778372)) (node (lf 8781505959233624260750) (lf 10470015004) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 130306960629957) (lf 828747552714588168) (lf 130306960629957) (lf 130306960629957)) (node (lf 9298226494919463764140) (lf 1098953083654291464) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 7748434236364146507923) (lf 13087703092) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653869361651925158) (lf 116561118134336) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1098999269653364884) (lf 698140415546802196) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 9298276040563618382004) (lf 6789140491931134230550) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 221195) (lf 963877533244899358) (lf 221195) (lf 221195)) (node (lf 8389107757) (lf 1134992876461064220) (lf 8389107757) (lf 8389107757)) (node (lf 16980353181) (lf 1130538757407031332) (lf 16980353181) (lf 16980353181)) (node (lf 141304224653533) (lf 8707746009480191049784) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 7158066364012550996100) (lf 3162411) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 127555698196616) (lf 954875284275494988) (lf 127555698196616) (lf 127555698196616)) (node (lf 57729259986953) (lf 1135006070600597556) (lf 57729259986953) (lf 57729259986953)) (node (lf 7986798631) (lf 1130537660848177232) (lf 7986798631) (lf 7986798631))) (node (node (lf 13624270987) (lf 3195235) (lf 13624270987) (lf 13624270987)) (node (lf 8929043885775664726162) (lf 98967589650476) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 61028197523471) (lf 1107970729612066824) (lf 61028197523471) (lf 61028197523471)) (node (lf 7449976937) (lf 1153011673955860492) (lf 7449976937) (lf 7449976937))) (node (node (lf 14295670933) (lf 1597518) (lf 14295670933) (lf 14295670933)) (node (lf 12416639157) (lf 117661435084876) (lf 12416639157) (lf 12416639157)) (node (lf 135254830145746) (lf 1130533258775068692) (lf 135254830145746) (lf 135254830145746)) (node (lf 136905775308983) (lf 9076861016248450646038) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 10551960982613777399822) (lf 954857684640038947) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 8523358271) (lf 7527136360068471586846) (lf 8523358271) (lf 8523358271)) (node (lf 1843297) (lf 1071947981182058534) (lf 1843297) (lf 1843297)) (node (lf 141304157634784) (lf 936856480001867844) (lf 141304157634784) (lf 141304157634784)))) (node (node (node (lf 13221568645) (lf 3522875) (lf 13221568645) (lf 13221568645)) (node (lf 3020201997) (lf 1117009268907638868) (lf 3020201997) (lf 3020201997)) (node (lf 114362699776136) (lf 900825487046672448) (lf 114362699776136) (lf 114362699776136)) (node (lf 136904835899593) (lf 1130537662727225452) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 95118293049477) (lf 3252619) (lf 95118293049477) (lf 95118293049477)) (node (lf 134702591025301) (lf 112161863598126) (lf 134702591025301) (lf 134702591025301)) (node (lf 12396644407632502292552) (lf 85221546967052) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 16577880243) (lf 1153003977508569102) (lf 16577880243) (lf 16577880243))) (node (node (lf 10256777044238822162438) (lf 1335422) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 16711688377) (lf 123159664394326) (lf 16711688377) (lf 16711688377)) (node (lf 1549291054145634376) (lf 936833944711200790) (lf 1549291054145634376) (lf 1549291054145634376)) (node (lf 66528306077753) (lf 936838887815823396) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 319523) (lf 954858789453594670) (lf 319523) (lf 319523)) (node (lf 4362575929) (lf 783720898397323308) (lf 4362575929) (lf 4362575929)) (node (lf 843843) (lf 1062950677531951160) (lf 843843) (lf 843843)) (node (lf 3449251) (lf 1153052359644790852) (lf 3449251) (lf 3449251)))) (node (node (node (lf 2617434119) (lf 3293511) (lf 2617434119) (lf 2617434119)) (node (lf 3154436111) (lf 138549404876924) (lf 3154436111) (lf 3154436111)) (node (lf 59928820162629) (lf 136347898544206) (lf 59928820162629) (lf 59928820162629)) (node (lf 8389501029) (lf 1152999579059339272) (lf 8389501029) (lf 8389501029))) (node (node (lf 9961593105863866925062) (lf 3408255) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 65424767508503) (lf 136351522422836) (lf 65424767508503) (lf 65424767508503)) (node (lf 8929188018558074372242) (lf 738668406630473742) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 136905641320629) (lf 1153035863346249742) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 118209782145159) (lf 1008913529384468508) (lf 118209782145159) (lf 118209782145159)) (node (lf 1466539) (lf 7527046286976412385308) (lf 1466539) (lf 1466539)) (node (lf 2056415) (lf 1130504672546062372) (lf 2056415) (lf 2056415)) (node (lf 1121531563521933496) (lf 1153022670817132582) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 15369412773) (lf 1008913530995081268) (lf 15369412773) (lf 15369412773)) (node (lf 1613893) (lf 7896071249239915102252) (lf 1613893) (lf 1613893)) (node (lf 1990851) (lf 1130531062973005892) (lf 1990851) (lf 1990851)) (node (lf 3244303) (lf 140753998102598) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 1204357) (lf 3178789) (lf 9076897093423981297774) (lf 1204357)) (node (lf 15637733541) (lf 954873085252239432) (lf 15637733541) (lf 15637733541)) (node (lf 98531217821732469624815622) (lf 900815591442022446) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15906676901) (lf 138005084799046) (lf 15906676901) (lf 15906676901))) (node (node (lf 13490004101) (lf 3391835) (lf 13490004101) (lf 13490004101)) (node (lf 532525) (lf 100066161770526) (lf 532525) (lf 532525)) (node (lf 8707800064226900869260) (lf 85221278531592) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8523735119) (lf 8781587002582412951560) (lf 8523735119) (lf 8523735119))) (node (node (lf 46732801187861) (lf 12885426211) (lf 46732801187861) (lf 46732801187861)) (node (lf 9076653868811560468630) (lf 138551351017536) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1761367) (lf 747682760227078164) (lf 1761367) (lf 1761367)) (node (lf 2023543) (lf 9076536757075279380502) (lf 2023543) (lf 2023543))) (node (node (lf 1269899) (lf 1134996726899245086) (lf 1269899) (lf 1269899)) (node (lf 12953559197) (lf 7895981169550786134046) (lf 12953559197) (lf 12953559197)) (node (lf 8523620447) (lf 828753601303609382) (lf 8523620447) (lf 8523620447)) (node (lf 9445872513900345000124) (lf 140749836959800) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 2483101701) (lf 3391797) (lf 2483101701) (lf 2483101701)) (node (lf 11745468587) (lf 1117004870861127756) (lf 11745468587) (lf 11745468587)) (node (lf 7047028805) (lf 9298023804341949300790) (lf 7047028805) (lf 7047028805)) (node (lf 16577798375) (lf 1062977065811017832) (lf 16577798375) (lf 16577798375))) (node (node (lf 24740957888523) (lf 3178857) (lf 24740957888523) (lf 24740957888523)) (node (lf 64324987412501) (lf 112161729380396) (lf 64324987412501) (lf 64324987412501)) (node (lf 100949364644900102929432590) (lf 140746616168456) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 909393) (lf 7674728317161321299980) (lf 909393) (lf 909393))) (node (node (lf 117110136283269) (lf 14362001443) (lf 117110136283269) (lf 117110136283269)) (node (lf 136902151184567) (lf 13691240524) (lf 136902151184567) (lf 136902151184567)) (node (lf 135254830145686) (lf 1130538756333289492) (lf 135254830145686) (lf 135254830145686)) (node (lf 1117028513516142774) (lf 1153056754604359702) (lf 1117028513516142774) (lf 1117028513516142774))) (node (node (lf 8191210140077751713934) (lf 1116987276527599660) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4228243487) (lf 900806792127774750) (lf 4228243487) (lf 4228243487)) (node (lf 15101321425) (lf 1107976778201088038) (lf 15101321425) (lf 15101321425)) (node (lf 1157563659344150720) (lf 140750642266180) (lf 1157563659344150720) (lf 1157563659344150720)))) (node (node (node (lf 11074183301) (lf 3506497) (lf 11074183301) (lf 11074183301)) (node (lf 95119232770189) (lf 1008923977362178134) (lf 95119232770189) (lf 95119232770189)) (node (lf 1044949476249731208) (lf 1135012667670364224) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 1117020816129425608) (lf 1130538762238869612) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 774704907278172292) (lf 3449251) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 9002857885867424759972) (lf 123156980039726) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14027423944) (lf 1062934733606715404) (lf 14027423944) (lf 14027423944)) (node (lf 66528306159701) (lf 738668408912248846) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 14429642899) (lf 774708756574732316) (lf 14429642899) (lf 14429642899)) (node (lf 516147) (lf 136354475212896) (lf 516147) (lf 516147)) (node (lf 1549304248956256328) (lf 1130533258909286422) (lf 1549304248956256328) (lf 1549304248956256328)) (node (lf 141303956300021) (lf 1098968476817080356) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 1368227) (lf 95668451393582) (lf 1368227) (lf 1368227)) (node (lf 17248559295) (lf 7822230229749414133804) (lf 17248559295) (lf 17248559295)) (node (lf 1892581) (lf 1098979474550980664) (lf 1892581) (lf 1892581)) (node (lf 3383707) (lf 1062963868517138502) (lf 3383707) (lf 3383707)))) (node (node (node (lf 10134560903) (lf 3375437) (lf 10134560903) (lf 10134560903)) (node (lf 61026049810471) (lf 95667980976156) (lf 61026049810471) (lf 61026049810471)) (node (lf 12249124497688531386436) (lf 85221278965768) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 68726792233005) (lf 7674584199774221926408) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 86871016292486) (lf 3539327) (lf 86871016292486) (lf 86871016292486)) (node (lf 93696104730989123407855638) (lf 109963377180726) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 46734814781461) (lf 828747553117241358) (lf 46734814781461) (lf 46734814781461)) (node (lf 139104933028069) (lf 738671707447132180) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 12416376981) (lf 85770363232284) (lf 12416376981) (lf 12416376981)) (node (lf 2056363) (lf 7822203199355556839452) (lf 2056363) (lf 2056363)) (node (lf 1728667) (lf 137999715713060) (lf 1728667) (lf 1728667)) (node (lf 1040507) (lf 936839987327451174) (lf 1040507) (lf 1040507))) (node (node (lf 1368103) (lf 900819991971561526) (lf 1368103) (lf 1368103)) (node (lf 97926681079912863791333380) (lf 7822338316140471222316) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315726437) (lf 1130534361507938372) (lf 7315726437) (lf 7315726437)) (node (lf 3277077) (lf 8781713142954398154832) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1204359) (lf 3309861) (lf 1204359) (lf 1204359)) (node (lf 12416491657) (lf 1008916280780783688) (lf 12416491657) (lf 12416491657)) (node (lf 4899528773) (lf 7379517383576880857140) (lf 4899528773) (lf 4899528773)) (node (lf 1892455) (lf 17181925446) (lf 1892455) (lf 1892455))) (node (node (lf 1006739467) (lf 3318163) (lf 1006739467) (lf 1006739467)) (node (lf 3691405331) (lf 10603839518) (lf 3691405331) (lf 3691405331)) (node (lf 44535523139599) (lf 1044920334828765192) (lf 44535523139599) (lf 44535523139599)) (node (lf 69826438291535) (lf 1153051256106614792) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 12147925139) (lf 13422362659) (lf 12147925139) (lf 12147925139)) (node (lf 66524816023607) (lf 116561655005256) (lf 66524816023607) (lf 66524816023607)) (node (lf 5839052823) (lf 882790749048438804) (lf 5839052823) (lf 5839052823)) (node (lf 65428660084791) (lf 1153022669743390742) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 1279038238836817932) (lf 878297596391964716) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 16980091061) (lf 9297942726354516951070) (lf 16980091061) (lf 16980091061)) (node (lf 6376054815) (lf 91269867552806) (lf 6376054815) (lf 6376054815)) (node (lf 14093884496544902529086) (lf 1153035866164822072) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 4630618117) (lf 3178809) (lf 4630618117) (lf 4630618117)) (node (lf 15772016811) (lf 123158389325902) (lf 15772016811) (lf 15772016811)) (node (lf 5436416009) (lf 900819989488533558) (lf 5436416009) (lf 5436416009)) (node (lf 16577781927) (lf 1099005862830047336) (lf 16577781927) (lf 16577781927))) (node (node (lf 42334217805837) (lf 3342697) (lf 42334217805837) (lf 42334217805837)) (node (lf 64324987297813) (lf 123156845821996) (lf 64324987297813) (lf 64324987297813)) (node (lf 5436465229) (lf 666609718919331852) (lf 5436465229) (lf 5436465229)) (node (lf 860241) (lf 8707800028486463782924) (lf 860241) (lf 860241))) (node (node (lf 47830836371475) (lf 15033720928) (lf 47830836371475) (lf 47830836371475)) (node (lf 12953526453) (lf 16643981390) (lf 12953526453) (lf 12953526453)) (node (lf 8120885333) (lf 747682760361295894) (lf 8120885333) (lf 8120885333)) (node (lf 1112522164304265398) (lf 1153012775078117412) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1581215) (lf 810743601377476654) (lf 1581215) (lf 1581215)) (node (lf 12953575599) (lf 86869874950174) (lf 12953575599) (lf 12953575599)) (node (lf 17248821469) (lf 140754334040102) (lf 17248821469) (lf 17248821469)) (node (lf 3219847) (lf 9002947964452679057476) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1105927) (lf 3195205) (lf 1105927) (lf 1105927)) (node (lf 846771849111306380) (lf 117660831432790) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 5302214667) (lf 7896161336625625464904) (lf 5302214667) (lf 5302214667)) (node (lf 16040960235) (lf 1108016360619688046) (lf 16040960235) (lf 16040960235))) (node (node (lf 7527046286980775231620) (lf 3391869) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 9002857885867424645268) (lf 100067638165556) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1728595) (lf 1098963530625744908) (lf 1728595) (lf 1728595)) (node (lf 68727597867061) (lf 9002749776382260445198) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 12282159239) (lf 819744752848519196) (lf 12282159239) (lf 12282159239)) (node (lf 1548467) (lf 16644030584) (lf 1548467) (lf 1548467)) (node (lf 12765696389844098957338) (lf 1107970730551590934) (lf 12765696389844098957338) (lf 12765696389844098957338)) (node (lf 141303956299961) (lf 8707800041680603316260) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 10773132750418740527108) (lf 900818892459933748) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1153027620231151800) (lf 7084369473998944649260) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1876131) (lf 1130538758749208632) (lf 1876131) (lf 1876131)) (node (lf 3260681) (lf 140751447654470) (lf 3260681) (lf 3260681)))) (node (node (node (lf 11208417415) (lf 3359055) (lf 11208417415) (lf 11208417415)) (node (lf 96218744414351) (lf 109961632350236) (lf 96218744414351) (lf 96218744414351)) (node (lf 130306155323595) (lf 698134917183275016) (lf 130306155323595) (lf 130306155323595)) (node (lf 139104127590605) (lf 1153022668803866632) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 783713206178758790) (lf 10603749406) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 135802102669479) (lf 117659958689846) (lf 135802102669479) (lf 135802102669479)) (node (lf 64327135043605) (lf 1044920335231418382) (lf 64327135043605) (lf 64327135043605)) (node (lf 136905641205941) (lf 1153029266679037972) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1220745) (lf 810737553727979550) (lf 1220745) (lf 1220745)) (node (lf 4362575925) (lf 9297978754052024352796) (lf 4362575925) (lf 4362575925)) (node (lf 15101305045) (lf 1130531060825522212) (lf 15101305045) (lf 15101305045)) (node (lf 2056435) (lf 1153035864956862502) (lf 2056435) (lf 2056435))) (node (node (lf 10847144912192639614982) (lf 963877534855512118) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 112713432342661) (lf 9298113870836938735660) (lf 112713432342661) (lf 112713432342661)) (node (lf 7852630117) (lf 1130538759554515012) (lf 7852630117) (lf 7852630117)) (node (lf 3375389) (lf 1153052360450097232) (lf 3375389) (lf 3375389)))))) (node (node (node (node (node (lf 155653) (lf 3522845) (lf 9076897090125446414440) (lf 155653)) (node (lf 15503646887) (lf 1135007172595253302) (lf 15503646887) (lf 15503646887)) (node (lf 8412634141899923931268) (lf 819750794927980590) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6778560549) (lf 127553751547974) (lf 6778560549) (lf 6778560549))) (node (node (lf 1188989884648439812) (lf 3424599) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 1071952929991475342) (lf 123155772080156) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 130306155323589) (lf 1130493675550572552) (lf 130306155323589) (lf 130306155323589)) (node (lf 1135037413930598572) (lf 936823494653034504) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 12013707411) (lf 11678277678) (lf 12013707411) (lf 12013707411)) (node (lf 135802505322663) (lf 109964048269376) (lf 135802505322663) (lf 135802505322663)) (node (lf 134704470204565) (lf 1130534357884059662) (lf 134704470204565) (lf 134704470204565)) (node (lf 134705544077493) (lf 9076861015148939018260) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 1269787) (lf 89620801503262) (lf 1269787) (lf 1269787)) (node (lf 4094074909) (lf 1134992876326469660) (lf 4094074909) (lf 4094074909)) (node (lf 14832803997) (lf 1098968479434702884) (lf 14832803997) (lf 14832803997)) (node (lf 1711436586065690684) (lf 1153055656166457382) (lf 1711436586065690684) (lf 1711436586065690684)))) (node (node (node (lf 1597579) (lf 3260711) (lf 1597579) (lf 1597579)) (node (lf 127555698213028) (lf 109964250038344) (lf 127555698213028) (lf 127555698213028)) (node (lf 44535120453641) (lf 9298059832039456702516) (lf 44535120453641) (lf 44535120453641)) (node (lf 7449927751) (lf 1071971070926241872) (lf 7449927751) (lf 7449927751))) (node (node (lf 11476770955) (lf 3514795) (lf 11476770955) (lf 11476770955)) (node (lf 12282388627) (lf 138549069316126) (lf 12282388627) (lf 12282388627)) (node (lf 43435743043599) (lf 1130534357481406472) (lf 43435743043599) (lf 43435743043599)) (node (lf 16040935598) (lf 1153003977374351372) (lf 16040935598) (lf 16040935598))) (node (node (lf 14295474325) (lf 13691805772) (lf 14295474325) (lf 14295474325)) (node (lf 1405189058732695604) (lf 13422805064) (lf 1405189058732695604) (lf 1405189058732695604)) (node (lf 103367511432038389123694614) (lf 1044920335634071572) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 136905775538359) (lf 9076734915458884042774) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 1302559) (lf 918841537910636588) (lf 1302559) (lf 1302559)) (node (lf 4362592311) (lf 9150395795362336374814) (lf 4362592311) (lf 4362592311)) (node (lf 15101321375) (lf 1130531060959739942) (lf 15101321375) (lf 15101321375)) (node (lf 141304224751809) (lf 1153052358839484472) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 9463472261) (lf 3391803) (lf 9463472261) (lf 9463472261)) (node (lf 7315234859) (lf 963886881576763476) (lf 7315234859) (lf 7315234859)) (node (lf 128106595131529) (lf 7822320312737077985344) (lf 128106595131529) (lf 128106595131529)) (node (lf 136904835915977) (lf 1071986464089030764) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 95118293049483) (lf 3482023) (lf 95118293049483) (lf 95118293049483)) (node (lf 134702322573477) (lf 100067235512366) (lf 134702322573477) (lf 134702322573477)) (node (lf 5436448841) (lf 1130494775330652172) (lf 5436448841) (lf 5436448841)) (node (lf 16443662547) (lf 6051207674188580175886) (lf 16443662547) (lf 16443662547))) (node (node (lf 10256632915856606773254) (lf 16912769148) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 16711622837) (lf 136353669906516) (lf 16711622837) (lf 16711622837)) (node (lf 8120967253) (lf 1130511268676403222) (lf 8120967253) (lf 8120967253)) (node (lf 66528440295481) (lf 882795691616272420) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1843393) (lf 918841538044854318) (lf 1843393) (lf 1843393)) (node (lf 864796144030826654) (lf 963857190132301854) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 827459) (lf 936849887965347896) (lf 827459) (lf 827459)) (node (lf 3326211) (lf 9003074065242245660740) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1543626759) (lf 3211591) (lf 1543626759) (lf 1543626759)) (node (lf 1062952877763625100) (lf 1135043458626453624) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1053954476615417994) (lf 1117002667207360584) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1941613) (lf 140753998405750) (lf 1941613) (lf 1941613))) (node (node (lf 43432789794823) (lf 3539325) (lf 43432789794823) (lf 43432789794823)) (node (lf 34638441930775) (lf 116560312827956) (lf 34638441930775) (lf 34638441930775)) (node (lf 16309215443) (lf 140754333827084) (lf 16309215443) (lf 16309215443)) (node (lf 112434676557187076642734132) (lf 8560226076996030562318) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 118209782145171) (lf 954852741669879836) (lf 118209782145171) (lf 118209782145171)) (node (lf 1564843) (lf 9150296715071022415900) (lf 1564843) (lf 1564843)) (node (lf 1810587) (lf 140754333909014) (lf 1810587) (lf 1810587)) (node (lf 141303956185273) (lf 9076861023945032040484) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 11611185285) (lf 963869287243235380) (lf 11611185285) (lf 11611185285)) (node (lf 1614019) (lf 7379562415175108132908) (lf 1614019) (lf 1614019)) (node (lf 1990891) (lf 936856485035114564) (lf 1990891) (lf 1990891)) (node (lf 3244301) (lf 140753326932038) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473695) (lf 9076897092324469669996) (lf 77978150488493595035746308)) (node (lf 8486322024707295297670) (lf 918844288233209928) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 98531217821735768226848834) (lf 7379562416274619760686) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 15638241445) (lf 130852286480454) (lf 15638241445) (lf 15638241445))) (node (node (lf 1122439) (lf 3293529) (lf 1122439) (lf 1122439)) (node (lf 4362461229) (lf 94568603549726) (lf 4362461229) (lf 4362461229)) (node (lf 130305886822541) (lf 1130504670667014152) (lf 130305886822541) (lf 130305886822541)) (node (lf 1135037413527748780) (lf 140746615734280) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 1220629) (lf 12215148598) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651925142) (lf 117660629778496) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1098995421161226388) (lf 1130485979774369812) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 9150688575524852891828) (lf 738672806958759958) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 1286299) (lf 1008895937332641822) (lf 1286299) (lf 1286299)) (node (lf 8389107741) (lf 6420241643651337650206) (lf 8389107741) (lf 8389107741)) (node (lf 1826911) (lf 140748494503963) (lf 1826911) (lf 1826911)) (node (lf 141304224653501) (lf 1153029269094957112) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 1089541) (lf 3244331) (lf 1089541) (lf 1089541)) (node (lf 1400875) (lf 1008918477656555596) (lf 1400875) (lf 1400875)) (node (lf 5436416069) (lf 864791189248278582) (lf 5436416069) (lf 5436416069)) (node (lf 6912794663) (lf 1107999867945271376) (lf 6912794663) (lf 6912794663))) (node (node (lf 13624500363) (lf 3228003) (lf 13624500363) (lf 13624500363)) (node (lf 1482805) (lf 100067101294636) (lf 1482805) (lf 1482805)) (node (lf 100949364644900102929465414) (lf 1130538755527983112) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7449976913) (lf 1153012773467504652) (lf 7449976913) (lf 7449976913))) (node (node (lf 99516339626117) (lf 14227767331) (lf 99516339626117) (lf 99516339626117)) (node (lf 136901614297269) (lf 123158993305676) (lf 136901614297269) (lf 136901614297269)) (node (lf 122060220809366) (lf 1071941933398343700) (lf 122060220809366) (lf 122060220809366)) (node (lf 135805995245751) (lf 1153051257046138902) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 10671546511) (lf 954857689941966892) (lf 10671546511) (lf 10671546511)) (node (lf 4228309039) (lf 7822284265248361283614) (lf 4228309039) (lf 4228309039)) (node (lf 6510338129) (lf 1130534359494672422) (lf 6510338129) (lf 6510338129)) (node (lf 141304157634752) (lf 1044942872669372484) (lf 141304157634752) (lf 141304157634752)))) (node (node (node (lf 10000375941) (lf 3350935) (lf 10000375941) (lf 10000375941)) (node (lf 7315234853) (lf 1135023665269669972) (lf 7315234853) (lf 7315234853)) (node (lf 1044949476249731208) (lf 9150539929242110165056) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 16712016101) (lf 1108015258624950299) (lf 16712016101) (lf 16712016101))) (node (node (lf 112710479093893) (lf 3277175) (lf 112710479093893) (lf 112710479093893)) (node (lf 134702859460773) (lf 11677581358) (lf 134702859460773) (lf 134702859460773)) (node (lf 123709085556937) (lf 936833944040112140) (lf 123709085556937) (lf 123709085556937)) (node (lf 16309182643) (lf 6125057700878335901710) (lf 16309182643) (lf 16309182643))) (node (node (lf 10256777044239291965446) (lf 1032259) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 2039993) (lf 136353804124246) (lf 2039993) (lf 2039993)) (node (lf 1549304248956272724) (lf 1044920335768289302) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 8121131065) (lf 1044925280483328036) (lf 8121131065) (lf 8121131065))) (node (node (lf 352291) (lf 1008901984982138926) (lf 352291) (lf 352291)) (node (lf 1441187619047702584) (lf 7379508371979579588652) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 843811) (lf 1130533261190987832) (lf 843811) (lf 843811)) (node (lf 3482023) (lf 1153055658179723332) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4764917767) (lf 3342663) (lf 4764917767) (lf 4764917767)) (node (lf 7449468967) (lf 138551552360572) (lf 7449468967) (lf 7449468967)) (node (lf 44535388872717) (lf 963886876946251860) (lf 44535388872717) (lf 44535388872717)) (node (lf 8389501005) (lf 1153002877594271752) (lf 8389501005) (lf 8389501005))) (node (node (lf 96217938911371) (lf 3441023) (lf 96217938911371) (lf 96217938911371)) (node (lf 65424633258007) (lf 138550545711156) (lf 65424633258007) (lf 65424633258007)) (node (lf 1744981) (lf 738675560569667598) (lf 1744981) (lf 1744981)) (node (lf 139104664576213) (lf 9076861011850404134926) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 7896026205551422750854) (lf 1116999920441557020) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1466523) (lf 7822194192156302082076) (lf 1466523) (lf 1466523)) (node (lf 1826971) (lf 882795697320525860) (lf 1826971) (lf 1826971)) (node (lf 1153058410315186360) (lf 882796791127900198) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 99517413499013) (lf 1116991674574110772) (lf 99517413499013) (lf 99517413499013)) (node (lf 46734412161093) (lf 864785694911365164) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990819) (lf 1062957274601717828) (lf 1990819) (lf 1990819)) (node (lf 3293455) (lf 8707908152260916215888) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 1335429) (lf 3195173) (lf 1335429) (lf 1335429)) (node (lf 12416508041) (lf 963880277192015907) (lf 12416508041) (lf 12416508041)) (node (lf 98531217821735768159698950) (lf 963865983540903982) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16443547845) (lf 135250333057094) (lf 16443547845) (lf 16443547845))) (node (node (lf 13490004101) (lf 3473755) (lf 13490004101) (lf 13490004101)) (node (lf 167130062766124) (lf 105563719991326) (lf 167130062766124) (lf 167130062766124)) (node (lf 8707854109071898132620) (lf 137997836664840) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8523735087) (lf 1153035862943596552) (lf 8523735087) (lf 8523735087))) (node (node (lf 10182981046450943836164) (lf 12886237248) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1515577) (lf 12885934144) (lf 1515577) (lf 1515577)) (node (lf 5839151175) (lf 1130494775867523092) (lf 5839151175) (lf 5839151175)) (node (lf 69827109511255) (lf 1153011674626949142) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 1286173) (lf 89620801896478) (lf 1286173) (lf 1286173)) (node (lf 16980123837) (lf 9150359766565317345310) (lf 16980123837) (lf 16980123837)) (node (lf 6510338079) (lf 1130504672680280102) (lf 6510338079) (lf 6510338079)) (node (lf 9445872513899808129212) (lf 8560226100085774745656) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 4630585349) (lf 3424565) (lf 4630585349) (lf 4630585349)) (node (lf 11611234443) (lf 1135019269370642508) (lf 11611234443) (lf 11611234443)) (node (lf 4899512329) (lf 900819986267308086) (lf 4899512329) (lf 4899512329)) (node (lf 15638257831) (lf 1130533264412213352) (lf 15638257831) (lf 15638257831))) (node (node (lf 42333143932939) (lf 3211625) (lf 42333143932939) (lf 42333143932939)) (node (lf 31339638464533) (lf 11543363628) (lf 31339638464533) (lf 31339638464533)) (node (lf 1712209) (lf 140754333794312) (lf 1712209) (lf 1712209)) (node (lf 7315726417) (lf 1044912086343794700) (lf 7315726417) (lf 7315726417))) (node (node (lf 7822230220957683957892) (lf 14362632278) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1515703) (lf 14227767374) (lf 1515703) (lf 1515703)) (node (lf 1108007568553951382) (lf 140747891441684) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1117028513516011702) (lf 6789149506826970382372) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 1302685) (lf 1135001675037114412) (lf 1302685) (lf 1302685)) (node (lf 8523341871) (lf 7822320294045380313118) (lf 8523341871) (lf 8523341871)) (node (lf 17248821471) (lf 1130538757541249062) (lf 17248821471) (lf 17248821471)) (node (lf 3162371) (lf 8560226106682844512324) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13221666949) (lf 3522881) (lf 13221666949) (lf 13221666949)) (node (lf 130303739125925) (lf 1117010366271782998) (lf 130303739125925) (lf 130303739125925)) (node (lf 1663051) (lf 7896125307828606435400) (lf 1663051) (lf 1663051)) (node (lf 1925227) (lf 140754334613612) (lf 1925227) (lf 1925227))) (node (node (lf 918820095354028164) (lf 3187075) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 9002857885867424759956) (lf 136351119769646) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 15034097868) (lf 1130533258238197772) (lf 15034097868) (lf 15034097868)) (node (lf 68727329415253) (lf 7674584203072756809742) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 10671546503) (lf 878296495806578716) (lf 10671546503) (lf 10671546503)) (node (lf 417835) (lf 138553498501216) (lf 417835) (lf 417835)) (node (lf 778315) (lf 1071941933532561430) (lf 778315) (lf 778315)) (node (lf 136905775554793) (lf 1107975676206039076) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1400995) (lf 107214061682734) (lf 1400995) (lf 1400995)) (node (lf 12953559225) (lf 9150395803058917769260) (lf 12953559225) (lf 12953559225)) (node (lf 1925349) (lf 1130537659237564472) (lf 1925349) (lf 1925349)) (node (lf 3178761) (lf 1071971067906097222) (lf 3178761) (lf 3178761)))) (node (node (node (lf 11208302727) (lf 3391821) (lf 11208302727) (lf 11208302727)) (node (lf 61026049810447) (lf 98966515908636) (lf 61026049810447) (lf 61026049810447)) (node (lf 12248998395249496195084) (lf 90170356359204) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 139104127639757) (lf 1153011673687425032) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 95667109314694) (lf 10940022812) (lf 95667109314694) (lf 95667109314694)) (node (lf 93696104730988573316399126) (lf 112162400469046) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 7852433477) (lf 882790748645785614) (lf 7852433477) (lf 7852433477)) (node (lf 139104933028053) (lf 7674584206371291693076) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1237129) (lf 774708756708950046) (lf 1237129) (lf 1237129)) (node (lf 2056347) (lf 783712105525526556) (lf 2056347) (lf 2056347)) (node (lf 2056395) (lf 936838887815544859) (lf 2056395) (lf 2056395)) (node (lf 1007731) (lf 1044926379994955814) (lf 1007731) (lf 1007731))) (node (node (lf 10846928735012479320070) (lf 900827140072210486) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 97926681115941660810297348) (lf 9150503889449974857772) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7852597349) (lf 1098986071620747332) (lf 7852597349) (lf 7852597349)) (node (lf 3162391) (lf 9003074071839315427408) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 1335431) (lf 3326245) (lf 1335431) (lf 1335431)) (node (lf 15637880997) (lf 1117002669690388552) (lf 15637880997) (lf 15637880997)) (node (lf 57729259987013) (lf 7896026217641687826484) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449944167) (lf 1044949473161969744) (lf 7449944167) (lf 7449944167))) (node (node (lf 2885787659) (lf 3375457) (lf 2885787659) (lf 2885787659)) (node (lf 7717969971) (lf 116558836432926) (lf 7717969971) (lf 7717969971)) (node (lf 61028331806791) (lf 1130531058946473992) (lf 61028331806791) (lf 61028331806791)) (node (lf 69826438094895) (lf 1153052355618258952) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 14295408787) (lf 13423108168) (lf 14295408787) (lf 14295408787)) (node (lf 66524816023605) (lf 117661166649416) (lf 66524816023605) (lf 66524816023605)) (node (lf 7986667543) (lf 1130511268542185492) (lf 7986667543) (lf 7986667543)) (node (lf 69826975162423) (lf 1153029266813255702) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 1279055281468424212) (lf 810742501865848876) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 12684992669) (lf 783713205037154334) (lf 12684992669) (lf 12684992669)) (node (lf 8523604047) (lf 137999849930790) (lf 8523604047) (lf 8523604047)) (node (lf 14093884496544902398014) (lf 9003056044246666379320) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 2483200005) (lf 3211577) (lf 2483200005) (lf 2483200005)) (node (lf 15771984011) (lf 136350381572174) (lf 15771984011) (lf 15771984011)) (node (lf 57729796874249) (lf 918834387998048310) (lf 57729796874249) (lf 57729796874249)) (node (lf 1108016365787996326) (lf 1130537662458789992) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 9887797112474035109892) (lf 3391851) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 93091568025198314593337380) (lf 136350985551916) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 53331750412361) (lf 698140415009931276) (lf 53331750412361) (lf 53331750412361)) (node (lf 1657385143260479568) (lf 9076861010750892507148) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 47832446984211) (lf 15033172035) (lf 47832446984211) (lf 47832446984211)) (node (lf 12953526453) (lf 16912449614) (lf 12953526453) (lf 12953526453)) (node (lf 6510272585) (lf 1130494776001740822) (lf 6510272585) (lf 6510272585)) (node (lf 2039929) (lf 828752496087728164) (lf 2039929) (lf 2039929))) (node (node (lf 1843359) (lf 819750800632234030) (lf 1843359) (lf 1843359)) (node (lf 12953575583) (lf 7896161313535881281566) (lf 12953575583) (lf 12953575583)) (node (lf 17248821457) (lf 882806692436803640) (lf 17248821457) (lf 17248821457)) (node (lf 3227907) (lf 9076734940747651481668) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1006706695) (lf 3227973) (lf 1006706695) (lf 1006706695)) (node (lf 1062952877763674276) (lf 1117015865977405536) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 99740291179273090748661770) (lf 954873080621727816) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15906726091) (lf 1130538762373087342) (lf 15906726091) (lf 15906726091))) (node (node (lf 918828892453707908) (lf 3416479) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1499191) (lf 105565196386356) (lf 1499191) (lf 1499191)) (node (lf 5839167571) (lf 1130537656284774412) (lf 5839167571) (lf 5839167571)) (node (lf 66528305913909) (lf 1153012773601722382) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 14429642887) (lf 878301993364799516) (lf 14429642887) (lf 14429642887)) (node (lf 1548459) (lf 16912466044) (lf 1548459) (lf 1548459)) (node (lf 1827037) (lf 1130538756467507222) (lf 1827037) (lf 1827037)) (node (lf 136905775456441) (lf 8781587017975575740452) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10773348927599370608674) (lf 900827139937992756) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 565315) (lf 7379517379178834346028) (lf 565315) (lf 565315)) (node (lf 1925351) (lf 140749837656120) (lf 1925351) (lf 1925351)) (node (lf 3293449) (lf 1071984262045827142) (lf 3293449) (lf 3293449)))) (node (node (node (lf 747680011046158471) (lf 3408207) (lf 747680011046158471) (lf 747680011046158471)) (node (lf 105015105872015) (lf 112160655638556) (lf 105015105872015) (lf 105015105872015)) (node (lf 130305886871749) (lf 698136016694919176) (lf 130305886871749) (lf 130305886871749)) (node (lf 139104127590573) (lf 882780298453483528) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1204243) (lf 13087522846) (lf 1204243) (lf 1204243)) (node (lf 135802102669463) (lf 123157516910646) (lf 135802102669463) (lf 135802102669463)) (node (lf 134704470319301) (lf 1130531059349127182) (lf 134704470319301) (lf 134704470319301)) (node (lf 136905641074869) (lf 936830091722801172) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 1515669) (lf 819744752982736926) (lf 1515669) (lf 1515669)) (node (lf 4362575917) (lf 819740902544556060) (lf 4362575917) (lf 4362575917)) (node (lf 15101305037) (lf 1062939682415673380) (lf 15101305037) (lf 15101305037)) (node (lf 2056427) (lf 9076861025044543668262) (lf 2056427) (lf 2056427))) (node (node (lf 12282355879) (lf 1008906383028650038) (lf 12282355879) (lf 12282355879)) (node (lf 125908377247941) (lf 954857687458938924) (lf 125908377247941) (lf 125908377247941)) (node (lf 7315693637) (lf 140750642962500) (lf 7315693637) (lf 7315693637)) (node (lf 3391773) (lf 1153055658985029712) (lf 3391773) (lf 3391773)))))) (node (node (node (node (node (lf 90119) (lf 3359007) (lf 1153055660595642472) (lf 90119)) (node (lf 15503515783) (lf 100066497904694) (lf 15503515783) (lf 15503515783)) (node (lf 8412670170696942895236) (lf 7896026214343152943150) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15906709733) (lf 138004279394374) (lf 15906709733) (lf 15906709733))) (node (node (lf 1188989884648439812) (lf 3178841) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 1071961176664260750) (lf 136349911810076) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 114912724033677) (lf 747682759421771784) (lf 114912724033677) (lf 114912724033677)) (node (lf 1067481769849749676) (lf 1044909887320539144) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 14161207443) (lf 13087653934) (lf 14161207443) (lf 14161207443)) (node (lf 135801968320663) (lf 112163071557696) (lf 135801968320663) (lf 135801968320663)) (node (lf 1098999269653364932) (lf 1098963530759962638) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 9298276040563618513108) (lf 1153055654958497812) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 237595) (lf 107212987547678) (lf 237595) (lf 237595)) (node (lf 8389107765) (lf 954848891365916700) (lf 8389107765) (lf 8389107765)) (node (lf 16980353229) (lf 1130537657895387172) (lf 16980353229) (lf 16980353229)) (node (lf 141304224719085) (lf 882806686732550200) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 1335443) (lf 3309863) (lf 1335443) (lf 1335443)) (node (lf 127554490237064) (lf 112163272900684) (lf 127554490237064) (lf 127554490237064)) (node (lf 7047028807) (lf 900818889976905780) (lf 7047028807) (lf 7047028807)) (node (lf 7449927719) (lf 1130534362313244752) (lf 7449927719) (lf 7449927719))) (node (node (lf 13624254603) (lf 3539297) (lf 13624254603) (lf 13624254603)) (node (lf 16308953267) (lf 10604232734) (lf 16308953267) (lf 16308953267)) (node (lf 61029271330887) (lf 1098963530357309448) (lf 61029271330887) (lf 61029271330887)) (node (lf 16040902830) (lf 738667309400621068) (lf 16040902830) (lf 16040902830))) (node (node (lf 12147925125) (lf 639011) (lf 12147925125) (lf 12147925125)) (node (lf 106115288719541) (lf 13690847308) (lf 106115288719541) (lf 106115288719541)) (node (lf 135804116164759) (lf 1130531059751780372) (lf 135804116164759) (lf 135804116164759)) (node (lf 136905775440087) (lf 1153035863883120662) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 10551960965571011592206) (lf 94568939372588) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 4362592303) (lf 9150404802561591132190) (lf 4362592303) (lf 4362592303)) (node (lf 14967038111) (lf 1062940781927301158) (lf 14967038111) (lf 14967038111)) (node (lf 141304224555201) (lf 9076897063737167347768) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 10000343173) (lf 3440955) (lf 10000343173) (lf 10000343173)) (node (lf 24741897609229) (lf 1008922877850550356) (lf 24741897609229) (lf 24741897609229)) (node (lf 128107132035209) (lf 8265042170506912530496) (lf 128107132035209) (lf 128107132035209)) (node (lf 16712016103) (lf 1130534364192292972) (lf 16712016103) (lf 16712016103))) (node (node (lf 112710479093899) (lf 3195253) (lf 112710479093899) (lf 112710479093899)) (node (lf 134702322573461) (lf 105564793733166) (lf 134702322573461) (lf 134702322573461)) (node (lf 6510223437) (lf 828747552983023628) (lf 6510223437) (lf 6510223437)) (node (lf 16443662515) (lf 6124994650483552600078) (lf 16443662515) (lf 16443662515))) (node (node (lf 10256777031044682629126) (lf 16913031292) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1581241) (lf 138552693194836) (lf 1581241) (lf 1581241)) (node (lf 8120868937) (lf 85222218055702) (lf 8120868937) (lf 8120868937)) (node (lf 8121147449) (lf 7674728330355460833316) (lf 8121147449) (lf 8121147449))) (node (node (lf 123158188507292) (lf 95668451000366) (lf 123158188507292) (lf 123158188507292)) (node (lf 1581121) (lf 1116979577463177246) (lf 1581121) (lf 1581121)) (node (lf 827427) (lf 1130517868027969592) (lf 827427) (lf 827427)) (node (lf 3350935) (lf 9076861041537218084932) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2617368583) (lf 3227975) (lf 2617368583) (lf 2617368583)) (node (lf 1433647) (lf 136350381621368) (lf 1433647) (lf 1433647)) (node (lf 1679437) (lf 1135017065716875336) (lf 1679437) (lf 1679437)) (node (lf 8389501035) (lf 140754334695542) (lf 8389501035) (lf 8389501035))) (node (node (lf 43433863667727) (lf 3359103) (lf 43433863667727) (lf 43433863667727)) (node (lf 31339772698647) (lf 117659824472116) (lf 31339772698647) (lf 31339772698647)) (node (lf 14430134419) (lf 698139315632504846) (lf 14430134419) (lf 14430134419)) (node (lf 139104933028083) (lf 8707800029585975410702) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 100615985488007) (lf 954870333855924252) (lf 100615985488007) (lf 100615985488007)) (node (lf 1564827) (lf 711654511487467548) (lf 1564827) (lf 1564827)) (node (lf 1827027) (lf 747687708499165220) (lf 1827027) (lf 1827027)) (node (lf 1153058410315284712) (lf 1153051257985663012) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 15369347237) (lf 963877534721294388) (lf 15369347237) (lf 15369347237)) (node (lf 1663171) (lf 864785691690139692) (lf 1663171) (lf 1663171)) (node (lf 1925315) (lf 1130517868833275972) (lf 1925315) (lf 1925315)) (node (lf 3326221) (lf 140753461166150) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 1106053) (lf 3490079) (lf 1153055660864077932) (lf 1106053)) (node (lf 12416508069) (lf 109964249645128) (lf 12416508069) (lf 12416508069)) (node (lf 98530627489893313900199942) (lf 864786794422992942) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16443613413) (lf 138004682096710) (lf 16443613413) (lf 16443613413))) (node (node (lf 13490004103) (lf 3342681) (lf 13490004103) (lf 13490004103)) (node (lf 385069) (lf 95668115193886) (lf 385069) (lf 385069)) (node (lf 8707854109071898132676) (lf 882790748243132424) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1957999) (lf 8560226073697495678984) (lf 1957999) (lf 1957999))) (node (node (lf 46731190509587) (lf 12214362166) (lf 46731190509587) (lf 46731190509587)) (node (lf 9076626847213796245654) (lf 123158187999296) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9003002017000365523092) (lf 738675560972320788) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 9298262528114529304756) (lf 7674584207470803320854) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1302683) (lf 1116982328389730334) (lf 1302683) (lf 1302683)) (node (lf 12953559221) (lf 6715389548831227346974) (lf 12953559221) (lf 12953559221)) (node (lf 6510338135) (lf 140748495478820) (lf 6510338135) (lf 6510338135)) (node (lf 9445872513900345131228) (lf 936849882932101176) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 872488965) (lf 3309867) (lf 872488965) (lf 872488965)) (node (lf 3154485291) (lf 1008918479804039244) (lf 3154485291) (lf 3154485291)) (node (lf 57729796874309) (lf 7822284278442500816950) (lf 57729796874309) (lf 57729796874309)) (node (lf 108203214782563847118569510) (lf 1130538760359821392) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 7453250302387237781643) (lf 3309923) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 29140480991253) (lf 105564659515436) (lf 29140480991253) (lf 29140480991253)) (node (lf 100949364581849158054887438) (lf 140746615382024) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 909421) (lf 1153022669072302092) (lf 909421) (lf 909421))) (node (node (lf 117108525670533) (lf 14228414548) (lf 117108525670533) (lf 117108525670533)) (node (lf 12953526455) (lf 136353133035596) (lf 12953526455) (lf 12953526455)) (node (lf 1108007568553951382) (lf 1098963531162615828) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 135805189939383) (lf 1153052356557783062) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 14966579351) (lf 1008900885470511148) (lf 14966579351) (lf 14966579351)) (node (lf 4228309023) (lf 7896071241543333707806) (lf 4228309023) (lf 4228309023)) (node (lf 193520556818512) (lf 1098969578946330662) (lf 193520556818512) (lf 193520556818512)) (node (lf 141304157438144) (lf 1098986069003124804) (lf 141304157438144) (lf 141304157438144)))) (node (node (node (lf 11074117765) (lf 3375425) (lf 11074117765) (lf 11074117765)) (node (lf 7315234829) (lf 116559172321364) (lf 7315234829) (lf 7315234829)) (node (lf 127556839309448) (lf 954868682575216704) (lf 127556839309448) (lf 127556839309448)) (node (lf 15638241481) (lf 1108015261108060268) (lf 15638241481) (lf 15638241481))) (node (node (lf 112711552835717) (lf 3309943) (lf 112711552835717) (lf 112711552835717)) (node (lf 134702322458773) (lf 116559910174766) (lf 134702322458773) (lf 134702322458773)) (node (lf 123159329734856) (lf 1044920335097200652) (lf 123159329734856) (lf 123159329734856)) (node (lf 9224480056519836713138) (lf 6789140487533087719438) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10671546515) (lf 1597566) (lf 10671546515) (lf 10671546515)) (node (lf 516157) (lf 138552827412566) (lf 516157) (lf 516157)) (node (lf 1549304248285167688) (lf 1130531059885998102) (lf 1549304248285167688) (lf 1549304248285167688)) (node (lf 8121032761) (lf 1062939679261245476) (lf 8121032761) (lf 8121032761))) (node (node (lf 417827) (lf 1116988376039227438) (lf 417827) (lf 417827)) (node (lf 12953575609) (lf 7527082324569524437036) (lf 12953575609) (lf 12953575609)) (node (lf 942187) (lf 1071957876786708536) (lf 942187) (lf 942187)) (node (lf 3514795) (lf 1153056757691367492) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4765048839) (lf 3244363) (lf 4765048839) (lf 4765048839)) (node (lf 7449468943) (lf 86871887822876) (lf 7449468943) (lf 7449468943)) (node (lf 59928820162573) (lf 1117009264277127252) (lf 59928820162573) (lf 59928820162573)) (node (lf 8389500973) (lf 1153003977105915912) (lf 8389500973) (lf 8389500973))) (node (node (lf 96217938911367) (lf 3473791) (lf 96217938911367) (lf 96217938911367)) (node (lf 65424633159703) (lf 12080627764) (lf 65424633159703) (lf 65424633159703)) (node (lf 5704933445) (lf 738668412469018638) (lf 5704933445) (lf 5704933445)) (node (lf 139104664576181) (lf 1153052356020912142) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1237141) (lf 1135014318951071772) (lf 1237141) (lf 1237141)) (node (lf 2056371) (lf 6715398554930970476572) (lf 2056371) (lf 2056371)) (node (lf 1728715) (lf 1130511269615927332) (lf 1728715) (lf 1728715)) (node (lf 1153058410180968632) (lf 7674728331454972461094) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 125906229502117) (lf 1135006073083625524) (lf 125906229502117) (lf 125906229502117)) (node (lf 97926681115943860034904130) (lf 7527172396562072010796) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 8929278100447367282850) (lf 1130533261996294212) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3424531) (lf 8781695128555888640080) (lf 3424531) (lf 3424531))))) (node (node (node (node (lf 1597573) (lf 3227941) (lf 1597573) (lf 1597573)) (node (lf 15637880999) (lf 963880282359513160) (lf 15637880999) (lf 15637880999)) (node (lf 1646665) (lf 1116988373153202222) (lf 1646665) (lf 1646665)) (node (lf 16443547813) (lf 138005219033158) (lf 16443547813) (lf 16443547813))) (node (node (lf 1646729) (lf 3490139) (lf 1646729) (lf 1646729)) (node (lf 1466419) (lf 109961766567966) (lf 1466419) (lf 1466419)) (node (lf 8707854107422429315212) (lf 936833943771676680) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7449731119) (lf 1153049057083326472) (lf 7449731119) (lf 7449731119))) (node (node (lf 10182981059645083369476) (lf 12885450816) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 35737953558581) (lf 112163608428616) (lf 35737953558581) (lf 35737953558581)) (node (lf 5839151127) (lf 828747553519894548) (lf 5839151127) (lf 5839151127)) (node (lf 69827109511223) (lf 8781397859094644441110) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 33537050976269) (lf 107212987940894) (lf 33537050976269) (lf 33537050976269)) (node (lf 12685058221) (lf 9297933719155262193694) (lf 12685058221) (lf 12685058221)) (node (lf 6376054863) (lf 882796796832153638) (lf 6376054863) (lf 6376054863)) (node (lf 9335178535360133824700) (lf 8707800052675719594040) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1409392645) (lf 3408183) (lf 1409392645) (lf 1409392645)) (node (lf 15772000427) (lf 112161125810252) (lf 15772000427) (lf 15772000427)) (node (lf 57729259970569) (lf 7896107283534492270646) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577847527) (lf 1071984265065775208) (lf 16577847527) (lf 16577847527))) (node (node (lf 24740957888517) (lf 3260777) (lf 24740957888517) (lf 24740957888517)) (node (lf 64325255864357) (lf 116559775957036) (lf 64325255864357) (lf 64325255864357)) (node (lf 44535523156041) (lf 698136016963354636) (lf 44535523156041) (lf 44535523156041)) (node (lf 893033) (lf 140746884169740) (lf 893033) (lf 893033))) (node (node (lf 1237015) (lf 14362894422) (lf 1237015) (lf 1237015)) (node (lf 16711622839) (lf 14362001486) (lf 16711622839) (lf 16711622839)) (node (lf 6510272597) (lf 140754333892628) (lf 6510272597) (lf 6510272597)) (node (lf 9150697582724241866934) (lf 747687702794911780) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 12953313437) (lf 1135014320024813612) (lf 12953313437) (lf 12953313437)) (node (lf 8523341855) (lf 9298059819944828796958) (lf 8523341855) (lf 8523341855)) (node (lf 141302345474257) (lf 140748628738075) (lf 141302345474257) (lf 141302345474257)) (node (lf 3187075) (lf 8707800059272789360708) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13221798021) (lf 3547567) (lf 13221798021) (lf 13221798021)) (node (lf 130304812884133) (lf 1117010368419266646) (lf 130304812884133) (lf 130304812884133)) (node (lf 5302231115) (lf 963880277192065096) (lf 5302231115) (lf 5302231115)) (node (lf 7449976939) (lf 1099009161364930670) (lf 7449976939) (lf 7449976939))) (node (node (lf 918828891447050372) (lf 3219847) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 9002839869819446395028) (lf 138550143057966) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 15034097864) (lf 1071941932861472780) (lf 15034097864) (lf 15034097864)) (node (lf 68727329415221) (lf 8560027918612425900046) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 12282224791) (lf 783715955829489692) (lf 12282224791) (lf 12282224791)) (node (lf 94905178124558540946620442) (lf 15033417824) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 680011) (lf 1130534358420930582) (lf 680011) (lf 680011)) (node (lf 136905775554745) (lf 140748494782500) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1466531) (lf 819754099167117364) (lf 1466531) (lf 1466531)) (node (lf 17248559293) (lf 9297969755648862617644) (lf 17248559293) (lf 17248559293)) (node (lf 1990885) (lf 1107986671322202139) (lf 1990885) (lf 1990885)) (node (lf 3211529) (lf 1098992666072973382) (lf 3211529) (lf 3211529)))) (node (node (node (lf 10134610055) (lf 3457357) (lf 10134610055) (lf 10134610055)) (node (lf 34637770711055) (lf 100066027552796) (lf 34637770711055) (lf 34637770711055)) (node (lf 12249124497688531386380) (lf 129752774959212) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 139104127639725) (lf 7674593206973476683784) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 95668115988618) (lf 13087506460) (lf 95668115988618) (lf 95668115988618)) (node (lf 101717107957927) (lf 12214452278) (lf 101717107957927) (lf 101717107957927)) (node (lf 5704818709) (lf 85221681184782) (lf 5704818709) (lf 5704818709)) (node (lf 139104933028021) (lf 1153022669609173012) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1515671) (lf 878296495940796446) (lf 1515671) (lf 1515671)) (node (lf 9224227824150015983770) (lf 810733703289798684) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1663131) (lf 936838890701586468) (lf 1663131) (lf 1663131)) (node (lf 1007723) (lf 140748629000230) (lf 1007723) (lf 1007723))) (node (node (lf 10847144912193109418018) (lf 918834390481076278) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 97926681115943859833552900) (lf 9298077842039919706156) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7047258181) (lf 1130537660042870852) (lf 7047258181) (lf 7047258181)) (node (lf 3211543) (lf 9076861048134287851600) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 1597575) (lf 3162407) (lf 1597575) (lf 1597575)) (node (lf 15637717129) (lf 1117002671837872200) (lf 15637717129) (lf 15637717129)) (node (lf 40136939708425) (lf 7527172400960118521908) (lf 40136939708425) (lf 40136939708425)) (node (lf 7986815079) (lf 1130531063778312272) (lf 7986815079) (lf 7986815079))) (node (node (lf 5033271307) (lf 3408225) (lf 5033271307) (lf 5033271307)) (node (lf 12282405043) (lf 117658348077086) (lf 12282405043) (lf 12282405043)) (node (lf 44535523106831) (lf 1062934733338279944) (lf 44535523106831) (lf 44535523106831)) (node (lf 16040935654) (lf 1153055654153191432) (lf 16040935654) (lf 16040935654))) (node (node (lf 117110136283283) (lf 13423370312) (lf 117110136283283) (lf 117110136283283)) (node (lf 1405158271937331252) (lf 123158724870216) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 65426781003847) (lf 85222083837972) (lf 65426781003847) (lf 65426781003847)) (node (lf 69826975031351) (lf 936831191234428950) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1279055281468424204) (lf 819749701120606252) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 16980091053) (lf 7379508364282998194206) (lf 16980091053) (lf 16980091053)) (node (lf 6375989279) (lf 936839992360697894) (lf 6375989279) (lf 6375989279)) (node (lf 14093884496544365527102) (lf 9076843020541638803512) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 4630683653) (lf 3277113) (lf 4630683653) (lf 4630683653)) (node (lf 8633859947400709554314) (lf 136352529055822) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 7047028745) (lf 9150539923744552026166) (lf 7047028745) (lf 7047028745)) (node (lf 1908841) (lf 1108013062084804712) (lf 1908841) (lf 1908841))) (node (node (lf 9887797121270128132100) (lf 3285391) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 93091568025198314593337364) (lf 138550008840236) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 5436465225) (lf 738675560435449868) (lf 5436465225) (lf 5436465225)) (node (lf 1990771) (lf 1153051256375050252) (lf 1990771) (lf 1990771))) (node (node (lf 30238650327047) (lf 15033983072) (lf 30238650327047) (lf 30238650327047)) (node (lf 136902151184565) (lf 1032270) (lf 136902151184565) (lf 136902151184565)) (node (lf 8120967255) (lf 828747553654112278) (lf 8120967255) (lf 8120967255)) (node (lf 66528440393833) (lf 7674674287159932289060) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1581213) (lf 900815593925050414) (lf 1581213) (lf 1581213)) (node (lf 12819292335) (lf 9150539910550412492830) (lf 12819292335) (lf 12819292335)) (node (lf 1153045214564942032) (lf 1130511270958104632) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3260675) (lf 1153035866970128452) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1543577607) (lf 3293509) (lf 1543577607) (lf 1543577607)) (node (lf 1062944631225090188) (lf 1135030264486920288) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 15772262603) (lf 9150548940839411433544) (lf 15772262603) (lf 15772262603)) (node (lf 15906726059) (lf 140753461534830) (lf 15906726059) (lf 15906726059))) (node (node (lf 1171471) (lf 3441021) (lf 1171471) (lf 1171471)) (node (lf 31339772796967) (lf 109963242962996) (lf 31339772796967) (lf 31339772796967)) (node (lf 14430150867) (lf 1107970729880502284) (lf 14430150867) (lf 14430150867)) (node (lf 68727329169461) (lf 1153022669206519822) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 14429905047) (lf 900827138327379996) (lf 14429905047) (lf 14429905047)) (node (lf 1548443) (lf 6346391615862070296604) (lf 1548443) (lf 1548443)) (node (lf 1810643) (lf 140747554906134) (lf 1810643) (lf 1810643)) (node (lf 141303956283625) (lf 9002947946860493013028) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 10773348923200854310916) (lf 918833290969448500) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 581699) (lf 7527091331768779194412) (lf 581699) (lf 581699)) (node (lf 1990887) (lf 140754334187576) (lf 1990887) (lf 1990887)) (node (lf 3326217) (lf 140753058463814) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1122313) (lf 3457359) (lf 1122313) (lf 1122313)) (node (lf 131403384938639) (lf 10469621788) (lf 131403384938639) (lf 131403384938639)) (node (lf 112713566560397) (lf 698139315229851656) (lf 112713566560397) (lf 112713566560397)) (node (lf 130307497500845) (lf 7674728314962298044424) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1543675923) (lf 11543085091) (lf 1543675923) (lf 1543675923)) (node (lf 100617327796375) (lf 136351656640566) (lf 100617327796375) (lf 100617327796375)) (node (lf 117112149942421) (lf 1062934733740933134) (lf 117112149942421) (lf 117112149942421)) (node (lf 139104664461525) (lf 140747421040660) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 12416360585) (lf 878301993499017246) (lf 12416360585) (lf 12416360585)) (node (lf 4362575901) (lf 7527172387765978988572) (lf 4362575901) (lf 4362575901)) (node (lf 16980386013) (lf 1130533259848810532) (lf 16980386013) (lf 16980386013)) (node (lf 2072701) (lf 1153051258119880742) (lf 2072701) (lf 2072701))) (node (node (lf 11745419399) (lf 1008913531129298998) (lf 11745419399) (lf 11745419399)) (node (lf 117111747289221) (lf 963864886713696300) (lf 117111747289221) (lf 117111747289221)) (node (lf 7315693605) (lf 140754334285892) (lf 7315693605) (lf 7315693605)) (node (lf 3440925) (lf 1153056758496673872) (lf 3440925) (lf 3440925)))))))
set_option maxRecDepth 524288 in
private def p35449 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x43e44595183806205bc77a518184da07e28bfc78722fb1a148bdc5e50e0d45d61ee860109ea0fd28b9c20103fe07f422886511ce6105c7a591731eba3d2c312806307be45d48bcd123082545de46a87d5011145d67a580630a26146c28c8f0f1ec21cdc3618f5f01121fc631280630fae1f7c46b884d0fe221b420884ab1daa06b40b6816f01fa3bd427c80310572045a8b9ce7300c602243ef884d10da45cc28985190e6a3d828b9c3df082618a47b0906b0e6514ce59d869316b514c629885670a6545c626f852ea2df1b0c30a85eea2db05ec77a516b89ee0fd242ac3e510a945a61779158a2cf0b6c43451658c52148c2095163a29a018c45c80870623226c3ee430f861e0d8c1885161808a035a875c1c921d545660e59158a2bf208c3f5c8cb0fd545760e581f922b7444404351598c4601ac0fd51578d861d5c39b5155839603fc17381fb22a7052c41282db917e1fe216bc2db06b60b5a8a8c1890ee6164c1db879d204a06a28a7c1590b4e14ba388c1250b0a142a385c4410c16194a346c7110bae1c2a344c68d0baa1a228a6c6210c8513fe27f8578a2971b0c38451498d86185438450e7856e439a8a3c3bf061145162f6802aa2873e648a18f991f29450e3a68ff09177213445d41df839200e412881de9f331d3c3a48f98a28304c416a513f814603c206bc0a301ad040e08180a300551ce62b583768e6b1cd42ef8738a1ff0d5c87f88d8a27b074c89dc63b041942961dd90a4a27303d411a80a304c544de479884b86ae215c425513591da20e64698838a2670974132823501a944c63998731060e14b2897c0a301a944b60c9818d01a944ae27086ce918f235c4635129814603ca893c1d5046a00aa892c41122474324044510580c64412890c2e903f5447e13386a2a23b18b4208c3df08213e9e3a4874f1f4d446e1ef806f0825446640c88c9917e232288bc29f06ed44561af837104b5444e0e986390bdd3dd603080631ee9444635287d4a21f09ac566510da21a2bb436c8ae4a21b1b6c36e8b46a217021440ac8152213235c3eb4831919620c2883c6a51165220e87c8882a20b0f7c2089103810a432643188d50fa9006e00d90c8a20308cc1404dd59baa0ad469850ff91d2210a468c37f07991f2e3e588d0a1fb0f741f950fb87be103287cc8d510c543de2b28577092143d60e481de8f031dc43c050f385021a8a878c6310ca51b163bd86c4a1df0f742fb842f07e543b63f288168d8b1b142bc50eb856a17e401e81e0a1d317dc2198642a1cf072c03582e703f24396190881f11aa20ea871c7030f2511d622b847481bb05642d381b281b3036400880dca1c316041fc8490a1bf06241d980e703551bfe37f86ed0bdd43763b987150f31436e1c586730f0943663bc85830dea1e5a0cec18709f206723cac5870f29435e3bc87930f2a1b0c30785ee8f7700343dd87b8a1ab16bc3cf90d3a0462272868c60b0801433e2fc81dea19b13f42808578a197065413dc5ab038d02a6054827b01e1432601080f2a18f0a9c1bb50c58b021252861c29f0615222e85a883c8f831f04445854e907f22fc41f50c187ca074402b802aa17f137c2bc50bd91ae1fc285dcd051a0615e285cd0b5116942de30c80570809217e44d885ea16b235c40a50b3835a03da40ec10506ed1f1e3e3881c815f064c05750b1917e222a614c2b918510b1616286170d8e1c3a855c1e50055201e8558806a0671a3c143480d8f9a20323e9c7d3100d21fe819887ea15f196c34f50ad83a6083243dc87b215723a444e50a9823a04a401550a78bca1c22852c233050d428e2c08508a143422c2d7509f8afa1334248509d90ba1f9646587e4a13723a443d47f3917e1fca84cc6c30e0d425e2be8490a12b15fc1cd90938ef21e52848c8d710b5423e3fe889e8f9b1f3443f47d38fa6423644e85aea117236c44f48858f962212844c85f1136206a843c587092d42161c89058a107194422947ff906a234c3ff50818466412a83fc3490ca21db283ec85b11ae22d283dc18f032603ca83cc29115911e0e36d83870f0541de32d8684a0eb20d446988dea0e708cc14150718c66194a837c2330cfe079c12e506d8ba61cca835c5df0bca1a7a834c5d30baa1a7a833c7cf11c54196058866520b1418e31b873291cf239c47488c091871f34461503f871240fa830d02311b1417e3b9859d0d261e62828c38520a14176189836b0515416e0ea81d706ed41661198260a0af11842bc50558ef20e7c3408796a0a71dc43c150518ee21b6c3c1504fa06a0f32826c8510ffb23743fe482b872e08cc0f1904b091209723dbc7b7105608c2825c1e3072e096a419c8dd106541261f383e90af1411e48f891d0055411606781ed04c5410e1ff802aa0830434368850aa07f19bc3c2503d853e40ee119839706ed40e60c3819ca06f0a4c558503591b6214242ac615080d1a9e40986a591aa207a07cc6a50bba1a9a07bc0f7003203e23e8c7d110a922a63db88a90ba140ce46288eea063040c015502f89be142a46dc8dd11b540b603880f2a04f1dcc813502b909e40a64748806a04f167c0c48693076e1e7c0d5902591e2203e452880ea04723a44735021872e097280fc8e711d2213a3e7c7cf1005407655e80bb165d406e26085910b5d40660c3837f0339405e0c48595075206a280ac45f091d) (ReplayFast.packedGroup 6 0x3d662c990d49e730ba4872871a841b3d2c1068f591e7210a41108e728fd323543f4516d804203ea8a9c2ef0a46454c40f4f399e96083479f918b1e7210a473991ad0c5a01bc28d915522d9462e1068f5908520864739484391d2210c1ab47f98ff222fc3ed48cf8c9a17ba2e6c2e7039609ac044911103e908361068f59119e06042e6517381fe13dc01f81168b9b3d642e6820c9ec7072c8c54ed58d861cc22e6c8cf02ee173479c88cf00b63c3c7398f4b0c5a0f7c28d841310c623543ea817d1dea2e9601880868b9b233c02d807b00f23d2c7878e731daa146c8ca803101fe173404148cf9e96233c03a807300b63ce43168f3f1e1e0f7c8b9488d8a3622323fac60701151ee631284ab082117363ea88d50fea1f7c426886d0fae235c3dc83df0826051c20785cd01c60032467cf3f1e96016c467807b00ee05540ae815b1e72468c7b08f631e7e39cc76a91a31ec218cc39b86c31ebe1d340b78f5f0c5a3cfc77a82d700620ae45d2915d01ce4412446c3df1119233e7a58f0f1ce63cfc1ef805b119e022479c87df03fe2134436851b0826189407c8f5c919f18b4277488d8c5a46ec444c2e7103d216e1ee885a8a231cac187450d8a1a157c288485b89ee00fc2a78889111a235c44d885b119e0fd42e18720a34701bc8d151c38aba14aa8e0c39104b546a63958530841b3d641068e73030246a28dfc63322ad46f61f28406a3773aa420951b9882246de07588678fd6219a8d4d1a9235946d62ea86a2a36715bc2b4852aa2e70b9c28d9173082546c68a383bf235f0dac14051a99e9601b479f83df04323ce40e5862d05ce46a40fd51ad82ea3c3a8d5c35d050146a6414884d10da469e28d84128b8f171c2e091a585ce07ea3eec3e500a21f728d1cb811d521c6e0e5871aa33f216c27b88d71112154a8cec5130e69466e07f814aa333069489451918bc2178c015517987be0bbc8b29173903e3aa68c8886a91570184043484190b6235c89047dd891a10123e9c26701e90f260d0804d01a908367ac820d0791171646a87d5011108367a587d31ec60832182c06317010c06180830506ed08364208f4b0b8a17c41068f3900c602242e385c10fba226c41381f904ce22aa106d19903a63d2c031820c8b8b3d2c2e288418c6621022e2c0631eb617ec7af80890fbe21344368b811ec21b0c2e285c10fbe1f74426889b10da209c2098ea90a26146c8cf8f38a2431f5c0414d778042036a455c26d0d7e3d723f8c1cb00c21c6e31591208117196c343408981120004045469987ba00d41fa43c987923d647a583df00c645cc79c81cb0c5a1a6442086330eba1d5479f8f5f09de3c3c04487df0fba213444d886d104e104c40f81f90a260b7413386bf0fe23d7235fc65b0d451a667a5862d00c60f7c6bb8f3f0d3200c477a91790a36467234cc62d0396018c1ef8085220a1f5c3ef87dd11ae213444d88ab10da209c209881f03f2099c35f8f610e36174432a86991eba460e31886a28d7f18b40e581f904ce0f7c35f4d779e9618b403184ef1e1e460c31681cb00c60f7c04291050fae1f7c3ee88d7109a226c455886d104e207c0fc82e904ce35da8b9cf5922e63d2c03180890fbe21344368b81233545ce7ac91991eb218d40e98f4b00c60f24303820d80fe02243ef884d10da468c10691730ca5468e5c08f610c6a0f7c1838f0f0a36104c3128f5d0cb607f4351517fa2fe1e1c119904b0d1935de7b086bf8c663aa42f286bf0ba21a646bb517ba2f61a0a8d0c6c30f0e1c1a8cfc737060e3c3a8cec1731e1d466e7b18f60a333085c79f519582fa3bd28bbc23b06ed4426884885aa24700d48ba43c987923d626bbc6a31eb9207e0e5862d03f513be0e582e703f645dc40f43c99e963d6c1e491231e7e13bc10b8f3889df3d2c03183df0c5a21046bb91231e7e0bf4319873d00c613bc044518b84d607e2891c73d00c60f7c3a3874d01123d847af87df0fba18cc361884d113621b44138ea91e72448c1838f0f0a36104c3128f5d03fa03e2891c3df0e6e418c2898f5d0c4a104a754c3df039618b40fd841305ba144c39b4d779e1e146c8bc4d7584ce03ea277c62d03960f7c3eb87df0fba235c426889b115621b4413841303f2144c13384ef0e6d21067a587d380c63d848918b8087e721ac8c881f887933d2c7ad83c91e7218b40e5806307be02243ef87dd109a226c43688271702104c0fd81f91ec2144c16e826704da0fca277c5e50d7e1a8c2e886571eb90fce8c58f5c8793085c7a580631e7e02243ef884d10da2e047b087d511aa1fd43ee889b1082223c31a81d307e63b541e48f0f060e083413f86af1eb90f2676a8b811ec2074c1ef8d750a36104c20785510c4a16447ae827f22760b74191814d07921f4c0d543f39e96018c79f80890fbe21344368b811ec201fc1f984ef1e1d2e061ef86290a32104a277c63503a60c1c10691731ec62c821f9cf4b00c602243ef884d111e21b43eb88d710b60f7c03f8d771aea146c8b28413081e153c7b08625095212942768f5d232a3d1c225803507e645d427784f708e23d7c2ad8ef51d521d5444881a111d22e043fd819aa32b04dc3058f3f232a0f94203919780aa060a7b1c7591ec546568b980f8a327424443251919136209a8c7c569091d46362f98642a31718dc39d91898bca1aa28c3c643230b)) (q (ReplayFast.packedGroup 6 0x156e5718b3b063a2c222a5c7eb0f79027e04f8175041a3d342a58ea11da23b142368ed30a3631540bd8ec309ee18ac62d454b841a027c7a6817502f6156c032820d0a963d147538ef307ba00ec04d846d01fe13dc1f888590f6a282c508862b8b0216b6284856f0921156e8bc8f0c8aa313dc58d454b893e13c628d8c56813f05d44878ec51d4218ac106809f1dae3b4c28d817b03023b0c76782191d9a0b963169154813f3b146758cef00963b4c1ef806d0a36188450a841310ca21a416d90b10a9616b40bd81811d863b3c07f803723361d3c0a387bb05ca153c04f81ab09e220442ad454b8aa2152c3a484ed1db5243e315820d22f24174305804b237a10140bd81810c5605d41068f0d1e7a2c647a882191e6e243c173830f1eaa147461b5179893e2c6282ec62b041a2c6424f8f469e231aec7884f5381361eea7a8c4a1093e3d4246ec50510a91f0e62f8143187118ae106862b08423b4a315c8dd04322374025860b080a46f40ba820d044205ec31587c3121f1604318890f0a1615bc8578494921f18c4305917e8c574174210862a918b03fc462462b861e3a9c7798f371eaa03fc315890e8f87182c10687c30c6645fc8bc82d708423bcc7a88f5309420ae457147c3a0ba10843e1517f8eaa194a3e1c30f1d4e3bcc7a88f37013603fc01b86270f8545e62108f3ca0bb10847864f1388c202ba6b9cd711ae615e2785c3bf20b9237646e820c921f026c01b87c380ce243c3e18f0b05de3d02487c0670f860b9c1748f128f87072c48791a50f86209a8b7c46d21f93d760338f5ca2d7188c0fc51659d52207a877c46d21dd458e316826b22bf3d6c88e51538c221012898c3bf0615438e8e6862d04d63d6a86ed06921e1436e8358406a19f18c48574edba37a185476d4ed9893e127476c503f81d6457c0fc4f5b90da20a40fc4f4d885a10847a24f478d763d32474c7f30019237621c84211e99235e307917e820f412408348d58c7644c2469c06122b92336215916284f3189413c48cb80c23ce2462c06f22a52236037888c917f0f948b548bd884e3d6a458c05d1eb922be0308f628b8f01ac2e348ad87ca45ba452c06f22f1228e1ef9164911301bc444489b8392433a44cc77121b5225e3bc90e2912b166486e4475897211d20d5c189035507760e481dc83b707240ed41e1839207820cfc187033d06660c381988337061c0cd43ef87ba0fba1f8c3dd07e10fde1ee83f6835306240d441a78312069a0fac1cb03e9104e1ef841283f3072c0fc41f7839607da3cdc7730f351e863b987a08f3b1dcc3ce47998ee61e62449c771207d1e0e3b88782881f0f7c207441587be10523c2c7710f091e7e3b9879e912310cc7a348578ea64682408c8571021201642b8804905f22944174881914a228a43cc8a51101213645288788f8b21343e247e7909a1f9a3efc84d0fbd1f0e44d87c290d7226c43547ed91361fb243bc8c510ed18be469862e8203234c080483591a620d232cc8dd0cb120b646e882c8f9323743e4487591ba21d2422c8e9108921c645f88cc8fdf232c3f747bf91961efa3f1c8d70fc51ed646a87b48cb322f432c462f916218ba2e8c8af0ba121be45685d08ab722642ad4847912a156a422c8910ab520be44b855a905b224c2ad445d90e211723f7c86f08b90d5e42383568f9321141ab4231905e08c23dfc82d046104063f7810080871f24021400d8f7e00323dec7bd00191ed63da800c8f871f0c00647c58f8a00328bec7870c1e45f28e6c62d00de472e24f84108f7301a43dc481f80de207a182c429060944ae3bd912a83bf17fc0ef511d80de447206ec18f01b91e563bc8794a1bf167c86f50d187ca4342054c0790151042e0c8810a8d9f1dec367423f83aa08fa232c3e708c9068e0c681a283e307440f8440387ca100a204c3e50811198e3be86628f271de43c947918ef21e423c7c7790f1d0aae0eb82aa89d70fa427541b3831e06ca3cbc7790f2d470e1c69052880b0f94202440187ca100285bc3e5216d41562c39054a30f01a40378ecca2d7121c202510786d60d94185440d8c420f7c8c3840ca07b137c295420d9ce605d41064f4b829e00aa787c433239509963d886f50f5d07ee31181cb220e07ea106cf0f041a01b47a5425f84be0d7413248498ab60d5c42488969ebf10cc8b54f47807e45aa79fc65b0d051f7630887dc9deb0efc81e480390060d5c424c8a5109120a64268828841b39cc0bd820c910f157c8e1486388c21252203c6370e61083610681811ce508367a5820d1e7e1d3c2138ef50c420f7c73991cd1e1e146c209886311aa221c2a784ed09f213dc7af8f470c2a0f940258097080d47360ba8e72a39700fc874907d22d5441e8838642a2d70f742fb916aa39300d404351c7834a071a8d3c3df234d455e31d82fb22ad041e3628579020e13aa281c021026913fe28184fe87eb0f741fa51a5839607ea1f9c1cb0c46469213cc1cb0f7209e41f951ad8c6e1afa89dc07b03a60c1c89d51a18c1e46828c0c84d0fbe02227adc5f50e924532739c20d1ce618fc7a5822700c6083421f91ad17023d6a7b0c1cb23013d763118f629eb73d8431d820d0d6e1ac47ad90af1eb9471632e8578a377196c3c38682917722ec3ef51ad841a10ac2e2c5c510c546568888080a2ab01ac8aa518b8b02142a86ac711038d) (ReplayFast.packedGroup 6 0x51474c805d082e472c7f140fd9fc618840a28e9908563bb402e920d0fae1f54188909121f222e420980fd1f8e00d42fb90e90a760fd207ec1451d3210ac3108eed00ba48343ea90f91e8e3cac03d8411093e3fdc2098513062222e43f487d7216a0f7c2538639020e3e8410782f91eca42b40b981c9006617e444d920b04ce3c148a682411d7a14ec0288487022a03f4005920e820f051474c8eed00ba10ac9068311117222f480686210faa43e4208849f1fee3d1c79584130a261f6c85887e90fae1f8c31f8e531c9e0c543a7822b020e13b428084fd0aa616ac0d784d4a41f03a40d2816c835f11e42bc81af0b51041e02b8615028a3a6402e8e531c9e48248de8467099a120c23c8487020e3af42d4802f013602fc0d2828f01d1045685e87bb022a02640ca80daa41b05140448e98a41717e48e752098c32015c20452078f92481642883cca40717942ea870ca40300bc02e8084a3ff015c8de51fd810e1f5c85a91cea2cf459c0f051fb88ce43f28fbc8b922ff0c4404444a7894e45fa8efc505117a4032804c60b088247da253c1451d323f8c21490091fc618940a28e9900c6129c7e3860b23be3df413690ef03f23fdc4138441062247dc042802f1d79477e2538fc720123f8c31281451d32018c1098f6523f600cc8ef8ff6a3f7182c22091f71d7a051474c8f65006602143eb90b50496473c0ed8603042e40347d082b51e0a47e602a88dca3ef014445f44a7a0123f8c31281451d32018c7268e51006a441404284a3094e12743eb87d5212242d435290f91ec2104c7be82131eca18148e791f587ea43f426e847710ee211a8f9c2131ec947c60a2843b1d313d863138f60a3df1f5404051ed828a3a64019821d1ec9478e15b91e2a3d718243af8652a3d305140408e98a3cf0c4404051e58c0a43f28f1c60303c145be302916ea3c3189401791df893a44128eec12b05a9476e22f8662a3b30a7c186488b91160c828b3d167022d22460a28e991122107c0288fc6a3af00bc8ea4891828a3a6420b8425083e22428eac05d22061ee28e9c7b50fc202fa8e8c4191d41473e01c824b21e946de01f82b503c146c641f8324a34f01ac17391a4a173010420e81e1217245328ccc29f077e0c328bcc55d0a5d458e1cb9058a1f704ac817509d82a6042a3e3c0410c0a1f4c15a88610f8e07827adc06f0c5a3d823e9c4f707e90fce219919e828b05d47f18f2b028a3bb403291631d7a146c29883f30fa63df410c9003042a084431084271f423d94209874f0bf242723e9c51b00ca0114135862d0fa6400c7ad886d1052222487d4f5b8a36104c8d0841b11233fdc7e3860b117d1f4e31684271eb6104a1f9c4171e56146c77680650fa6400c310841310ca42441f98ff708863f1c448917887e73cac28d83f31dd91f4e795851b1dda111c7fb83f3893e2cda0a2d1631d7a3cac0a28f6507e6105c3e98f7d042a08647d090030e9e17e47f1806d0a361884209909da30a45323e9c4171fc601ac05180710a3618b4209886d105242721f9d1631d7a43ec038804501463cac1f9873d0e9e1d34801900d043218247be806b05ce1f4c41282db2332194a8d0c51b0842104a8ccc5e10bc600ac7f180fd0a36052a1f9c0711e56051405183f3107a20ec85a86a52342466480182191efa01ac3e9c7d303e946668cc8f64a34301c416e82e71efa08647aa917fa2fe400a1f9cf6507e60b748d082e7200608647be51a1862a01c431f82251eaa45fa8ccd0eb22f10fce19082b522f1051605180710436084410f8fa11efa400c035862307e60b9c3a788250d4a0b6c45990e91f8e430407e91990289458e795809722c602c47b2825f0072092c558919b1f8e43ec025817b062a3d9478280ff056a2aac0ed82d7103218543f991bd09da045a8b1c2111efa458c7f1519f8c0a43d484483f4a337106c7f1517f8d624022434c36504c11f067a3851b0f8221a28b9c03f07ba03fc4749172a2f305ec78251678fe620628b1c62d030205d40bd8fa11e561ef478250fb83023e82157c7d70faa42d435281e121ea07e48d28383055e08bc1d687c9106e0bca24cc0611749124e24985610931216e28d862905d6216a877c62d00de09b424e915e9da300fc76850e38c5a01bc352909d8fa607e282ecb4d16a640fe29b8b449eab09fc31c90ac9ea30f041864f4f8e7613a4365810a9d9f3b3c87d4f4780da469a7a2c6e70bdd216e3a3885a9e7b0ee41ed4f3780d21ee413791b69e231aec1064f0d853e0b42784c2a7225508ee11d85ee9de7042c0154edb8a0a102276bc5dd0d053b4e2fe809b0076093c05f909d21f93b4627b83f09d9f42c44344ecda0d61cea762c57f0f1d3b0e8cf8890813f025c04f4ea78af61422750c06721c5101e3618753080d33be2be848e99d7196c456411f823e042a3a5c5f50e96190a62ac03b21dd301630083f48a97152c0754a15809628463058404902309ac81f409f813e05d44088a111d8a3b4c28d806d02f6060476182191d9e3b34173862d2336459c2094a119022027c0ba820d0302086450a849f121e284250acf3d1e1a3cdc173826b15e646c45644a1180d2458c7844811813e05d410688111e22243e28d8b1c90233d1c10647bd8a36455204fc20d1e9a027c3ee87bc8fd730540a18c048f7b083421086b91e9d18ae31987551da9))) (q (q (ReplayFast.packedGroup 6 0x177c2e9870ca1930ec4864508fa11e16ba945c61523f246f4944c0cd03452ec62c9859517614a1e26b8492a50b3ed4747841f1fa14a0e1d08792a4c3162c930528182460b5a93fc61703e149f60ff822285130cd41018222850b0a241b28284a4f707f41875279a4f2308c18d8c1aa4f30c7418b8c38a4ef0494284527583fa49ce8838282a4d315fc934527189ce042a937c55f0a5d49b634a926b876e16843cf521f821a487a934c7a7212546262ef9188a4cf0b2c38452658ee61c5c14c91370f3904163658104a067037c819479b8d2a1e6a931c29906320af2864c593219149861d09092a4bf408c915435586aa090c15e525d8dbe41d292dc45708ed49663468fa8a4af1e8c92ac6f70f25494e1049146a4a30eac914c5992451493e1d5879ca4571674915524d870e1b7c829524b8b3e0edc915524983c60b42923c6350ca5491634a879ea4871bd491c52418ad2125291fc611237948f62d0916ca47715bc24a5239873e1e8c91bc57f0f253f8e7f18472a26b44d43ce523588ae11ca919c12b0a15239e47386bca46307cc1785075870e41d4829480b9072202a917c615080948b6271810aa4571a4c3cf52298e2a1e72913c12305a948963c3825ca447078c169522189be14b290fc6d105a9487622b84b0a43701e40155219811a08aa90bc80d09613b3631b8ecca42b0edc3ce9213a04a06aa43fc87f095948462ce845723e5483e058866504c1483634e879ea0eb41d415f51ff91d6236c3c151f38f3e21fc25851f186d609728f6c0b1033147a636c9052a3bf1b648e151cba0c2414a426c84d11e1466e41788f0a2ff1c7c3ce516d8762432638b879ca0630ac442150118532210a806c3830176044c0cc500390ee20027f1c84d11c53f1e23285789f8b238443b84769f4308dc3414f7d8a0e3d9602a91529e57183c3848f058bca1a0a75ec1370e260c3274cc1fd0501393603084290c5a021c86484129aef18148e748dda3c60adc44548918c12182c7e244a780ba02020a2c8bb236d045602091e3211245d205ec4a720223f8c46e80bd1f4235dc4488e4d0c62051474c80870faa1a948b686a30baa0d3432940bd9aee02f444884a72022393446e8631028a3a6404387d7216a478c08a900c9aef3f8c0a284291d3102f67f181451d3210a446e8f65043a3e840a28e99017a3f8c1098f7d0c5a22447268d7711a61f5413386a521f2400a448c0bd1fc623740a28e99005a00cc01a8031005e47b47b28fc71e0a3af47d081d104260f9405188911efa22347958077206140468088417241940467f187d50d4a40448b6ce4d017a129c133827f1efa42ce31681f8a02303e425350039112207c2098f2b05ba144c7294e4d828a393474c48dd828a3a6446e8e4d80c63f8a46ec8dd1fc5041608282aa91bb23747b29003028a3a64726802d006a00c40178fc71e0a3af430c901123be46f4904848708a1404680181451d323fde21591f69c9b051474c9003085618846bb87d521f23d1c7264f5f80f23d52726d0030c42051474c842b1aee1f5487c84130a261a9405e8f2b1c9a3df440f916b1ddb0b741338e53835a394603b916d02d9393605e84a704fe42cc05e4d77828a021c74c48dd817a05140ec88dd00f2089a46ec1451d32400c7f1842b00c6237475e8c058066442c90548dd828a076405e84a70146089c13f80f4917745fc40d4847806a1736420917489fb00c45d291091ebd0d5e27d8c04820f01840e580350f76116c25887cd108d04063ea90f91e8d02f627e817d017903f6311874f21d102f67d080bd028a3a64776805d01fa3df408085cd1e5504060b784fc817b02f48cd8fc6817b02f475e8107200640247fb91f10201041e0a28e99087e040690680fd1efa051474c8eed0faa1a9408088b1200504063ea90f9017a3af407e8f7d1dda40247fb91f1239a3f8a05ec4fd00aa03f47be8eed028a3a6405e90030c46040446e900d0bea10fc3a492011176190a080c0fd1efa051474c80bd2006188c776841724021f54352805d234a041c0808fa0820f03f47be84fd05ce05bc795410182fa13f205eceed028a3a6401780fd1efa01747f1862d085202f42208ff72206041a05ec4fd028a3a647f1842901fa3df431683df0c163bb404d802f00aa04340e5805d1c9a3944202846724021f5c3ea87e30f761a9487c80bf017a07e440f8f4708260e241388277053614540808356902b00c421a87d283b70ad40ed44fd89fa3c12280c61923fd13f60a28e9900623bb402e808101fa3df40a28e991dda01743ea86a51ec618b47f1440f8c060aec04081af902a078207ec0fd20063bb4253863909fa3cac2808fc7042e3e848f981451d32182c02e8033035e0ad48f482b71e0a1f54806850500aa43e48de841708823f8c7fb851b093e103a280c0fd20063bb42538639042e3e841098f65035e051474c80351dda017407e90032336020c3eb90b504263d9430291cf1d7a03f480185010c0a47ca280c2ad028a3a6401a8eed00ba03f4801919b01061f5c85a909107ea43f427684670fa63c1402682131eca43d412081a11aee04d227ec0fd20063bb42538639042e3e841098f65035e0ad40b78f0485f31b1c15541af828a3a64019805d01021f5c85a91e3201a1f5487c81e103b61704302824b1f8e3af48048ff7020e04568f59010820f) (ReplayFast.packedGroup 6 0x15cc8688b6b0a1534d6237895908d20d7c1b88261102a345c649824f005a34d495981df102e1f946ee907b18f9377604d80be9a6b15dc2b283eb0836125c5f74d1788d22564237835f06e2098440a8bf30aee159469a83eb08e2125c68b4d35991e1104697c6b71935345e234895908de0d7c1b88261102a093c5594bf38d72325a40ac5770aca31ec0258049008e125c95286b7199e205468b846b197233242b285730a1213dc5f94d178c62111c8f58ce2902b32e465f8cc906be15941b6857319b60b6428792b088df11bc665846f08d210a40168063010a1f5c84890b5102a32fc2ff8d16902b06440c990c100a6332465c85fd1029345e95290f5197d2f7e0318193031e03ec13f8cc3179f18b44cd446f92b211a4016846f179e018c5ef86b719f64ab4133827f1b4618b40fc899b1042107c85a8de903be015c6bc4bdf80c600b435b8bdf1bd2015c6bc81df17eb479c40d4bdf883e3b4a5e7c6b71c0922ee03086231335129e45d920a88df129c2ff91cf10360c444ac8469005a064c0c7846f23fa48040318061099f33dc2678d9a88df11bc2ff91cf10360c440168bcf17a7018c0404bcf86be093c1b882611c2207641af856506da15cc21a8de100aa0b6468f850b057613e45e9446f8bfe473c40d8311102e1f94127802d08de001e05f8007010121f6214843b1c0111be2ff802d06be0dc4130846f10fa01545e78417088247f40318e00979f11bc2ff91cf10360c441278b6b011210a47004b6b88ce4344318835f0e1647ac3b186fd21b24af46ee82b51a6921f623885ff0c6221f48f58dfc90fb105c8fe80631bc1129e4ac824f08d200b41af837104c215dc0c885650ae6064c25392b92182014c30681e9043a125c697887d08e236f46cb806101021f54352871b1bf21b0c3aa85090e1921f6318835f0aca2f3c5ef909323d6105c43e8d131a36018495d487d831a2dac2b2857310f92f7e0c68b6b179e15942b9887d179e0d9c1b68d1b1a2e4afc5fa870906321b0c1858bdea57f194421a8bee9a5f15942bb849706be06342b987970a1e4afc5e78b6b17ee2fcc36f81131a5d4afe2388dbd1bea346c15c92bd8cda2f5a95cc24f00fe00b41af837104c215942b98d670446018495e87971b0a4afc2338471257235b432880550a16434295fc63100fe15dc2b292bf2582125c38587651b1d4b065fb8d8f0eca2fd438586db0db201645e7813317e54af6304876325724af495fc6b904194af6318870b0ca635b420b92bb8bfa210487e52b98c6211c42378d6d0e160832253c9590426129c95bc193031e133e13f80fa894f093c234802d19da4adc04d84a70fae1f8c05f84711ada110426744a7805a129a267c467099e16f46c74ed388e23b4a95bc35f06e209842bb8565092a08342378ab2a56b03cc14352b189f60aec5e9495986e211a41af826112b21abc95852b3a566015c0258c82a567323c0248d6ca56315dc2b28cd71946093c02584971be24a9e2388ab292b311a40168959254e17fc3578cd71c1a018c21491fca54f1abc6c0497781f642ea4acc46906be0dc41308577032206342b285730326430402984970d5e37c466b8d2d08e2093c5b581e9179e21f6089850917e511a60c8819308d221f40e890c1005625dc4ac824f256525662b28577092e0dc40c6836719a6391495382831b4e09b44e280bb12b14a9e10986b11c6525de1af837104c221f40c9819103a24ac243ec46906be0dc4130819106ce064c43e89770506074c953802aa5671abc66b52a7a54a240a4bbd2a50322064c95389771c8a09b46d381d32563240c0154977a54e064c0c780fb0322064c95781d300560f944bb52a5a5624a94669487d88d20d7c1b882610aee06441b385650326125c1f2802b03a60a0c95692af254e4ac443e8cd2a563092c1278d7ca55f4abc137826b1b554abe2bb856d0aca15cc678826d21754ab60c9818f01f545766cb826b19e921f66618cb7197e09ac12692a688d311a49568191032621f4126824f197e0744015907b0bce17844d4c37106ce43ca4cdc193031e03ec133915c90fb0d7c1b88261255a11a443e85650aee125c83d899a93470ea41e6446b934611bc2358cc8934733342388de493370dc40c883670326063c14092a712ee00ac4d389751336268a4bbc18f135226944bb899b81ce33d42388cb690fb4ab40c9819107ca00ac2f485e309630dc41b386a320f60a02234c1910326334c234802b03a235f4125835f06e20984480446986be0dc413092ad1b4e334c3478193031e0f946f68e09007618b403784691afa092c30290f50962204a234cda71c1201bc31683e51bda00ec0c9818f08d238cc10f8c9f083e02143ea84b18d4a3d8c6ba44699b4e3824037862d07ca37b401d8c7706e206140c68367083a17dc957885f10d60fd487e8c550822104c23484dd0b2e20b443e84b101be09ac14089590176266a957c06f0c5a064c0c788271eba35d60fc8d7519fd4ab60c8819303a618e401592ab8bce1a7a954c6b71bd14a9e0c881931336266401552a5849a32fa44bc5830736225a951c0bb033d4a86095929f8682060a94ec5430a8a2c8294dc3e90a594a66308860f0a0d4a5e8278784a52b169c39581690a5d4a4e2c98773030e20b2948c4df0a1149fe167927ea51f0f941f3848e8e031bbc38085eea51b)) (q (ReplayFast.packedGroup 6 0x14c0c146d586ce0db410990ad0daa0162385c3f30d121e1c30386870bba11a4099835f06ce194c3b183db0ca91b560b7830c8cab36bc81b8b0488d3181c2b28573090a11047b284010d0e1a242ee84690e1504ce0458ca318f60dc41b38133190e0a0c31392ad18fa026c033881103ef12ac649413381160fcc3038c7b03ee1a243428655032606442f485e700561b546478bd5032606441f986070d0a17a42f3802b0bca084c02c8cb10ebe235c099870897ab119c01d92ad042631f4641809b049618148e790ed017d1b566478ca317aa119c6498625042e084c6458ca70c0200ec1ee835f06da320c16981c904960adc8e78bd71026206c454885f0daa0fda5eacc8f194e1804651837106be0d9c2b2836d0ae6321c141826d255a31f40338bd500a6087463f850f05aa30046454bd5990e320c8e786a71ec107de6478ca306e20d9c0fb8213050608741098c8704da32c43c38c8b03a2323c2b28573194e2f5402981e918fe143c600c4fb057230025eac19103262da6483802a89630cb416a41f79946181c64184b108ce1a1c32a81f70c0e320c25884670d0e1954302824b03920f746bb8813042e32c45b488a90c4a324a5b4cc8b19060d7c1b68787194e0b4c36082b719561d643a68bd483ef320c302824b03920f746518c7306e206140c68367031e321c141826d0c4e35dc5c68b691026205c11180b50d4a22a44188315052a1edc0fb829d07520dfc90344b19aee181401d881b10be43f420d8c92811712c40454db9806600bc65f44b1a19e0fca045c3f31ba635d42038ccf193637a4017808b1af235dc302881b062212c48fe920100c233ec95b8da28963107c702408b993636e4045861b0c723dd46d180850faa266c6fc408b8cb612c4045805d256e33ea045c6130116119c6ba8de9010a1f5c84890fd0c0238ec8218ed11a49410e029927e9bf31a944578cfa9ba70fcc203837106be096c6e98df9199e36e4017861d1c7e38147aac0631e6f440c1824e5b926e14dc4984df987e60d7c1b8825b0426196c31884b09ba7101c1f9835f06e2096c6dc8c9b1ba6084c6434dd39926087464591a30c3a32aa6dcc193032243046d78c930836323a6d7c43508523782203c3f306e206441af8193080e36bc6dc8dd32182096c6ba4dd3887e324c20e8c8e9b73101c6dc8439192d36e6203843d085638026d7c407087e36226c7c6b11c1935d63088d749b131ac46514ce3813612ac79b461d8c6e42ba253c6bb192d101e1f9837103220d7c0c9861d080e31ec64786112182096c641920b0d6242d465188b50cb6129c3a48ca719621e1c34244a7832606448608c830bf24534649440799c6129c66491f70d6237c46fe8d890faa43e46f08621060a22f472f8df91bea144c2034d89a40241ec67a44a787e60dc40c8835f0326430412d84a723ee064c0c890c1197e17e48a68cca894f129c0c981912182184435886bb1b0208346bac4850115338e1f9837103220d7c0c9873d0e9e1d243a18d752182096c6c48ce319b6374c6c28c050d62018402e8e571b5e341c17d8f549b13337c6c48c050d62018402e8e5b1b664adc6844ce38326064486083e52086215c6718d8f180a1ac40308db8a087064c0c890c12086338c2538d8ea0871e1c30883e50322064c34286890bd2410a6bac5650ae636f46fa8dfd21a237e230ec3f307d6187439e874f0e921d0c6ba85650ae6322c6538cb11956434630788570d861e1c93385089ccb399431c86371b65399672d863b1b5535d61f9861d011200d43a187490bee1f5c84883f50a76399431080350bee0fd42768d749ccb00d42fb87d721220fd427687d521f235d472fc063082518762fb8191031a18743218f0f116a22e484890b50622022463d8c7f007635dc1fa9175190613b465380531a6b0b3c09a461d8c36187469a87d7215e397a69ad0911a69397e0448ca29a6b188c310861f0c3a186c2fb863f1a6a397c8578ca29cbf00d489190fd07ea119c2768e5f215e395a72fc60f1b72396c8dd8e649b73183c36188571cbe36e4769c65b222535d670a8e1910ae384269acd2f143e324c70a8e1922461d4c7084d2f87ca113a5f9c51b1431285e0c88193142e28640154b6b8c2213f24acc61f0e86190a40ac191032617ac8a244fd890a1012237c19103264642235c5191c9911a637a850a87e711a4016835f06e209842bb856508d6334c23784971bda13f464f8049008e4a946be8d29102a22ec71084471c6613dc1f948bb88da2aca40ace0908362ac227ec46b08d211bc6f68cd3005a2054719843709fa22ec3588e4491774ab413f88bb1b4d13f6235846908de37b40168cd312b235f402988151c6610dc6948cff00ba13f240acded12b235f440a87d50d4a2fcc7048b6b1a2f064c0c7862d115e35d25f9c06116d7084c6d349599aee206c1888e0900c6107c042446f805a015c0258055254a35f464f8d2908de205604484291c1111be66987d70faa42d487c90f52416076c2e086031c66372c7248e0900c610a418284131c9e0cd428991be88d711a41af837104c215dc2b2895908de20541278b6b0096125c5f98d1708d6111c9544d17849e4a9a5f9c565009615dc24b88150096093c269846b88d62aca5b5c35f06e20984234895908de20541278bf31a2e34d423892b3191e015469784670aca) (q (ReplayFast.packedGroup 6 0x6440c981d31416083412582171b8a2f3c5e4802b07ca379420f870a9793018c5e48055083e37925e7cdc51a462fd40ed4bc9849602148fe87d70c0a42d46f281db1791282e04584070426014a18fca0b07e6196c203808b00a618c43518133192e38040318bdf06e20d9c18f8281179e367a18fc3f3080e022c029837106be0c7c109825a863f196c30387f50d0a0c7c87b4a0b811604cc43e8c9693c33784031849d093e37c467a865b0c621a8c13f8bcf1b2d04ce09989e117be12ec505497792ee332a5efc191032636e48608468941727845058ccb084a0fcc882861b0c4a28ce8578cd69417101c0458053026611b450583f30d66433c6f84a0b93c200bc045813308ce101c02983f306e206441af81932182096c3fa86b3098a36047068063220a17048fe49e18266119c203808b00a60fcc1b8819106be064c63d846d191e430412d87f517cd04ce1f984070116014c09990cf17cd266e1a082228fb332c43c38ca68267022c43e808b080e014c09987d9199525de24e8cd68fb3018c0c881930fb232fc8608469199202143eb909121fa1acc2e08cd7220a127c5ef8cb68fb3018c1f9860706e20d7c0ec803304b602143eb87d5212243e48f28cc90d66335c32d87f50d0a0c7c66191cd0c5a266c65b4133880e022c02983f30aee0dc41af8565005e1f640ec813304b625dc2488de10fea47846f8497794161f641af837103b2096c55983e506be0dc40ec825b0322064c4bb8901005525de1af837103b2096c1fd8ab08fb3022c203805307e615dc1b8835f0ada15942b987d904b635cc031802f0c0e47840428d810faa196c3fa90f90d0a43dc18f8bee8fb3282c017808b07e6101c0298577032215940c990c109222784109821d1b36370403080850fae1f543ec87e30d4a20c46ee8f6112ed278601780632206018c2bb808b0aca064c0c890c10922282c017840700a60fcc60f808523c21f5c3ec87e3106237744bbc21303a206440c989770cb618c43fa86a303ca078c133802b13c20a54506831d0ca228ca60fc02f183d25de2bb83710ada0d9c2b285730326063c1418976983f018c109821d1b264734316899b19e52fbe0318d06941702243ea90f90d4a1f5c1258241005e022c1f9840700a6181c5058bef23c2307c6c0865b0fea1a1487b831f1a0f359c8e6862d133633b218fc3e50c6206441af856506da15cc0c981d3222600ac1fd831f0ca5307e8f09091048200bc2bb81910ada15942b98193218212443fa8df121fa1704882849f2176266c1098daa97df092c1208577032215940c98d71218212443fa8b7f9c1a3d841098d9a9417022c203805300c601846cd82131ae11136017808280a715dc0c8818d0aca064c6678c9b1c3a3814017842507be018c6838bef049635e40e890c1092211346f48b7f14162834059802b00a6349489083f1a1221eec08783f097df333c64d8e1d1c0a341c0318425005e15dc0c8818d0aca064c6b48d7903a24304248844d1bd22dfc5f78a0d0056014c0f68d25183e044c6c2c08322120fc26b4cd0700c610940178193031e478404291fd1c6e1f5c2e087e31bba33ec4cd80fb04fe368a683c063084a00bc0c8819308da37a48608d7923fa170425d9104826710c40994d0384b61a2266dc5bf07b6071a639c15f03053006248868697cf1acc6514bd5810a44447b04bc980aa348a46bc061232a3d8218fc6e70d9e1d643c941339aee42248b7408b880e04cc045837106ce381418f84070266326c0458e37199e064c0c7842919c603ec67d47a9998636ac6cd8ce319e104ce045907b06e20d9c143819303220d7c099825b03a20794109802b255e241a32ac283255911a60178035199104ce045837106ce04cc18fd07b050d04ce04583f308d204cc32a831f0c0e4ab446b87a9255e2f223d4c35f06ce18d410b865307b61ea426b4bc99b5e2b2246bc655255a022c1f9846902660c7c46b8daf1791235e148818f051e2f9c5c8869701ce340a18fc3f308d215dc1b88367213e41ec143831f0dab1b54148828f155d1b5636a8aa8863f0dc41b38287082e0fcc234860706be0f1c60092af0c6a085c856865104260f6c16e8db911ae02243ed883f063e0ab45ea8787181b429c3424bd5882e36e404487d521f21f5c8488bd518e6448c6b64c01831e2b4c5ebca8f0ec72b3480d889d2046492c56c465587e611a4303819103261a1c2f385e900561d8c32a46d585262b1a32ac3f30d1215941af86d50f26181c34385dd08d204cc045837106ce2f5c1098283180219525e4cbc905263032600c417255a3002639ce111cae1ee46834c0181121f5c8488c011992448c66d4c019802448c6f88de123ae33d2600ce111cae475c6834bd787e61b540c981910c0e1a1c2f385e9005600b4234813317ae105c5ea8d6d1b0a0224884912297af0d7c36a83f308d2181c34386890aca1e4c2ee81330cab194c3d2865497ab235c04487d7216a478c6fa8d7719b51b560c9818f01e61b5246bccc71b8236f46b480630e1718148fe46d58e1615b41f981930322181c34385e70bd200ac2ee85e508d215942b986510daa1ccc31588d50a5a0bf4111805303d24a4438646d586e2022c1b3828707e6064c0c886070d0e179c2f4802b0bba11a42b6836d0ae6063c29586d50ec708740be80588dab1b54185822302da) (ReplayFast.packedGroup 6 0x16c03c807519fe327c704849f042638cc3109124982b1fa46698193009e12d42b2857703222706860848f22591fa63f48cff016227046d380790075270660a89c1084a327a60ac9c1193e018401787e919fe02143ea86a521f2063c704862d103e468420981f905ba354428982671ca127063f48cff016201c41f941338322064c09947e9896a15dc2b280b1092a0dc41af818d04c227047044425884a38222e5c1cb0fd21a940fc81f501d2172c09c87b49383127c4e04c018b4206aa5fcce251ec2367a5f7ce0d17cf35542a88daa97bf0e343c24bcb82861c7c6ad4bc9a0560f325c9c8230942127c70649c194fe2ad405d8b269063407454348238aee15b42b2857319f242ec24e8cf6902306340c781c6852b0f1c0e340fb8076204463e8079190e01dc640829501f6087464582e718f6208c64f824f06be0dc4130836d06ce0c2455640fb8076204463e80791046016c64f8c7b1926321c3168c8303be204c35280fa90470a5401d881118fa324c03c8c870c5a01dc640805b06e20d9c303883119460a0c1368823196218cc3ac8653082e3d847548f469063433c14ac03b102231f463d829504ce2e4a14acc7d00f2326c14a8228904732046438c930ada0d9c1b6857319560c4c29a852305de301a14acc7d00f2321c02d8c930c5a07e435b8c9f104242d49058c830c26003c14a824113810a5663e8079190e016c649862d03f2208c41882950d760f1c64b8cb1031a063c2de81c69727063c07b48e991d2045a408c8111925285e2508acc894f129c64d49c1868207c2408c03b1022321c03d8c810a3615b42b9852d18f60dc41af818f1382099c1378ca3138a098464f824f1726039c5fc49c58c721afa4e0c03b1022321c0ff803b00f6320428d856d0ae614b407c8ca309563052408c0df007607cc1b38371050218b463d809b00b6204425580f919452056214888c880f101c2a8c51b1c99101e018817d197103ee0c7808b83f2014e13380f68077014c04b83f300a6022c25b835f06e200ec12d81e508de079c0e8881501f619e42f7821b043e08440f1818d0ada0d9c1b68573031e05d40bd90a309fa0c242968a1312be26044ee89f5142e044c0a18d0a80770fcc029808b0076012410f84b70322064c27e904680770fcc029808b096e06440c9803b080e240448189c48077270401d805301160fcc25b80fb0aa22f2c2338d770496205c3f28ddd17912f2e2bb856d0aca15cc20d8d728aa306442b98193208e2ac402384070496428c2a88d0e9177010430288bb1aed2f26029808b07e612dc83d8cf5030205d40bd83f300a6022c25b857301f6428c20d8d1f09ee13f4029836706da08641848d47012a37046cd82e717c127061f98053011612dc6648cbf138233240c0817b198e1f1c65c49c18836332a07dc053012203ea27ec9c1086613f24e0cde1084e37a227ec41b1c0903ee0c8819301f617642ed802a81f70fcc029837103220d7c0c984fd0056179c4e0821f01f527060c9819109fa00ac2f383f30d0e064c0c884fd005611bc1f98053011612dc1b8835f06ce096c1088bc9138237846cb8bcb050637c4956826d179e33d25e4c37106ce2f247028da306e20d9c1418e37255a09b467d8bcf895627224e0c37106ce2f3c14192ad255e270420e8d8e979f11bc5e5c37106ce2f2683d82810d7d13f61f9837106be07442f480fa896f1844025844309f9022e029808b03a6271c1f984b70cb615dc2b2849106e206441af81930422096c048802b0bb21a1a4e2c091005522ee84490fc896f12dc45d8ccf12ef1ac466b48bb80a6022c25b821112ee27142bb8053011615940e989c7092212dc1af83710422096c4bb88bb156925de71286b11c3922ee4bb88bb1bc212746f84a0b8bb2179c34349c584961acc6c044b780a608640454407938a3322045d07b011502562bb856d0aca15cc665824b1ae5022e1af8371080e096c045805307e60d9c14084b7012a4abc18f870b0496282c905881b10be2f2462a915c979324044e34a0b99f609ac6d1470b9ace09ac676431f8cb6460a04ac4b706ce0dc4140870b06be101c12d80951332092c6b8409581160d9c1b882810e16014c2bb81910aca064c4e38491063e025401549c78322064c1f2804b005512de3858cca812b15dc2b2804b09222b2c56684b7012a2b22385c08b06e20d9c83d82810e16330c65b849f221d1c2e1b3837120f60a042bb870b06be101c12d808b00a615944e38bc90922282c5e5824b11752f2e6b3918719da18b424f809b04d646e25e4c36706e20a040c88193009611bc01585e9120a1a8c95749c78322064c20c8a0b009611bc01585e90d464abc4cc89c704963b62505cd6d19ea365c125849f04d62f2a32ac37106ce19524e2c24b1ad91c2e2f3835f06e2101c12d83f30bb215dc2b283e51801101e045805307e615dc1b8819106ce15940c981d121820124248846f00560c7c83d8281080e1c2c35f92ae8e1727144e4846d093e33d2203ccc3196e127c13589c8863f332c6f0846d124904ce0e88049005503ee12d8686811741ec6cf8ccd00a60dc40c8835f06ce064c1408cf904d6241c482802b0092096c106824b1551014e1b883670326063c04581331c020c7c71280530506367c07d826d19f212ac5664053811604cc64b8e0100c62f7c666840700a6))))) (q (q (q (ReplayFast.packedGroup 6 0x18842158cbd02020222458c621085600ec02d804706e20d9c1408c05005e32dc66188b104f2209c66b886b0cb6104c045851919bd30161b38371050200ec215805b008e15dc2b685650ae602143ea86a5180a33c47b090bb1eaa46b46844c05885600ec02d80850faa43e4352836706e20a043dc842b008e3d743d4865b0d463d547324bf38bee43f2487c03b00b6333c67d802f085202143ea86a5121e353403d8da3138318b4457490f99f6333c01d807f026e01f4023842919c638dc424c6390cb60fc60ff86a2812b00ec02d804706e20d9c6dc87bb010a1f5c85a809507e207fc14040959c0a025444d8d7087e300ec03f8227040e016c6dc80470f7602143ea90f910920fc43158c0512ed212601d807f044e081c03d805b1b72011c3dd80850faa43e43eb90b5003a35e46678cfb1a9a35dc8fe8ce3114637a43018e371c7e33ac71d47bba22a10a4702843d086e38046f08d751b1d18ae67687b91b0112a6255910487e7368c3588daa87e31afc0234277a1421e120cbc485216d04ce00780450075041e244912c811718dc35140478266022c7108277193e38242238e330c42065c6f681071afa181420b804710b2424487c88b51e8e45346a8874f02f2372a023c1330116388413b8c9f1c12111c71981971bda041c6be86050082105c0c8818d07ea1f4c2768d29008e04d40bf82ad1b961d3c85c42779c12018c0cb8ded020e35f40208133082e15b42b982770a5a021c099807f032e113c7048ded082e1f5c3ea909121f2448c1828e490c56393a13bce0900c6065c6f681071afa18140208133082e05bc694813d8fa644245d24107820e003c02783f2820f065c6f68133082e022c71081071c66111c64f8e09006a018c10980871b4e1f545f986a51a2d041e0998107012e327a083ce0900c618840cb8ded006a17dc099841704ee02c40839201220a1f5418884ab0d4a43e445c8e451cbe190c289873d115e369c1f9807b1aa2436c45180bc820f02c4099819700c618846f6803507ba105c0458c77030a33fc042910500761f5c3ea807700f21a9487c8d511b4e397c35891590a42165c09e810684ef018c0cb8ded006a04cc20b818d0326063c669827719fe035483d846700f243f407b8da710b20b2e13389c084ef065c6f68133082e022c63b818500c600d404291050fae1f5425484a5212243e48fa8e5e832f022c710819707e2334a0cbc08b1c4204cc2218c9f121e34a41658d7d03260644860802f1c12018c1ef84411c66188420b8c77030a06340c780870fae1f5435290f91cbe3d1c20885970a2a354403b807b19fe369c04d84a50396207c0fc87bb053609dc13880e714de065c424490f859635f402b808b1c4204cc2218c9f005e382403184411c66105c0c8818d010e0c4445c88bd1c92172e2828d348597022c71081330886327c01785cb1a5201540458e210266110c64f802f088238cc2fc8e090596392445fc74911990b2e2e58d29011638840998443193e110471985f91c1206440c68505026a0b2c6e5874f1199172e0458e210266110c64f84411c6617e470480630c42105c63b8185174a23343ea87490e9e1d0c87c8e491b96393c72f8f470a260abc8ab8da6826704cc48785cb19fe01c460f47e98c060aec8b345cb921e04cc2e58d5100e6307a2e5c7e91bda04cc007808b1c42172c63d8c9f006600bc6be8cd30c3222fa2e5c133011a327c0458e210fd237b41f88cd3013631546d3813300b609ac2e54c7b98aa382409b8da70ada0d9c1b68573030214b46e583090a360b9c57d45cb8b9647ba62ac90f026601d460fce090852327a487c133183e38241ef807b1aa201e467f890f193e1fa46f6805b011638840c783f119a600bc900809b152e246c3eb82030f7604e45794c1f921e327c3f48ded0266022c71083f119a600bc60f49c18d4a07e2487c1330ada15cc0398e091aa214b448747e98266270403a8c9f006a38243f4805b001e0dc41af818d032602143eb9091216a31542e0862121fa38cc23382131afa097487a80db2549315609989c11c121fa403a8c9f006a016c04287d521f201ec7a38d5093831fa409989c1193e00d460fcda7193e38245f9c05b0c5a15446a8807719fe456c45749c19b4e1fa409983710ada0d9c2b9807100e633fc1408e091aa214b4135851b18211fa620d8e0882670fcc0998e0887e30144243912c82670fc4719808b1c4221042438ded083a022c7108841090e37b423383f11c660dc41af818d0ada15cc0c987e9193e0114069817504ba35442968bf302651fa62fb80350fd243f2420c37106be06340c980d501b2013c12e47e9806a018c42043f1811638840c8818d0326063c4e087e91c12327c1ef806307e640246f6841f006a41ec67f84d308ce246c042904714f62a5c3eb804d01c60fc46944c15809a034a4e0c08b1c421fa464f8e09007640246f6841f16311fa61b8835f031a064c10f803b04ba011406944258c0a010420cd10b21e9022e04587e919a612d41b8835f04ba15dc0c68565032603640698051091d022e3f48cd3096a15dc0c885650326013c4e08e090832369c1b88367011633fc24f8281221d022e0388c9f0832369c704862d00b610940c780890faa1a9404544258842382220cc191032630542128c9f00ea43046f684191c1110962128c15982a) (ReplayFast.packedGroup 6 0xb4c295830b026a05b43d4913f04ce0b2c48687bb1a8e350c69d8d5b1a7e106c8d147bb8f760b9c1778dd88f77366c6cb8d931b66344c210885a8f5344b40238193031a034c33c89a902891dd60ba852e8c5737846f28d971d4233d22cbc18d0326035423380d30482165c2fb84ef1e21165e35d8de4899f01bc26744ef808213ba234c06f04f10fc664785f7008e12240c6810701b200b4026804f048231fc6418095233e206c85a84fb10be22d465386430c1e1cf4658878707e11096316806f0d4a447c0fc43f1808218148f283f508ce13b48bd42cb9b3e08347168dc51a963804714862921cd05160a285770ada15942b98dab1be2389470691d121750516957837106ce0a0c16540958082181487a4053808e051404a80531b5e12a443e42cb831e03dc5668b93104612ac7004095808e014c0a28425012a0b2c234803b00b602143ea86a507e201e46cd8f61219e38321f8c56d059615942bb8573008e014c0a28425095237842348ccb012a00ec02d80850fae42d46bb8d730faa1a941f88b7e88d3041c0234425859638041658053008e433c3598e0c85970514029804700c6109401780950596333404487d521f22e0466f86330d6628ca165c047028a1094019803508d20b2c6b64469808e051421ec18d032609640694095806600d40c68193095211a46b68489012910960a280470b2e041c212859700c60514029843d04261ea404287d521f218ac3ba882317261ee4712477580c602143eb9091008e06340c991050eea189412080db08ce12348f28df08f53063c32ac079225110f61b88367031e0a0c07b8655220a208c5c9843d1b3d10962cb804700a6181c32d86310f521a0c34284670912123412082591092011c24684890c62196c3518267084a07fc3dd4425808e12340318085084a1f546cb86a521652126031807f1ce635b404287d70faa424435290fd0b82441424f86a319da099c13f90b31acd1ea602381450f52165a3ddc063010a1f5c85a804721ea10942e08de513c244123d4c18d0326035434080d28b2f011c02990cf0b2d0fc6318865b06e20d9c87986310cb60fc401d459780c602143ea90f90d4a00ec02987a90b2e01ec3dd85c10c4a335c8fe82130c551eee03180850faa43e488284130f76146c6aa47bb8956146c67447a980c602143ea90f90d4a00ec03c80770caa104c3d48f610a3634ea3d4c03b00f201dc5f346558c4a18b46d545978f524abc85944efa1fa422487a44a988822daa0a2c00f0076013c0268051005a014c25484ef0b2e195410b814500c62124458890f010e1eec3ea90f90c55243e6f891d519e922c6007803b009a00b469691d519cd21266e791d519e51eee8858100828b378468f8d71028a37023bac7d70faa42d487c84110b82189487a8d808cab003c83d4597801e00ec0288dae89df014c2548635215e011a254c4ef008e014c867800f007601446cb8d9b083e00b46d586550c4a12a467844ef801e00ec0288053008e07cc0308daf219e195495784ef0faa1a947b081f90c5a3832277c02d010d133e316915e887b01840f980850faa1a9487c8f6117f2473470644078d06033c34241458c0a0512080c605236d014e080843f0202014c02384170fba10d46f443f383a2013c01541018202014c023818d032638141f98d7904b2013c06943f380c60fcc6f48407009a34943028063027b00d409e440787e637a43028035031a064c04284250fae090484891fb01b50fce0238051059712348964185831e44a2080c0530202061401680350d76101c02341858d760b2c0588047031a064c21e8063010a1f5c84883f301b609640c2840687e7119c5f983f2887b011c0838e008597011c32d800f099e0b2c233843d21222fcc35d83f2899f013c028800f016215dc2b685650ae6090421e9091216a226c6b981851ad910f68908193031e018c030805d099d0b2e027804d00a202c416587d701110b2e02390b50596346c6b685f903c21a1c15d860f1be90b2e8488047030a347c1ab8e110c1e1a1a0c2c5f707ba06140318621010a44143ea90f9082610f43ba877718ea0724454410180a60b2c6c780b1008e06140c6819300c6188488280850fae1f5484890b521f2104c3588c7909de10f46f88101091a226c12080da887b165c2fb86bb087a43f2277cc790b2e02c40c28051009e37c46c085f723ca1aec21ec45723e9101e89683f3891212346f242cb808e00b401a80330d6204060c681931be23604246809584b2036a029c03b012a01e402983f30076025403c8053008e04041658407005e25da203c03b00b602143ea86a522d609b401d807900ee2fba165c03b00b6333c6d18e37005e2f52029c04700a604063dd8429087a3812029c095008e196c01d807700f2016c08080531996366c6a3802f010a1f54352916b22d2099c0458e1480a700ec02d809500f201dc023865b020218840298cbd198613bc2038cc680a7063c01780850faa1a9487c8c051a76014c8b541019c0a333c6d18d4d005e18b445280851c7e1f54165808a812b02540808e0519ee332c023843d24021f543528f5d1b3600ec4248d8e887b10f47008417086e065c6f041018076016c487842b0c4222c403d8101005e021488287d521f2307c03d8c0519d1307e01d807b008e12ac60288491aa930163108f468203)) (q (ReplayFast.packedGroup 6 0x157c2b784969a7704ac1508d3a9a970eac6a54d6da4d640cc6004d698f0a419c5bf4d678aba49026adc8db0ffa0e5c42d8b7f0f0a0dac9074d55824633c26a8c77d046e0dda6a6c39703de1bec1694d4b91b223946a3c7eb199905560aa8f4a9a8718fc1144cf181a233c269fc1ef0df60b5a69dc14f245934d6368871189be1c42696c0b1218934a60c882a12075347e1c68d1f207133fe0778cfe9a4b07b409382d69a4704b49444d1fa0ce470a68dc3f92521345e38382d499cf16046734d1387324502687c1370305342e32d825c85870e5c1b582c304b534262e991b484770dac1ae83710475341e1b5835d05a533fe076802a99f719443b74cf985461b3a4d8c9af136217ba67bc2a1005533d61cb903b20b60a8c2f74cf38b020fe4655850699e316240d1423ba0b608ec1bb4ced83c6089a675c2a306ed320664082d899d3114403891388d931b242f74ce787f2123a671c1e318f1337e09881a299b71bf46434cd783fa025c1144cd3846e476a667c3a5209d33363e883cc9997470c08686d10a1933262cd81aa998f0ea40d54cbf8b1232fa661c39d01a2098265fc39d01a205f40d14cbd873a034482c4cb987820dda65bc1431963166c0d44cab8ade123a653c397026203440d14ca38cda1e1264fc12b0a19322e14f81570619321e1fc850c990717bc392820b061532061b5826298ff0b0c13147258e4a1ca42f74c7d853e3d4263dc1e3045531e6119825c881f00f42074c778ee63d621f9c41d07e50d9e01e836698eb0e0494b4c5588523d521aac38306a9307e30290b8980b10cc76144b18dfa12c23fac6150fe92fe61da924482db17d40b641458c060512144c08d05112fbe26f927697cf12e492d4bcb8b4248525dcc399244d1f4e1cb9222893310fc24c41db807a076a3bbc041233d00fe01f87d280cf019c7b146598eee1962118c1cd04611ede0e687b68f7f07343df47ef87c21fba22ec3e108b92e4e1c492a290db168443648238762208a27ec39b09f92dfe1c6819e96d701048f24b6980de42ca448c6071121228e21a912286af00fc1ab406d80da228a519c7431f4d11be309846e84f3185413c4a15872a49a24f0c58b250527162228a1492ef0edc814902312ed26a692590d3203525de2d0886d03521c4c09b852e921f47e494348e9898e16ba466d0b70fba096a097c12f034512c614f8131096122c62d088d92052408c0d5887d84de49aa436c3b70f39216e1c687fd11b640e490f91c290930e6c095870305a920a60fe9146904716648bf47f58802162494547eb8b4240a481181a905d61e723ecc6fd0a151eee04d803711d11ea62ca87730b5e3d6444e868f2052429406f81aa8e17434c3ce46bf877e3a62315c55d0ace187e37e92328b2f055c1e0830889fb1bdc3c844f186d60d6c0f1825c89df0a0c14380a32435129e1cb834303c647c4911448b870247a223ec6810f2911be027825903e110f623e848b0af10fce01a85f70c42021c46687d70faa424487c83f50a76397a1f8c0330bf223321b3c4f90576045a18fc06122d509e602a8eda83ef06440c983f2830b183c8bd416d8c3e1cfc321414585760782083c3f908a503ee3a4864280e71bd43c9405b890a1a0a029c05300e6324c0b6807300a6041c64b805b18fa03ec02381910ada15cc0c9818f093e10847508c8703a6084c6418185191e0f94028802b00f63204296851b1772080c0ff81450fd5061664b84210ada15cc1f5844b042e322c3e38c7f02de320429684f082db01cc02984a7020f014c0398c9300a601cc0b68c9b008e03ec2138621020e01441f8416d808e016c1b8836702da0a1c32d828100a601cc07d84890c0e084c80487f50d06320c6478c930482010420d919f09ea1f620b6c16d00b6014c0398047030a09e431a82130d7e085c64580fb2012323c64181d318fa06440c98ca304de07dc649841b13921f1c015804d18fd09e60298073193636240c289c5008d0616029807300b631f40238c8704d6019c64990b3104e21ac0c28c9b084e09e45c08ca3235a32aa0c2c05300e6011c02d8c7d190e019c64980fb2012323c20d8279063e328a0b6c07300a603ec023800f020d0516133826f04d6328c4e28c8680b7014c03980fb008e0514007810700a601cc0a28c9300ee320403c8c870c5a016c0238c97084243bc8d088a5194621b465588290c6e42cc13386be828b014c039818501f504ce0998e01085a3782099c41b08423792039c133008e051401d8107225a1234039821909dd01ce0a2803b031e44a40a2803b0266011c21e819306e206441b3828100e61c2c4828b6880e701cc20b80470266051401d8107225a12342cb4145811e01ce039808d007501ce09980470ada15cc083843d0fba05b4237807500e201cc296809f0b2e13f431881448b2f064c0c680d3048244b423382cb0c5505b602381330fba041c0b684efa25a011c0c9818d01a60904233843d09fa165c6bc8de905971814277416d811a011c0998107225a064c0c680d30cfe194c110821903220b2c01587a90eb2063c0c885730ada14ac1b3836d061605b40c788fd126e24445e5894e8f530d7c0c6856d06ce15940c78cda85970d7c0c6856d06ce15940c78cdb008e064c0c680d3225a19fc329873d0fba10f40c8835f0ada0d9c2b2836d0ae6063c3af87590a0e) (q (ReplayFast.packedGroup 6 0x16145f740a981520c02959c07b2159369e1a18da681eb004407a52b18022003c07946c9a0921b242bc52af85560dda3c8c67d0de61e4290dc2252436088a956c6cb05550bce14c83af05e54aae2c18506a2ff05448bf52a98dfa4772678c39d19e104be2c2839d019604ba953c38523a905361d8814c8a07140c1e4516f877e45ba199c39507720cca952c299057d4a8e1ca8072a52f14740d45287854a4a1a945c3810f094a2611783830f913b6e2e986131db54a1e19b8828a50708643b64d79877e07f41db85a1105235e418551f1a0ee196c8f84f2b9ff23cac7fe447d873e11f293fc1e524891b9e1cf86e70f2540ae8159140a4e70e7c1bb526983fa0cd42cb5267866e0c2a8aed15d207146fe2c08497237e125292fc25b0cb6184c34142bf870a0afc8ad525d804600740785253815611928dfc3f909ad143e1c891be88ff16042bc847f0a1d4046332825e875b0eb480846c78d8e1c22922c0cf04b5490636684e7055545ae1dd839122d548ce38b86e0a4630a9c185522783fa0efc6ec522383fa0efc83950438756410a274c4e90d9d487e903879ea437025c329521985561b2c3b552158bc617a434f52138042004c06a4d6da052408c6b641078ca2041a3d0c37b23dd05362cc87a0829305340048148a41f1bd482a5191a072470c0869190a41b456c833924ca40f0e34903520b83ca0244115520791d623cc666c80b199948060e881d304490cce3d2833307b501ce2c18072a3f71e948dd42bf82260afa8fac1e5019e097a8f9c04501a947c62e986a0a3df0eac8f4c31d0799479e42790232451475638b91d4a3cb169c8b8428ba052408c600926b01be0a2a8f0c0970305476e20b84d6a373161c8dc51d78dea1da2145c68f051547561d88319053206242d0886d1796499447680df045a20e49188280a3a31b0c39951cd877646fe1a383daa3770d241ed51b98cf61bcc3c74f458b0e1e543c986750cf63d128dbc3b9236b0cbc1ed51ad8dea1e3a07ac00f01e93af61e08ebc90070a6440192a29e1707f478551a18ca208a28cfc3bf03fa0cbc8cf880f11e221b493587130d1e49ca8cfc32f076e168460081a92307037c09b91830d7d4646368902ea30f0a0c19a918386d620a2405c38d101545fe1528828a2f7090c4214c0d8c1e30328bbc209050145be81490231aea0dac6b6516b8466419447588091ad9459e306825e8d5b1ab43c240498092060a8afd0391e86457615d91c2a2b70e140899038a2b3044c92e514590a245061d283cca0cb0e343fe88db20c935b61db8d6c996f0ebc65b506596fe41943c2513fa3fe48f2892c3b12455448e319873aa2431ff481c480b8ffa236c81c82b923850bce0a1859b05e6202c0d451158c121c22887c0b109251ffe1dd83da857f1ffc15f46f98df217ba3c0c38d0f022dfa885c023002a0352884c3e907ca141a76cc04f009a0b42372c6930b3a1c5481187988dc33b6442745c38dca170c3705105875648aa87bc6390d3d364e1a08d92a1e7009400b80d2a1db0ec43f587faa1cf16841db81a8a1a70e6c38185830f2d43461db87ea98030edc60050bf8b02125c2b7850ea177105c5b550b98472031c78950b38c1a182416b50a7875616741e6901f22d9428634780df050942262f285dd0e6d41ee26f906d87f2428a823c60f0d09410e6c0879ea06707540e982829f4f49ac1db85a124251956143865505053dd630986849ecb08041424c838d1e1e623d0c71f0f411bae14f86fb0dd6320a7b1c77d22ed38de26f858107f2141a0b3d0231c6e1dcc1d781892052408c60082ed01be210c116828682c3059c0b0802a9b270a7c6c942ed8762168443682ed035133ae3bd8cea9eb3013402782d69b3f160485f4d238b120e646914a2f8d8641b4383412d873204b46cf4a2d945a28bc0154f4b8dfa16147a54f5591b21e126bac5a1076e40a48118d749ea30b4430b82d499730a7c65c4f4b826240ba788c8f10f413b6e112822b00ea42b276cd02310d9366e0938d9a9da340d48e14ec38b02123a75ec5a702d206ca750c63b0e651e0640287809d33061c4014e738aba1422732c1e32501395e06292190055394682683cc9c9f0dfc0cf475189f21d42726c59d23e539260388075050139160ad92528f370eb43cd4dcf872e07b46e74e3f8bc24aaa6f8c39703da37c271dc6390d4135e638981371af138de347926a9c670e3481c4cf989ca1c8c3758cf89c5b1d7c3d54e2982ea14c26aac3971aa935de1db85a11aee49aa712c3b124bd388620e8e849bb30edc6ec4e15853e0c226fac0b11be935a61c68d688f0323943c04e11a046208a706c70705a538260dd80f6994f16146534e058c661cca700c4eb0af137e62cd83b71046050c6bb4df58f9e2dfa6adc38d1ab537c6022825a9bb308cc140907301be1a3c6ec8c009bdb082c1414de98456089403a913c9bb340949354dd389ea3e326e7c0cb04b5337e2c28cde86271c4c09b83129b9701ec2984dbd853e353477a877b1b79371608691ec9b830e04829479b8e2e1e6a6dec29f1dea0efc3be8c829b731bf46d9c12b05ad36ae0f1825e9b4f1bec0f582d69b4715bc2964d9f83d20b426cdc1e905ad365e3818c869b2707f42cb4d8f8b3a48326c4c1fd0615360666688f29afb05742984d7990da35de81281a89aeb21b475e81a89ae3) (ReplayFast.packedGroup 6 0x10a477f400b8b860c943b88381051a02fc061818b0016210c08b87fb20710d9e2148eb685b739ec20b8405216e00b45d291e310360c4416d42f588523dda16dc02d00c2020214dc7590eaa39ec39e864d00ce001c804875d0c663a3473c8e69096a105c39e8223032e140485b8e9b09da119c241824f000a39bc0b78e6d231640bc15c84e100120b7439d4149806e093c3f190bd022e002c05f4009a1ca207a002c06f0a3622241738821104a1f8c16d883f216205240a583230a9a00146ee8c4c800f402420b821904262e9473d800900aa10142548467053600cc8f1881710361f941888bd300663adc1258006853739a474d81df049600e440b88dd0fca0b746ee8e6b1ebe1abc74e4009911e00247368e69006e051446e8819053646c2004c0330012478a14dc3a5103223243f988130c0607cc3898009195e32cc7368e69079613e41b3824b0dc6002c07f829b0b9e39bc17a913b106e099c3db87c88013206c18888190fe640cc77f83670012103a73dce9f08523fa246bcf7711ae3f9a73ace75085210ec7ed4e759d2a10847464ba59cea10a47ab408381063f6c2168fb2911f0ad415b8f0690c33fa47bb92d91e411dde21a8fb28913106c2148e828107108499840678912020c3ae87590c9a019c025877680cf105c8de840500ce1dde73d84291f25019e10f82191f263d0c7b5842100de18b47cd84b7201211e47d18eaf03be204c35281f900ce099c76f91bf037a03da244c75d0eb2122473d87770eb21d7404184891cf63e4c32687551f5211145d2873d04323dac31687c089131d643ae808310c23c6c7c987551f52193439e8651174a12248c0888e974b13b427c91bd00aa3bda430c75d0eb23e4c3ac875d00c62e944308f6a974b020c3ae87550eb23ea432882131e86180c01991fd1d5e40243ee8f9b0d723e8a430c75d0eb221843ea86a521f2374c289862d0eba1d64033881f16d23bb476f486180c62e940b78ef68913146c2a740838eb21d747c687551f52122473d88a310c21f7c01a93370106018c7c94dd38c5a446a3bbc1751e3512263ac875d09123e6c99b87551f523e3431987771f46087c7a1804122ea216410c8f6b1ba63e948778f929ba7196c2128f928eef1d643ae84890d723e6a244d3370eb21d543ae8dd31f1a087c7a18777048209341258fa31d5e122434489e101b14cde3ae8759266b3e4c20d8f8ca6673e3c20d8f88a6633efc20d8fdaa65f1b8c2e491a6a65b093404a5119a23207826e9cdd31f5136066c0924ea597164c965924ea65715ec28353299eee106c7b845618ade158428353278b464882992c57b0a0e4c8e2b385bea5ef164c97b53218b02141a98fc4c9162d4c761068ffd056e3e6a98dc38f25e60f6a98cc57d231e16fa7a4cf5708363d2298bc7a70f254a662bd902ea38b4a64341877d2389477614f832b23b94c5637b92f8a5471e949515313852629c2988c3b7245147a61bd91e8a26f1dcc117913717f149de1c29038a4cb0d3467d4d978256365a8bfc58524ed0fce03183f2a06700cc5e94791873e1e426cdc33522fd363e1a08d9a89d30ed46c744b1873212c20a2c03d02890aa615484e886e30dc4029866506be0982157c03d055d1ea61db87a889df40cc2774e5187624992601c3b1180522c61bf8e50874f0e9c458530fa3f20b42986c38b20a54c2e1c4819ea353057c8d453098e761daa983d305143214dc5094db9868a36e2982c53d0a862912728ce51033d1fe608d87f8978b164c2ca858f17894c0e2c98595154d2266833889891a30ea44685301913e16ba5d7c019001e034a403c8070b5d1c165d785371759014628585090e0a014420252ff847a198a5dfcbbf08054bf62b785610a154bee1c49038a5f30e6c3cb52cba59623c297bc70b0b5d4bd62c9924ea5e70d8c1ac82d29eb307447ac52f18b161e5a66fc3ab18ed138e1cc8cde823f138c08f512b854644aa65cc18f19714bbe12c9280a13b0fa42f585e10e6614aa7acc1d504b9035e7ac80d68ff3139c84e41478ff2051a976c95f0a9225b2975c15f1c294ba6126824b1d7544d6304860d05a5320630591bc98a31c5c38f8c5098e344d417a4c6f95822b641468b14977f015c6404bbd977e14fc2a28bbc977f2efc29b8bc298db31bc29f854518d931be638853718dd4b9e1cd87010f2d4b962c3848e9c030a841b782a31c014b8e2c4848ea5bf074496f405983d201623e1c53d0a7e1f0a08fc2a1023d4276150909ca5c31c14169512b8de244aa96fc1d304454b763fe8b92a5b7184420042d986c60d6416c4ef382fe05e47794807900e06a296cc2e711b94b5e0d6818299030e5c028805519014b560ac852ca5a701dc03c8e14a5a32b2c1468ab2a59f32dc57852cd8732063467bd05b19ee0dda965c8810b5d4a7694e8b450a922c6a964c5ab20ba14fc2a28b409c1b07440eb8e0ca58f01dc03881829337078c4cd4e0d8bda176c70652c589160e048274c4d8b2a0ea4624c5af100e06aa622cc45189a150c62452c3874a0bc268bcb8f06362e52622c5490a8a311237cc2d50d863d4468b46e98dd21be28d6c583235940461c687fd11b62dfc3c280b120210afe36e82bea5832fe48308ca2a57f41843c252bd82b6082418742f786ee0bdc14052bb820a0dda95cc1250345444618f911109314ade30b870897df)))) (q (q (ReplayFast.packedGroup 6 0xda4347826d099e0a0c430c69313a9205e07e8d42902b1a7c65245518e7a43a2177c437239107e61b78369061203f42b5857103a208a430681f90aa2191c318853505de32b46ed8db51aba205470b42ef86d20dbc18482ef102e20f61b983690506367470782e91079205e1b983690506205c69e8dad05d6148c41d86951885205e17488171aae20f6136883b9812301c38a8c0a902f0ba4291874718810bbe1b9836905060dbc1848d951a82370c6e882ef0a46205a41bcdff083e32d22a8c1d106de0da418480fd045218340fc877d0ef6173c2a885ee8e4328244fd8715140515461b783690612206441b86510e4232346ca8d411b8615446df47218ad615c429a87211a7a36746da851905d627ea390c8190ad615c429a883b0e42357241dc2e7141227ec5018715195a385c6fd8551806a154241bc56b0ae214d41b78369061227d450c8a250e3e376c6da82e71ab920663bb8c910852378a3bbc41b086a32520fcc77d0ef615ac319873b253617ba07ec211043603f40fc81750eee0dbc1b483090ef615ac2b8852d0e7618dc21386e286af36546e883571ec11dde0ba81f901fa086c108821f0ad615c429a877706de0da4184841708d2109c2808dc31b3a352470b87e505ce14748aa8c411a4214143b5481784da301a3a2cddf0e8a399a3f2c7430e9e376a3f1c6b11c4d108e3f18423085e378a3f1ce03083a379a234c4270866378a0fcc175043e08446d2821b1b92353c703862d02f61ef469340fd843e084410d81f901fa1a946e48da508d205d46a744698efa01ac8d382e71ec2186c0fa911f1c7107e607e86a5043608443be836906de05d418484690c4607e43bd856b0ae235043908d5d1a9214b4037873b1ec218dc6ab4721a34635220fcc06b234e45a40fc8f611ba2376c133808a88d308440ba80fd21f234f43bb8f471b390d5e6e1806f1b2903f6459821b0422087c07e8dc91b4a381c8d1821f0422086c45980fd1b4a381c316806f1c821c840fc882710d6374c28984690c6e173c1ab8dea88d33694316806f03f2209c4358dd306e60da41418e3908d233f407b81ad0a36353a1abc8590ef60da41b787310e760c2472187531c7a0d5c0b88d268e43087c72082111b4a1df4133826d011638e22e7c77d0ef607441f286190bdd171e3588e4681fb1df42e785c70fc603f439086370d3d03f63f280fd1bc51f9607e877d0d3e18dc8d18dfa8fc71de46e18dbf064a1cf435d8dc71bbe16f43d547778c42188c6ce47219b3a36646da87450649171e3be877b03a20f9430c85ef0c6e171c35b8da9096e17ce35d8da08b8f171c35b86bb0be6468c70584b71c0517ce05e84b71c5d171e6ed89590be61aec2e346e38d62383a2e7c6b11ba236b435b8e4701fa37cc25b85c98d76389a2e3cdcd096e371a267c26d099d170e2e186b11a09170e87c86a51eba36b43dc8d9c8b8317dc2fa8df68a9b140426692088a530e5498b4489849a43d2241c6152531103e0898b1a8797131c336827686cf19c43378b30864b17dc20e914c864313d430086e285eb1464314872085c7188c32142df8eaa452a16dc5a1076a437c34e829b901e3c42128c69518ed07c61c5866f04ed07762ca8c48833b165413b4149873615fc92b40398ffa236c0ce91c280130c6c8a040058eb20014004803904324ca201cc759000a12243bb8e8c80131cf43ac875500ce001401c8fcd1f66122410f8f49056e05d400482e71e3900e63ac875500ce001420b84350836020c7468fe9043e180427a8f490082478c40d885f07ee119c269400b856e001a002c759000a002c01c84211cea08647bb40399ef6086473a400b800a105c033864d0eba1d543ac8e750096087c8de800b263a3ff4276873d000e05d4793400b800a1d6473a864d043e019c3aa873d0842105c7ab8fe9056e180c00588130d4a39d402591bd09da206446486e30b92469c0ba8f20801707748e7824d1d6e1f747f2400785ce0c8441d80070d4a171a003c83d1076231c352932e800b4024033864d0eaa1d6439e80070292087c25b80051d823adc7558ebf1d5a0adc301824d03ba204c352888902ea3a92002c64d082e052402591bd201212dc10f825f0e7a1d643aa8067000e00147c28f3b056e092c6dc8aaa800b193420b8149009646f427689c508ce12dc10f84b500ce1d6439e8005007207c2002c64d082e052402591bd09da271423384b70e7a1d643aa8067000e12d414d800b1fd2403c128800502ea3cc2005c4ed0e7a0adc8f18819107e23243f988170fca204c352800b02ea2182005c06f00150a6e3268417009646f427689c508ce12dc10f84b500ce1d6439e81f19eae3d9c127800502ea3c520a4c73d0eb21d543268067000e402414d82f500c20d9c017919505361d6480483670e7a1d543268067000e0bd403081f102920b7440f91a503ea189c13380f91fcd07c601782f500c239ec20b8501174a062e5fa91e282930a6c3ac900906ce00bc39e87550c9a019c00382f505b6121423c846700c239ec31984ed07fe052404087d70fb61f8c85e90b5118e20fc8f18ba500160ab40f883710852018470d88d709fe41ac39d80f90a52099c79082e703e9002e00581f90b821724371400b86420b8c16f82690015052627687590eaa39ec033818b005e01842148fe501020ae40a487d68317) (ReplayFast.packedGroup 6 0x32743be86b121ee329202dc4290b8a016c04282130206173c31d8e410efa1dec1f28619222638e410282010c36397c3dc806d0a2633f47298d4e8207018c02d8085042637ac01a80870faa43e43eb90910206228c1828e3d1c821d4c72141038faa43e408183051c8107e63be90f682071df43bd863b01f61ccc28981fd1cbe18943548e3880b702143be877b0c4210ac08183e50c32444c0fc8ff70e9e1df43bc918d0d761ac4713805b1c8d07e604281030efa1dec30c83e52226083c3588dd082070fcc0818df70c2e02143bd86b71bde1ac46f981cb9c7e3b4a0cbc77b0c760c1c39d410388561884042820f07e636fc8fb874a81f71dec045c63b0e61021607e8103010a32240458d9907e63672045c0851b3a021408185f3010a07e408180fd191210ac2e7861b06e60da4045802f0062331468a848704f236c445e88b321f2397c1828f470a2636d469e863705fa0a0c72985c28117021408180fd1912173c62a8db50c6e1ac46d6408583f20d3407e8103010a022c45986a501f60b7487c8c9500de109c5c08dd3233a32b207dc81f1929022e07e80850206022c64886190efa1de435d86b71932016c650408b81fa07e40428103011632a407d8325192903ee39e873f195a32d43bd87790d6232943d6832f20c5022e081862303f21dec3bc82c90aa24ada042c10303f202144109091032e03ec08180850d4a22cc045842b032e1adc413831100c211343be87790b82072c0b68cdd05de392a0e5c103010a1a94459808b0856453439e806103f21ac435b8827062211344358dd30a26072c1ee87350c6e0ca42e3846f19b10f763be8779017a3384177c2591ee9072e3be869f06ae39720cbc1f90206021441383110d4a22cc045842b032e018422686b7117a3374313846f1c95065e30c877b0ef20b2438792b70a0a1d840cb408b810a1a94459882706222084848810303f2022c0e54197893234da045c08b01f61704030819705de1d246fb4197887e0b8a07dc77b0ef20b2430b870f256e13b43b08dff0bee10dc34c408b8ef61de407d8197011503ee3bd877901f6065e16492b70ec2386a07dc62304d2065c709841701f509a635b8e0a83971aec7014085820610fc042408b8bea384a042c10303f21dec3bc8415010a0b2495b87611bfe00d42e4408580c207e40818415039622e418882ef00c207e4081841511720c447b0831f04ce022c8b48d4502e602140188d1c811737cc3be808b1bf5072e2e080611ec2188c8d282dd063e099c35b86430e7a17340b685d1006a0f7418f829104d201847b08623234a072c45587d7062242445f984590d3117463bd8dfb20c637ca2e6c0f91cb111663bc86dd0db21b4c2e884590cb223ac3cd8c53067630aa2e4c5f70ef61de416486170e1e4adc276873d07ea41f4171441580c2040c7b084150b9a1722313c6190efa1de416481e31c963374246868a8b9b189c08144158206188c7ae80611ec2105445988b9062211342e68627863e099c07c45cda1f2341466c80a31c1e438c7a380771aad10560308f610b9e186408181f9043a03f43be877b0ef21adc20a86371c8e383c242868b117a33b472c8757256d10562e7831f04ce03e431e410383f2087407e81d1193a369439087f1082a17341f280570b9e186c31b8e071c8222946a788d7104e22bc67e810300c2189c7208f371c0d189e3be877b0c6e418c35482dd0c4d17360fc821d1bd61fc439080fd193a0d0401a8da500c21dec3bc92b70b9a38f2313c26703e910563f881f9043a03f464e8da500c238e47b08827062210548e48dea882b36940308e391ec2209c188844d19a2013c435862703a20f94703911d09563d1c67e8d4f0206105240bc6b31c71040e03b802f006233440818d268fe307e410e8e07043a03f42148c9c8e430d340fc44159b4a01845ea8e3883f303f40fc822886af1dec39887330a260b7440a41f9882a0d5c2b5836906de15c40fc86470c661924318830b0e4214ac1b083690fe20f6c40b883b187630dc41ec7151ccd20ee18d8c4b18a2399a40bcc3918ca317c38f8e668fe31de43bbc7ab038a1eb2390c36f06d20c2c2b585710852385c295883c83f30744306841506ae07e407e877d0ef6173c2f787211bc600d440c877b0eee205c3ac8e1a8eef367470b87f1104e0c4445547218ad60da41b785710eee107c41d830b10c21c843288a2513ea1c7c2958a188e431c84463874714d1231e2b585710e3e1c5c2958a568e430dbc1b4830b0ad615c4295872090c30dcc1b48db51c7e0a0c4308e5c90771ddc20f85630ae220ec3ac87550ca2141c50984f51cc520ee3bd88178e62057c3994815a2ca374a3bbc77b1b3218b43bb8dfb102a1cc4399851305ba206440f8ea91cbd20563ac8dfe8eef366446e87f0882b205c1ab80fd03a232743068c95082a173c3bb8c90882b3224316806f06e60da41b786470c6618c41858cad0506329438d82e904da209c41d8c0b10d6144c34984148eef1df43bd85ef192a32243be8777118e20522e5c0570b950d5e6e188c91b7e173c07e8c8d102e372431986311bb60d5c46ec82711af21ac18248c981fa08a407e8c8d1b86107c6ca837306d2074430688c90c9218c41418dd1099f09b42678693182523266ca877d06e61dec1b485ef1c7e0a0c6e8886184da218426748c786e6)) (q (ReplayFast.packedGroup 6 0x257c94081b503c626044d087eb0ce6227450685af096a4b8a23bd1a90106236447287d108ee15442db88bb144916de1d2902307d2164c3f5924f0e26453c47e4551a04640a48d4895d1412164c92781b50e2625fc2988137202d11de8a083cd07562822172c8bb1441076e37e8c9e808f020c0ed82e50b6e076c02387790c4d076e041891f01fb0f9404b844a8053020c4a3802911ed011e0ed8083008e179c2ec86830bc21a7c4958925129e03f425d847683b7020c02381db0bb2179c34283e50afa0f9c24880d1091623dc3548946808f179c2ec804705ca1a0a023c5510c4e011c17280fc8aa316f42f385e10d3e171c2668a0f0aa228922e3c5bd0b8e289c2ff8a408b8f179c2f0869f0b7a171c5368a390bff19b472a45c78b7a15422ddc5c71c6916de00f8017225a00ea245ca210266257a190d06109150bd6336866f13490b96266891e8203168c296408587764402041c619082e17842ec83e502020b9404284210106229411093330ca647ac10c873d0eb23eec7b78fbd0d8201bc17a4085882e040417283e51bc2378c04282e50202186420b85e10bb20f944528fab04423e1c2dd865323d6087c10c87591f5e1c6c7b68fb1056e0ba426489eb103227fa172c41b085a0c84041c08323b5040630c81810b6e201c30c83e501060b947d9843302ea05ec7ef8f211dfe087c10c84f71e924ca42ff82b502020b9c2a4888a85cb0f9420d84271f8605d40bd82191e3a3bec1729328900f0f9499a45b78a7a1504289861907ca0fa4041880714ba05ec430850914be161409985b68bff0f9452385d114a512262ff8488914b0f944528fad08723eaa452c42708423ed2042c08509ad1c6e1f28f4d0419186620b871b0c312266214843f086a3eb2438c41b084e3a02430c6f5104b0f941f492aa90334bcc8614807a60a294c29c8a468e37135c1f288190c321c6c20d8429191e189a3f8c4331d0d1c6e30c83e510321c6c64986268e3718641f288191b5e189a353c9470cde240a313c3e707d2189a2dbc3e507d214f429c896b1d4e259a2d8c595075e201a0edc57d251d04ce014808303b502161f383e90b6216dc2bc40838b760f940428083026616f420d8e18810b16ec1f280850b7a106c70d408387ce0f941f487f10106189e2dc85b30af116ee1f383e507d2189c25a80830b7616d404281330af113ee35391e283b700a427d81db11320c8630c83e51f5610cc7e88221043e3e3c10683e51f5610cc7e88083082e17842ec865323d61cf40028fd71fb20adc360832083b700a430c83e50106105c2f085d90842106c2138fb50442087c10c8f89041a3dbc03781db1f7243c48f5873d000a3eec7de86c105eb1c6c174882510e20bd20edc77f0bce17641f28f61104242d43578bdf1f6e238c3e786851c6609040ed46198c320f944304899927e12f4495486b886e3882430c8611cfa108473f4861885a106c7424619886a1862390c7211c651d2e14f839724911b4e44c8b928c7b0cac9754623839a073c3e444fba3b600a627d8029126113ee31e874a80531b4c01444778d263fca014c0170052009400f84fb10d628b4311838d0efe179c2f085d90bd60f944308a3b08ae1a0c651866d11c2238c43b87cf08ee38cc5c980b1021a26c42868dab0e1121ae1f283e921461b8c46348619176247a27dc623114a21ac430874b07ca227c3fe88db09f638cc5bf91c317be043405886d10cca42fc498486b8e9621ac44f87fd11b62dfc2388bde90d7188c452479b8f36296a430c62310c21d2c1f2889f09f621aa430c5af0b2628e23a5c6230c4e0f94430874b113e229449f4861919222ac311862710c2291a464c8ab0c46189c48f83e91192470c47187cf110238cc086906d148e229645285ae919322ac3688931118f160488448bb87ca1944457c097089d22ae3118627127e22942d7889f0ffa236c71984f9238521864308a2a914b16442c98a4290d71d2c5154861871a0f2c651866d0aaa3f8a313c8610b7a16e4313486187ca3efc6f38de50fe11aa626686a88c47188c48f483b87560f32354c57d0d51188e25a862310761aa42be893e9077249425d892a8fe316d42dd90488f374a6c84e8169132d188e25a879b0ec2188c72d47b9948a14fc525479b896a0f9422587610d5215740ba929a8ec313042638a268e971ff446d8ccb1c651cfe2d392d48e43419c5ef44fb8ffa236c71984fb23851b4e1f283e90af61b4c28486e38da2043468f46d387ca0fa499546a987ce0f9494784910d33199432cc0b11ad118f627a84f71a3d189e1f28dfd1bfe16cc824462387ce0f941f485810a0e3b0c24886d10cca02c43c0461987ca10ec2148faa8bef196c32f82868be7174c2ee86868643180c02091190641106603180330831174626f8e732441173e38191dc8b9b0e2c337878488db11b445d45c980820fd2294c57f0a51171644f901a8b87146c6b245c19bbe1d3c72145518d263982282cf471a8112661c6904f17bd11be62b8c59186a37e45d9445982f63482226c6b91c6910563be837306d21a7c07c863905010f7635d8e34864b1adc69542ef82f6349a164c77b03f318ec17d873282071de41ec85bd0f5d03f64a3866d12490216042842d0836380a042cde30842379a02dc0850426016c70381f90dc501b635b8e2280b703f402d80850426) (q (ReplayFast.packedGroup 6 0xfa497684ab021a40621f4c0fd004a0f945f7812b0106222c24543e789d2409486f42e58656466207ec0fd004a005c023893f0a7a14fc50f40fd808e24fc01280171432152452b4025808e24fc3cd894f026626c407e84b50b5e22748149023004a1e6c023893f129e04cc4d880fd096a16bc44e902325ea229c3e89029002e0f941f482e5202e0f9c28e917f14ae25a43a3801e85cb005c4a7813313221c544c540179176005c44e8047127e04cc4d889fb0b5d005e02382e5032a04cc00b81c685cb1e6c023893f129e408c97a871320520b9480b81370a6211dc4128819220a258a412c51d14b120663cd8047127e253c81192f50e2640a41729017026e14c409988188b8f1bdc94042e5810604cc45d89808267171c0da88a502660b944b6847710c225ba172c133036a0fa429f873f12d104ce452818f0f360dfc09982e511ee23f43bc8583104a222c8248703021a169c4f390190f9e214c8f78a5a91ef04cc47b88fd92be2962172c083026614fc0ca88f705ca271247bc79b114a04cc47b88611116043480c8a3f0ff6408c88248f794da218453448a5837a24fc4af8e5a90770dfc00447b98782055c19591d88f37005c48c46e58f62225a0dbd0292046405c354924e81e71cac50140258756493c3898531026e405c9158986803f0dfc41d4017929e071449f801f124a1e6c00b8e3f0b2616bc44e902321362fe448390a501be24ac349921c803f005c00f81b711ee071449f879b031e04cc4a3877908fa161c3d2894f2092250c2c985a70b5e24ac49b86e51139007e00b81c5127e38fc00f802511fa27fc49580f3214a241c51a83b303b91e6e0e28a2a8d4f1e9423e468b853231c22ddc3b90b7517ae2c98bf884a30ed412845e7877641ca2f0d01304da3e0a2ecc10d207113f63d284fc8b770c9c8ec455187b208aa255c5d90bd60f9445243e78f72151429b8a56802f06fc00b423f876a44da00bc3e7002e071449f83a3095612d44838251129d00a61ca91fa802f007c879803b07ce0d1c0dd801707b60e540144017804a179c11f801707ae0ddc14b81c5127e240c47b930311fa253c4838389030e0ecc89b43e7868e12ac0e283bb037e178434585510f4a06ec25a893f07ce16bc520879a87cf135444f87fd003e43cc71f83e707ca009484380f30f0e0a1414388250426341c47b890b22b624c22a8c4ab037e12d42dd891f113e1a9c2a8491f838a16bc49f455191b615444a3468b803e0d1c1dd8e3f004a1a2a469cd6d21191a2e3ff835d03764ad22f0c0831472247a2ddc1c5127e06ec4d844ab895606fc51645518f0a2f7c1c589548957071449f80fd141e12ac07e85e10bb215441a486528aa30f942a88a0b1f6e3f4c25580fd0b760864748841f123d16ee2a88a0b07ca3edc2dd820d0c0a38fc7f98fd31ef201bc345826d1ec2208485a91cf1d7645847738285179d1a2e11185bb9c7e15445058ff31fa618941f28fb70956084c10f8f791d2209b420f803511a512ae2f385d90d0e12ac2a8c0fd010626843388a0c89573fb471f86b11fe50bd67f986b11fd9005e0e2893f002e158c3bc85e70bb21a149478550802f1de42f385d90d0a0bd425587790bce17643428563037e005a17ac7790bce176434285630d161de42f385d90d0a272471f82f50b7527263bc85e70bb21a144e481c5144219443d5468b803e00943454a219c7e39843578e54939312d404187791342288451281c5127e164c0f8468b81e606dc00b44ab85ea382c71f837306d20a1c7238d01095609bc4e445518bce1de42ec868b0ac6154417a8e2294970dcc5254a35920e039c47e4a2786c20dcc02d825a941f28d451384c3141d28d625c84bd141923261c788c8936f0934755479b8b1a1e6a24bd2bf24d50bd617a89b70ce228d200bc01707ce0f9401280d3092d109621288132659292e02d825c948f0434058819a948b0e6c92a4a438712093c0cf479b808e24fc2c985950b1e2944430879a948316bc2a28595132128ee02d837306c2097251cc0971a5d28b62f385d907ce0f9487984910926161c3424a2b93fe24fa50dc3811945282618b837b205632da501c33724f526961c789a48aa30f9c1f284b50aa127fe260892a93f7132448f49f5898e4c7a215c42b1cfd228643b88a093d74b7444f49dd873e424a4eac4b90b5d27164b6813314c926c62c88595130d269619f83da932f12ec22b8fc492ff1c5c05e496b8dee1e944f049678782322a4afc3e90e7d20662d4881892bb12ec92d4911824a33c246ed035134522ae1d588aa91af0e840d148c9864e3cf23b0c38f0ec1231e37b839b05a922ae1bd91e723dd2296286870911170f941f485830a1120663bc818d0b164122403d04d20711d8614f832705a91c6e14f832707720c22360c34303c60b5a354c1370c4f1c4c298461991b2493223bc477123204cc0df88f688ef22ec023808307ca0fa450d813308ee257c8bf93068bff236c9264477a35224442e38477129d171e023893e88ef020c23b85c7062e22ec4ee45c78b260e941c083e707ca0fa48a08c75109e214c33290231102493c2d78713096a14ac2ae8551891e1d8223bc59307020f1c099877f008e0d1423b8dc10da215448a0884f2046493c38985b78f5e1da22a8c381026611dc3c286651b821b441a28593074a020c1f383e51176) (ReplayFast.packedGroup 6 0x22d484885c909da05ec698870f0c1e0c92164c05b0aea15ac2b185711ade35cc310805b1ad61d3c1f98f0f190a05ec688427f8b7a38aa134c05d08d2017421f84270872325470184b704d1085618b914083f7017431f803f08ed05ce3a9868d22921422035ce13056e370a02ec05d00d61dec01f877d03f6005c96f817283f71de43bb8144810707143d5406d8c6a088a035c05d007e051402d877b06c20da43bc836f02ea05ec16882190612020c03581df0ebe4452035c5710ad614bc02d836f06c20b44035806d1a8236546ed88c51b8501b61b4836f061207ec6a48d3d1aba01bc03641fb83f636d470b862d0f7907ee175851d183901ae68c8d151a1a34cc035806c83bf016c0ef8d6b1b0e0ae468841df9baa0adc15d8d188393319c5c18c27241a31720bfcbb716c62e7c9068bb482e7191c467410380b6362c15a8d3281071d64245406d8e8e3ce202ec03f00b60d841b784ab2402089403a806d01060b4400b805b1af60dcc1b0836f0ae205d40488d4f021600ac02e8cd104b6092c555405d8132349c02d8d7b0392028c67e806522e637ac02e87dd1c6a0934555408382f612aa036c4ab00b635ec6e482b505dd00fe0a2810302e600fc041806d089a387a036c0830d7601b20b6c05b02da077c6bf416d849a092c66a408380ba1df43bc86110d09017602d837306c2096c3ee8a4a807f05cc02d816d1af6387c6f5860500ba090401f8c9d08621064703403f80b609046bd8605008243d440d885f02fe349c216803e80bb05cc0b68deb1c3e10b40b9816d1bd6387c0fd88171c3e016c6bd846d19a21df43bc907723e21a2482385db08ce38f417184f5193a089c041827f00ba33f20b6c1fb028a1aec3f18de700b608343be87790592326421b82cb04821a248f8904708ce099c7158b6b10b2424435288b5063e05b4717875b04290b2e21b805b041a01043be87790596226c233881b0d06217c30788a31c550b26164877d0ef20b8c2ed90770d060904233842305950b2602d83730aea0d842b1877905910b8e1718415002e01141b7857101463bca171c07108290b262488d0283f705cc0fd86b70d72387a10ace2f059236820fdc3dd1c45077e1278cc082e705143bc876507b21eb20a2c173028a390c70d81df0852088465a41798c661cc20b9c1451c86077c0bc801703be386c0a28e4302e60bec3be877b03f6398431882150bde0b8c51142fb8eba146473342e38a261dec398883d14390856318805b1b221df430586071bfe109472a41fb8d1e07cc70d837306d20a0c2674179842e36ea0b9c1451c86386c0ef805b1b22085c1108dbb196a01bc6e980332205051670d805b1b2215ac2b885f9084e07ec73081451cce14ac28c874318c61a4c20641459c36109c0ef8145059236ec1ab85d302e61cd416e82fd0b8620520b9ce1b03f63984213805b1b22077c2b585710a2614b46e9817908d600cc65a4145884e188402d8d910bf21cf43ab86431cc622d445990b521f205147a38d3702e635920fdce1b084e18840ef877b0ad615c40fd8dbb0c720b8c46a82fb042a1d5c39d8cb51cc6144c72f918511790b8e00b877b0efa386c0fd8dbb222618e40e984270c7e077c18a856b0ef215c4733852b0a321d0c6308c5f0ece1bec36886e90c2a308462d8dff09ee41d414c8337186d07ee213805b1b2217e403781fb1cce25648c28b8083f701bc02d8d91084e18842fc863706ae1cf417181fb11660b7487c83e888d7016c6c8877d0ef2219485a889b04821aac3428e5483bf11ac0ef84ab80b608aa235c4ab0b82377c02d8d9103be32d41b0836f0e8a11ac73182d30ed20adc61184291c3511ae00b87451cce077c65a805b1b2200cc3be877b0c121e6c2f786351c3611ac6dd479b8e8a399c0ef8cb51bbe12ac2e0805b1b22074c6dd82e9119627cc15a84351a6e47e46ff4745802e12ac6ef805b1b221df43bd836106de18cc245864d0eaa00142f78e6305a60adc4ed45c19bbe1cf42e0848b0e8e399a255ce1b002e12ac0e981df1bbe016c6c8877d06e61dec1b0836f0e8a390c31a85ef0c12182c30391351cc620dc72a825d056e09345e647458956016c6c881df196a1dec2b5836906de15c43a2830d07e21cf446a474580b636440ef8cb509560c1c3a283f089570b7402d8d9103be32d46dd8e1b103e209c188903289171dec70241df83be36ec00b81d300b636446ef836106d20f6c3be83730ef615ac2b88e1b091612ac3cd852b0c76235418385ef04321cf43b7860f0c2a390c72a825d1bfe093460f8bdd062e2f923cdce1b091612ac6ef81971cce1d1c28c928318bd12ae70d8ddf00b636441b0856b06de15c46b2852d0a3605ec69b82d1056a3082245c01703a61df43bd84270836390c6ff86350c1617ba0efcddf02ea359470d8889111a208485a81de88ef016c11241df80b636442108427083638c47218dff201212dc67281df1ca90fa631b877b20c61cec2898413084e001472143e5802e098412e80a3215501de11986bf077e0ddc414805300ee199407e825c83ef005c1df8233053e3bd4694819306e23b6401592d322ed06de1b5835d05a104ce00b86131da503f600b81f70075020e01a8d84808f048c924402586a20f3200bc047127e04cc3cd83e51362253c00b802501fa020c50f89810a8a06dc50987fb17de)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe4c1c783790bb617b41ea83d704960674384424b91ea06744a281d112021c043c0824b1ed106764a292010ca218140dd893b123a23e4264819c8e1f005400e8023031a034c01d47019282251436d89088dd71a041cf8f588d17074c0eb91308c370c541d481d312120c5c48685ef126a166c0d48137061e1c4c436894a8c0b186c30283151212251434581c1038a05dc19c817d11ea2454486829922b224bc380884f205232dc49a85a30dd51c061c389a28dff125420585bd1ead1bae2bd84df205e1d5c2974605838a186c4a289150d1624241c381d303ae07440e088f505260a44480890520224b7c42881751346451c30246e9862e1b9e80891448d1706f447c409f813e060a339c8db0ffa0e1c405915e8cd30ea41d589948c37070430d4643899a16fa30dc7a30cd2190c30d4669802a008c069847d2215190e0ea81d105262404316c39f04b5186e0e289148c0b0c5c48645ef82be14422e4c6f5205d170e0de897a8b8306343bc83a120b515d64ca901714c1153e3d890928a0b26cc277c99d0db626d2179c31705e5133e18b92a489570efc1198287031a0e741bb82a5054e04cc06280cb005511de25d921c88db02440f2822288d31c0c87d44078992130458c436796a62d5c38b8afc853b0d9c559866d157d020e14e838f06da020c92442fb8ada15cc295429d88d20eec81d84f107760e3c1ed80832102096416b823319d6183c234846b05f60a740dd912885f7028c12c82d70c1e1e1c119865b080e4b1c17d446b850e072c14042c78d021eaa161ca9b09722a6214ed0a500f2179a041c23308d20e3c1dd808305860dc41bb40838466020c0f19020822b21c473e40838106181c0bd8c7a81070eec234866500a640ec1638233071e33ac0268d2903f60f6c32d81a1053a045431b8631010a44bc340876b010511a60e2836f071e016c169877907760f6c3d58e2d0df6016c3be877b044a4804100805c8033006400780d488b32f240d4444d83b642dc6dc44378af60fe484f856f0a11109614f832b05a9108e3408cc28833182484c416389ce058c29744158162412a206c681197904ce119828120b204cc12d43f386fe201c00f43e98ffa236c8c843dd88ae16bc450847284af1ff446d8e332082414a12ac25504ae0dda1b4c6330d9601721abc093011e00aa192c39f0dce1e44849867700b901ae31b90930cb601aa18fc8eb11e21ff440781ab062338cc3dd8b7e8613168c81e42fd8c2a1e5a053c65d014e119200bc01725cd0bee00b8cf685df005c9664161802e05820aac01702a90b8e00b8f448597005c37542c9802e395a15ac01719fd0a7600b8cf48477005c11d4269802e36f20fdc01709dd077e00b8724832f005c8544171802e1c020a2c017224d045600b91128207005c37f406b802e435a02ec0170bdd00ae00b802a807f012c2014001802e045413481fb03a6017431f803f00b61df42ba877b0ad6158c2b882cb000235cc310806b02060ab40a2863b0bde22b42f881df229a22cc87c8f471cbe34e40b88c84828b005c2b8857500b615ac2b18d7300d6074c3be877b0ef214ac62f8c630ed6185488985ef0e1e360c10084ed1822153c34e8ece820707ec00085710aea016c2b585631ae601ac01f805d05960454134863f06c20dbc08187130a56317c610930f0ed5040e00b81fb000215c42ba805b0ad6158c6b9806b00ba18841ef803f0596045413481d303e61df43bd83610ef20dbc6c5863b11aa17bc45685f10c220b4c8a6840d1afe27646128c27184222cc2ce852d0e5604dc89d8c1b18f20ec45e68c710cd20a74454406b80b6144c28c851b1b16065c69c4001802e00fc02e81fb0596045413481d300b61df43bd83610ad60dbc2b885f900d618548fc85ef05a2186c31d86430a5622d485a8001184e30840f08205007a306c38f8d328003005c02e85f9007e07ec16582690ef61df40e9811500d618542f7861b0c8622cc87c88b5216a1de48fc85710ad618ec29586d1020605145c085190002318c630840d113608049868c1111b2408c27441459b860ad469041038206376a035c01700ba17e401f81fb0596045413481d303e618fc02d877d0ef60d842b5836f0ae20b4c0a286110bde186c31d86430a561dac4598c5f18ca308c87c8599040a01ac7a38c390a320ec4345414580b60dbc1b0803f05a601742fc81fb059609a431f81451b9a382c7258621229a0adc45a88b3184642d487c876b03c23d1c0008d530826144c0cb4145807e01742fc81fb059609a40a2806b03be18848a688b3117243e41888f47059205bc6a042c9856e40cc6ac81711951051602d836f06c200fc1698269049a292c5e6411584d207ec02e803f028a0b242fc82cb022a36fc6f18621229a22d445988b9216a43e418890eb1e8e40cc68e8d4502e2324208ac2cb022a370c31085f907e645347878c8d116634640b890f90a090b2e3bd856b0ae21cf446a87e4822b17e43bd856b0ae21d3c08a82cb05c60fcc70982ef008217e43bd8779212242d42e4809503c213b4156870f0c1e093470542e38bf21dec2b587790ae232546548c1f229a0ab445a9091216a17245b5809509da1c3c346860f0ea632842958cad0ce6146463042cb85960b8a177c8b512b2385c3a988d485c71f1c22c42cb8f8e04543a785f90ef61de460f914d055a) (ReplayFast.packedGroup 6 0x9c31680da804f07540e8839504b6009a15dc0e70d2e12ec774427383ae07441cb82d0813f074c04f8249867217ba04fc2bb11ea242405e837f0cd2481c12489950672027c1e6880b1012186a04fc995178a19a41bf81d1109e214442990290ffa236c4408575035640648ae85af026e037c08684b5013d092648488f5057619a49038bc50ee20dfc0c381d303aa075c0e892f50f3e1c4c1b0884f10a240a43fe88db101640645bf915d1b822f7c15980b110860ce4124830b061e1a2c79a8359026e096c139901717190d86903879f06fe0f34405889f06a71acc2d742bb83a6075c19c8596849f1b441e7424ba4de16fa05ec24f11ea02f415d8341062a176c2f687090a0a092c1bf83a506a629341eb83a906c10d4e1bf843713de456c15f87fd06a6481221bc37f07ae48341d485c2874b298c4f6920d14910aee05e860484c705bc298424f817a251447a83c701b61c0415d837f03aa07441d292c507ae22c424c83cd0da21b6c05886650cda214413187fd072e38cc4f289e3049e0434643854113b50e960de83a50bc6176c0e981d1066a486a15dc2bb075206f44c742bb94aa0dfc0ea81d107ae22c424c83cd0da202c4332866d10a2098c51887fd072e15f471989ed049628f408682bb086e4bf437f8a1c8e030c5430246d9872e1b62302c5e30bb6074c0e8921a817b23d44a28605068a1b641cb80bc8db3075c0e882d385a61b8c1684685821a4482339c84f2052408c1ea45e18702333c829450582fa4a62277c381063a23743c143d79da20f321eacc01214249aa1d2c3a9074a25f21e8c5a30b7d0f3e086929886f3164c3cf4361837a262213fc02701b5090e2c588d682db1b8400f40db922a02f6149890080770e2c1e54027804e00ec1ac81d703a20cec168817b25bd009e01d83bb0772009c1b0899e804f02f43bf802700760eec1dc85e90bc6176c2f686a101b61ccc384816d06f226e20b6c5e90bb61dfc342816d1332273c337897e82db074c2f08717051e26ca06dc16d031202f4013803b07760ee41d186050692036c90085a10ca2090c147899d070e472c5fc424380760eec4cc89cd137e06761c5866f099209da06dc9f101b626e20b6c03b077a23e205ec03b077a23e44a5803b0b4206241dc85e30bda074405e8733079e242448689410486240205ec0bd00760ee40df8909121a00ec1d1894512024a8c0b6892e817b00ec1dd8904804f009c4a2894b00760eec48280bd033a00ec1dd83bd03a609fc935925d072709bc1368edc84ff02f4484877100760ee448688eb031200ec1d182992512240205ec19d017a1dc401d83bb07720ef41d181d303a225d44bd899512fa25e41c58593053208bc13f88d90f0a0e4c3cf88eb251209346c643938d3a261213fd02310861e7c1368db6833b0f4c01d40db87161dc450389d30532173411790fe817b02f4302893a804f1b4405e87a513c20054011803b06b21e4c2c380db004e4a8c09a83bb07720ef41d18901033a27c4503899513a628dc4b88a4f07060a640c4822f201a02ec08987fb1976210a0cec027002a04d44848773070606744c1898912fa25e44a8900d053208bc74c419d87061dcc0c4819d12ca272c4fc8a29045e200a0cec18907061dcc0e8819d137a27dc4ad822f201a02ec08987fb20623a8a0cec18907061dcc0e8829902da255c4e1915b022602ec3fd917b1d4505b614c818907061dcc11788430ff6456c47a40bd8da200ec1ac85e30bb6074c0e880bd02da26744d986dd135a160c3c983d1243505b605e85ed00760ee42f18733077605b414789ce82db1b4429483bb07720ef41ac819d04fe1e4c4f085830726164c0b6854513c505b61c186dd12ca272c4fc818702d90e4e4f886dd149d09fe1de83b907761b44294819d07a209fc1bcc28f13a509fe13f8361851e26f213fc59303a21c5c13f83191bae090a13fc28f1375090e38b8383063239441218f40833b29844c689fd139a06744f440bd80760eec1dc83bd0a0a09fc05e866507720eec1de838b07260f541b086db13e2168495f916c86c30e4c0c483d5071627b41bc8a66817b17b41dc85e30e660eec1de83d707160e4c1ea866f031202f41b089ed14ce273c14c85a1047d0f5e14789d087ab280436d89d68727263c36d897a86f3273c117877107461b6c14c884b11e613a451e43618db627c438b89d6849f093c4ef427f94d6298c4f78993140a27440cec383031216840b6c22f1ca100ee01d819d037e176c3bc85e9002a008c069868502d906760ce85db0bda00ec3bc83610e1217a42828e6306f21a1472586b904fd0de60ce85db0bda00ec3bc83610e1214143d58e6286c30d2401d92010ca200020cec03b06c2075c0e8819d06f20cfc1ed875f05a50de601d83610ef2075c0e8833d05a204ac706419d8676480201dc1d503ae00ec1ca8378807706740ea801d03ae0f5401d419d8db206744da839312a60e3c4ce81d107ae13bc4d98605135e19cc44f901b134d13be4da838f0bb617b439e84ef0e120e3c4ce839312a607441eb8d1f1f523da4086888e833b067436c424f8db628c201dc377031a1c0401d419d87ae0e4c0ce870103a2093c4db4701802a008c06946d983aa075c1bcc70f06ed092e1258a6313de1b74526424b8496278c36c89ec833b014c0ce905a84971b6c36f8a48833b)) (q (ReplayFast.packedGroup 6 0x38cc0cf8ca301fe00dc8e94231876e1dcc0c4902920460bb442141fb871e0a7c42d86ea83872d443f681fb15ce070c55c8383052620f458641c383f62b9c3d382310846070a0fdc7a703f620dc55c47ed96a21fb455c87a7106f0a4c0df8b0c8fef0a7c1948d788fdb2d3c5a887a703f62b9c1c3823104660eec6b688d91946218459541fb83f61e9e3d38b0d0fee1fb457387a704632c341188317244e2bea3f6c7a7161a1fb43fbc29315711fb63f68a828f4f2a0c3fb8b4f106e21943d38847169521965418ae7070a0eec0148b4d23aa2bec1ca91b4907b0eec8cf8029107920de54187f7169e0e541dd85a10d220cf455c83db0f4e1e945a58b4d104e20dc59548598ff623645218bde8fef21648b58ab904ce24cc3fb44238776168411984231ada2cac44e88e890c30eec1198cc31ada19947aa4859838a2d2a423c9a9166d20f65a691d515f520de2a48545163a365c5a0482793d623a23fbc3df13520e242e6866f11b2238c6b490290f9e02dc8738c01207203fc04d47ed8466489c8258afb01620b4458686918676020a168c3b7116243b4727423184ce0ea41498ab9244e08cc57d80eb15ce412c058823111622a0a118c2931572099c9138afb01d62b9c0fdc39d03c631e41198dcf2096048c1a082d705a20d8c15082a30c1e37640e581fa81d716843b983a903120dec14c9043134611643488693109e04fc81488431802028407587ed04611d160de8a9e8387070c5a5414b87be1b6c03290511a3e238c07f81110f9e052c5bf8f530fed1bae40488eb10da439c38981370b750f8e1fd844a87c31bdc1f043df87be25321f0c39b08490f7e1f183e10dd60f7c94988eb0e8a20249358593113e16bc60084a112511d163a281bb11f51d1648b87450dd52096359879e90431bf43b0481f8e4e1c8c02e4819866a335a40bc37f0286166c22c4815875222c215fc29906320afa403c67d0f2d1f8e3a0905287bf1bac3f189610fc60f7c349897287bf13041ef47e38fc61d144a6480382ba03343f5c16f0485033606380cd00551fa630486070b8511d64ea88a108e91f96478888113a90f7e80d887b07bd1f8e0df89168263162c26f87030262142a1efc3df07c2164425646eb8dd624f23a2c92909821d123e3d26b0942300222fc45f00b9093e46d87fd1c66093c8e147c38b4645c2284c19700560ffc28447bd8e0641523ddc51d10d91e6e3d1847c8e8b16741ef83e10e891e0e25d84ac8f031a4c82145ad87f2346c71b810d0f0e443c0cc456187f216b43688cf30ac2199432c90e08eef0c6c96246eb8dd606f447d4767897639323adc6d10f0a199467946eb929a24a492585a103121dcc37588ea8e8b4414349887e8e870e044d14731a052203c42788f113461d1c92746438afa190a392c74d1b811c3e475924a8e1319b45ef47018b4e488237fc38f222d06ce15a81b281e30efc0fe828301e20dac18a8d788dd70f841f1882c8dd30efc93a45ad8b02347c8e1810d11c637d42d646e78cea017236cc57f0f2d1b268ff90c88d170ee4414927b03fa0dac3898c83050519ce1d58381079a1d1c3a691cb25e919a62d785930b2a2f1c2a28bc08c5b1a7463b461ba0aa1eba302c4bb220a1a4c47341618c661d643294015802a0582076c01501d90d5e00a835680d700540354325802a0c92255c015095507de00a81f687cb00541f24017802a005a301c0150d91055600a8154854f005415342c9802a0b2215ac0150569075600a81d483bf00540ef45ef802a271a0cbc015032d05c600a81708b9f00544564103802a040a02ec01500b900ae00a802a807b13e401e85ce8bdb0e6c38645e98cda12622a5d1cb26210c0e1e1802285c7079c63c41618f4a0e5417140ef8b0e1e5a076c0ef01da00ac0b0928685ff0c0c17f83768137019404d854a8bc71e1c0c245db854a49c20d7c603006640cc15b81ae8b9f03fc3f445c98ad2159c8708dc520d900163b480050edd170e1d092f08b8310d442345758756164c90f450584661afa240c11307e510de46d86b925150a9e19682a684ab016c12a442f885221c21e8c42f10d50da62bd83d080c301847b041d783ae0da21e7c5830b91058e2d38162874b0e443ff43938736173a16fc60905bd07461b281d0814f120405343738cf2334a1b6c38d23210b2606582c885ef0efc17b43618a261f0a165c38522b90a9e1df82ca84ff4b6c5df426986da380211dc6071db50756196826883a70d1495441d186e608ea05ec2a70d9d027e37a8710803b1bd41d0812521b2321c28687dd0485005613f85e90bc6074c0ea81d7002a027c1c88f590cca014c05e80230d420f4c482801d07263bbc1358f80817b06fc4a281d503a20e4412d80b11eb219946b488f4813f005448a82911209008e3bc9272802b005448a827f03a648542f3401584fe0f1c0e88023002a23d41bf8945013e0c5437383351219027e1e38015128a02f447a85e30bb6074c0e886d9121209cc49d890d013e486a139c37f0dd1008e0ea81d1073a096c068836106f6008c48483c9068209ca1b0c1d503a20e7412d80d11eb217a42ed81d30d06170449181c1036a0e8c1df893b11f224344a5859301e223a43f5889c81e319cc4d140db90fa300200ec01d004606c4078402782260c741f94015802a008c01380db0dd60352013c1d503a2) (q (ReplayFast.packedGroup 6 0x9f459f80e711f22b62050c0cb015209040da870b0e460eac48080a116622a94576837b04ea0f3418b8b0102be280c1d3cad705d70f9c59e42758b26214c440883c81431c8c48083ab0b2616ac050833904ea16dc3688dc111b2238c1d39029204622048b78c010f3e285c2d7427595322a6c211874481431c8c480843711ce0e041d585930d8e24246a582eb0e321c746e0928b079a410c2fd884f0cae40a41188c01039a09d405087be92132bd457c8adb15ee108c92648e7953a2a4c4738a9092031c4c39592f511e61f4421b8aed042a2c0221bc59325ea23c444085af086e23aa3a2ca9d249a2a42391c593160e1244471888113aa2c22385c593019602a438587231afa232c2af855d113604dc3638b31154a2cf44bb889d13a91b1e2c983810d8e0f2c54c472382461d141a285930e26207c97a823711d623c446d88810e462cc441ec9d516791c8e3fc8123073a370494586d10cca349413080c511ae0d5c0c1470b819602a40c68a950e16075441e470b81521c2c3898d7d1196226c09b8a95160e2bc458484b90b6118b65838b0912122b1c25c862c8e17164c5838af116120ec438589d48d8f0eac2c983810b56439c22c8809062a236c6e086d10b6d12465858b13249a2b72065c0a90196069c24841f9853e011a065c0cb073a12442c2812f17de049438886150346031446b81f922921b1c6be9271114907e6097839d0b0a04940d180c511ae1c443fc88cb0de20d5c6be807d03f2060a248c0a9036a4c0c0eb8887092224045ac8b2f1676108c39149018a8a2c2c5a384ef15c9221e5ad85451691124605481b509221c4c6be8887119512460eb886d11e223cc44087d10cd2124446785450ce62c2a465c39d02461fe4480489b8abe45e2391caeb249a2d12364cb590dbe2baa33ccb0b0a8a2c42248cb470a8a2d6213ecb1516662cfc25c8c4c819702a4065929d034f2fbc097922f0e21032e06f839d0196069c5f78585024a04bc38881a32292031446b8530834f06d498181d704fa1c4c298813702be069c46588090a8a236c5ac924d15d509f65e58b1516ba2d6c2778aee83af2a742a28aa2819702a41ce81d7018a032c0d087f911ae0d5c94f42638ba618cc204844e83af138c09181a30abe1574296852b02be05d40bb8a2f0df20b5c1519209113504661b58c7e815316ac054905508fa33c43d8875304c5041626b8490815303440548cf10b5606d409081190b8605bc0bd8d550a6201f431d81d723521c8c2e7827d0cf21ebc0824679873a4162082c63b0e46173c6aa8cf1020a32fc068839d031a0f146a8805d0c9a243c3b7427d99e205bc29891a9020a05ec0ff87af04f9173e33f867900b909f68d4863b073a06341e28d5124ca19442e7844e83af33c40b780a902f6034409081190b8609f40eb45c38b8600aa13ec20300f9075e678816f023205ec09080a903ae42e401581ff00f9075e0da8d5503ae2444465854516b22d6c5758aa315aa0e9c92640a9815206d420680f683af2c545898b1115e21b2456e40a999e205bc6aa80df073a06340da8cbf122205ec29880f70466245402d81e7198619e440f81d7015209f495d41d78cca079c38993030452075c12a91470746232c48688d90a8a2c449458b58922b08cc068839d04b52436814902303561e74553490b8dee41523fac4092412182c3088ce888571924224427f873a1fd413f43d1a50a0f442158faa92130ed46014907828a02ba325c6450c9601721b7c7230ea60dba0d9c3c303652416272852e8d9f11243ac85308b870514789436f911a170a177c4e50d9d0b261a0804706de0d8c09181e3036e399412180c501961ec41779261011a19dc16481710c6a266a47cc2332096240c6e788f885cb057c17249038682078c046927c842b0dec10a48d782ba235a480c1a3114b031445248fd873a063411983bf07be1ec44f092610cfa1c3247dc2a5004523e6062802a91ef1ec44f048f58466096a473c3170dbe178246ec4df0b02187a46bc1530055235656a8aa3165e0aec59d489b91361cca467c4c7165d232e5a28b49168e2b943648af8907b2b1c1d98b0901ce20f2462c25b04be181c7d0483d958e2c54583883d1611011e1ce8046917706dc91282d69173078c825825f0f0e341a45ad1ad23ae19d40ef48ad899a0fe422548a9873e01ca452c0cb0055228e2c581230dee0d1498a92ef048522860589058913718cc227488d8cfa19dc02e46e18dc220ea445c385033d222600c912890ff19946b8487da0d64aba3dfc7bf0f3121be2ce904287bf1dec8634013802646f204dc3df01350c7e1ef831e86230f7c188400d87be00323e2c3df0f891ed61ef87b48f330f7c437469b905205d411446298d361e6431484ac90f712d42b0485b870e0f2a3adc75b20a50c9e14f885a83f70c9c0fd483d8d3a12e4908480d8b3e1a5c07390df101a11da275c45721be039c34e92168027004c2754745868a34fa169c39703c60a7c16941c3907a2d2c0e1874490e308cc91186bf0d1e037c23b426588fa099482a433f867e020a41ecb51107a2c344328b3690d71abc66f4865898221863498cde908f13040f8483d838606ec54f483780ca0384176c7fd11b60bb23f6c3b309821e9e07381dc8e4b213c46c87250799108e84589d483872d440e18ad107ce2cda176c3df071a) (ReplayFast.packedGroup 6 0x44e40a281ef19d6017206ec0dd0b6e033c30d45fb868a17ec40f86fb0c9a1dba3dac5ab013e1c740e346cf81f20dca016c5ab013e071c0ac85a7244200b223acb3309722cfa0a3c63308a100b636785ab09aa11d421b85ab013e071c16581590ff2169c0d98127005a069428987231e063c9c94e80ff082e024c74a805f028d1c8e2d587b088eb1b3c2d587b1086e03e444384751ff51c760ac85308d9f16ac04f82cb068a071c0ac87f90b4e1b3c11983c3036603740938df125ad1b3e2d584d5086e03e438e86cf1ff611d4380cad90d2e2cfa367c5ab013e0b2c1a281c702b20e5c3d786f71a4a1c0406e87f50d9d1c7632b85430c591c062d587af0dee0d141b187d28b8b1cfc0e34473878608cc3fc834502b2037415a81271be2060a00bc587002d0b2e04f82cb0e022b7453c8b09070a1714585901b113a227c81487fd10ea236c93b819f021a02c483d8b0708ae12e438e8b1120a22c4c1cf858325220fac23986650e7e2a5482c82c88e3b2c245838add021a2c2c2c88385079e0f2c58945c5a2b61ff42e24701813e16ac0e3873f013e1c0438e87230f6a406c44f88a70ffa1f448ad8b450f422d223daca870a8a2a02391c09f0b56071c38e809f0e021ed43df889f114e1ff43e8915b042a1c8a3dfc09f20361c023dac86515151cc62a28aea8e3b027c380886515dd1c065718a7f166a456c3fd87fd2046227c59f84d18b260eac41285ae87d338dc371907a8597027c2d58701160a2b7453c8b09097a16442d7889f0e3a1ff48ad8b0b24ee043446d83850e622c4c165905307d21b442c0850d09a242dc10647458f6a1f82380c407013e16ac8e387450e022a5c3c2c54915451c063a281590e024a7239fc4df0e7d1d4e59d854916311d1604f87450ea61e1439887bf0b2216bc44f88a70ffa1f448ad82150e462a723dfcb190a862cd23c2c7450b561e142c885af113e229c3e881c7042a1ff48ad872309be4a54580880b003e2c0a391c72315f11e1654d8b3d241a2cd426f929515ee085442988810b5e164c59f475395c616442d7889d20464414577474594ea29bc53f85910b5e229c3e8821514ee1c8e39587231d791cc626f8583073e1bd41e790d920aa3df2393c6530c1a088a181c23306051c8e0d685308e3b2c442a48b04809f013c89746c9a21a1b22379c6f316911c6602591528d931b245a2470b94f62c6c8ad8ade8de72a2c577920d16b91b1e1c0837f1511195e5a48251159d18b656482511649189e2678b028c370d6443445fb8ea6186a2f0c39f0de6201a0a3c147010d170e5378a91153a483455245b78b86032401544ab91ae14b2250c291159510de26084c7164d108e1488a8e87bb164454d42c9958e437c584427f875247a2090c39d0056229409081a28263131c583412f846e0982075c15d02a622943f540cb9b46198a054c66124a5028636885e0813f0e7405480a10b16027c59980eb09be032c37a90d90a0e2cfc33284c707d616441ee40eb8152027c5998b1501421de444388a306de06d45779303154e0dec6be84c711d2313414888a701be2b643e884ab13460c5c58140cb8b56028404f8b5b01522ccc58a8b3f0b22275445387d1036a2a9c1d491e915de1fe4164409f8152028406580eb013e06d4098812f024a090c06288d704fe108c2c988f30fca1f4421b427f8b262cbc5708b2715321e841bd831d10a61cc48218881180212842d742638f422a42075c0a90196164c13f88e90196028413181b511460eac2c98241113a408c3cf847504ce46a407544c3911a09821b7c58b0e4e0dbc19240eb90ca2a6c5718af7062e03aa23ac8650d2a2b3213fc865164d098e05080a9019616ac47b929d04c606d40eb847504fe23f40fcc4c30a8a07e459d44c3966a0f9c567427f84fe124657f854515f109fe2c9849116762bac13f89d48923164c2a290c90fca2cd223acb2f0a8a2ca2131c58b0dde048c465800f02ba35f4047818304c60cac399443795c61e8459d427f86f609d20fcc3e715a9032e06581a7952a06864d48b08819702a4583859311d22274811909b01962bc475e80df16121a4c23b40cba24a2c22050c0a90142032c59281a70a862d22065c1f90142032c05481a1036a069c13f91a911ce10dc2db83810b26352c13a85af09862c6c9268ade84eb0eac44e8d47114d06862c981f9014202a42d58b13160a2b745838387098616bc44f88db0922414c26f86d121aa07e42c980a9160e028458284c30b5e227c46d849109be032c2c28b1315ba0e1c82986d10a161e14332839d252a068482c862c83f302840658f4b03f22d242a18b2483f3032c0508f4b04fe09d419681f884ff2d1c2a18b2284eb032c05480a11e9609fc2d584d104ea06d41a2827d086e11d42dbcaf90a862bca23ac3810246164c6a58dc10da22ee41b184750a86130c59a85af07ce22740b38ace88eb2c6c58c84f509f212e477c44379652150c58b427d952e150c54e42758142032c7a58b0b0a862c12050c0cb01520e740508585025e3d2c5f781b5024a1c440d183eb26061b4405880c511ae09d423a8dc1086e238c13e8b3288eb2cc423a8b3c886f370446c90230847189c97a427596262b745838b09070e108c82940a1815202845ae8b33169206d4981827515de4934471827d9102275459f4275814202a40da8aa70ff2)))) (q (q (ReplayFast.packedGroup 6 0x415438684df122e359c295407d80da00b40df81bb2606101c2d7889d2052051c44f88db0ffa18b407c837310a608a411181e702c2078c0f283c923d601743d282a90b6e150c0ae86570306226c1b6810d24ee2bb2036c8cb01ee035404b80d5005a0e44036832f119616ac26c89f500fa0814108821902ca04bc3d588d5026a1e1c8a141358722097412f82350e4d04be8d4806c80fb27d42d584d9005a01b419783b901fa01f4395872f0f5603e444682f500da1cbc39588cb0ebe16ac26c81350ca503f6396923081ab00b41c8806d065e0ee42d580d5040a04bc07e822b0c9e19443d5815f061a0974332888d00a60f7a0b2c2370d4503f6101820507220cbc1dc805b03ce079407e8165061a0b041bb805d054a00ac23180af04b203e4331412f80da0354102802d119616ac26c89f50ebe04bc09a91a90ca504d607c88cb0c9a152446a412f8a0e1542085ca9122b629ba06ac02d072201b419783b90b56088c11481e701aa468432480f90f56042c129825902be2104160805d026a1214331410b82161cb402e888d025d042e9189107098503560b0807d82be0c3a036c8cb01ee01b203dcb3f154e2034599407580ea05d43fa406d80da025c03688cb005a0e444fa875f02ea05ec048808d0a86195c26f85d1021642dc466825c80db01b403e84370b561354465930310a600b41c884510c6a084c856807b037e006429881830b5e231445c8713021a227444f90290ffa051c81c9277069e4bdc577407d80da214c016822303c646842d584d507220f4c225920901f21eac480858302de09e408e807d0a621e5c95680fd04a901b621b85ab09aa232c239875f10a600b42d5850d00da241c11d81e701aa097a483c405248e0f423afcb1715922c644068a968a1b00b416585510c5a141e85b83d088e7214c01682290446079c0b081e50b5611cc06a853102a6057446b91b3120d11ce01683d310a608a411181e702c242dc0f1843707221d7c32384730c5a150c32b85070a1a05bc44d492f925e095248ec17502f6023493885b690672474298452f867631ea11bc2371a150b061dc83de83bb08cc83182ab0a5e15cc1bb419b8b5e227444f90230ffa20cc345819b16ce2ddc16081dc832f4294042869104660e443d59069058e41ac82a908504ba1c3493f834703fe0324108819711ae060a497cf050555247e105891e809f08cc1c8804e8f171e2c33b8fc69257199442049298c0e459a492c6330a61248e2ae918e82170dac0858144923f1cbc187491d89ca1cca247c7ab0d0247d426b848e9177078c0db904a82071eac82a868123ea06c445d872f0d9e040a48cc1030c92113a48bc0cf0192235c0c181970a6201f431d91d1121124062c184df0a161e1c22886490206474411b91b30cc501b600781e5120201b42a845db82be02442ed4915836222ea487c15d02a624340f285b6861b0dac11b830d0e5a017205ec4e5017924362a882230c9242b245dc30f11760c32247c7ab20aa161c3408855091e40542b785690a6a1cb4397805d23d6079c2a848bb854a080c2db42fb83c622ea06ac1bf003200041e989010bbe2434319863505f611b4111899b0f560354129802300420aaa486c1bf07a60e44905855118f644b406a825300424aba2edc08d0bb5242682a87aa920342b41e445db82f6176c2db40bd8e5a02f2393c1bf23e50f263938228826b0e440df815f030601341e491330042078c09a48fd828a0f920b9c1730a15013e842804f04b917ee1bb85fb255a14ba47bc77b0b9e28ea239c57308e501e603c80710451239e0f28224907b0eec1198391214a021431c83490bee41ac34f81330efa033c06488d703fe025c40ec183103a16da2fbc085214a18e41a483bb067e08cc3d283910bee41ac834869f08d61df412e82130d7e20f2465c1bb0059121e30d879e890b15a491042618ca20d2404b822b03ce482c1c880f9089e114426a848706e6121440f82610a6235f40a9814490d3174c76b403980722022429c3d900590be619f91a905560be4835876b0426179a41ed20b225a03541bb802105f248622fbc3bb04660e4484286a10bee1a0a17ac2f5104b1abc35b8fee85df097c12d85cf06d60bba40ec1911039201e0f18d0720951fd689e85308fd70d2483f8cfb0ca237a430b881e8fcb207c3b646a184c2184c12d42c1869e0b02288d1890d42173c097416b841205ac288471d846644a412d82610c261a0c32d92748bf715c492083768b8b1a545dd447389ca49046a8805c85ff207c9568d5082cb05940a282fe85971d6431a92b30a61027e5888a7915e22c2c15f8adc805b00b404f85ab0b8900b6165802d0cf10b2e2fd84730595186e1c6861a8bf716ac04f82cb0fca03e41b981c70bf61c723f2c02d0f7f2b1c58a8b070f6b131c1284473813e16ac23981c68df7169c0ac81b28c3700e447544698b0611a20fcc397208907be2af8caa836305ac0b285b6828f29fc53990df14dd03d6095907a81bb075c0fc8886805b027c2d581c701ba0b2c119839702b21fe42d381b303da491401640dd805a1ed42d5809f059617140e381590b4e204407c83730bf64a7429684e5028e1cbc2e7832b0e5e03e41b987f901ba06c496980f4828f1c4c3998887259612d404b814681bb056475e80dd1d42023c03e40f58ff20e5c06e81b101ea) (ReplayFast.packedGroup 6 0x3a122e3c63700b9036e475880901b50a96152811d245913ae2d084ea8a9f0e6c98a854e8b870ce48dc88b4802f19ec00b4591851208d428845518472055205cc18901710bc613882f0817316841bf83ab0ee6007c82188510d26188c2d0837f0756007c458813307e6213c05c80ff2052026c0d5454b882a393a297c4bb2469144608d81270055143e427909b10e1073e18d81ca839b07340e788428a1b1a4c24b45078db60e1c2a541ed83da00aa190c3ab064248a2261c4570d261d9a25ec695092d0b2e2d081890ee60b2c4bb44b98af6142a0a6c14d196d00962d083a90e2e0c6c5e5924f01be23b4479828510721f440f9802505e1095e1c68256836f078c82588070dc606da255c77309ba466c91442f38e3e0bca247d2330f41121633880bb1726400c4ae44739172291c17d44638e2e1b8222cc39f0cfa18243cb4419873e19f417143db84660efc47d4115913204521ecd0e71802492c03c431181fe0c421ebc6db063a04f21e9c1370f850f262c987fb0ffa2014811889f11ca49ac35685ae864f0cb4193414d901e23c40a643bd8d1e1ba21dcccb717b501de25c807684ab08e412a437586fa0dec5ec437186d60d7416a436d88ae2c221a7caaf172629e21a4c69316110cbe708889c861b078c4038a4705ad0c1e4118ba6848b163c2c88c68846321641c08d4b046209145ef423b83aa0dd411d42ff87020eac339872510a2408c46d87e325e90be63498d76810b021400442ef81be141216fc7a51489052e82888d92052439c0a58c008597136c42242c786fa0dec55542c182d203ca15fc32f0d150aa61c083ca84c30cec3ff4259a20a2ad212ac3bf222d094e3698aa484770cb407e42378d1e37b2112c4c70f51081e925884d17cd080e34e84bd18ed07de5be8b9317c5079e53f8b931569077654580bb1581072e1d7881683631ae44124119872e0462023c341008d066e2c8884682a7054c401419787721bfa0b5c60720e105961a285c682c3006c0e141478eaa106209ec37f07ad04ce1d48458825f10d409e40fd872e07da042d01f219101e607f809a80ef0ecc3d3404f96661a54565402d959a1a5459f402188c64bfa00dc02d0722008400d91cc80471c5c53b401b805a00841dd8233072216ac0dd869100460cc40af81bf123e013c47b93032352065c06f801b0f560b1c82a908504ba07f4911906f00ee49ec1f280790da202c40ec80fd0d3e0a5c0b08e490e1a19840c18ce7021a12d40cd404f804200b4011833102be247c0df83bb04660e442d5810307be02143d5888d009e1afa042c1bf066206ec1dd83910f4a05ac395871d0bed008e010802d0b56008c097834b010904be34881bb077608cc1c887ab058e065c3bc908500360f9432a813302ba41ac2b681dc810b06fc34881bb077608cc3d2808501be4ac409784df028e064c2b684aa828f06ec042801b0d220eec1198391026619fc17f81470caa096c17c8254828f41ac15587390a5504ce1dd82330722421451d887d0ca904be37985c3204e35b459a8ae30c322cf2042c1bf077608cc1c890a5010a20f483586390002173c09991f504ba032410888d703fe2072011c02d00421a440dd83bb04660e442d583d9037e135421b81650f5604bc06f804f003622240a3878706e2096c01182ab20d6179c1099142825f0eec1c890a5010a41a483581cb0266210409741658d2206ec1dd823307221e942fb804f003622241b886a1125e096a0a3cb5b1546409c59d412f877608cc1c890851476484c957410380a624ac1b840dd94e60f9c53f407580ea2b6206acad501ce2cea067cad521be2cea03ecb3b166a2bdc53f82bf15c501ee025840880eb2cfc86f8aa680db13241284021805a38240168391004246dc03a807b03760d1c04b850f06ca01b423e927f00fa078c07a931b0ff228bc6be85b680fb11f401681bb01ba41ec71b83f902de113c16f853080f701d40168391004246dc1a487eb07b60ef4367806d886e01b203ac02d004216ac0dd840709ae03e45eb8eeb04de3fea036cbd704a201ea010c02d1c1201b403a85db00da008403a8ebd005a0cbc1dc85ab00fa040c06e407d865e0ee4328872b0aa2079448a40758042025c0368021005a16ac03a83d901f20dcc13082c70f564154067807d03c6005c103890c80fb4154946807c819f0fe448c407da15a47446e5407580da008401685ab07b2468411486490f5641548e8890f0a610086036802d0b5601f401085db07220cbc1dc820500ea1cac1838103091d01d648a80cf03ca08ac8f582ee804301f403a807d00da16ac01082cb0c6a47ac484402190a601f4036802d0b56154429781e703ca008416380d5080e135c17a40d58f5641541c886391c76144448b9202804303e41b9881f1b9616dc01088d70fe901f6036802d00fa0cbc2ed82230452079c0f2816103620c3a03ec85300da00b41c885ab00fa04bc0a3821f0c8e0b1c06a41478b5600b4036885300fa03e426b8407044a239c0f181bb037e05ec48e9303248216bc3168bd70a86227444f86572052408c46d85810a16051c36891c3026a1a0417a4135954a49b45ae412f825e47ac82a87ab0eb238a2097c0f906e6089447381e700ba05d448e86cb0a6103568fa825d06d6247203ec5ab09ae214c03682230452079c0f1816100fa177c32382c70f56)) (q (ReplayFast.packedGroup 6 0x66c3378927167e35a41e48c0121ce02dc08741d185262c220d7c19b161106b60fe863c813726a4873809b180101c6038912882b3066c59a4155985e1514618414f828604ca093cc6d177a14dc29f8df9187d02be14f8e450092144202cc1f7187901260c98254800b06d46c98005015e01240dd80af02a9012634485ab086e135414e8ff8800b01641a280af037616ac093800502f60b5c10f87af0edd001602481c3068a1cf42d5815524ca00143b7876900ce3b3420384d71ff63ff474a8fdb0c4a14dc3e081af1e4e08340d682130509049e02c8345015e1bf409381c30a7a14dc58d80970ca208ac0f483c3031e016c16682c5059e0ddc2a88182824f0d140ac814f024e201a0aac5ab0f5d01661a080af078601646c7814f0e6a09149648d3b0256321c8958db30d9e07ac0aa81d10416101c2d741d1805602344014155842607420a7c7f90df5016605781e7048a07fc69d812b00b21b3c0aa820b0b5e12d40a7840682ab34ec0aa802b011a4a82105c4870162082a02cc0af0256091404883ff00b202c410585af096a0f8c203420b8bae227a0ffc0af2592079e1a085a702b21fe439f86fb145e049c04881e90a6a139438390b30455053e1fc906d0ace112c0ba80930365046e29f853d164102be3bc839b015e0a7c0ab832b1c8a32e48a382390416144416a40af85d21bdc6c7839b0236036405785ab02360ba426a86f71b1e01240e18345029e14f429b8b1a829f025c32890830ed6079c20440af9a7618ac09581d30d9e06cc97e836b015d046e17486f70736005c0778675029e046c203414f85d21bdc6c7839b01de053c02481c30b1e16bc44e90230a6e17da0a7cd3b0c56076c36781b3091a121c0aa411b9b1e01241a283c3031e025c32881ff0ea61dac08d814f1e9d01261a285a702b21fe40d9812700920b5a3f8c5ab0a7e41721a7c34f160d0ba60dd85ab0f62205c0e182e90e6a16ac21b84d51ffe14647ed42e98736161c3c986ef002e1e5433a805d04020d042d5882505d2207420342e98e6a3ffc7bd8f9b05d21fc2412c6ef002e19d402e834109ae207604b8752902f169c0ac87f90366049c1a088078122060a3f8caff0e2a2c0a375c19b052630b22eac4c91645174e1c786ea87930e341e44229899216ba00bc5d30baa005a0ffc2290ea607fc02e802b047233aa217cb0103362bda08ac115113210bc3f842458b260912367c6cf0569200e0ff82288fbb3c9c28d8fda854f157c91d42819ec60a9a0e8c285050218c40e846e986d61ba40e8479785262ad2365c6490c9e01722ebc8db0ffa175c36542d58786063c7b1817105a91d4e10086490451175e5bf930b157d1716419852c84c30e3c130448784723c4a0f3c5d70ba61cea07ac1c300ef19cc07a848700ee16543cb81bf003623a444f87fd03cd121e33985eb00360a3c54640f5890e19cc07a87ed164d03d62f586730f2e121c0df85ab100e171446e80f50f5603dc20384d71dd6039c3a945c580361712369c66f092d171636985c50fda2cfc3ee8802900f1e5c24386730ebe11a440385450b89201e3f68b3a8d2f151454345c58fda2cd21e4c3c92071121e3cb86730bd6201c54c81bf11ba1d7c55285c507ba2a745538a6f076a121a2e2c6970b89201e5538a990b26006c0eb846901ea2a94546840703e100e61c6803890072cf41f38b5c8fff2adc2a28abc8feb0e6437b80ef0cf619d440f81530a6100ee583803b16251f7630d926c897b19bc1c584bc8d9b224c176467f85220a3c5c846739586198633985eb0cc22a3c56c87dd0d9a0e3c0b0867f0fea1bae19386ea8feb37e4562467f82c20e3c29b81bf0cfe2dcc3f5c29f03a51f7636687dd0fd51b3636687f50ffe165456b8aa90ebe209c56547ff837e2dd44d48b708feb2e6c5c68b9d12d61d7c2c98b61104e2e623f5cad725462b3a3f1c6b30d72125a330c6730cc21b523eec53702c1198633081608e8b1d146ee46ff91d21bfc44f410f821e026a33fcb751bf22dba00ec6fd068a344c15184e31e9612c40ed90d3003a1f742f98651261119ce56a86730cfe1b363668aa88f4f17ac13d431180ca0c4481c479782c21b5233fc67f15ad1d9e0af872f0a6118660a185b08bd717ac30c81bb158d1d7e2c382de8d9b066c56646ad8f9a1ab22f5c5eb0c3206ec56e42ab8d9a0aaa39cc09121051c9e0cd8ae28e4b225c095839706820bea38ec53716151bfe3fe830c8dd307ac97046e196fe2f7c058887e8da70a3c53845eb8c3217ac0dd8b110ce61b522f5c1bb0c322c5436a85930da617ac47888810dc2242c4748b068dc3006c1cb85ab0f5e2c4c31686e08dc7406c58446e18c362c2a369c1bb036a29e2367c1ad023d1b2e54485cd14e11ab628a84ac8d47131c96546a1872e18b22a7c5870d02153a057c0af02a91a2e34b8c6a846b08d4789467f95aa19c42348545159d19ce00d86708c330a4430c8ad50a8a2b3c39f86718a7e070a331c28d1579186630c82911585186630c8161052219860f185371b722b3a32bc29115ad19562608b3c8c730e5c1a2818f07820a7c4b38d4d1aa2077a316c3450dfa074c8ee876f0ed20a8c8914619878e1b522fbcb4910462be22f3c4c1167d14262c085088bbf199469645db81c60194176445f892643141fe845e87a30f44216843908763a022e8ce8f084e) (q (ReplayFast.packedGroup 6 0x163c2f580a100f606fc0e98aa514de0a5c1c58aa7030e08fa03dc2ad000a03d429b801d0bd62a7201dc67f0cc100e601d801d818e01ec15680390246007402c800501ea144c04282ad01ea1984146871c818f01ec156800501ea14dc01c8123003a01642898ab7010b1bf4258815280f706fc01cc2ad000a049c03d801d055a0014330805901ea144c042853d0b561ebc148803917ca1bf49324085853e00741568059000a03d4289838f03a614dc0d08bfb0ba62db203dc2ad000a01ec07a401d80b20ab400280f50bd619842d580c7024606fc1f0801d0a6e03341468085185d033628981d70341031e15680050f4e02861568059068a001407a851305be15943af87a509fa1bdc3bc87690ede19342f986870bca197c0cb873a80b30ab400285eb00b2098407a4059855a001407a853f00b219843318b1080b3031c05082ad000a03d433081bf0a7e090c54383b309da163c1c48b5900b2224a063c0c7055a001407a8661019a0a340d140cd855a001406640c7855a0cf40508393000a19841d9812b01ea163c29f853d018e06a4814889d01420ab400280f50b1e16bc4678d97164104b60a18a76824f0a3c33040cd848603d2050c2ad000a005c07a403b855a00142f58a8c802f144c3f84005800a005c01d80cd0501007600e8126802f00142d58195052a001400b80a10dfa04ac01d812d0ec22a52096c195035a16ac00280170142049c09681c30b1e00ec0aa889d113e408c0b28823154d06b62d58005002e028409681c30b1e00ec0958b91104205545c7832f154d028605082930401028605081c30076001410540a1800a005c01d8201059a0b140d68293172e2d7c68b8b8f01421c42166c201002e225c1e38722858b08041e3800521950a0654a8269837e29ba100c201007600140e182618a7e2a8a105c53f1729080600b8469007600142d58a950f56098202cc8d911c640a43e7805880a31ff40284059835201468148771031206ac0e683108077005c095805900761bf402881bf09623d2c0a9c59502a616bc0e1889d205232dc1008293155908060e18cb7085e082a028c01700761654028815582561bf42d78153886e321c2034051800a16ac14a889f11b6005c01d86fd00b204ac02887f70ec20b145f6405180b216ac00b803b025a070c44e9029196e227c1a2812b02ca082c0288be2825b23742268651012e135422840c7826e47841b0405187760e3c81190291ada0f54100812c807701640aa803b0526005c02c815502a600ec2ca805111b2031c0e182438a7e2af2063c3410e22031c3688dc111d22fda01dc1bf155e00ec0f5c1c3034714fc5884153913a0144149889d00a240a400b812b02aa01940df80590076070c65b86eb186500ee0df8341018e00ea028d029002e04ac0aa80650346405c09b815309c616141a0812b09be031c0c1809700a101961cc834100ca016c786415580b216ac3d580050b5605520d1c0590b561eac1308aae82cb236c0b28893160105962e68b7a82ab09840e34153838632dc556412d8dd21bc41b84059802e016400e801700b206fc3918896824f4a8c0e34059802e165402c81270b5d016600b83410e0636cc095837110920d8c15181eb08d2070c1c990d3113a40a465b80590cea0174100828b1605016600b8469038622748148cb7113e1ff41a0870302560dc44248363072635b402c412781ae365c20340d7886e16ba032c34107320a7c6cd80491c8a04b40154017802e019400280cd85262a3200bc065002e00140df8a94810b37e429b8c4e80cb005c04280cd013201940e1829300f701ec560409982460e640c6829f077e0a04212407b9bf22ab2032c0cd052603341e385ab000a005c04280d70f5e0ab43fc83450246369c06384370b2a16ac62685af113a40a480b813700ca060c0488097011a01ec26c802b1f7e3c0c04c84f7135645ca066c017019a070c0df871c8077165401d40cd824e02142d58005002e035c1a28595037e00ec063c7f902460e6469185890346031c06688d702a9035e1a281230b16090c37b8165118e4c541b883630546184c05381530fea035c23541538b5209a2093c017037e2aba042c085110e00140e187f7024d021644387ff002e048c1cc80050ff20d043fb815306fa02142c481a3019a05740aa4085892209d404288cf0cd10556046818282a7221c00b87f70b56054c3d582610cf1054e1a08123037e31140aa8097030604dc0a991510e2e233c2d842c58b9a314a12ac29f1051075e29b8df917c106865fe853717fd00e65f4853717d5005e01c8017000a095413d40178ffe06840028a6f0526075c1a28005034200e4162875f002e1c12162c1a1000a0b145d8882717550b1601c81d704ab0eec3d289a4802f1d7c00b8bad0a862ea20ebc00503ae068614981a1151609164d48a7e8343068411ccb4913522cd200bccf90dee0e6c00b80ef0cea207c115c64b0ed5068601c822b0b2a209c11c81a1162908e63af8b3313522c9a115c54503ff2d6c4d48b3a835b0efc0d64039807207fc0028a8c83ff00e4538803903fe2adc560861b076e48ac55a420b87722faa0ffcabf007300e40028aa5000a00e40cd8a9a807300e40ff8b8b13522e120ffc03903ef066c53f41e990da1aa487341e78622439a01cc03902b32d74087c9a9167900e613381590072) (ReplayFast.packedGroup 6 0x1efc95182e90f6a14dc59442e9a5460b7e29b8b4885ab2d6c3da8b2e859b2d743da8b3083db2c0450d8af480930e5c1958049015e0a7c7868e4503d90b169678a9485830a4456742bf852229ca155c00f0e3a0582152c85b15310a06589885b160d09f613b903f040109de122867084d3244400742458036003a08dc58f023508e610a8afe823716bc43d811a83d7003c00d81ea846b14fc57542038b1e14fc46785ae8403058400741ff8c6a0c3a0fbc33903be1db20f8c5852571075e2ab84ac836723643ad419d91d22e820c8d06511d505661c2889f199a229a028c05110a1054e26392f68297164c46940fd865603f2091c3810b2a1f8c43582768143028428440af865602ba032c12300c9042e1d4820080ef144c03b410983220f6a07fc18f06050056120801481eb0ab407a40cd82120aaa063c0c90469030e15686608183160c2d6409b8ef21e2a03dc39705f501b62ce86288007030c00180c0805b15841fc84b50b5e227c3fe88db0215003e007801502a62a3200ed13f0295005600a807b02b2165400e81bf086e16bc44e889f20461ff49858b93164e492c0664015805a01b400a83f900f6056404d8595003a06fc00280ff0caa16bc44f87fd0bae4bec058810d018e3034643402d80f605641c4801500da06740d989a90a7e070c83d810d02de40e43fd902920463004436926b2192037c389868f005a3c2c57b41b382b200741ca806d002a0fe459f828f20362b6444f87fd25f64c2c08680b1190e031c3c391cc833b01ec04d81fe82b3056400e807b037e09120acc01d026b06fc545410b8dc2095a04dc09b00f60054036801d254605642ca80ff83e212d42b084368137007400a81bf254607dc544406d80da01ec59289a9163101b60ce809b00f6042c2a48b5b00da165407f8b5a8137005400e92a300f6042c2ca85d50b5e2274811800f16ba04d404d410b803a06fc53d819d021506b6974820c821700740df8a7b003a042c2a481bf150d067603d85950339042e00e8015037e4a8c544407b802a003c03d810b036606b42c781c3154a0fa40eb41ad954a075c43d81f080f706cc00e80152546042c0078aa307ba0e245538827153214fc0e181ad00f641ea0d9c00f04d200720d6c59317f243245478a9302be0afa085c00f152e042c1ee819d1549042e00e800f002a2a5c9518784802b0054085815383662b02085c281002b003c00a82391539005600e81bf000a005408581530b2a1bcc122920d22b606b459e41538e4e2bb2085c005001e00545528a6f241a2a4200ac01d037e0054085869722b61ff444f901b0405042e0028730802b09f400e81bf003a0014007810b069600542ca81530b5e12d404b865108a1054e44e889f20461ff48ad8a8b249629fa00ac5950f4a0e5453a882715c200548dc87950cea19143f281528217042c3fe889f20362a6a13ec01d037e003c00285430e1609f43fd9023164a492c58c4297978e0c1c5e142958a3a2f2a140c00f151909d68b788d884a703c457a42438a6e2a72114c53d1609082e29d8b0a803b007458a800f034d0076149800f151a2b042ca820b003a16ba105c3a90b2a0014163889d114e09d481490230fa22ab40d5837913460c54137916f1551080e2a28b3a84030edc1d98c0e83bb3fb47da84711d71075e1298a9882a3054415240f1a4d61a3c078419591d620240ca41d3867235d20d6c7fb0ffa06b498041b393522ad20d7c3b5040506b681490230f8d06868b7885881ff08a404dc89d2052439c44f87fd07124bec98580b701fe40a40c48773076e073404d415b8672056c0c140a1832602820cdcb9f0a7a2e8a0cbd029204606563dd90e6820b0c5c0a740c79ae2428a050c5810af21184284407b8d0a23aa007c0c7001e1cfc0e140398a7e2a1a007c1b50376003c21b858f00f616bc01c889f032a1ff40ab834f1c9e0334965871301421b52066c1dd1665003e0da800e81272a2c53a8a7911562a1a007c1bb001e024c0d188650a7e2cea049cb15010b0a4c560400f8376003c36a404585222b62007c5ab018e163c06681bb032a055c1528339001e02140d98567012601145578865156901161c48293161206bc80d8b13008a227a049c0050bce2c541ba8b3f158216bc0cd889f16ba01163fe86f5207204348c5400f8b020044007812907fe14240c1856f008a024c082419596062bdc4328af0819b06ec01cc0390b1e03342d785e700b21b8a066c89d114e408c3e88823042a2c5201cc005019a0ec438f803925ed0596792851b1fb1031e0da80c682c71a4c016415589822b320a9c5370385050e55b82931615031e0a180c703762c2a0a1c0c705262ada063c085018e050c8ad87fd113e06ec37141438376001456e412783762c52063c085018e17ac8ad87fb0ffa408c44f84d1078e31ba063c085018e055c0a1812722b61fec81192f50e2602820a1c53703860b0444340c78a6e070c0638593024e456c08987fb0ffa0fcc811889f062e0c7497a85af15fe1c4c2a184b502c61bec81b843707f61ce2093c00505262aaa063c005018e1ff442880cd042a2c0a066c00515dd031e8ad8aee81430cd493d4085837601ee9898a7880b3208c80f82148077389446c403989822b8a00ec4c1156900161568005007200742f5803a80730e3c15680050cc200e400e805901ea))))) (q (q (q (ReplayFast.packedGroup 6 0x5c5ae408b802e08042c782fb16b90226100853d001e005c04480f50116049c1c380cd0376000c1dd8233002a29ec53787a91ada12d40d940cd802a29e44328a7e8117080429b80151501022600b81270402163c00a885b14f900e604580170006003c01c8089040214fc5ac916b040206ec1304039802a00e4100408b840214fc045827d002e08045ad80cd16b2049408d40cd840604945ad408b802a024c1004017802e0e5400183bb23f60334100853f002e000c007801b16b603fc0458681210a06ec058888b0ff6408c0cb82968117005c100853f001e000c5ad8233077606ec04540ff840200545bc8df903762d92066c2010a7e005c001800f0466006c1ca83bb0662042419981bb16b6022c34081fd08da1afc91188fd21b64af2045c8cf02962a8a00bc01701160334100805901a3219457b40cd83d6022c00b80c3070a164c001800f04020aac2c186f5241e034407f80cd0a16043481c8437211d03465788df91529030e00a8a78802f022c007839f002e0ce406880c3040214dc4328b3481a3003c19c839f01860aaa00bc2010a7e003c04581eb002e03442c183ab000608cc1cf83bf0b561ec44678793212631dc37682371119030e2c186f521b2178433b81df1e12048a045c2010a7e030c29f858f011603d41c28003001e2d6c55380ff019a0b7c2c186f50a16043481c85e7211d030e0d28b5b001e0b7c90780c28117080409a858f0a6e14f40458131001e0ce455381570bce16bc44e889f21361ff493b810d0306047c068809718b904d60d2800f040214dc5a480d1018504c600a800f04020e7c29f85370a7a2e245c38b8306721bd486c867d0cee077c784822a824f0054544412583460eac455815916b1048e3b586471119047e100858f001e000c5998871167d03d600a8a8a818b005413d404f8ca22062021c86515c5005600a818d0006003c10081b5037e010c02780f5075603145488d5503aa2a4c38f82c325ed0316100804f1bf2000c0c6800f036a06fc02180f5018a065446d811f1aaa07540f6411f82462bb207acadd152a0754070cdf915e1013e001800f037e010c10081b5031a2bbc5538d5503aa013a062c00f037e010c0da88a315de2a444d48ae28087047c0da82010086016409380c5152606d4100804301c2047c0938269018a01640ca88db03d90316007839d03e203140928585000608cc07a41278402090c1008059001e000c29b8121a44e2be2021c11f001e06d4100871d00862a5208fc0e10402163c001800f036a08cc1ce8b5d154e0e1c29b8b490b0a06fc09281f1162a03140828b0301eb0efc0a881211c92056a070c003001e06d410081bf081a030c070800f0402000c0da840d018603d44328a9a81eb003c001840d040206d4061858f086e0b542d740e1837e06d40d340c38b1e000c58a8aa708ea0dec0828c4d05de2c0a00ac015037e08042c7827d04d214fc5888b2f05522d6200ac015037e16ac10080170dca08d2045c53f16b500560df8201002a02241d081b504d207c405885ab0f6214fc9308aa316762cbc3328206802b0054100408984ee2d6a00ac2ad0a6e0052001c0030376022c070808902aa030a070c089158d030e4308acc81172b64044c0c30112022c14883b5001e0aac0b08b0914f214fc34e81af18ee2c1425a81310ac2031a068c5ab04c9031e0078b131622483c155408b8522022a061c1bb0005022e0938002811306d4001407784860582021cdf9073a07c4062812515e20544452815b06ae08a200acae5168a2d244558b0a8007000c5539303151e1ed45fc8a9911e2220400a8a91000a03d429b8a9d0f7a329c5528a6f023614f40ed83f9152d0056100930300062a3c5538bf911d6236c3da8a990a6e2a7400a8aa5070e094425a84c90eb62a5a00ac003151e2a9c29b8a9d0f6a2a64007920f04c1000e00180c307660ab403b80f5000a0e5c2ca804309da04ac00a8df90f6a2fe434a88f11aee203c4408137028204ec600811f01be02240458ca7018e094429f84c901a2038419e818306ae246c18f8b2281c300141cb85ab0f5e18b41488b1081a329dc3f58a86811700141cb8af50fd6080a044c3930f7a2bd200ac043025603d42ca808916ba005429f853d16b6336c592401596660f2c1c683810029022600283930f7a013e58184750c31010e0028241055a01dc07a80c30b2a013c6fc87b517f21a5447588f11aee203c09b8141180214dc0708b29125a2be40218b4702460bb458581bf1501013e16f80f4808700142d5890b20aa153c377871b011616ea00ac1350f7d000e3b1804f07ce2b8c100804f002a119c06882eb0a6e0e1c1f38773076616540c48bf90d2a12f412888eb11da23c48118d77092e132428e851b0a2e236c311814102760a5433586670d6a20bc82980e108ba1fbc36b82ed0fbe1f9c3e2885d0f32000c1f7862f04e21f2404482b30562010a068c59517f223c434a8d7711d61ff41f387730312094425a8517105e115400785870d02125405880d1111629fa027c7ed167d00562ca82cd002a19cc42d8aca802b165416682fb048a070c00a82e90606013c4908bf91aee23ac14a8141037e03841768a7c86070b342ca87b505f72ccc42d8aee85d30a443df42cd848a070c2ca82cd15b22b2c47482d5832e2272166c277048a070c16682d50522) (ReplayFast.packedGroup 6 0x1a4c60c41a3865631ca077d23f08062154077419da64e05bc1e740738f4601ca0cdc3ab1b01065e19c83250bc2177439481ff03ed00ee01d889280f3061c3368078832b133407f417186520952098c0c3112606fc08840998e9e04c2044c1890b423942032c2910035011e084800f008e0c6c0a7404781320a7c0b8804700ca02220b8c00f053e0c540888811038e0f042cb8d93040a006c146811b072e078c3e98d511e1a1b440b8810d1a3e030a0c8c8eb11e22f2c3fe88db101e477c0f34079871a1c243908d6911b200dc81481cd035201e40d5418d83620bd435986bb200105fe2cf81a882c338cc40288e50e11056e222804b237905663a781548007000c1b34155800630120a9c0031271053e0018afc8297000c265413580062cb2098c0030aa5049e0018b42824b000c55041238006311a08fc00315d1046e0018aba8223000c542410f80062ce2084c00316a504160018b1e809f0edc2d0824f11d6202443681a90e260f4a002c335077e07f40849223020a0d6c1859147000a013c0af90da800b04242699223023604444948405020a0d6c0fe83bf0c62194c93387590a0a1d5419b800501da0e741c882332096070c0e39325023e14e4087411f953a489c5a4411b8212488c082835b03fa0cd434d4111a44604240f2825f03fa3cfc3038091044d043e0bf92270391042601c810906b6141493488888213488c28281fd0466028c00c9213225e47cc1f281e51e7e181c11341058466497c82c40ff8afe1e8c2df40eb8ef61df402e40c78afe031a068c1e3072e412c2c88f0c817f000c5878afd062e2ba201cc039008e0a8447c409d87021dc446888b1027a126442788510cce19b43fe8e3302220acc421809d017e1f8414887b6819b176c0d4405187520dfc468813300a2213a062c0c50199021e0e08086819b28cc7ce874720090316368874114661d347cf40878072000c043408980062c3c0448aba8133000c5748b0f063a2d4a044c28d15a5021e066800e808703dc0434039837e022400a81c3008646a400181b5038200540e18ae9161e2d545ab8aa115fa0dec6a580391a6a3702045c00315a62d5c55082db167100e60018ae900722d52043c0f909aa021a044c0150386010c075836f0a61021e0018ad3165a2a8415d8b3880870704001800f036a2ba45a98aa106f60c740018b571672167c3c04015837e034400a8043013207040da80c4808706d406881c10086030c00a80650115010e06881c1002a003c032800303821dfc0da804315760df4044404381a20704021808681f70efc10491af1c8903460e0800315d206fc07d800f01a2000c57e8387036a03fc55040fb81f6003c0828003067203340018015077e06341ce8233122233c41ef8b4302f614e458f8cc30ea6173a082c00f01a2000c00a81b5165a2a8450d859b11b2426c066800310e22ce207fc59b020903ee001800f01a22d4c36d80fb00061dfc3d98b53063a1b6c1498abb197e244492c40fb80061dfc3d98b2d0cda2ce426a84bb1e5503460018b5501ae003c06881b500062a841798afc81a3003c068801501ae003c206800307562cb459c82ef098503d60fe918681af000c5ab40d1800603361498aba818f1e8c19240c580062a8457e8df916ad030e0018b548117003c001838101132a845a98afd0b360c6c0a7408780062d543928b428087000c29d8b52807349345a1402d882e021a00ac0150382006e0018ad2802b0a440df800303822c3a007c003161d00163958d88800700e4021800f040200141cb8003002a00b40c88822802b16ac007800500061a4401c877f0f5e022402182ff003608041cb8015150e18b429b8a80807302240458043001e00140018233040200b441188eb0ffa152a016c0430112003c00280030466006c01683c300720342045c0890086003c00280030466006c01683c30072080434880150b562a2453b854f0e3e1a8c53e40898086003c00280030d2216ac045877f0f5e02240078005000608cc00d802d078600e41008691072e2bc4411853f0c362c443168b0a8117010c0078005000608cc00d802d078600e410086910b562c4c578854f07621c7c0a98b068113003c00280030d22030a021c0430b56003c00280030d221dfc3d7800f000a006c10085370a7e2d243508b5a80872d7400780430dee001400186910b56153c1a280f50402163c37f8b3280872d7402180f506fe003c1008005000608cc34885ab0a9e080c44f87fd00ef10540cf4043801e00140018691162900e61cb86391972055c19587b901f63852016c00f000a000c34880c4802f1de40848048801f010c0458089002e000c007820100360e442c78039037601dc832916b0336227c016819c8117010c0448201002e2bb49518234808700e400b804315b9022600b8ae50a6e080203bc017002a29d201ccaef002f00e400b80890116035c100853d001e000c06381bb019a45ac54b802d00ed03360878aa4818f08042c780c7019a0eac2ba815906a50336155802d1609031e39e80cd018d035e00b8089011603fc100858f001e000c06b916b03760a9206bc0170112022c07f82010b1e0a041d5815901ad03fe00780ff0376000c5988225154903fe58980cd90ca2cf2016c5810402163c016408b819a022c04482010a7a163c00b80150de62c942c0802c819b)) (q (ReplayFast.packedGroup 6 0x4d62168028826312cc2aa84ae824f424c2f6878e824b133400141238382000a08fc00315da2bbc0278a74823715f400141178af6000a08acb09162a0be454a411182c61c0206ac0d51545043e49284488213069c34a868a820b0f44229802881eb131401440ed8afe000a02dc05b216e140423c8d9e80cb102c014403988a206cc014400f822a00a2006c3ed0051000e006800f00ca000c14980390235035e00a81c2811316041c687fd11b6095c0cf8bdf0ade177a014c0c300520222066cc1508fd022604481228187071400640bf89be4712059c293109e214481480b2805300a459240b38b3e0ea40668cc680870ca416940298086030c53d80bf01ae00a43fd884f11b20a4c4688b2315620c545bf8e33238602c415c80b2805341e40d283ab2052408c9158029244e07a423740d7a0f216841d5810501ae213c8149023198e06a4436926b01be04dc389868f1e162bcc2318b210f3640da06bd079020a0a4c4688ab1073e1e6c3409227046609740f192788087010c53d80c383820412021c04316460a4c0618af31562001483c40c387560a4c58b8ab10cda35a424c80b1062a0c5c059c1b715bd010e08280b3008602fe54b81bd0209010e590804315e641e491380be80872c840828463008502fe2d083ab077e1fdc0fe80c3017e213c8149023051606a4436836b0625030e18e8293179902fe4d187a106fa2f3205bc5a1076e40a481190e70f3a4c4409b87130f86070a024c3bf000234a402440b3838229ec3d1873d0efe40dc45480b30ff6408c8828b18816740642078b2315be0524590408b9962460c6644089838a2c12041c55f2645011e2d1824a8087070453d402985262fc200ec4050906100a00dc3bf01e900360df800382a604440148109008e049400e814f01120ab4006838d01ae000c041400d8112007400d800d008e00a408880c3112e049c092814f075e042406b80030b421e7447588f10ffa203c873808b0712046c23e86910085022e09b833d01d902260888029008e006c00e811f070a047c0a781250212035c001808b0776475200ec0b70a26006c0068047024a00a4084811102a6035c059811f003a022406140b7803600340238125005204240e180d7017e047c28380c3072a049406b91b7016d02fe06b88c9016f37e40a740b3803600344644089872a46da006c00d0037011c0e3400d808e00340a78089003604948cf80d68113011c09280d707ce043a006c047024a00a4084811105ba003405b80c3072a035c00185a11bf22fe434a8bcb038623ac4768d77068e1ff441c8089023e11a409380b3071211cc08d40b3826e2fe447687cb11d61ff41a381872072067c08680b123c202cc082811b0c8208fc170875081130ebc1c2829906320bc404440b7822200a40068109030e1dc41c680b7023e1b6c82888d911be238c1d688350f9e08b4117926316fe046c0ec80b1238102de0238125001a080c088800d16fe02c410280b38676077a041c191247900360888029008e049409880c3003604241a3800d0e42347c33786db0236020c08f400d8262030c1c6877100360ebc0848187017e003408f829906321b6c82888d911be238c42188350f9e0af45bf81d90162091c47a811a801b0d1c061801b075e042415686910236224c33788d91ad240a405980b7001a06a42cf810e801b04340a98137027204fc8f0800d020a1fcc2a381168263006c1dd82dd0212035c0018df9254e21b40e1811f11d623c4234833d0d221ff440781270236439c1c4813701db40e408691e102ad02fe3bf877102120e441c7811b023e04c414c83190db6237c472884b106a0d52023c0ed026a04440dd800f06fe00a4023810901ae07fc0cd87130e2a070c0b48c7d017e03b20abc547020904d619a80ed822206ec007837f0052080205fc15701ae07fc08f81110376003c1bf8029008e04240ed88ab03d6066a014c029037603b409a80290222003c1bf80d702ce02fc0ff8781021d059e1cb81670036063c06181e318f21a6447a418f831e0f0c1cb823319d60d143bc86f71a52349415a8233072e078c20c846b18f1059e148800e82330dfc6e08bdf0da2199436087d3021a47b408c40ed82ce003c01481350672019428281fd08da03b20b3c1bb005104d608d802903760a4c007402982ce04d409281ed038e049406b83b702ce04d4088801b077600a403c80c283db20340874167824a04440a980d7038e059c00d81b501861a9c1024167838e035c0928111077607b43af833f0186046c1c6889303f623640b3814e83db071c1a580d7024a04441038333018607b48b5866f0235081e0e380d7029e044408f838507760d2c0928207074a46ec08d810f072a1a4c36980c2840f047c1c283bb0f4a059c06188d922d604c408d41b5897a06d2102c28f0235080e3fd902921be043a100c047001e035c001819b03ff167408741f1853630020f6c27517bd07ae0e1871323c9079e20092db05f907960f1825d09e23b640a241df836e22e406141db801e049c0ed81110226047a0edc04701ae0fcc08841d58cf61b9a0e4c04b232d06c6194874a80f30e340d8807881730a4405c41b58d2a49b46bb8fa7106e23aa03cc5a10ee619b41c6850d00f106ce0d9843b0872108474341b38ba210fc2148fd08363168496041af8cda265c38441a7982e) (q (ReplayFast.packedGroup 6 0x2cbc0ad8ae1065a2acc0d092d080872ccc0918a7d045e2a640ad8ae108c62bd43fb804325a1056e001815b038229f20adc0c3160e056c0fe8b29004e2cca0fec00302b608bc54c80c3160e09fc42780b71665056e0618b33045e07f459882ad160e056c53e8b2f00061e8c54c8209090205b45948713033a070c8eb8a0906722bd2104c22f15322c1c1488acb062e2bd4913820883fb2ccc0618b0704122c1c1178a99076e0e1c0c480030482070453e8291013a481c565831704a504f6790851d1fd501d67d981ed1fbe00a4110806f1f2641c43a3820480a3000c0288315037a04f45538aef1016202403a81fd011609240e1413d8526010c560405187020f3409e805110a21b7c5778327072e0212028c0031692061c1c083cd10a2093c0e18085048206f4553859b013a0142066c00304aa000c0e08a8b16ba09645818257019909661d48381000600243bb8851049e2d2212bc00303822a2c277804315dd03365ae80030e7a070454581b9037a2a9c2778aef019a2c0c0af832b154e13bc577829f10b240a44148074819b13bc1d4831b0eee033459f4255837a2a9a0eec2a7020106e60018abd01862abc0e08a7103ba06e455b41dd957a053c0e180c3155e2b040ee846915561e84427902304b107760a781c300062afc0e081bd14e22a340278ac083732b0400181bd151a009c2318aab155a0a443fb8aa8831707743d0414f829e030c557414f9582053c1178a8c829f2af492888f1101e23ac3fe81b9157e0c841d587150b32062c47f8003038229c40d4814f179506e60c58aab157a06e455683930a762ada117c1bd000506e655e8ac124a223cc3e881b9107629c20dcc22f03722a32117cabd0006073c0e08a7083172af44558ac081cf2bdc0738ac4819b167c0284095833e3d5a037c0cd0316182c327806f0432077a037c095019a062c30382551f2e18247fa860d041a182c7db804123c6204c3528f791fa601bc5b48f61045d095630580cd0316193c35790691f72067c7ea422f84ce34247f9418b84a2062c327864d0c1643743578fe7033e3f2a0c5c64f0c0e18240c58fe1033e22420c5c64f0c0e182c04a818b1f22067c7c5418b8c9e181c0c5821909ae16f41178f7f04ce09b4684900a845f181c305860d031608647bf8fc91fca3d9c1178b688317000c327860b0b7a00a2019c033031508be02084fa805308bc0df80291f6508d627a83f6812b025411a82518b7a000a04ac0950442182c7418fb30c9e06fa04ac64f0052088430686070c1217c41288e711d163a24020809484a3193c0cf4235819a0884305864f03bd025624484f51036217c1fb80950005077e0ef8e7f037e3eaa0efc029033e3a120d3cb1105222b5204ac467042e0884066860d0c0e193c269820d04a20904494809510261a940d38d0905c60e7411a8019037a44a20d3c1a71d0a39dc7ad8e92834f069c0ef80611ee5094623384d30c0e18241288255142a1b641ac835d20d20a0c36a425588ce0a72128cfd3034e3a42066c64f03d603d4593864f019a12d43058607092607ac0588003038229fc35c8d68819b193c0f58609019a000c2948b3c819b000c32781eb01ea000425a864d16120334598857f08b208261498ab2819b182c3038609124607bc67784930aee118459e8b3b20aa054c3f480cd15c62cd436e82088333059c0cc41df834e077c7ea424b8f4646b2123cfed03763f4a122c55f02be157429642438cb206da11bc0390b7a08ae11581bf046d08fe1bf8162846f3a340c88fde846b0d648d5416582ca147428c8f1e845f3a0c0cf8e8c845b08b477281b31dc508b60c781bb1dc108ae74b81bb1d1908a60dd81ed1d61051675981ed1d71021e0a2825c809b013450a80870a0506e60dc800283e3020c080414b9106052a0eec0b7109d066607a81dc825704ac137826b1e2d04ae763826d1d91028605e81d4811f0fe43bc80a1011e112a08ac0030b46070c11480030b4a2a540958b13162a2c2492588eb022a2c2c2ae856704ad04ae0958003022a2c2c0f885a303862c2458a85a5152a1e8c349814d0b862bc2095c0030b46070c588820b1622000c2d181c30ad207c409581d9099a4382095c0b10006168c0e18b1104162c4400185a5152a2c541db85a3038648a447587fd03e2159c0ec906d021a04ac00a8add14f20e140cc41f1960e000c5848457162a1dcc2d28a950312168c0e1858d0d2612ec92588eb11de1ab441641158006169454a8b1516121c3c00185a5152a08ac58a8c01022a168c0e18b090b6616d426e87730312163441681f109363f6a115c00316122c542d28a95101e23c492541158006169408a41f1876e1294251852303e108a600a8a78844f1b0c2e342258abe0402104c2090366067c7dd42099f5e04d47eb4207826a3f02102cfeb033e3f3a0a5c4170295080e20b83f48403105c87e41ff882e104a0fdc417082100a621a802883db10cc01441eb897e00a20f4c5470051077e218802883b710ec01441d98a8200a20e3c539005106fe21480288377109c01441b3884200a20d3c41f0051069620e8028833f106c0144191887e00a20c7c4390051059e320802882c70c6c85340d18682034204cc43f0131056e1e3808682af182c0ad415381da4be20a4c1490005053e1c6831082731664255409b8d02026a075c0eb0c05) (ReplayFast.packedGroup 6 0x24008812302c6031403e82610d964784272810d20321fec3fe897710a209fc577407d826e05bc0af823100fa167c17c813306362c0a062d143018a12ec3898b3f0ab605b20b1c67d08d2004411080ed03fa1e1c69284090cee1e3402987d303c60a8c16b805d02f605bc21581e6819b014c06180430012004409182210f5a1a240d2823b0106033403b89770ff6213c46c87a114362bb41868a88817f088405f410f820205d401c4105844201bc2954009801208bc55340778bc6061407681fc8013030c1178a9500a608bc0918009154629bc5528a9b06fe1674882829302c60a4447781b915262a3c3e6868110e2010a004c3ab00a608bc0618665024608843bf87ad03fa158c08d928b0d1223943e88381154629bc148800907ae2a3c54980fd1521014e11080ff002208bc061812300a62a945448b5d16260dfc32b8293157e08cc9138b01020a1fec427821500ee2bb2082d02324962cf2029c66500a635a43908bdf11b2239481490230fa202f454a8913162a06d404d40bda0460a4414980a7154e02b68828a9a814f408c81480b1071a061c3b883a9039a026c5608051036e2c0c10a8aee813700dc1ec40538cca29bc53c8a8b05220a4c1c08a7314e2489c53b8d4b2515011e26f8254804b02f40c78206802305dc1108011023607f401280470eca0982023c181007100960c08039030205dc05682210022046c0fe8765066a1712008c34d02ee05f40c0822f0186048c02380a7044203b40fe878d0f0e08c40f380ad0c22102490487790cca014c00886870cb6197c958804303721b5414382f705b201f42428a6f150e2a2c53c802514ed004633280530c221024008822101da07f444684e5013502b64928450814f06040bb8047044203b40fe878d02fa1e1c11881e70ef208bc0618665024604140878607066a0d0410e821700a609942bc865d014e119434380ad04b509963328053215e088407681fd0f1a1e1c11881e70ef2139427386cb111a197c2fd83a3078a0a1406f804300fa06e426184851515079e07681e7020a09860378530817f045c05f4047830200e443481770186181c34183350bca1eb4399804684b303640529020838309640d981c084b33e240cf8f8e8147028c0c781bb1fa9028e7ee81b31fdd000e05180028197032c001418b8316000a0eec1dd0005092e125800284af4c9c00141f183e2000a080c10100050136026800284ab3a9c00140b7816e000a129d0970005093e25c8002849348dc00142458c86000a041c0830005007600e8002808f011c001407380e6000a121d243000506760ce800284831e6c0014195832a000a07fc0ff0005013e0278002818f031c001423b86d2000a11bc309000508c694c8002845b4c6400142298a9a000a112d239000508862d18002841b169400142098f46000a0fec5bf000507562dc8002839316d400141c58b66000a0e0c1351f0d06f624e8625015503860708b14835f2a342538a90834b010c59d8a8716b201b45ad419981ea010a007c44f001d0636456800282973c6c28d8f92824f199412140ab829607ea051c0ab0146427a074c2930371032e1cf9237212622343618904817b3fc40f68fba814345f405040b5800602d42de8126816b02f405a8002817b049c06580bd2352057c001819901d214c439784d300de068c0c686c883473fa40dd900683433fa40cf8fcc8333057c19a8237005206460e48c80831b0754762416ba0d20632093d1a902be14c4093806f0071056e0ed81b3026a39f2093c15f0a621c4c06591a90302000c0de81c1264e03a40bd81c500de049c0f5815b15362c2459f816d14fd056e0f5855a824f450c093815b1f1e3bf427c8c2882b7067c0dd8fb51e463c04280803d0419049e7eb81bb1fe101be03790708197057c00185a32442032a06ac0d51c3a064464b40d583b6063c64d40cb82be14c4093800302d61cbc8f5872d0f121e1c2de81c5038206f48d4815f020200e42b7817b01de032c97292030e1a1a7c30b815b01b22224116922301aa07a41608b0a82b7097c0ad88310332010a0b5c127000607148d487ac82b708a40a281b31d6903be02580ee824f000c0af85a324420cd40ad91a902be060c8fc800f024e05ac29841278b461824298852d0e5a051c2af812682b706840af81810a621cbc39681c5044a068c0ea847d21260d6c0ad41a382be168c11284d30b7d06860af932723521a340af85310e5a09143b385a30b7e46a426981a103aa42520d0c15f0a620cac0bd9327038a0a7c37c839702b720a436a40e9865605ec21282d706b2084431e40cb86560a7c05a87670b46057c0d184251e1a3d441088e15061e451c1b2872d10ae017407c80ca816b168c0af922080db0e3465188e1118621dc46c909b204619b43b8818708ae492c25d86930b3a06bc82f806d09d211dc91a88450d7a12b405a81a50a3e01a4074886703fd036e2428ac080f30edc03c40438086030c5834043845e2a64599812314fa056c570804316620524597846315ea1fdc2504043845e2a6459985a1024629f41bf80db15ea352c5ef80430d5e410a021c043165e056c570822f15322ccc0918a7d01b62bd41a2823115660dfc6a590d10ff6046206dc043165e2ccc0918a7d045e2a640ad8ae1065a06846ad823b01b62b2a0d0c12314fa08bc54c8b330086)))) (q (q (ReplayFast.packedGroup 6 0x3c8400782791e621d2403083f11e29018601a8f2900fe003c13c8f311e4222f401a8f2900063c9c03f800f045213b47908d611aca22cc45b86a52162026478d820f1e32071403089c109fe3cbc0548eca809b00d4794803f83763c8201ac0031e4e00d422384d28073013479040359cde000c79384d308823c7401a8f2100c600e479786250c92194401f802d1e621f5487c830503fe3ccc2898ed4809b3ccc2988519038500fe0018f271e42018c22085c11e3900e673780031e4e110478e80351e42018c2e0802d1e621f5c3ea9091216a43e41828f3301423cb42fe932d025e08041018f151de211c427682cf1d4a01340a34003807e000c0d98f208007046c23384b50176091410680031e5200e47378f210c4201a4765902d038614647998075093a3cbc30e807110c501d654d8bcb167d01a603480aa8073000c25a807f0071000e0018f1d07f2119c0ab8e6f1e42018c03a81bd1e5d01d686786b91e59000e09a800307d612d403a4003807e119c05f83eb096a09141168f21041a433c001821f1e5e3b2c78a849d0c4a01a485d919303f502fe35d8f288157127c05540bb84420912009c6c50c2a15e486680128143196c05040a59aee2a52001c003205901d622580748143183c113405b814204a4110805a814704b453740a18442011c1ff805b80b640f2046c4b5158e13ac584405d80fa05e2025ca9b15262a54553823f14dd00fe01f84bb008500fe01f80c3018a08bc0918b3f14fe2a6c025820900860a4414980b9159a2cec55a831b0ab6005c57b404b896a00fc06180c501da02840e182911bf2030c0628293159a2bdc9138ab4807f010c09184bb167a29fc59f8079045e2a6a00dc0c3003601040e1822f03d62cfc54d8b091bf20a4457b8acd244e00863cb8b08803705d402081c302ca006c3198637014a1ac4051401b838605940bd801b007e01f4010403f8096055c05d91bc804300fc0e181650e7605ec0918181003608bc02583fd08be054402e807100420dcc2db80fb01f1008603880d3047a008435f80f8803700fc0e18165009648fc2468611215e01f439d805d0036054432f8f13011a00aa00dc22f003603da03ec4e10d86093a01fc04b007e1c645088405049601f40e18175033202ee834824701461aac052cfd10a363c8a050c22103f902560678aa2810f0dfc821408386fe04ca03dc07b03b606fc7ed407b9d1a06cc74a407781da424a03ac15b03bd016e11088d70a4e02fa029c0e31611007600e819f03da3f7a020c17502f6025c006846700b601dc128853100ea1cf403d821f04321d5403381a100a6180404a888f0082078440d885f046901ee00e819f1dfe05547ef407584c200740cf8eff1fbe01d40aa405b811a024404b807b001a08842f7805b096e094408d8175030205ec12b815710aa1e3c3b782d70d92068a03dc097012205d4004825702ae05ac8de4077801200340ba822103de14b2029c73d00ce3bec78e8f7109f2001e15c8006803b3ecc0dd8fc2801b003404b84d2801b01dc0bd8097012200740218199001205ec0238097016a060409180c3001a3e2477c8fb700f62d14543811315d6014c35b8fb480f707a457c831b161501de0bd80970122007402381810332010c03d800d00ee3e2203ec221022e137c11d817b0eea00443ec817280f7025c004846701ea19b401f800d1f6d01de11080ff0186025c233803f016a0234048800916262c0418b8aed0ff206647db8b13062e2bb4233829d03c60e5c043400d8246025c0068a8108ce00fc004807701b22adc0d680bb043e051203bc097016a2be4091800900f6097c03b91f280f7086c10f81e315ca01ec18b80c3161501ee0f68f9480ef02940918a810012096412e8ae507220e7c5858273168d014e03b80530ff20044004822100f618cc24591d100de17140a9834100f901ee110852b01061eb42988177045e01dc029812300f614c409b81b905262a540778b1080fb025c0ae844b0442149c0a382d7241202fc860407780a608840b785310c661712029c7f90012048c11080b502be0cac3b3810103e214c42af856f0ae215cc029817b0896182c07587ad02a61e242e582890446144411e830080a70cac0af91e0804b0e9c5ae4011802208c4012823704ae18cc0af91d0804b137c087401182de095a004c22100a601dc03e800909be38dc99082310002041421e817b01a900261108077023607f400480530186033434080110372040c0128137124a02842e2410383a206e2077c1b9004a2cfc57b8b0908c629fa012c2f905262c52008c22100ee046c0fe80cd0f1a1a0403e8053002208bc0918103016a00e40ba80ef004a17140878531038215bc30e863b0e9a094c0518baf22520a140844103812e00e2066c0770186088408d81fd00a61eb205fc11b0326415a03ec22100ee046c0fe805301861e1c3d6407780a6088403e8077017e08ea03ec0430cca030c004807d019a18fc0628b0908ae088458a86930596230435e40cd818601f406280530022450c58840c5808612ec58440bf8f0e1a2408180be80fb014c00886650246088402180cd01da07f43c3807d150e2a2c53f84bb1f32181203ec0cd00a6030c0048293037201f45ad8b3b220a069c4798163244e1f4411c8aea80fb033402980c300860a4c0dc867706fe088407681fd0f0e) (ReplayFast.packedGroup 6 0x1f34256845b0ab200ec4758773078e08bc011846700920dfc3118037038e2a7201bc37f220a23ac3fe80e505260be47279039027600dc3a240498386035c0e38a80804300bc000822f03862a6c59a805300924c444118af70042005453f4021967600bc1e3802101fa0904571920d1679012654d81c311d623c43fe880f01ae29fc8ad8293196e2b8c55a804915ed014e1488acc80770194882869311de1f34098402f818600bc0e1803b1622082c02980970319014e061803b005e070c0ec8b108077000c0618b15007609140318b08807708bc061820916262c5454a8349005e070c0618b15122635dc7d3926b028223ac46d80d714f2014c366402f8076030c58a822f152a2c2434983e700d62b1c07980c300d202ec3d680670076030c1178a95162a01a458483e7158e489c55787f715ba0e0c92588eb0ffa456c0178b0a80d704dc0b480a480d302d401d4067824629e202fc7f7001d00ee0618b150006030c57883b112262c242ce869300be019c0ca822f02462c4c54a8a790f3e0be47d3803b11d604fc02982ec80cf017c0618af116121a4c2ce83b1122608bc54a806304121e7c17c8fa7162623ac09f8053024629e401d82ec80c708bc54a8061800e04dc17c405f845e030c584859d15e20ec4349879f11e2203c47587fd152a0b1416490e7038604dc091805d14f21eb402f809f0736094400481dd01624c2c6718aae80bf0944008405d8176001a02bc1eb00ca075c2924051951601445ae4055a4da026a014c879005101361a1811880630a4c018403f807e14c2017c02f0175012e10491d6808b0494083403f81da01aa01ec0ed064900e607689dc806b08243c84033841246e2018c189013900be09280c0805b0e5c0f2402380460edc1d48b1480472a541d58aa68007030c08a80230006088406b81c3041a15ac5518aa70526012c4558a8d152203f42114029830e115c0058515105d008e001822101ae08345378003041a045454d8aa7220a23ac3fe8023154a0524548829322b62a341218a9c8047000c1068aa7022a2a6c00ed10511d6236c8e186d117be199444983ab240e06ba001c023003a1dcc001810b0312088406b81c30aba0454088926b11d623c44078c01029a03746bb829301ce0dfc09b81410c460a4436a8acd0392038c0cb82ed0049008e00e8003022249ac478880f11d61ff408a822101ae070c600814d01ba033c14980e706fe22ac0a78291158603446e281b0803b000c02281148007000c1d481148007045401182210006070c014801d16b600b45818cb71412072c404802f15dd00b611081c30aba01445ae82090bc2090c0638b490bba07dc32281c6803b0074021802900062cfc0118221038616342b581cf160603f4577850f04fd0076014800300460dfc11081c30b1a15ac016803116b6073c58180fd15de09fc18e885101061ff400e40318442070c2ae8567241e187c5ae8aef00a22824581402d8442035c00181c30ada15ac5a4802d1dea2c0c29d8cb703962d6c404802f862a05243fe88db02322d72016cb490de614ec1208b5a8053000c04240238442035c54580038442035c0e181151bf20a4c001801f94e2489c53b4003876e1634014886d11e2203c0d48003039204dc11081c3038a1f74359851b1fcd000e08a8023109e00a42c683b710da23c440781a9000608840e1801f062a022c7664003826e088400181c280530454011884f003e0c5411081c31bf20edc3898029101e23c4915926b077a2bda014c22103860edc2c69296804708840e183b70b1a40a481181a910da04dc38980038392000a00ec137003a0724003401d824a1722001c0030a3604f200dc34d0edd004e0118a8a801f0374537400b88ae1e0a003c007003a003c10c8007001e01040e1801300de1d540d0821f0302002a009c007040a146409e4007801e000c003817b003601040e1851b002604f402e815680273f6c0c78fde800f003c0ea8041038607140c0817b09a611e40148229042213b4000800303b2146c0a58e191dfe3ddc00980071fd100a6007804109a611e40ea81c3038a06040bd8001000600a410c851b001638640098fe88053000428d8e191eae3bfc009803d0345002e00181c703b2146c0a58f7700163d5a007c07b0456003c01480030a36070c130853104ae1d740c8400f8006003c014805500ae3bfc7ab802f038604f4016806e805f000c1308531005b1d5401e8fe8801f00a4007826100de04f40e1400f9902402439e8e8d1d6e095c01781c3027a1d540338fe90006017c04080330faa1f6c7ab86a5107e084c7bb82e703ea0a4419140039e42000c793800f024a00b40df8e6e805b00b479480031e4e003c092804102f6060401c81c31e3601bc032819f0eaa087c0488f1d1e620b5c78a84a920120adc796825f049a2f42016c0031e4e003c092803e801f00b4778800f1cde00d479480031e4e01342218f1d02b2060478d402d801e05ec737400f806a3ca479080611de200c40078f310bea22fa007c0351e52000c793807f00c200e4007802d1e2a08a403e8257030607147788d611aca1d5c8669157066a3c6439b9089222218dc929812a805b00d4794807f00c200e43898183062a3bc40188f2100c618840268d631abe17e41f8802d0e921f541578f3121f23c640ff851322ad018601a8f2900fe)) (q (ReplayFast.packedGroup 6 0x14580831715da420405882d116b9002646883150002001c021866d143635a40b088d90162002418b80bd203a06dc57540098002010c3368d69143623640b0829111a20c541498007014e000480e8aff000a2b52003c22f0e7a03a4091800714de005c0088009144e00349138a75091e29da006c123000e29bc00880fd0019001e00b83c700460dfc00c800f000e0f32007c0190022002439e800f0029006600b801100121cf4000804308c602e4149831d0372420401d40178e7a0f1c0918a8b052606e40048023154e005c1cf80110466416412d866503c62bbc13f831d109e214484d87fd10ea40648ad810d169200040218a8b154e2cfc2cf852f10e20fac58180470396070a00bc00100862a2c5ae802102c217a4577810d062a22ea008c01100121cf40008043052606e4148842315b2118c05c8ac5063a03445614013a04640a43b981cd00a9004609182be801f0a4c84081b88013000409180d90162010c00d8013001e00241bf88b11c9e0c6c40288e51946004400c822f002e108a00cc22f1525002609180088027000409180d900360e5c00c8013053e0cac76c912f0a0a0afa009c0190002048c06c801b001b048c53b831b00022a2c00985a11bf221b40cd81c311da0d4441c92c303e600344cd40198752000409180d90036484c00c80b100860dfc4588e4f05220c5418d87fb10022014811887711ca328c00e802d0cca257457b401d8002048c06c801d000a2b5a00ec01715b21d1c436401b8162006c1d4801d06fe22c4727829106360c743fd8adb1586408c0788aee803b006c000812301b2007453b8a8b0522489c539401d8246006c53a848f1515006e0588123001e00544588008802b0c741178a90801f0f1c0074011845e2a92007c22f004500261178a6e800f213c81180ac800308bc004802f024600440008a9b000e006c59d818b00662b8a003ca9b14fe0a445668293167a2ad402781c31bf2489c57b400182460044004802f078e008c00a8001000e025c022400782460044004802f078e008c00a8001220a23cc3e88293000e0be40308251003a29c40078a89244e1d0c0518a7703860c5c46e811e803b00bc091801100120f1c01180150002001c88288f30fa20a4c478880f11d623440448abf004a489c5808cb7062e070c46e8aec800f29bc00e8aa48003000c017910511de1f3447688850b3a1a4c00483c70f5a09140038001026e016c03081c315461c5402b4015805e006c00a829300621a040dc4015805e006c88288f30fa223bc461869303d6005455181670d7a19948698262802b006c00a802f0036009c575803385261ef4024402783b2070c23480b514ea118c56d4015805e062c88288f30fa223c4407859d012a0a4c0d582150372037c2828afe8023048c59f802f078e2a2c00a8aef154e167c01180090042006c5ad831d010604dc0038009004e00c41288b5b002207640e14031800604941fc81ef011e047412a4027805e1a04042400780060914003401b8006046c039824b0dea00cc10480ff06be19d400d834d08f6012c31980ea80432a2c5ae84ef00622d6c18b805116050056553802f002a2d7414980211581005601780090f7a0212004c015006e08bc0048123004e00bc020879700570b1c8828693052621bc4758ab714e20c543fe802a804f048c020802f009a2cd45718a7f241a009c59e824116750136017910511d623cc46d87d1009a2a0453a924d0f422a241208a86809b441447987d111d61ff42ce869306fe021c148831500562a745678ae5244e085457c402ba2b640e4548810d1a1e0be2004c123002a00dc1178053005e1fe40158a9b14de017c349859d0012021c1488315151e458c481802c805708bc0178015006e014c02e829100c62b344158003006e0054117802f06fe0a445668053072e0024032886d24d61c4c1728af708c6352c299802b029225dc59e87fb009900ae119800903f21fe415380c9120600aa032c8eb0ffa22847274063805e0dfc02091050d260be443788eb026e0c543fe85d9030501763fc8a7f001e409c17c823301be04dc02e8251001207e448185b680bf00bc148882b151d014e017829300932a3455a81b911fe409c17c8123220a052407280e314e223ac1768abe80772a449138ada806f08bc0178085154e00bc1e38023169200540918a8b006e1de4120847d0d020e7c5ad8041167e0a4456c803b02fe04dc12881dd0162205418a831b063a060c58180af15dd00de0918a8b154e00bc5ae86f3167e00861cb8949052202cc56c87430466078c18a812704b900560e18015009208bc017802115362a745379105052623ac54682910ffa2a3c727915b0162420454840218092008411781c3005e37e401b8b3515f20a4c1f38ab7244e2b3a01bc02f078e008c0e1846700c6017c0298037001d017e6fc802f08ce017c01b87f715ed017e02f8a7680c7000c01783c700c629fc0498a75220a065447585ff1511018e001802f08ce00dc571853b241a2cec0ca8b3c806f0dfc0c48773220a409c47580e30c4600da024c0030042049401783c7045e008c0e18aa716922cfc06b8a8b05222b6401d8cb702fe2c0c09b81710de614ec07f8b5a807720243fe8e4f22b60a4c0588aef21022b02010c0211692071c0e140218042070c2cc869303d60194017910511de) (q (ReplayFast.packedGroup 5 0x60618005024629e40038001008601b45844003800e030c0028b090d26000c0e18b11112a001c00181c30b321a4c000804311de1f3400588f108ae030c3b98005024608bc53c8a95030e0be4290882e8007000c06180070ee600140008043024608bc53c8a95030e1684584845724960be44758137001900260618007000a000402180091622003c5858011024629e41178a9500f202dc58987fb10e6225c1a78add007249dc332810d008e0fac2978b088023030c0028067000e070c2cc80050186002458887150ee600040218b090d26417c01488f0801f001406180091622001c0008043024608bc53c8023030e003c0e1836d0271003e00280c3045e2a54004812309da0044007809e8023000c0618005000e0004021812314f208bc54a8079162603b40fe839b1612023424282f9204e2abc09b80df019600fc7b2400f9612000c00385a10312030c3b980050002010c22b8693249601ac475800d905a136c2964009818600140048b0b000e00040218123045e29e454a802300f22c4c0a48add22b61fec811922b161100260618007000a00040218123045e29e454a8079162601cc0ce824306b60d640e1834f01c2074c3fd4007800a030c58a4005801200345a48005024600240068a81000e0524572822f153a0f1c00080430172050c148831702422b3a006c0050246001c1178073033a090c1ad81c3001a003c02c829105262a345568aa9067235e2007c0050246001c121800f167d0036002800704860524000804314ea2aac2428ae2800f08bc0038b5b0002010c5518123150e0a4c05c829103722b540068aeb062e489c57f400d800e0a4c0dc8009168a1c94002400980060014003800100122cec10480ff0292134c5718797007a00d411281230bba19143688a7f03ee133c57b4009824600040218457045e0014003801115462a1c5ad8009001a06242cf8773220a0e7c47580650ffa21d44168665203213cc2974011800608bc00084ed000a082407f814909a6004403b82490c1e1b44009803d0cee19140fb80151516189c5774015800a082403b803d0c8a19940008043220a23ac43a852f07d622ba009c00f012e00aa007c001001e010a008c003000a000407f84d30292010c1cf80970056003e06d8a8a801b00040218aa3101a2b52004c00100862a1c24281b8800b08bc091800515160014537800100862a2450d88d9204649b453986c70526352c00f40058002001c1e38043000a2a94551866d1436236447287d1004635a40b08499062a02f2002c3a90002010c0c386c7000a213c42887fd11b640e47278a1b00262d72002c001052623440048abf0cae) (ReplayFast.packedGroup 0 0x480c3000a000458982090005)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35449 : (runProg 6 (evenMask 217) (s35449,get4 s35449 0) p35449).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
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
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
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
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4429 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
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
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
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
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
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
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
  have Z5899 := (m.poolC false [17] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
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
  have Z6027 := (m.poolC false [3, 63] [60] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [12] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [60] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6289 := (m.poolC false [10, 63] [12] 0 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6291 := (m.poolC false [10, 63] [60] 0 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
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
  have Z6397 := (m.poolC false [17, 63] [12] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6445 := (m.poolC false [18, 63] [12] 0 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6525 := (m.poolC false [27, 58] [12] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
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
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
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
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  intro h8 h24 h44 h46 h56 h64 h72 h76 h80 h84 h99 h103 h108 h120 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s35449 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3455,Z7833,(R u1 Z3 1)⟩,⟨(R u84 Z969 84),Z4502,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1759,Z5514,Z1759,Z1759⟩,⟨(R u49 Z2530 49),(R Z6570 u99 99),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R (R (R Z162 u8 8) u12 12) u20 20),Z3686,(R (R (R Z162 u8 8) u12 12) u20 20),(R (R (R Z162 u8 8) u12 12) u20 20)⟩,⟨(R Z1195 u88 88),(R (R Z4761 u8 8) u72 72),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1960,Z5966,Z1960,Z1960⟩,⟨Z2780,Z6842,Z2780,Z2780⟩⟩,⟨⟨Z429,(R (R Z3990 u8 8) u72 72),Z429,Z429⟩,⟨Z1401,(R (R Z4847 u8 8) u72 72),Z1401,Z1401⟩,⟨Z2179,Z6152,Z2179,Z2179⟩,⟨Z2990,Z7266,Z2990,Z2990⟩⟩,⟨⟨(R u80 (R u76 Z608 76) 80),Z4216,(R u80 (R u76 Z608 76) 80),(R u80 (R u76 Z608 76) 80)⟩,⟨(R u29 Z1504 29),Z5154,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2360 109),Z6386,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R Z3180 u64 64),(R Z7629 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3500,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z1035 84),Z4584,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R u44 Z1823 44),Z5611,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u49 Z2578 49),Z6610,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3761,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u93 Z1286 93),(R (R Z4779 u8 8) u72 72),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1987,Z6012,Z1987,Z1987⟩,⟨(R (R Z2835 u120 120) u127 127),Z6887,(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨(R u76 Z496 76),(R (R Z4013 u8 8) u72 72),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R (R Z1437 u12 12) u20 20),(R (R Z4865 u8 8) u72 72),(R (R Z1437 u12 12) u20 20),(R (R Z1437 u12 12) u20 20)⟩,⟨Z2204,(R Z6200 u99 99),Z2204,Z2204⟩,⟨Z3023,(R (R Z7369 u64 64) u99 99),Z3023,Z3023⟩⟩,⟨⟨(R u80 Z708 80),Z4332,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u93 Z1536 93),Z5238,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2398 45),Z6420,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3237,Z7725,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3586,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1095,(R Z4644 u103 103),Z1095,Z1095⟩,⟨Z1856,Z5695,Z1856,Z1856⟩,⟨(R u56 Z2645 56),Z6668,(R u56 Z2645 56),(R u56 Z2645 56)⟩⟩,⟨⟨(R Z271 u8 8),Z3826,(R Z271 u8 8),(R Z271 u8 8)⟩,⟨Z1332,(R (R (R Z4812 u8 8) u72 72) u127 127),Z1332,Z1332⟩,⟨(R u56 Z2038 56),Z6048,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u49 Z2895 49),(R Z7035 u64 64),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z530,(R (R Z4038 u8 8) u72 72),Z530,Z530⟩,⟨(R u84 (R u76 Z1453 76) 84),(R (R Z4883 u8 8) u72 72),(R u84 (R u76 Z1453 76) 84),(R u84 (R u76 Z1453 76) 84)⟩,⟨(R u44 Z2250 44),Z6252,(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨(R u44 Z3055 44),Z7520,(R u44 Z3055 44),(R u44 Z3055 44)⟩⟩,⟨⟨(R u80 (R u76 Z816 76) 80),Z4384,(R u80 (R u76 Z816 76) 80),(R u80 (R u76 Z816 76) 80)⟩,⟨(R u93 Z1591 93),(R Z5297 u127 127),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2490 49),(R Z6498 u99 99),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3324,Z7756,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3641,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1145 u88 88),(R Z4706 u127 127),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u109 Z1906 109),Z5777,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2719 113),(R Z6700 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z314,Z3877,Z314,Z314⟩,⟨Z1363,(R (R Z4829 u8 8) u72 72),Z1363,Z1363⟩,⟨(R u109 Z2115 109),Z6096,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2969,(R Z7137 u99 99),Z2969,Z2969⟩⟩,⟨⟨Z550,(R Z4159 u103 103),Z550,Z550⟩,⟨(R u93 Z1488 93),Z5059,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2315 109),(R Z6290 u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3091,Z7544,Z3091,Z3091⟩⟩,⟨⟨(R Z907 u20 20),Z4436,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5447,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2513 113),(R Z6534 u99 99),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3372,(R Z7788 u99 99),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3462,Z7844,(R u1 Z9 1)⟩,⟨Z979,(R Z4512 u127 127),Z979,Z979⟩,⟨Z1763,Z5529,Z1763,Z1763⟩,⟨(R u113 Z2550 113),(R Z6582 u99 99),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R (R (R Z166 u8 8) u12 12) u20 20),Z3726,(R (R (R Z166 u8 8) u12 12) u20 20),(R (R (R Z166 u8 8) u12 12) u20 20)⟩,⟨(R Z1199 u88 88),(R (R Z4766 u8 8) u72 72),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1966,Z5980,Z1966,Z1966⟩,⟨(R Z2784 u120 120),(R Z6851 u99 99),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z3998 u8 8) u72 72),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1407,(R (R (R Z4851 u8 8) u72 72) u103 103),Z1407,Z1407⟩,⟨(R Z2184 u108 108),Z6162,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z2994,Z7307,Z2994,Z2994⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4226,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1508 29),(R Z5191 u127 127),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2364 109),Z6394,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3197,Z7689,Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3506,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R u84 Z1040 84) u88 88),Z4594,(R (R u84 Z1040 84) u88 88),(R (R u84 Z1040 84) u88 88)⟩,⟨(R u44 Z1827 44),Z5635,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u49 Z2589 49),Z6618,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3765,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1299 93),(R (R Z4799 u8 8) u72 72),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z1995,Z6020,Z1995,Z1995⟩,⟨(R (R Z2839 u103 103) u127 127),Z6951,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R u76 Z500 76),(R (R (R Z4019 u8 8) u72 72) u103 103),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u84 Z1441 84),(R (R Z4869 u8 8) u72 72),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨Z2234,Z6214,Z2234,Z2234⟩,⟨Z3034,(R Z7387 u64 64),Z3034,Z3034⟩⟩,⟨⟨(R Z747 u16 16),(R Z4340 u103 103),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1556 29),Z5258,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R (R Z2433 u103 103) u127 127),Z6432,(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩,⟨Z3309,(R Z7731 u64 64),Z3309,Z3309⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3595,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1105,Z4662,Z1105,Z1105⟩,⟨(R (R Z1865 u99 99) u108 108),Z5714,(R (R Z1865 u99 99) u108 108),(R (R Z1865 u99 99) u108 108)⟩,⟨(R u84 Z2664 84),Z6678,(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨Z283,Z3847,Z283,Z283⟩,⟨Z1348,(R (R Z4816 u8 8) u72 72),Z1348,Z1348⟩,⟨(R u56 Z2047 56),Z6062,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u113 Z2933 113),Z7064,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z535 u12 12),(R (R (R Z4045 u8 8) u72 72) u127 127),(R Z535 u12 12),(R Z535 u12 12)⟩,⟨(R u84 Z1457 84),(R (R (R Z4888 u8 8) u72 72) u127 127),(R u84 Z1457 84),(R u84 Z1457 84)⟩,⟨(R u44 Z2259 44),(R Z6260 u99 99),(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨(R u44 Z3066 44),(R Z7530 u64 64),(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4392 u103 103),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u24 Z1611 24),Z5421,(R u24 Z1611 24),(R u24 Z1611 24)⟩,⟨(R u49 Z2496 49),Z6512,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3329,(R Z7762 u64 64),Z3329,Z3329⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3647,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u24 Z1149 24),(R Z4728 u127 127),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z1931,(R (R Z5827 u103 103) u127 127),Z1931,Z1931⟩,⟨Z2743,(R Z6730 u64 64),Z2743,Z2743⟩⟩,⟨⟨(R Z321 u8 8),Z3881,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1369,(R (R Z4833 u8 8) u72 72),Z1369,Z1369⟩,⟨(R u109 Z2128 109),Z6106,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2975,Z7148,Z2975,Z2975⟩⟩,⟨⟨Z557,Z4168,Z557,Z557⟩,⟨(R u93 Z1492 93),Z5088,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2319 109),Z6358,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3101 u108 108),(R Z7565 u64 64),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R u84 Z923 84),Z4450,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5457,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2517 113),Z6546,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3382,(R (R Z7795 u64 64) u99 99),Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3467,(R Z7848 u64 64),(R u65 Z20 65)⟩,⟨(R u84 Z1018 84),Z4561,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1788,Z5545,Z1788,Z1788⟩,⟨(R u113 Z2554 113),(R Z6590 u99 99),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u84 (R u76 Z181 76) 84),Z3733,(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨(R u56 (R u24 Z1210 24) 56),(R (R Z4771 u8 8) u72 72),(R u56 (R u24 Z1210 24) 56),(R u56 (R u24 Z1210 24) 56)⟩,⟨Z1972,Z5992,Z1972,Z1972⟩,⟨(R u56 Z2789 56),Z6858,(R u56 Z2789 56),(R u56 Z2789 56)⟩⟩,⟨⟨Z476,(R (R Z4004 u8 8) u72 72),Z476,Z476⟩,⟨Z1411,(R (R Z4856 u8 8) u72 72),Z1411,Z1411⟩,⟨(R Z2188 u108 108),Z6180,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z2998,Z7314,Z2998,Z2998⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4244,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1528 93),Z5211,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2384 45),(R Z6400 u64 64),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3206,(R Z7700 u99 99),Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3547,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1065,Z4610,Z1065,Z1065⟩,⟨Z1831,Z5660,Z1831,Z1831⟩,⟨(R u113 Z2602 113),(R Z6628 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z247,Z3787,Z247,Z247⟩,⟨Z1316,(R (R Z4803 u8 8) u72 72),Z1316,Z1316⟩,⟨Z2001,(R Z6026 u64 64),Z2001,Z2001⟩,⟨(R u56 (R u24 Z2847 24) 56),(R Z6992 u99 99),(R u56 (R u24 Z2847 24) 56),(R u56 (R u24 Z2847 24) 56)⟩⟩,⟨⟨Z504,(R (R Z4024 u8 8) u72 72),Z504,Z504⟩,⟨(R u76 Z1445 76),(R (R Z4874 u8 8) u72 72),(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨(R (R Z2239 u99 99) u108 108),Z6224,(R (R Z2239 u99 99) u108 108),(R (R Z2239 u99 99) u108 108)⟩,⟨(R Z3046 u127 127),(R Z7396 u64 64),(R Z3046 u127 127),(R Z3046 u127 127)⟩⟩,⟨⟨(R u80 Z758 80),Z4352,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u29 Z1566 29),(R Z5267 u127 127),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2469,Z6440,Z2469,Z2469⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z7739 u99 99),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3615,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1114,(R Z4672 u127 127),Z1114,Z1114⟩,⟨(R (R Z1869 u99 99) u108 108),Z5740,(R (R Z1869 u99 99) u108 108),(R (R Z1869 u99 99) u108 108)⟩,⟨(R u84 Z2674 84),Z6683,(R u84 Z2674 84),(R u84 Z2674 84)⟩⟩,⟨⟨Z293,Z3860,Z293,Z293⟩,⟨Z1354,(R (R Z4820 u8 8) u72 72),Z1354,Z1354⟩,⟨(R (R Z2078 u72 72) u103 103),Z6080,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z2946,Z7085,Z2946,Z2946⟩⟩,⟨⟨(R u76 Z541 76),Z4122,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u29 Z1469 29),(R (R (R Z4893 u8 8) u72 72) u127 127),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u44 (R Z2267 u12 12) 44),Z6274,(R u44 (R Z2267 u12 12) 44),(R u44 (R Z2267 u12 12) 44)⟩,⟨(R Z3074 u64 64),(R Z7535 u99 99),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4414,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1639,(R Z5435 u103 103),Z1639,Z1639⟩,⟨(R u49 Z2505 49),Z6520,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3339,(R Z7770 u99 99),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3670,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1160,(R (R Z4753 u8 8) u72 72),Z1160,Z1160⟩,⟨Z1943,(R Z5861 u127 127),Z1943,Z1943⟩,⟨(R u56 Z2750 56),(R Z6797 u99 99),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R Z347 u72 72),Z3885,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1382,(R (R Z4838 u8 8) u72 72),Z1382,Z1382⟩,⟨(R u44 Z2140 44),Z6118,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z2982,(R Z7187 u64 64),Z2982,Z2982⟩⟩,⟨⟨(R u76 Z593 76),(R Z4186 u127 127),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u93 Z1496 93),(R Z5107 u103 103),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2323 109),(R Z6366 u99 99),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7596 u64 64),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z934,(R Z4466 u127 127),Z934,Z934⟩,⟨Z1734,(R Z5465 u103 103),Z1734,Z1734⟩,⟨Z2522,Z6554,Z2522,Z2522⟩,⟨Z3413,Z7805,Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3493,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 Z1025 84),Z4568,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1819,(R Z5585 u127 127),Z1819,Z1819⟩,⟨(R u113 Z2558 113),(R (R Z6598 u64 64) u99 99),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z194,Z3741,Z194,Z194⟩,⟨(R u29 Z1255 29),(R (R Z4775 u8 8) u72 72),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1976,Z6000,Z1976,Z1976⟩,⟨Z2803,Z6876,Z2803,Z2803⟩⟩,⟨⟨(R u76 Z486 76),(R (R Z4008 u8 8) u72 72),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1417,(R (R (R Z4860 u8 8) u72 72) u103 103),Z1417,Z1417⟩,⟨(R u44 Z2197 44),Z6192,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z3012,(R Z7331 u64 64),Z3012,Z3012⟩⟩,⟨⟨(R Z692 u16 16),Z4314,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1532 93),Z5226,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2394 45),Z6412,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R Z3232 u64 64),Z7709,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3575,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u93 Z1082 93),(R Z4620 u127 127),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u44 Z1835 44),Z5669,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u113 Z2614 113),Z6660,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z265,Z3799,Z265,Z265⟩,⟨Z1323,(R (R Z4807 u8 8) u72 72),Z1323,Z1323⟩,⟨Z2032,Z6034,Z2032,Z2032⟩,⟨(R u56 (R u24 Z2856 24) 56),Z7010,(R u56 (R u24 Z2856 24) 56),(R u56 (R u24 Z2856 24) 56)⟩⟩,⟨⟨Z524,(R (R Z4029 u8 8) u72 72),Z524,Z524⟩,⟨(R u76 Z1449 76),(R (R (R Z4878 u8 8) u72 72) u103 103),(R u76 Z1449 76),(R u76 Z1449 76)⟩,⟨(R u44 Z2244 44),Z6240,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨(R Z3050 u127 127),Z7493,(R Z3050 u127 127),(R Z3050 u127 127)⟩⟩,⟨⟨(R u80 Z807 80),(R Z4366 u127 127),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u93 Z1580 93),(R Z5286 u103 103),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u80 Z2476 80),(R Z6446 u64 64),(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3319,Z7744,Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z87,Z3632,Z87,Z87⟩,⟨Z1140,Z4688,Z1140,Z1140⟩,⟨(R u45 Z1879 45),(R (R Z5767 u103 103) u127 127),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2705,Z6692,Z2705,Z2705⟩⟩,⟨⟨(R Z297 u72 72),Z3873,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1358,(R (R (R Z4825 u8 8) u72 72) u127 127),Z1358,Z1358⟩,⟨(R (R Z2082 u72 72) u120 120),Z6088,(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨Z2958,Z7091,Z2958,Z2958⟩⟩,⟨⟨(R u76 Z545 76),Z4136,(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u93 Z1484 93),(R (R Z4901 u8 8) u72 72),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2310 45),Z6284,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3083,Z7540,Z3083,Z3083⟩⟩,⟨⟨Z883,Z4429,Z883,Z883⟩,⟨(R u80 Z1651 80),(R Z5442 u127 127),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u113 Z2509 113),Z6526,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3353,(R Z7774 u99 99),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3677,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1167,(R (R Z4757 u8 8) u72 72),Z1167,Z1167⟩,⟨Z1951,Z5939,Z1951,Z1951⟩,⟨Z2770,(R Z6817 u64 64),Z2770,Z2770⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R (R Z3982 u8 8) u72 72),(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1394,(R (R Z4842 u8 8) u72 72),Z1394,Z1394⟩,⟨(R u44 Z2152 44),Z6138,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z2986,Z7249,Z2986,Z2986⟩⟩,⟨⟨(R u76 Z599 76),Z4198,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1500,Z5135,Z1500,Z1500⟩,⟨(R u109 Z2328 109),Z6378,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7607,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R Z959 u20 20),Z4486,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1749,(R Z5482 u103 103),Z1749,Z1749⟩,⟨(R u49 Z2526 49),Z6562,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3427,(R Z7811 u64 64),Z3427,Z3427⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3456,Z7835,(R u1 Z4 1)⟩,⟨(R u84 Z970 84),Z4504,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1760,Z5521,Z1760,Z1760⟩,⟨(R u49 Z2531 49),(R Z6572 u99 99),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R (R Z163 u8 8) u12 12),Z3689,(R (R Z163 u8 8) u12 12),(R (R Z163 u8 8) u12 12)⟩,⟨(R Z1196 u88 88),(R (R Z4762 u8 8) u72 72),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1961,Z5974,Z1961,Z1961⟩,⟨(R Z2781 u120 120),(R Z6847 u64 64),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z3992 u8 8) u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1403,(R (R (R Z4848 u8 8) u72 72) u127 127),Z1403,Z1403⟩,⟨Z2180,Z6154,Z2180,Z2180⟩,⟨Z2991,(R Z7271 u64 64),Z2991,Z2991⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),Z4218,(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨(R u29 Z1505 29),(R Z5156 u127 127),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2361 109),Z6388,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R (R Z3181 u46 46) u64 64),Z7630,(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3501,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R u84 Z1036 84) u88 88),(R Z4586 u127 127),(R (R u84 Z1036 84) u88 88),(R (R u84 Z1036 84) u88 88)⟩,⟨Z1824,Z5614,Z1824,Z1824⟩,⟨(R u49 Z2579 49),Z6612,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3762,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1287 93),(R (R Z4781 u8 8) u72 72),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1989,Z6014,Z1989,Z1989⟩,⟨(R (R Z2836 u103 103) u120 120),Z6903,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R u76 Z497 76),(R (R Z4014 u8 8) u72 72),(R u76 Z497 76),(R u76 Z497 76)⟩,⟨(R (R Z1438 u12 12) u20 20),(R (R Z4866 u8 8) u72 72),(R (R Z1438 u12 12) u20 20),(R (R Z1438 u12 12) u20 20)⟩,⟨Z2209,Z6202,Z2209,Z2209⟩,⟨Z3028,Z7371,Z3028,Z3028⟩⟩,⟨⟨Z722,Z4334,Z722,Z722⟩,⟨Z1553,Z5241,Z1553,Z1553⟩,⟨(R u109 Z2409 109),Z6426,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3302,(R Z7726 u64 64),Z3302,Z3302⟩⟩⟩,⟨⟨⟨Z61,Z3589,Z61,Z61⟩,⟨(R u24 Z1096 24),(R (R Z4648 u103 103) u127 127),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1857,(R Z5697 u127 127),Z1857,Z1857⟩,⟨(R Z2652 u20 20),(R Z6672 u64 64),(R Z2652 u20 20),(R Z2652 u20 20)⟩⟩,⟨⟨(R Z273 u8 8),Z3829,(R Z273 u8 8),(R Z273 u8 8)⟩,⟨Z1341,(R (R Z4813 u8 8) u72 72),Z1341,Z1341⟩,⟨Z2041,Z6050,Z2041,Z2041⟩,⟨(R u113 Z2921 113),Z7039,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z531,(R (R Z4040 u8 8) u72 72),Z531,Z531⟩,⟨(R u84 Z1454 84),(R (R Z4884 u8 8) u72 72),(R u84 Z1454 84),(R u84 Z1454 84)⟩,⟨(R u44 Z2253 44),Z6254,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨(R u44 Z3060 44),(R Z7521 u64 64),(R u44 Z3060 44),(R u44 Z3060 44)⟩⟩,⟨⟨(R u80 Z819 80),Z4386,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u93 Z1593 93),Z5300,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2492 49),(R Z6500 u99 99),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3325,(R Z7758 u64 64),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3642,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1146,Z4722,Z1146,Z1146⟩,⟨(R u109 Z1917 109),(R Z5778 u127 127),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2731,(R Z6708 u64 64),Z2731,Z2731⟩⟩,⟨⟨Z315,Z3878,Z315,Z315⟩,⟨Z1365,(R (R (R Z4830 u8 8) u72 72) u103 103),Z1365,Z1365⟩,⟨(R u109 Z2116 109),(R Z6098 u64 64),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2970,(R Z7139 u99 99),Z2970,Z2970⟩⟩,⟨⟨Z551,(R Z4160 u103 103),Z551,Z551⟩,⟨(R u93 Z1489 93),Z5063,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2316 109),(R Z6291 u64 64),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3093,(R Z7545 u64 64),Z3093,Z3093⟩⟩,⟨⟨(R u84 Z920 84),Z4442,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5453 u127 127),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2514 113),(R Z6536 u99 99),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3373,(R Z7789 u99 99),Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3463,(R Z7845 u64 64),(R u1 Z12 1)⟩,⟨Z980,Z4553,Z980,Z980⟩,⟨Z1770,(R Z5531 u127 127),Z1770,Z1770⟩,⟨(R u113 Z2551 113),(R Z6584 u99 99),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R (R (R Z167 u8 8) u12 12) u20 20),Z3729,(R (R (R Z167 u8 8) u12 12) u20 20),(R (R (R Z167 u8 8) u12 12) u20 20)⟩,⟨Z1200,(R (R (R Z4767 u8 8) u72 72) u127 127),Z1200,Z1200⟩,⟨Z1967,Z5986,Z1967,Z1967⟩,⟨Z2785,(R Z6853 u99 99),Z2785,Z2785⟩⟩,⟨⟨Z455,(R (R Z4000 u8 8) u72 72),Z455,Z455⟩,⟨Z1408,(R (R Z4852 u8 8) u72 72),Z1408,Z1408⟩,⟨(R Z2185 u108 108),Z6170,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2995,Z7309,Z2995,Z2995⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4232,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u29 Z1509 29),(R Z5192 u127 127),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2365 109),Z6396,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3198,Z7692,Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3517,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R u84 Z1041 84) u88 88),Z4596,(R (R u84 Z1041 84) u88 88),(R (R u84 Z1041 84) u88 88)⟩,⟨Z1828,(R Z5652 u127 127),Z1828,Z1828⟩,⟨(R u49 Z2590 49),Z6620,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3767,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1304,(R (R Z4800 u8 8) u72 72),Z1304,Z1304⟩,⟨Z1996,Z6022,Z1996,Z1996⟩,⟨(R u56 Z2841 56),(R Z6958 u64 64),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R u76 Z501 76),(R (R (R Z4020 u8 8) u72 72) u103 103),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u76 Z1442 76),(R (R Z4870 u8 8) u72 72),(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R (R Z2236 u99 99) u108 108),Z6216,(R (R Z2236 u99 99) u108 108),(R (R Z2236 u99 99) u108 108)⟩,⟨Z3035,Z7390,Z3035,Z3035⟩⟩,⟨⟨(R Z748 u16 16),Z4341,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1557 29),Z5259,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2435,Z6434,Z2435,Z2435⟩,⟨(R (R Z3311 u120 120) u127 127),(R Z7733 u99 99),(R (R Z3311 u120 120) u127 127),(R (R Z3311 u120 120) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3596,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u24 Z1107 24),Z4664,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R (R Z1866 u99 99) u108 108),(R Z5716 u127 127),(R (R Z1866 u99 99) u108 108),(R (R Z1866 u99 99) u108 108)⟩,⟨Z2668,Z6680,Z2668,Z2668⟩⟩,⟨⟨Z290,Z3854,Z290,Z290⟩,⟨Z1349,(R (R Z4817 u8 8) u72 72),Z1349,Z1349⟩,⟨(R Z2052 u8 8),(R Z6066 u99 99),(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨(R u113 Z2934 113),(R Z7067 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z536 u12 12),(R (R (R Z4046 u8 8) u72 72) u127 127),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u76 Z1458 76),(R (R Z4889 u8 8) u72 72),(R u76 Z1458 76),(R u76 Z1458 76)⟩,⟨(R u44 (R Z2264 u12 12) 44),Z6262,(R u44 (R Z2264 u12 12) 44),(R u44 (R Z2264 u12 12) 44)⟩,⟨Z3067,(R Z7531 u99 99),Z3067,Z3067⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4394,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u24 Z1617 24),(R Z5423 u103 103),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u49 Z2497 49),Z6514,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3333,(R Z7765 u64 64),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3649,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u24 Z1154 24),(R Z4730 u127 127),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1936,(R (R Z5836 u103 103) u127 127),Z1936,Z1936⟩,⟨(R u56 Z2745 56),(R Z6747 u64 64),(R u56 Z2745 56),(R u56 Z2745 56)⟩⟩,⟨⟨(R Z323 u8 8),Z3882,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1370,(R (R Z4835 u8 8) u72 72),Z1370,Z1370⟩,⟨Z2133,Z6113,Z2133,Z2133⟩,⟨Z2976,(R Z7151 u64 64),Z2976,Z2976⟩⟩,⟨⟨Z558,Z4172,Z558,Z558⟩,⟨(R u93 Z1493 93),Z5093,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2320 109),Z6360,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3102 u108 108),(R Z7587 u64 64),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R u84 Z924 84),Z4452,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1712,Z5458,Z1712,Z1712⟩,⟨(R u113 Z2518 113),Z6548,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3385,(R (R Z7796 u64 64) u99 99),Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3488,Z7849,(R u65 Z21 65)⟩,⟨(R u84 Z1019 84),Z4564,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1789,(R Z5550 u127 127),Z1789,Z1789⟩,⟨(R u113 Z2555 113),(R Z6592 u99 99),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u76 Z182 76),Z3735,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u56 (R u24 Z1216 24) 56),(R (R Z4772 u8 8) u72 72),(R u56 (R u24 Z1216 24) 56),(R u56 (R u24 Z1216 24) 56)⟩,⟨Z1973,(R Z5994 u99 99),Z1973,Z1973⟩,⟨(R u56 Z2795 56),Z6859,(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨Z478,(R (R Z4005 u8 8) u72 72),Z478,Z478⟩,⟨Z1412,(R (R Z4857 u8 8) u72 72),Z1412,Z1412⟩,⟨Z2189,Z6182,Z2189,Z2189⟩,⟨Z2999,Z7318,Z2999,Z2999⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4246,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1529 93),Z5216,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2385 45),Z6406,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3207,(R (R Z7704 u64 64) u99 99),Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3564,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u93 Z1070 93),Z4612,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u44 Z1832 44),Z5661,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u113 Z2603 113),Z6654,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z255,Z3793,Z255,Z255⟩,⟨Z1317,(R (R Z4804 u8 8) u72 72),Z1317,Z1317⟩,⟨Z2002,(R Z6027 u64 64),Z2002,Z2002⟩,⟨(R u56 (R u24 Z2850 24) 56),Z6993,(R u56 (R u24 Z2850 24) 56),(R u56 (R u24 Z2850 24) 56)⟩⟩,⟨⟨Z505,(R (R Z4025 u8 8) u72 72),Z505,Z505⟩,⟨Z1446,(R (R (R Z4875 u8 8) u72 72) u127 127),Z1446,Z1446⟩,⟨(R (R Z2240 u99 99) u108 108),Z6228,(R (R Z2240 u99 99) u108 108),(R (R Z2240 u99 99) u108 108)⟩,⟨(R Z3047 u127 127),(R Z7397 u64 64),(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩,⟨⟨Z776,Z4358,Z776,Z776⟩,⟨(R u29 Z1567 29),(R Z5269 u103 103),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u80 Z2470 80),Z6442,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨(R Z3316 u120 120),(R (R Z7740 u64 64) u99 99),(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3618,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1127,Z4676,Z1127,Z1127⟩,⟨(R Z1870 u108 108),(R Z5752 u127 127),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R Z2675 u120 120),Z6684,(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨(R Z294 u72 72),Z3861,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1355,(R (R Z4821 u8 8) u72 72),Z1355,Z1355⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),Z6082,(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,⟨Z2949,(R Z7086 u99 99),Z2949,Z2949⟩⟩,⟨⟨(R u76 Z542 76),Z4130,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u29 Z1473 29),(R (R Z4895 u8 8) u72 72),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u44 (R Z2268 u12 12) 44),Z6276,(R u44 (R Z2268 u12 12) 44),(R u44 (R Z2268 u12 12) 44)⟩,⟨Z3079,(R Z7536 u99 99),Z3079,Z3079⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4418 u127 127),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u80 Z1642 80),Z5436,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u113 Z2506 113),Z6522,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3341,(R Z7771 u99 99),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3671,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1161,(R (R Z4754 u8 8) u72 72),Z1161,Z1161⟩,⟨(R Z1945 u46 46),Z5875,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2754,Z6798,Z2754,Z2754⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3886,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1383,(R (R Z4839 u8 8) u72 72),Z1383,Z1383⟩,⟨Z2145,Z6126,Z2145,Z2145⟩,⟨Z2983,(R Z7206 u99 99),Z2983,Z2983⟩⟩,⟨⟨(R u76 Z594 76),(R Z4187 u127 127),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u93 Z1497 93),Z5108,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2324 109),(R Z6368 u99 99),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7597 u99 99),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z936,Z4474,Z936,Z936⟩,⟨Z1735,Z5474,Z1735,Z1735⟩,⟨(R u49 Z2523 49),Z6556,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3417,Z7808,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3495,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z1029 84),Z4572,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R u44 Z1820 44),Z5588,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨Z2575,(R (R Z6600 u64 64) u99 99),Z2575,Z2575⟩⟩,⟨⟨(R u1 Z195 1),Z3756,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u29 Z1266 29),(R (R (R Z4776 u8 8) u72 72) u103 103),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z1981,Z6006,Z1981,Z1981⟩,⟨Z2804,(R Z6877 u64 64),Z2804,Z2804⟩⟩,⟨⟨(R u76 Z488 76),(R (R Z4009 u8 8) u72 72),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1420,(R (R Z4861 u8 8) u72 72),Z1420,Z1420⟩,⟨(R u44 Z2198 44),Z6194,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3015,(R Z7352 u64 64),Z3015,Z3015⟩⟩,⟨⟨(R (R Z693 u16 16) u46 46),Z4316,(R (R Z693 u16 16) u46 46),(R (R Z693 u16 16) u46 46)⟩,⟨(R u93 Z1533 93),Z5233,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2395 45),(R Z6414 u99 99),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R Z3233 u64 64),(R Z7711 u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3581,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u93 Z1083 93),(R Z4632 u103 103),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u44 Z1836 44),(R Z5671 u127 127),(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u113 Z2616 113),Z6662,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z267,Z3800,Z267,Z267⟩,⟨Z1327,(R (R Z4808 u8 8) u72 72),Z1327,Z1327⟩,⟨(R u56 Z2033 56),Z6035,(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨(R u56 (R u24 Z2859 24) 56),Z7011,(R u56 (R u24 Z2859 24) 56),(R u56 (R u24 Z2859 24) 56)⟩⟩,⟨⟨Z525,(R (R Z4030 u8 8) u72 72),Z525,Z525⟩,⟨(R u84 Z1450 84),(R (R (R Z4880 u8 8) u72 72) u103 103),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u44 Z2245 44),Z6242,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R Z3051 u127 127),(R Z7500 u64 64),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),Z4370,(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨(R u93 Z1581 93),(R (R Z5291 u103 103) u127 127),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u80 Z2477 80),(R Z6448 u64 64),(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3320,Z7745,Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z88,Z3633,Z88,Z88⟩,⟨(R Z1142 u88 88),(R Z4692 u127 127),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u45 Z1886 45),Z5768,(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R u113 Z2708 113),Z6694,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z298,Z3874,Z298,Z298⟩,⟨Z1359,(R (R Z4826 u8 8) u72 72),Z1359,Z1359⟩,⟨Z2083,Z6090,Z2083,Z2083⟩,⟨Z2959,Z7092,Z2959,Z2959⟩⟩,⟨⟨(R u76 Z546 76),Z4142,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u93 Z1485 93),(R (R (R Z4902 u8 8) u72 72) u127 127),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R u45 Z2312 45) u46 46),Z6286,(R (R u45 Z2312 45) u46 46),(R (R u45 Z2312 45) u46 46)⟩,⟨Z3085,Z7541,Z3085,Z3085⟩⟩,⟨⟨(R Z904 u20 20),Z4430,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R Z1654 u88 88),Z5443,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2510 113),Z6528,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3355,(R (R Z7775 u64 64) u99 99),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3680,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1186,(R (R Z4758 u8 8) u72 72),Z1186,Z1186⟩,⟨Z1953,Z5954,Z1953,Z1953⟩,⟨Z2777,(R Z6838 u64 64),Z2777,Z2777⟩⟩,⟨⟨(R Z352 u103 103),(R (R Z3983 u8 8) u72 72),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1395,(R (R Z4843 u8 8) u72 72),Z1395,Z1395⟩,⟨Z2156,Z6146,Z2156,Z2156⟩,⟨Z2987,(R Z7256 u64 64),Z2987,Z2987⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z4202,(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u29 Z1501 29),Z5136,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2356 109),Z6380,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7611 u64 64),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z960 u20 20),Z4492,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1751,Z5492,Z1751,Z1751⟩,⟨(R u49 Z2527 49),Z6564,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3451,(R Z7814 u64 64),Z3451,Z3451⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3458,Z7840,(R u1 Z5 1)⟩,⟨(R u84 Z971 84),Z4506,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1761,(R Z5524 u103 103),Z1761,Z1761⟩,⟨(R u49 Z2532 49),(R Z6578 u99 99),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R (R Z164 u8 8) u20 20),Z3719,(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨(R Z1197 u88 88),(R (R Z4763 u8 8) u72 72),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1962,Z5976,Z1962,Z1962⟩,⟨(R Z2782 u120 120),(R Z6848 u99 99),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z3994 u8 8) u72 72),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1404,(R (R Z4849 u8 8) u72 72),Z1404,Z1404⟩,⟨Z2182,Z6156,Z2182,Z2182⟩,⟨Z2992,Z7285,Z2992,Z2992⟩⟩,⟨⟨Z618,(R Z4222 u103 103),Z618,Z618⟩,⟨(R u29 Z1506 29),(R Z5170 u103 103),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2362 109),Z6390,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨(R (R Z3182 u46 46) u64 64),(R Z7631 u64 64),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3503,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R u84 Z1037 84) u88 88),(R Z4588 u127 127),(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨Z1825,Z5615,Z1825,Z1825⟩,⟨(R u49 Z2587 49),Z6614,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3763,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u93 Z1292 93),(R (R Z4782 u8 8) u72 72),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1990,Z6016,Z1990,Z1990⟩,⟨(R (R (R Z2837 u103 103) u120 120) u127 127),(R Z6931 u64 64),(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R (R Z2837 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R u76 Z498 76),(R (R Z4016 u8 8) u72 72),(R u76 Z498 76),(R u76 Z498 76)⟩,⟨(R (R Z1439 u12 12) u20 20),(R (R (R Z4867 u8 8) u72 72) u127 127),(R (R Z1439 u12 12) u20 20),(R (R Z1439 u12 12) u20 20)⟩,⟨Z2215,Z6210,Z2215,Z2215⟩,⟨Z3029,Z7375,Z3029,Z3029⟩⟩,⟨⟨Z724,Z4336,Z724,Z724⟩,⟨(R u29 Z1554 29),Z5244,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2412 109),Z6428,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3303,(R Z7729 u64 64),Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3591,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u24 Z1099 24),Z4652,(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨Z1860,Z5710,Z1860,Z1860⟩,⟨Z2662,Z6674,Z2662,Z2662⟩⟩,⟨⟨Z281,Z3830,Z281,Z281⟩,⟨Z1342,(R (R Z4814 u8 8) u72 72),Z1342,Z1342⟩,⟨(R u56 Z2042 56),Z6052,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u113 Z2927 113),Z7054,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z533 u12 12),(R (R Z4042 u8 8) u72 72),(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u76 Z1455 76),(R (R Z4886 u8 8) u72 72),(R u76 Z1455 76),(R u76 Z1455 76)⟩,⟨(R u44 Z2254 44),Z6256,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3061,(R Z7522 u99 99),Z3061,Z3061⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z4388,(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨(R Z1604 u127 127),(R Z5302 u127 127),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u49 Z2493 49),Z6502,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3327,Z7760,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3644,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1147 u88 88),Z4724,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R Z1920 u103 103),(R Z5787 u127 127),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2734,(R Z6710 u64 64),Z2734,Z2734⟩⟩,⟨⟨Z318,Z3879,Z318,Z318⟩,⟨Z1366,(R (R Z4831 u8 8) u72 72),Z1366,Z1366⟩,⟨(R u109 Z2121 109),(R Z6100 u64 64),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2972,Z7146,Z2972,Z2972⟩⟩,⟨⟨Z554,Z4162,Z554,Z554⟩,⟨(R u93 Z1490 93),Z5070,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2317 109),(R Z6292 u64 64),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3096,Z7559,Z3096,Z3096⟩⟩,⟨⟨(R u84 Z921 84),Z4446,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5454,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2515 113),Z6538,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3375,(R (R Z7790 u64 64) u99 99),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3464,Z7846,(R u1 Z18 1)⟩,⟨Z988,Z4556,Z988,Z988⟩,⟨Z1786,Z5532,Z1786,Z1786⟩,⟨(R u113 Z2552 113),(R Z6586 u99 99),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u84 (R u76 Z175 76) 84),Z3730,(R u84 (R u76 Z175 76) 84),(R u84 (R u76 Z175 76) 84)⟩,⟨(R u24 Z1203 24),(R (R Z4769 u8 8) u72 72),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z1969,Z5988,Z1969,Z1969⟩,⟨(R Z2786 u120 120),(R (R Z6855 u64 64) u99 99),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z459,(R (R Z4002 u8 8) u72 72),Z459,Z459⟩,⟨Z1409,(R (R Z4853 u8 8) u72 72),Z1409,Z1409⟩,⟨(R Z2186 u108 108),Z6172,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z2996,(R Z7311 u99 99),Z2996,Z2996⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4234,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1510 29),Z5208,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨Z2382,(R Z6397 u64 64),Z2382,Z2382⟩,⟨Z3199,(R Z7696 u64 64),Z3199,Z3199⟩⟩⟩,⟨⟨⟨Z35,Z3521,Z35,Z35⟩,⟨Z1042,Z4602,Z1042,Z1042⟩,⟨(R u44 Z1829 44),(R Z5655 u103 103),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u49 Z2591 49),Z6622,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3769,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1307,(R (R Z4801 u8 8) u72 72),Z1307,Z1307⟩,⟨Z1998,Z6024,Z1998,Z1998⟩,⟨(R u56 Z2843 56),(R Z6970 u64 64),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z502,(R (R Z4021 u8 8) u72 72),Z502,Z502⟩,⟨Z1443,(R (R Z4871 u8 8) u72 72),Z1443,Z1443⟩,⟨(R (R Z2237 u99 99) u108 108),Z6218,(R (R Z2237 u99 99) u108 108),(R (R Z2237 u99 99) u108 108)⟩,⟨Z3041,(R Z7391 u64 64),Z3041,Z3041⟩⟩,⟨⟨(R u80 Z755 80),Z4342,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u29 Z1564 29),Z5261,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u44 Z2440 44),Z6436,(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨(R (R Z3312 u120 120) u127 127),(R Z7735 u99 99),(R (R Z3312 u120 120) u127 127),(R (R Z3312 u120 120) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3613,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u24 Z1108 24),Z4666,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R Z1867 u99 99),Z5735,(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨(R u84 Z2669 84),Z6681,(R u84 Z2669 84),(R u84 Z2669 84)⟩⟩,⟨⟨Z291,Z3855,Z291,Z291⟩,⟨Z1351,(R (R (R Z4818 u8 8) u72 72) u103 103),Z1351,Z1351⟩,⟨Z2067,Z6070,Z2067,Z2067⟩,⟨(R u113 Z2939 113),Z7082,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z537 u12 12),(R (R (R Z4047 u8 8) u72 72) u127 127),(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R u84 (R u76 Z1459 76) 84),(R (R Z4891 u8 8) u72 72),(R u84 (R u76 Z1459 76) 84),(R u84 (R u76 Z1459 76) 84)⟩,⟨(R u44 (R Z2265 u12 12) 44),Z6270,(R u44 (R Z2265 u12 12) 44),(R u44 (R Z2265 u12 12) 44)⟩,⟨(R u44 Z3068 44),(R Z7533 u99 99),(R u44 Z3068 44),(R u44 Z3068 44)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4402,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5433,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2498 49),Z6516,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3335,(R Z7767 u64 64),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3651,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u24 Z1155 24),(R Z4732 u127 127),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z1937,(R Z5842 u127 127),Z1937,Z1937⟩,⟨(R u56 Z2748 56),(R Z6763 u64 64),(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨Z340,Z3883,Z340,Z340⟩,⟨Z1376,(R (R Z4836 u8 8) u72 72),Z1376,Z1376⟩,⟨Z2136,Z6114,Z2136,Z2136⟩,⟨Z2978,Z7165,Z2978,Z2978⟩⟩,⟨⟨Z564,Z4180,Z564,Z564⟩,⟨(R u93 Z1494 93),Z5095,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2321 109),Z6362,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3103 u108 108),(R Z7588 u99 99),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨Z926,Z4458,Z926,Z926⟩,⟨Z1723,(R Z5463 u127 127),Z1723,Z1723⟩,⟨(R u113 Z2519 113),Z6550,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3388,Z7803,Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3489,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z1023 84),Z4565,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1791,(R Z5560 u103 103),Z1791,Z1791⟩,⟨(R u113 Z2556 113),(R Z6594 u99 99),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u84 Z183 84),Z3738,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u24 (R (R Z1222 u8 8) u20 20) 24),(R (R Z4773 u8 8) u72 72),(R u24 (R (R Z1222 u8 8) u20 20) 24),(R u24 (R (R Z1222 u8 8) u20 20) 24)⟩,⟨Z1974,(R Z5996 u99 99),Z1974,Z1974⟩,⟨(R u56 Z2796 56),(R Z6862 u64 64),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R Z481 u12 12),(R (R Z4006 u8 8) u72 72),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1413,(R (R (R Z4858 u8 8) u72 72) u127 127),Z1413,Z1413⟩,⟨(R u44 Z2191 44),Z6184,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z3005,(R Z7319 u64 64),Z3005,Z3005⟩⟩,⟨⟨Z671,(R Z4250 u127 127),Z671,Z671⟩,⟨(R u93 Z1530 93),Z5219,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2386 45),Z6408,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3208,Z7706,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3566,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u93 Z1076 93),Z4616,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u44 Z1833 44),(R Z5664 u103 103),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u113 Z2605 113),Z6656,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z256,Z3794,Z256,Z256⟩,⟨Z1321,(R (R (R Z4805 u8 8) u72 72) u103 103),Z1321,Z1321⟩,⟨Z2030,(R Z6028 u64 64),Z2030,Z2030⟩,⟨(R u56 Z2852 56),(R Z7003 u99 99),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z510,(R (R Z4026 u8 8) u72 72),Z510,Z510⟩,⟨(R u84 (R u76 Z1447 76) 84),(R (R (R Z4876 u8 8) u72 72) u103 103),(R u84 (R u76 Z1447 76) 84),(R u84 (R u76 Z1447 76) 84)⟩,⟨(R Z2241 u99 99),(R Z6230 u64 64),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R Z3048 u127 127),Z7490,(R Z3048 u127 127),(R Z3048 u127 127)⟩⟩,⟨⟨(R u80 (R u76 Z804 76) 80),Z4362,(R u80 (R u76 Z804 76) 80),(R u80 (R u76 Z804 76) 80)⟩,⟨(R u29 Z1568 29),Z5270,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u80 Z2471 80),Z6444,(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3317,Z7742,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3619,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1128,Z4682,Z1128,Z1128⟩,⟨Z1871,Z5755,Z1871,Z1871⟩,⟨Z2681,(R Z6688 u64 64),Z2681,Z2681⟩⟩,⟨⟨(R Z295 u72 72),Z3866,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1356,(R (R Z4823 u8 8) u72 72),Z1356,Z1356⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),Z6084,(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,⟨Z2952,Z7087,Z2952,Z2952⟩⟩,⟨⟨(R u76 Z543 76),Z4132,(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u29 Z1477 29),(R (R Z4896 u8 8) u72 72),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2303 45),Z6278,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3080,(R Z7537 u99 99),Z3080,Z3080⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4420 u127 127),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u80 Z1644 80),Z5440,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u113 Z2507 113),Z6524,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3351,(R Z7772 u99 99),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3672,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1164,(R (R Z4755 u8 8) u72 72),Z1164,Z1164⟩,⟨(R Z1946 u46 46),Z5899,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z2768,(R Z6805 u64 64),Z2768,Z2768⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z3978 u8 8) u72 72),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1386,(R (R Z4840 u8 8) u72 72),Z1386,Z1386⟩,⟨(R u44 Z2150 44),Z6130,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z2984,Z7207,Z2984,Z2984⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z4194,(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u93 Z1498 93),(R Z5114 u127 127),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2325 109),Z6369,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R Z7599 u99 99),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨(R Z957 u20 20),Z4476,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1736,Z5478,Z1736,Z1736⟩,⟨(R u49 Z2524 49),Z6558,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3422,Z7809,Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3496,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z1030 84),Z4578,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1821,Z5592,Z1821,Z1821⟩,⟨(R u49 Z2576 49),Z6606,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3758,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u29 Z1267 29),(R (R Z4777 u8 8) u72 72),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z1983,Z6008,Z1983,Z1983⟩,⟨Z2807,(R Z6880 u64 64),Z2807,Z2807⟩⟩,⟨⟨(R u76 Z489 76),(R (R Z4010 u8 8) u72 72),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1426,(R (R Z4862 u8 8) u72 72),Z1426,Z1426⟩,⟨(R u44 Z2199 44),Z6196,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨Z3017,(R Z7361 u64 64),Z3017,Z3017⟩⟩,⟨⟨(R (R Z694 u16 16) u46 46),Z4318,(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,⟨(R u93 Z1534 93),(R Z5234 u127 127),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2396 45),(R Z6416 u99 99),(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨(R Z3234 u64 64),Z7720,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3582,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u93 Z1088 93),(R Z4638 u103 103),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1837,(R Z5679 u127 127),Z1837,Z1837⟩,⟨(R Z2626 u99 99),Z6664,(R Z2626 u99 99),(R Z2626 u99 99)⟩⟩,⟨⟨(R Z269 u8 8),Z3803,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1329,(R (R Z4810 u8 8) u72 72),Z1329,Z1329⟩,⟨Z2035,Z6038,Z2035,Z2035⟩,⟨(R (R u56 Z2861 56) u64 64),Z7029,(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨Z528,(R (R Z4031 u8 8) u72 72),Z528,Z528⟩,⟨(R u76 Z1451 76),(R (R (R Z4881 u8 8) u72 72) u103 103),(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R u44 Z2247 44),Z6244,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3052,(R Z7513 u99 99),Z3052,Z3052⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z4374,(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R u93 Z1582 93),Z5292,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u80 Z2481 80),Z6494,(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3321,Z7746,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3635,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1143 u88 88),Z4700,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1894,(R Z5773 u127 127),Z1894,Z1894⟩,⟨(R u113 Z2713 113),Z6696,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z299 u72 72),Z3875,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1360,(R (R Z4827 u8 8) u72 72),Z1360,Z1360⟩,⟨(R u45 Z2084 45),Z6092,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2962,(R Z7106 u64 64),Z2962,Z2962⟩⟩,⟨⟨(R u76 Z547 76),Z4144,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u93 Z1486 93),(R (R (R Z4903 u8 8) u72 72) u127 127),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2313 109),Z6288,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3087,Z7542,Z3087,Z3087⟩⟩,⟨⟨(R Z905 u20 20),Z4432,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5444,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2511 113),(R Z6530 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3357,(R Z7783 u99 99),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R Z139 u99 99),Z3682,(R Z139 u99 99),(R Z139 u99 99)⟩,⟨Z1191,(R (R Z4759 u8 8) u72 72),Z1191,Z1191⟩,⟨Z1956,Z5958,Z1956,Z1956⟩,⟨Z2778,(R Z6839 u99 99),Z2778,Z2778⟩⟩,⟨⟨Z406,(R (R Z3984 u8 8) u72 72),Z406,Z406⟩,⟨Z1396,(R (R Z4844 u8 8) u72 72),Z1396,Z1396⟩,⟨Z2170,Z6148,Z2170,Z2170⟩,⟨Z2988,(R Z7257 u99 99),Z2988,Z2988⟩⟩,⟨⟨(R u80 (R u76 Z603 76) 80),Z4206,(R u80 (R u76 Z603 76) 80),(R u80 (R u76 Z603 76) 80)⟩,⟨(R u29 Z1502 29),(R Z5137 u127 127),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2357 109),Z6382,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7625,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u84 Z967 84),Z4494,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1755,(R Z5493 u127 127),Z1755,Z1755⟩,⟨(R u49 Z2528 49),(R Z6566 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3452,(R Z7816 u64 64),Z3452,Z3452⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3460,(R Z7841 u64 64),(R u1 Z8 1)⟩,⟨(R u84 Z972 84),(R Z4510 u127 127),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1762,Z5526,Z1762,Z1762⟩,⟨(R u113 Z2549 113),(R Z6580 u99 99),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R (R Z165 u12 12) u20 20),Z3725,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨(R Z1198 u88 88),(R (R Z4765 u8 8) u72 72),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1963,Z5978,Z1963,Z1963⟩,⟨(R Z2783 u120 120),(R Z6850 u99 99),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z3996 u8 8) u72 72),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1406,(R (R Z4850 u8 8) u72 72),Z1406,Z1406⟩,⟨(R Z2183 u108 108),Z6158,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2993,(R Z7291 u64 64),Z2993,Z2993⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4224 u103 103),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1507 29),(R Z5177 u127 127),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2363 109),Z6392,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3195,(R Z7688 u99 99),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3505,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R u84 Z1038 84) u88 88),(R Z4592 u103 103),(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,⟨(R u44 Z1826 44),(R Z5616 u127 127),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u49 Z2588 49),Z6616,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3764,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1293 93),(R (R (R Z4783 u8 8) u72 72) u127 127),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1994,Z6018,Z1994,Z1994⟩,⟨(R (R (R Z2838 u103 103) u120 120) u127 127),(R Z6950 u99 99),(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R (R Z2838 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R u76 Z499 76),(R (R (R Z4017 u8 8) u72 72) u103 103),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1440,(R (R (R Z4868 u8 8) u72 72) u103 103),Z1440,Z1440⟩,⟨Z2231,Z6212,Z2231,Z2231⟩,⟨Z3033,(R Z7376 u64 64),Z3033,Z3033⟩⟩,⟨⟨(R Z746 u16 16),(R Z4338 u103 103),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1555 29),Z5255,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2421 109),Z6430,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3306,Z7730,Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3593,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1101,Z4656,Z1101,Z1101⟩,⟨Z1863,Z5712,Z1863,Z1863⟩,⟨(R u84 Z2663 84),Z6676,(R u84 Z2663 84),(R u84 Z2663 84)⟩⟩,⟨⟨Z282,Z3843,Z282,Z282⟩,⟨Z1343,(R (R Z4815 u8 8) u72 72),Z1343,Z1343⟩,⟨(R u56 Z2044 56),Z6058,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u113 Z2928 113),Z7055,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z534 u12 12),(R (R Z4044 u8 8) u72 72),(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u84 (R u76 Z1456 76) 84),(R (R Z4887 u8 8) u72 72),(R u84 (R u76 Z1456 76) 84),(R u84 (R u76 Z1456 76) 84)⟩,⟨(R u44 Z2256 44),(R Z6258 u99 99),(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨(R u44 Z3062 44),Z7523,(R u44 Z3062 44),(R u44 Z3062 44)⟩⟩,⟨⟨(R u80 (R Z827 u72 72) 80),(R Z4390 u103 103),(R u80 (R Z827 u72 72) 80),(R u80 (R Z827 u72 72) 80)⟩,⟨Z1606,(R Z5311 u127 127),Z1606,Z1606⟩,⟨(R u49 Z2494 49),Z6504,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3328,Z7761,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3645,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1148,(R Z4726 u127 127),Z1148,Z1148⟩,⟨Z1924,(R Z5788 u127 127),Z1924,Z1924⟩,⟨(R u56 Z2736 56),(R Z6712 u64 64),(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨Z320,Z3880,Z320,Z320⟩,⟨Z1368,(R (R Z4832 u8 8) u72 72),Z1368,Z1368⟩,⟨(R u109 Z2122 109),Z6102,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2973,Z7147,Z2973,Z2973⟩⟩,⟨⟨Z555,Z4164,Z555,Z555⟩,⟨(R u93 Z1491 93),(R Z5072 u127 127),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2318 109),Z6350,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R Z3099 u108 108),(R Z7560 u64 64),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R u84 Z922 84),Z4448,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5456 u103 103),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2516 113),Z6540,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3380,(R (R Z7793 u64 64) u99 99),Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3465,(R Z7847 u64 64),(R u65 Z19 65)⟩,⟨(R u84 Z1017 84),(R Z4560 u103 103),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1787,(R Z5541 u127 127),Z1787,Z1787⟩,⟨(R u113 Z2553 113),(R Z6588 u99 99),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u76 Z176 76),Z3732,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R u56 (R u24 Z1205 24) 56),(R (R Z4770 u8 8) u72 72),(R u56 (R u24 Z1205 24) 56),(R u56 (R u24 Z1205 24) 56)⟩,⟨Z1971,Z5990,Z1971,Z1971⟩,⟨Z2787,Z6857,Z2787,Z2787⟩⟩,⟨⟨Z466,(R (R Z4003 u8 8) u72 72),Z466,Z466⟩,⟨Z1410,(R (R Z4854 u8 8) u72 72),Z1410,Z1410⟩,⟨Z2187,Z6178,Z2187,Z2187⟩,⟨Z2997,Z7312,Z2997,Z2997⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4242,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1527 93),Z5210,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2383 45),(R Z6398 u64 64),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3205,(R Z7697 u99 99),Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3524,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u29 Z1044 29),Z4604,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1830,Z5656,Z1830,Z1830⟩,⟨Z2600,Z6624,Z2600,Z2600⟩⟩,⟨⟨Z244,Z3773,Z244,Z244⟩,⟨Z1315,(R (R Z4802 u8 8) u72 72),Z1315,Z1315⟩,⟨Z2000,(R Z6025 u64 64),Z2000,Z2000⟩,⟨(R u56 (R u24 Z2844 24) 56),(R Z6991 u64 64),(R u56 (R u24 Z2844 24) 56),(R u56 (R u24 Z2844 24) 56)⟩⟩,⟨⟨Z503,(R (R Z4022 u8 8) u72 72),Z503,Z503⟩,⟨(R u84 Z1444 84),(R (R Z4873 u8 8) u72 72),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R Z2238 u108 108),Z6222,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3045,(R Z7394 u64 64),Z3045,Z3045⟩⟩,⟨⟨(R u80 Z757 80),Z4350,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u29 Z1565 29),Z5262,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),Z6438,(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩,⟨(R (R Z3314 u120 120) u127 127),(R Z7738 u99 99),(R (R Z3314 u120 120) u127 127),(R (R Z3314 u120 120) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3614,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u24 Z1111 24),(R Z4670 u127 127),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R (R Z1868 u99 99) u108 108),(R Z5737 u127 127),(R (R Z1868 u99 99) u108 108),(R (R Z1868 u99 99) u108 108)⟩,⟨(R u84 Z2670 84),Z6682,(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨Z292,Z3856,Z292,Z292⟩,⟨Z1353,(R (R Z4819 u8 8) u72 72),Z1353,Z1353⟩,⟨(R (R Z2077 u103 103) u120 120),Z6078,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨Z2942,Z7084,Z2942,Z2942⟩⟩,⟨⟨(R u76 Z539 76),(R (R (R Z4048 u8 8) u72 72) u127 127),(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u29 Z1468 29),(R (R Z4892 u8 8) u72 72),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u44 (R Z2266 u12 12) 44),Z6272,(R u44 (R Z2266 u12 12) 44),(R u44 (R Z2266 u12 12) 44)⟩,⟨(R u44 Z3072 44),(R Z7534 u99 99),(R u44 Z3072 44),(R u44 Z3072 44)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4410,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u80 Z1638 80),Z5434,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u49 Z2499 49),Z6518,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3337,(R Z7768 u64 64),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3665,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u24 Z1158 24),(R (R Z4751 u8 8) u72 72),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z1940,(R Z5851 u127 127),Z1940,Z1940⟩,⟨(R u56 Z2749 56),(R Z6778 u64 64),(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨Z343,Z3884,Z343,Z343⟩,⟨Z1380,(R (R (R Z4837 u8 8) u72 72) u127 127),Z1380,Z1380⟩,⟨(R u44 Z2138 44),Z6115,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨Z2979,(R Z7169 u64 64),Z2979,Z2979⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z4184,(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u93 Z1495 93),Z5103,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2322 109),Z6364,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3104 u108 108),Z7589,(R Z3104 u108 108),(R Z3104 u108 108)⟩⟩,⟨⟨Z927,Z4462,Z927,Z927⟩,⟨Z1733,Z5464,Z1733,Z1733⟩,⟨(R u113 Z2521 113),Z6552,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3405,Z7804,Z3405,Z3405⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3491,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z1024 84),Z4566,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1818,(R Z5563 u103 103),Z1818,Z1818⟩,⟨(R u113 Z2557 113),(R Z6596 u99 99),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u84 (R u76 Z187 76) 84),Z3739,(R u84 (R u76 Z187 76) 84),(R u84 (R u76 Z187 76) 84)⟩,⟨Z1254,(R (R Z4774 u8 8) u72 72),Z1254,Z1254⟩,⟨Z1975,Z5998,Z1975,Z1975⟩,⟨(R u56 Z2797 56),(R Z6873 u64 64),(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨(R Z483 u12 12),(R (R Z4007 u8 8) u72 72),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1414,(R (R Z4859 u8 8) u72 72),Z1414,Z1414⟩,⟨(R u44 Z2193 44),Z6190,(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨Z3006,Z7328,Z3006,Z3006⟩⟩,⟨⟨Z688,(R Z4252 u127 127),Z688,Z688⟩,⟨(R u93 Z1531 93),Z5220,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2393 45),Z6410,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3209,Z7707,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3574,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u93 Z1077 93),(R Z4618 u127 127),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1834,Z5666,Z1834,Z1834⟩,⟨(R u113 Z2612 113),Z6658,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z264,Z3797,Z264,Z264⟩,⟨Z1322,(R (R Z4806 u8 8) u72 72),Z1322,Z1322⟩,⟨Z2031,Z6030,Z2031,Z2031⟩,⟨(R u56 (R u24 Z2853 24) 56),(R (R Z7008 u64 64) u99 99),(R u56 (R u24 Z2853 24) 56),(R u56 (R u24 Z2853 24) 56)⟩⟩,⟨⟨Z512,(R (R Z4028 u8 8) u72 72),Z512,Z512⟩,⟨(R u84 Z1448 84),(R (R (R Z4877 u8 8) u72 72) u103 103),(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨(R u44 Z2243 44),(R Z6232 u64 64),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3049,(R Z7492 u99 99),Z3049,Z3049⟩⟩,⟨⟨(R u80 Z806 80),Z4364,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u29 Z1569 29),Z5275,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨Z2475,(R Z6445 u64 64),Z2475,Z2475⟩,⟨Z3318,Z7743,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3620,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1139,Z4684,Z1139,Z1139⟩,⟨(R u45 Z1873 45),(R Z5762 u103 103),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u49 Z2682 49),Z6690,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z296 u72 72),Z3868,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1357,(R (R Z4824 u8 8) u72 72),Z1357,Z1357⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),Z6086,(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,⟨Z2953,Z7089,Z2953,Z2953⟩⟩,⟨⟨(R u76 Z544 76),Z4134,(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u29 Z1483 29),(R (R (R Z4897 u8 8) u72 72) u127 127),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2306 45),Z6280,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3082,(R (R Z7538 u64 64) u99 99),Z3082,Z3082⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4422,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u80 Z1648 80),Z5441,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u113 Z2508 113),Z6525,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3352,(R Z7773 u99 99),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3675,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1165,(R (R Z4756 u8 8) u72 72),Z1165,Z1165⟩,⟨(R Z1948 u46 46),Z5935,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2769,Z6810,Z2769,Z2769⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R (R Z3980 u8 8) u72 72),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1388,(R (R (R Z4841 u8 8) u72 72) u103 103),Z1388,Z1388⟩,⟨(R u44 Z2151 44),(R Z6134 u99 99),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z2985,(R Z7247 u64 64),Z2985,Z2985⟩⟩,⟨⟨(R u80 (R u76 Z597 76) 80),Z4196,(R u80 (R u76 Z597 76) 80),(R u80 (R u76 Z597 76) 80)⟩,⟨(R u93 Z1499 93),(R Z5126 u127 127),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2326 109),Z6371,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R (R Z7604 u64 64) u99 99),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R Z958 u20 20),Z4478,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1737,Z5479,Z1737,Z1737⟩,⟨(R u49 Z2525 49),Z6560,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3424,Z7810,Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3498,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z1031 84),Z4580,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1822,Z5608,Z1822,Z1822⟩,⟨(R u49 Z2577 49),Z6608,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3759,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u93 Z1281 93),(R (R Z4778 u8 8) u72 72),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1984,Z6010,Z1984,Z1984⟩,⟨(R (R (R Z2834 u103 103) u120 120) u127 127),(R Z6882 u64 64),(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R (R Z2834 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z495,(R (R Z4012 u8 8) u72 72),Z495,Z495⟩,⟨(R (R Z1434 u12 12) u20 20),(R (R Z4863 u8 8) u72 72),(R (R Z1434 u12 12) u20 20),(R (R Z1434 u12 12) u20 20)⟩,⟨Z2203,(R Z6198 u99 99),Z2203,Z2203⟩,⟨Z3018,(R Z7362 u99 99),Z3018,Z3018⟩⟩,⟨⟨(R (R Z695 u16 16) u46 46),Z4322,(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,⟨(R u93 Z1535 93),Z5237,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2397 45),Z6418,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨(R Z3235 u64 64),Z7721,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3585,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1091,(R Z4640 u103 103),Z1091,Z1091⟩,⟨(R u44 Z1838 44),Z5690,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2628,Z6666,Z2628,Z2628⟩⟩,⟨⟨(R Z270 u8 8),Z3823,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1330,(R (R Z4811 u8 8) u72 72),Z1330,Z1330⟩,⟨(R u56 Z2036 56),Z6046,(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨Z2893,(R Z7030 u64 64),Z2893,Z2893⟩⟩,⟨⟨Z529,(R (R Z4032 u8 8) u72 72),Z529,Z529⟩,⟨Z1452,(R (R (R (R Z4882 u8 8) u72 72) u103 103) u127 127),Z1452,Z1452⟩,⟨(R u44 Z2248 44),Z6250,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3054,Z7514,Z3054,Z3054⟩⟩,⟨⟨(R u80 (R u76 Z815 76) 80),Z4382,(R u80 (R u76 Z815 76) 80),(R u80 (R u76 Z815 76) 80)⟩,⟨(R u93 Z1590 93),Z5295,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R Z2482 u108 108),Z6496,(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3323,(R Z7747 u64 64),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3639,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1144 u88 88),Z4704,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u109 Z1905 109),Z5776,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2714 113),(R Z6698 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z300,Z3876,Z300,Z300⟩,⟨Z1362,(R (R Z4828 u8 8) u72 72),Z1362,Z1362⟩,⟨(R u109 Z2110 109),Z6094,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2965,(R Z7127 u64 64),Z2965,Z2965⟩⟩,⟨⟨(R u76 Z548 76),Z4152,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u93 Z1487 93),Z5058,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2314 109),(R Z6289 u64 64),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3089,Z7543,Z3089,Z3089⟩⟩,⟨⟨(R Z906 u20 20),Z4434,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5445,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2512 113),(R Z6532 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3359,(R (R Z7786 u64 64) u99 99),Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z141,Z3684,Z141,Z141⟩,⟨Z1193,(R (R (R Z4760 u8 8) u72 72) u103 103),Z1193,Z1193⟩,⟨Z1957,Z5962,Z1957,Z1957⟩,⟨Z2779,Z6840,Z2779,Z2779⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z3989 u8 8) u72 72),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1400,(R (R Z4846 u8 8) u72 72),Z1400,Z1400⟩,⟨Z2171,Z6150,Z2171,Z2171⟩,⟨Z2989,(R (R Z7264 u64 64) u99 99),Z2989,Z2989⟩⟩,⟨⟨(R u76 Z605 76),Z4208,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u29 Z1503 29),Z5148,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2358 109),Z6384,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3158,(R Z7626 u64 64),Z3158,Z3158⟩⟩,⟨⟨(R u84 Z968 84),Z4496,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1756,(R Z5498 u127 127),Z1756,Z1756⟩,⟨(R u49 Z2529 49),(R Z6568 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3454,(R Z7817 u64 64),Z3454,Z3454⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35449 ok35449)
