import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1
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
private def s19836 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 783720899605282860) (lf 57349) (lf 57349)) (node (lf 8707709976289488486564) (lf 108860778528776) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1925283) (lf 3359103)) (node (node (lf 79791760605869319544422404) (lf 1130480481410842632) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 65424633258007) (lf 1153052356020912142) (lf 65424633258007) (lf 65424633258007)) (lf 7315693613) (lf 94568939651116)) (node (node (lf 3691192343) (lf 1130494776001740822) (lf 3691192343) (lf 3691192343)) (node (lf 175926223011896) (lf 17181474884) (lf 175926223011896) (lf 175926223011896)) (lf 25502253116) (lf 819749693805658128)) (node (node (lf 1351717) (lf 138004279984232) (lf 1351717) (lf 1351717)) (node (lf 65426915254343) (lf 1098997068146311256) (lf 65426915254343) (lf 65426915254343)) (lf 3359035) (lf 83570400690200))) (node (node (node (lf 1335443) (lf 963864884700430380) (lf 1335443) (lf 1335443)) (node (lf 96218744414351) (lf 9002758780282980319240) (lf 96218744414351) (lf 96218744414351)) (lf 15638241477) (lf 6442737680)) (node (node (lf 24740152582149) (lf 1130512367248523272) (lf 24740152582149) (lf 24740152582149)) (node (lf 31339772715033) (lf 10066788374) (lf 31339772715033) (lf 31339772715033)) (lf 202317723713640) (lf 98962489499700)) (node (node (lf 7896026202252887867526) (lf 1269816) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 680003) (lf 135255903092846) (lf 680003) (lf 680003)) (lf 3547567) (lf 100062001020944)) (node (node (lf 88858040197222780681601030) (lf 1130512371275055172) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 9076798002144061571270) (lf 140753863868472) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3260743) (lf 7895990175650529263644))) (node (node (node (lf 11074084997) (lf 963865985285799982) (lf 11074084997) (lf 11074084997)) (node (lf 12148170899) (lf 8560262102494514708488) (lf 12148170899) (lf 12148170899)) (lf 7449927719) (lf 810737553593761820)) (node (node (lf 9961448974183116652550) (lf 972862741059141644) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 2056381) (lf 11006312484) (lf 2056381) (lf 2056381)) (lf 134706416615604) (lf 117660831105096)) (node (node (lf 84122707067016) (lf 1130494776941264932) (lf 84122707067016) (lf 84122707067016)) (node (lf 57729259987013) (lf 9002902910864219226148) (lf 57729259987013) (lf 57729259987013)) (lf 3522845) (lf 83567715876888)) (node (node (lf 57728185999399) (lf 1044953871208480856) (lf 57728185999399) (lf 57728185999399)) (node (lf 14564384921) (lf 1153055660864077932) (lf 14564384921) (lf 14564384921)) (lf 3539297) (lf 963856088607408156))) (node (node (node (lf 4764917767) (lf 7896071254737473241142) (lf 4764917767) (lf 4764917767)) (node (lf 103915996881045) (lf 1153029266142167052) (lf 103915996881045) (lf 103915996881045)) (lf 108807456308923179341512744) (lf 107215269134376)) (node (node (lf 1946361877) (lf 1130493676355878932) (lf 1946361877) (lf 1946361877)) (node (lf 4094074925) (lf 15570698344) (lf 4094074925) (lf 4094074925)) (lf 17249001705) (lf 83570400100368)) (node (node (lf 990895282651873428) (lf 137999849816102) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 129757137633420) (lf 1153040263003439142) (lf 129757137633420) (lf 129757137633420)) (lf 3244331) (lf 783709905562746904)) (node (node (lf 11745452171) (lf 1130538762775740532) (lf 11745452171) (lf 11745452171)) (lf 23623114840) (lf 3457393) (lf 100060390408232)))) (node (node (node (node (lf 1106053) (lf 7896017206044386557996) (lf 1106053) (lf 1106053)) (node (lf 8707709976289488437388) (lf 135249057988616) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 1876069) (lf 3473791)) (node (node (lf 83572078723204) (lf 1130485978969063432) (lf 83572078723204) (lf 83572078723204)) (node (lf 105015642742935) (lf 107762072190996) (lf 105015642742935) (lf 105015642742935)) (lf 130307833233580) (lf 864786796906020910)) (node (node (lf 5838921751) (lf 1130512368188047382) (lf 5838921751) (lf 5838921751)) (node (lf 21475369016) (lf 17181491270) (lf 21475369016) (lf 21475369016)) (lf 25636552814) (lf 94564442800144)) (node (node (lf 88255274414891845003001860) (lf 138001863180344) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 65426780905495) (lf 140753327489132) (lf 65426780905495) (lf 65426780905495)) (lf 3375425) (lf 85769423487004))) (node (node (node (lf 872488965) (lf 7084360467899201519662) (lf 872488965) (lf 872488965)) (node (lf 8781505959783715651726) (lf 1098975075229401096) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 15906676901) (lf 10939662352)) (node (node (lf 10537246859) (lf 1130531058946473992) (lf 10537246859) (lf 10537246859)) (node (lf 35737953443865) (lf 135249997512726) (lf 35737953443865) (lf 35737953443865)) (lf 7986896947) (lf 878307492667850806)) (node (node (lf 13745439023113) (lf 16846094424) (lf 13745439023113) (lf 13745439023113)) (node (lf 11953940559313576148996) (lf 17181884534) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 3326217) (lf 105560632983568)) (node (node (lf 88859811120685952352403462) (lf 1130533261996294212) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 9076798002144061472918) (lf 8560262135479863541828) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3195211) (lf 810733699665920028))) (node (node (node (lf 11074183301) (lf 819754095744565300) (lf 11074183301) (lf 11074183301)) (node (lf 1482805) (lf 1153055654153191432) (lf 1482805) (lf 1482805)) (lf 16040927463) (lf 963859940924637212)) (node (node (lf 9346855575561) (lf 1130485979371716622) (lf 9346855575561) (lf 9346855575561)) (node (lf 1466539) (lf 134151425392676) (lf 1466539) (lf 1466539)) (lf 7986798679) (lf 117655261069347)) (node (node (lf 118757524684936) (lf 891802896575283236) (lf 118757524684936) (lf 118757524684936)) (node (lf 57729259986953) (lf 1153051257985663012) (lf 57729259986953) (lf 57729259986953)) (lf 3473695) (lf 6641602569237720039448)) (node (node (lf 57727112224777) (lf 1130537661385048152) (lf 57727112224777) (lf 57727112224777)) (lf 1810643) (lf 3260771) (lf 94562832187432))) (node (node (node (lf 11208302727) (lf 100063074910262) (lf 11208302727) (lf 11208302727)) (node (lf 1098981675319574692) (lf 8559964868217642598414) (lf 1098981675319574692) (lf 1098981675319574692)) (lf 15638249700) (lf 10939531304)) (node (node (lf 99516071190675) (lf 137998641856532) (lf 99516071190675) (lf 99516071190675)) (node (lf 499757) (lf 2097328) (lf 499757) (lf 499757)) (lf 17248985305) (lf 85766739034128)) (node (node (lf 19193315342) (lf 1044926383417786406) (lf 19193315342) (lf 19193315342)) (node (lf 1826959) (lf 1153055656166457382) (lf 1826959) (lf 1826959)) (lf 3457325) (lf 810731503327019032)) (node (node (lf 59926403964941) (lf 1152999579059339272) (lf 59926403964941) (lf 59926403964941)) (lf 106994141370981130044981282) (lf 3277175) (lf 105559559241768)))) (node (node (node (node (lf 1597573) (lf 7896026213243641315372) (lf 1597573) (lf 1597573)) (node (lf 1360147563759878158) (lf 8560027915313891016712) (lf 1360147563759878158) (lf 1360147563759878158)) (lf 7047258149) (lf 10939072528)) (node (node (lf 5033287691) (lf 1130493675550572552) (lf 5033287691) (lf 5033287691)) (node (lf 1107989974220161174) (lf 135249863294996) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 7584210991) (lf 107214061436974)) (node (node (lf 100615582834823) (lf 1130537656955863062) (lf 100615582834823) (lf 100615582834823)) (node (lf 1153027620231151792) (lf 135254426697816) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 3227907) (lf 95662343831568)) (node (node (lf 125906229436549) (lf 127553751547960) (lf 125906229436549) (lf 125906229436549)) (node (lf 119311441748119) (lf 1098986069003108408) (lf 119311441748119) (lf 119311441748119)) (lf 3522881) (lf 7084324429206577840156))) (node (node (node (lf 1409392645) (lf 7084369475098456277038) (lf 1409392645) (lf 1409392645)) (node (lf 11879694508) (lf 7305793433487435923464) (lf 11879694508) (lf 11879694508)) (lf 9003074085041038983332) (lf 819744752580083736)) (node (node (lf 11611119757) (lf 1130538755527983112) (lf 11611119757) (lf 11611119757)) (node (lf 11511056563710483300376) (lf 1107982275423682582) (lf 11511056563710483300376) (lf 11511056563710483300376)) (lf 9224480056519836713138) (lf 100062001127478)) (node (node (lf 48932092846103) (lf 16846258284) (lf 48932092846103) (lf 48932092846103)) (node (lf 12027664485213765386246) (lf 1153012775078117412) (lf 12027664485213765386246) (lf 12027664485213765386246)) (lf 3457297) (lf 117655261069328)) (node (node (lf 1035927981531652258) (lf 140754334285892) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 5973401673) (lf 1153055658179723332) (lf 5973401673) (lf 5973401673)) (lf 3359067) (lf 819740900531290140))) (node (node (node (lf 1006706695) (lf 864790092018352180) (lf 1006706695) (lf 1006706695)) (node (lf 64325255864341) (lf 91268860657676) (lf 64325255864341) (lf 64325255864341)) (lf 16040911015) (lf 107212853608476)) (node (node (lf 10134659219) (lf 137998239203342) (lf 10134659219) (lf 10134659219)) (node (lf 2056363) (lf 11140530214) (lf 2056363) (lf 2056363)) (lf 16577880247) (lf 702645106632753168)) (node (node (lf 1269899) (lf 1130533259848810532) (lf 1269899) (lf 1269899)) (node (lf 57730333745161) (lf 1107982276497424422) (lf 57730333745161) (lf 57730333745161)) (lf 3260709) (lf 7895981166252251250712)) (node (node (lf 10920940896786378424328) (lf 1130534363923857512) (lf 10920940896786378424328) (lf 10920940896786378424328)) (lf 2056403) (lf 3211625) (lf 95662343831592))) (node (node (node (lf 11208417415) (lf 105560633049152) (lf 11208417415) (lf 11208417415)) (node (lf 1499191) (lf 135249460641806) (lf 1499191) (lf 1499191)) (lf 7449960523) (lf 783720896249823267)) (node (node (lf 99516071190661) (lf 1130531059751780372) (lf 99516071190661) (lf 99516071190661)) (node (lf 12953559197) (lf 16375513144) (lf 12953559197) (lf 12953559197)) (lf 140753999134936) (lf 95660598951952)) (node (node (lf 303139) (lf 1130534359494672422) (lf 303139) (lf 303139)) (node (lf 16309215443) (lf 17181311032) (lf 16309215443) (lf 16309215443)) (lf 3277107) (lf 864774696171208728)) (node (node (lf 11068532857727317475340) (lf 82472499068936) (lf 11068532857727317475340) (lf 11068532857727317475340)) (lf 1876163) (lf 3219847) (lf 7516782632)))) (node (node (node (node (lf 1597575) (lf 7896071249239915102252) (lf 1597575) (lf 1597575)) (node (lf 105015240155303) (lf 792724803009429512) (lf 105015240155303) (lf 105015240155303)) (lf 7852564517) (lf 98966985670672)) (node (node (lf 1155085) (lf 85221278416904) (lf 1155085) (lf 1155085)) (node (lf 31339772813353) (lf 1153040261795479572) (lf 31339772813353) (lf 31339772813353)) (lf 16040943791) (lf 864790095440904244)) (node (node (lf 118209782145159) (lf 11141341222) (lf 118209782145159) (lf 118209782145159)) (node (lf 140750441906352) (lf 17181769832) (lf 140750441906352) (lf 140750441906352)) (lf 3416479) (lf 963869282075574288)) (node (node (lf 1026919682161262724) (lf 138004682096696) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 119311441649815) (lf 1062977062656868408) (lf 119311441649815) (lf 119311441649815)) (lf 3293509) (lf 774704905331245084))) (node (node (node (lf 4630683653) (lf 7896071250339426730030) (lf 4630683653) (lf 4630683653)) (node (lf 1466419) (lf 7969885227341442498568) (lf 1466419) (lf 1466419)) (lf 7047274567) (lf 89620666974236)) (node (node (lf 1140973575) (lf 16845471756) (lf 1140973575) (lf 1140973575)) (node (lf 1564861) (lf 1153040261929697302) (lf 1564861) (lf 1564861)) (lf 958565) (lf 963877535526600768)) (node (node (lf 48932092846089) (lf 16846340214) (lf 48932092846089) (lf 48932092846089)) (node (lf 15503909063) (lf 1044925280483213348) (lf 15503909063) (lf 15503909063)) (lf 3326231) (lf 702645111196188696)) (node (node (lf 31338833174565) (lf 1130533262130511942) (lf 31338833174565) (lf 31338833174565)) (node (lf 6510288969) (lf 1153055658313941062) (lf 6510288969) (lf 6510288969)) (lf 3408225) (lf 864776896805077020))) (node (node (node (lf 1543626759) (lf 963869282746941492) (lf 1543626759) (lf 1543626759)) (node (lf 93091568025198314593222676) (lf 134149814779916) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 1908841) (lf 98966985670696)) (node (node (lf 1220629) (lf 1044920335231418382) (lf 1220629) (lf 1220629)) (node (lf 4362575925) (lf 135251071254566) (lf 4362575925) (lf 4362575925)) (lf 1112522164304265398) (lf 819738698689216528)) (node (node (lf 156134677913612) (lf 1130538757407031332) (lf 156134677913612) (lf 156134677913612)) (node (lf 1941701) (lf 1062940778772758566) (lf 1941701) (lf 1941701)) (lf 3260711) (lf 6715398552731947221016)) (node (node (lf 90068884478223274941366282) (lf 140754334613612) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 1827031) (lf 3244397) (lf 98960878764072))) (node (node (node (lf 22541666230281) (lf 117654187327560) (lf 22541666230281) (lf 22541666230281)) (node (lf 65424767508519) (lf 1107982274886811662) (lf 65424767508519) (lf 65424767508519)) (lf 7584194667) (lf 864785697394393132)) (node (node (lf 810731505810817156) (lf 1130538756333289492) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12953575607) (lf 118760409858116) (lf 12953575607) (lf 12953575607)) (lf 2056435) (lf 6442778640)) (node (node (lf 1351843) (lf 16845766712) (lf 1351843) (lf 1351843)) (node (lf 5973254165) (lf 140750643134532) (lf 5973254165) (lf 5973254165)) (lf 3424567) (lf 83569326751768)) (node (node (lf 103915728511141) (lf 91268592222216) (lf 103915728511141) (lf 103915728511141)) (lf 1892547) (lf 3441021) (lf 6641611587432091074604))))) (node (node (node (node (node (lf 155653) (lf 783720900679024684) (lf 155653) (lf 155653)) (node (lf 8707655931444491223180) (lf 118756383326216) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 1990851) (lf 3383707)) (node (node (lf 83572078723204) (lf 1130481580922486792) (lf 83572078723204) (lf 83572078723204)) (node (lf 65424633159703) (lf 91269397528596) (lf 65424633159703) (lf 65424633159703)) (lf 13429734148749317144620) (lf 810743593928343587)) (node (node (lf 5838675991) (lf 138000521674774) (lf 5838675991) (lf 5838675991)) (node (lf 175926223011896) (lf 118760544075846) (lf 175926223011896) (lf 175926223011896)) (lf 208914994790460) (lf 864785690750451728)) (node (node (lf 29140078370853) (lf 138005085290612) (lf 29140078370853) (lf 29140078370853)) (node (lf 48934106488855) (lf 140751985311832) (lf 48934106488855) (lf 48934106488855)) (lf 3391803) (lf 783712100156768284))) (node (node (node (lf 1597587) (lf 963864885774172204) (lf 1597587) (lf 1597587)) (node (lf 131403384938639) (lf 1153012773199069192) (lf 131403384938639) (lf 131403384938639)) (lf 15638241445) (lf 6442999824)) (node (node (lf 24740957921293) (lf 972862740790706184) (lf 24740957921293) (lf 24740957921293)) (node (lf 35737953542185) (lf 108861718052886) (lf 35737953542185) (lf 35737953542185)) (lf 202317723697256) (lf 107214464090164)) (node (node (lf 963870386017198214) (lf 2056248) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 1614019) (lf 17181818990) (lf 1614019) (lf 1614019)) (lf 3178761) (lf 100063074762768)) (node (node (lf 88859811120685952419553314) (lf 1130522266879852612) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 8191327264458147414166) (lf 7969885260326791331908) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3293511) (lf 783712103512260636))) (node (node (node (lf 13221568645) (lf 95665028595758) (lf 13221568645) (lf 13221568645)) (node (lf 16308936883) (lf 1153040260990173192) (lf 16308936883) (lf 16308936883)) (lf 7986798663) (lf 819744752848519196)) (node (node (lf 11745222795) (lf 1130522263121756172) (lf 11745222795) (lf 11745222795)) (node (lf 1564851) (lf 118758262374436) (lf 1564851) (lf 1564851)) (lf 2023543) (lf 13087014984)) (node (node (lf 972861642219094152) (lf 90170355810340) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 40136939708425) (lf 1153030367264423972) (lf 40136939708425) (lf 40136939708425)) (lf 3359007) (lf 83569326489624)) (node (node (lf 57727112241161) (lf 1130531064315183192) (lf 57727112241161) (lf 57727112241161)) (lf 14564376728) (lf 3162467) (lf 963856089681149980))) (node (node (node (lf 4765048839) (lf 864791190456238134) (lf 4765048839) (lf 4765048839)) (node (lf 134702859460757) (lf 82472901722126) (lf 134702859460757) (lf 134702859460757)) (lf 13282128667113555558440) (lf 4832165923)) (node (node (lf 3556974613) (lf 1130494775867523092) (lf 3556974613) (lf 3556974613)) (node (lf 4094074909) (lf 15839133804) (lf 4094074909) (lf 4094074909)) (lf 17249001689) (lf 85764591550480)) (node (node (lf 990895282651873420) (lf 1130511269750145062) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1827015) (lf 8707908129171172032550) (lf 1827015) (lf 1827015)) (lf 3309867) (lf 7084360455804573614104)) (node (node (lf 15772016811) (lf 5460866824533992112136) (lf 15772016811) (lf 15772016811)) (lf 843877) (lf 3482023) (lf 100062001020968)))) (node (node (node (node (lf 1138821) (lf 810742497369554988) (lf 1138821) (lf 1138821)) (node (lf 1433647) (lf 17180983304) (lf 1433647) (lf 1433647)) (lf 7315726437) (lf 3506559)) (node (node (lf 10201669766) (lf 10402988040) (lf 10201669766) (lf 10201669766)) (node (lf 135801968320663) (lf 118757188632596) (lf 135801968320663) (lf 135801968320663)) (lf 1957999) (lf 107214061240366)) (node (node (lf 84023517546404981246148614) (lf 1130522263792844822) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 141300197744817) (lf 127557845188696) (lf 141300197744817) (lf 141300197744817)) (lf 2105536) (lf 94565516541968)) (node (node (lf 88255274414894044026257412) (lf 138001997414456) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12618104419557713788950) (lf 1099009162774216814) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 3408193) (lf 6420241642551826022428))) (node (node (node (lf 1409359877) (lf 7896017207143898185774) (lf 1409359877) (lf 1409359877)) (node (lf 8781505959233624260750) (lf 1044909887320424456) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 16443547845) (lf 734172511369134104)) (node (node (lf 11610988683) (lf 1130533257969762312) (lf 11610988683) (lf 11610988683)) (node (lf 11511056563710617616424) (lf 17181098006) (lf 11511056563710617616424) (lf 11511056563710617616424)) (lf 16577896691) (lf 107214598111286)) (node (node (lf 31337759301653) (lf 15570526312) (lf 31337759301653) (lf 31337759301653)) (node (lf 125357547602052) (lf 747687701855387684) (lf 125357547602052) (lf 125357547602052)) (lf 3178765) (lf 6443040784)) (node (node (lf 100617059360903) (lf 1130534361507938372) (lf 100617059360903) (lf 100617059360903)) (node (lf 9076798001593970114710) (lf 1153040265016705092) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3244363) (lf 810733701276532764))) (node (node (node (lf 13221666949) (lf 864790089333997620) (lf 13221666949) (lf 13221666949)) (node (lf 64325255864371) (lf 666609714423037964) (lf 64325255864371) (lf 64325255864371)) (lf 16577798375) (lf 89620667432988)) (node (node (lf 149534722342920) (lf 10403037198) (lf 149534722342920) (lf 149534722342920)) (node (lf 1466523) (lf 135250937036836) (lf 1466523) (lf 1466523)) (lf 7986667575) (lf 7516979235)) (node (node (lf 118757524668552) (lf 1130512369127571492) (lf 118757524668552) (lf 118757524668552)) (node (lf 57730333745221) (lf 1153055656032239652) (lf 57730333745221) (lf 57730333745221)) (lf 3490079) (lf 6715389545532692463640)) (node (node (lf 57728185999369) (lf 1130538760896692312) (lf 57728185999369) (lf 57728185999369)) (lf 2056413) (lf 3309923) (lf 963864884028997672))) (node (node (node (lf 13355786375) (lf 963870383332311094) (lf 13355786375) (lf 13355786375)) (node (lf 1098981675319574676) (lf 90169483231246) (lf 1098981675319574676) (lf 1098981675319574676)) (lf 7449976939) (lf 13087014952)) (node (node (lf 99516339626131) (lf 1130511268542185492) (lf 99516339626131) (lf 99516339626131)) (node (lf 499741) (lf 14496235576) (lf 499741) (lf 499741)) (lf 16443580633) (lf 963856087935844368)) (node (node (lf 2342934) (lf 1130531060959739942) (lf 2342934) (lf 2342934)) (node (lf 1958031) (lf 127555160834104) (lf 1958031) (lf 1958031)) (lf 3359023) (lf 7084369463003828371480)) (node (node (lf 59926403915789) (lf 81372987424776) (lf 59926403915789) (lf 59926403915789)) (lf 1892581) (lf 3342711) (lf 105560632983592)))) (node (node (node (node (lf 1138823) (lf 819749696624312364) (lf 1138823) (lf 1138823)) (node (lf 97318524510375) (lf 8781388844198808289288) (lf 97318524510375) (lf 97318524510375)) (lf 7852630117) (lf 94560953065488)) (node (node (lf 9597722763) (lf 747682759421771784) (lf 9597722763) (lf 9597722763)) (node (lf 1107986125593821334) (lf 17181081620) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 7449960495) (lf 95668451278894)) (node (node (lf 118207768879239) (lf 140754333909014) (lf 118207768879239) (lf 118207768879239)) (node (lf 140750441922748) (lf 17181638744) (lf 140750441922748) (lf 140750441922748)) (lf 3260675) (lf 963865983540641808)) (node (node (lf 810742502000967812) (lf 138004279394360) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 122610110881991) (lf 140750642249784) (lf 122610110881991) (lf 122610110881991)) (lf 3547567) (lf 774704902646890524))) (node (node (node (lf 2483134469) (lf 7896026214343152943150) (lf 2483134469) (lf 2483134469)) (node (lf 105564995961004) (lf 7969876220142187741192) (lf 105564995961004) (lf 105564995961004)) (lf 1892455) (lf 878307490654584856)) (node (node (lf 774704907278172292) (lf 140754333794312) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 499755) (lf 140749300744214) (lf 499755) (lf 499755)) (lf 2007157) (lf 100066497790006)) (node (node (lf 31337759285257) (lf 16846274670) (lf 31337759285257) (lf 31337759285257)) (node (lf 12027736542807803314182) (lf 96768029556772) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 3162391) (lf 7516979216)) (node (node (lf 1035923583015338118) (lf 1130522267014070342) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5973401625) (lf 8560262136579375169606) (lf 5973401625) (lf 5973401625)) (lf 3391835) (lf 819740901605031964))) (node (node (node (lf 1543577607) (lf 963869282075738164) (lf 1543577607) (lf 1543577607)) (node (lf 64324987297813) (lf 11812306956) (lf 64324987297813) (lf 64324987297813)) (lf 16577781959) (lf 94568939094056)) (node (node (lf 14161191059) (lf 1130511268139532302) (lf 14161191059) (lf 14161191059)) (node (lf 2056347) (lf 118758396592166) (lf 2056347) (lf 2056347)) (lf 16577781975) (lf 83565568262160)) (node (node (lf 1286173) (lf 1071946881670430756) (lf 1286173) (lf 1286173)) (node (lf 12101532535098123534344) (lf 140749300875302) (lf 12101532535098123534344) (lf 12101532535098123534344)) (lf 3309861) (lf 774702705234247704)) (node (node (lf 1400875) (lf 1130537662458789992) (lf 1400875) (lf 1400875)) (lf 1728667) (lf 3260777) (lf 963865983540641832))) (node (node (node (lf 13355901063) (lf 963875879816708160) (lf 13355901063) (lf 13355901063)) (node (lf 31339772796967) (lf 17181032462) (lf 31339772796967) (lf 31339772796967)) (lf 16040960235) (lf 783720904101576748)) (node (node (lf 99516339626117) (lf 1130533258775068692) (lf 99516339626117) (lf 99516339626117)) (node (lf 12685058221) (lf 16509747256) (lf 12685058221) (lf 12685058221)) (lf 135256306680024) (lf 98959536488464)) (node (node (lf 319523) (lf 1130537658029604902) (lf 319523) (lf 319523)) (node (lf 14430134419) (lf 891820490170613828) (lf 14430134419) (lf 14430134419)) (lf 3375413) (lf 7896071238244798824472)) (node (node (lf 11068532865973856059404) (lf 675614714654539784) (lf 11068532865973856059404) (lf 11068532865973856059404)) (lf 1876131) (lf 3375485) (lf 117654187327528)))) (node (node (node (node (lf 1204363) (lf 864785692898099244) (lf 1204363) (lf 1204363)) (node (lf 97318524477583) (lf 747672308692598792) (lf 97318524477583) (lf 97318524477583)) (lf 6778560549) (lf 100066497314832)) (node (node (lf 15944059559947) (lf 137997836550152) (lf 15944059559947) (lf 15944059559947)) (node (lf 31339772813337) (lf 9003056024455457079316) (lf 31339772813337) (lf 31339772813337)) (lf 16040911023) (lf 107214463893556)) (node (node (lf 819738705199775878) (lf 16845684774) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 565315) (lf 134156257230956) (lf 565315) (lf 565315)) (lf 3449251) (lf 98962489376784)) (node (node (lf 8412526040113556504708) (lf 138005084799032) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 135804250415255) (lf 140753058463800) (lf 135804250415255) (lf 135804250415255)) (lf 3342661) (lf 6641611578635998052380))) (node (node (node (lf 4630814725) (lf 864786792409727022) (lf 4630814725) (lf 4630814725)) (node (lf 3691421747) (lf 8560181037701221892104) (lf 3691421747) (lf 3691421747)) (lf 7047274535) (lf 774708756574732316)) (node (node (lf 3154255887) (lf 137998104985612) (lf 3154255887) (lf 3154255887)) (node (lf 1548467) (lf 1153051257046138902) (lf 1548467) (lf 1548467)) (lf 958517) (lf 105564055797824)) (node (node (lf 84122774184073) (lf 2097307) (lf 84122774184073) (lf 84122774184073)) (node (lf 14430036103) (lf 1062939679261130788) (lf 14430036103) (lf 14430036103)) (lf 3375389) (lf 702645112269930520)) (node (node (lf 22542605918217) (lf 1130534361642156102) (lf 22542605918217) (lf 22542605918217)) (node (lf 6510288921) (lf 1153051261475323992) (lf 6510288921) (lf 6510288921)) (lf 3473761) (lf 864776897878818844))) (node (node (node (lf 2617368583) (lf 963869283820683316) (lf 2617368583) (lf 2617368583)) (node (lf 99517816152213) (lf 135249326424076) (lf 99517816152213) (lf 99517816152213)) (lf 62129453998121) (lf 98960543219752)) (node (node (lf 29139004465171) (lf 140754333843470) (lf 29139004465171) (lf 29139004465171)) (node (lf 4362575917) (lf 17181229094) (lf 4362575917) (lf 4362575917)) (lf 17249001717) (lf 83567715745808)) (node (node (lf 103914386137229) (lf 140754334023716) (lf 103914386137229) (lf 103914386137229)) (node (lf 1613965) (lf 140748628885542) (lf 1613965) (lf 1613965)) (lf 3309863) (lf 7084333434206809341976)) (node (node (lf 11745468587) (lf 1130537662861443182) (lf 11745468587) (lf 11745468587)) (lf 23623114840) (lf 3211631) (lf 963869282075574312))) (node (node (node (lf 40133852274697) (lf 117655261069384) (lf 40133852274697) (lf 40133852274697)) (node (lf 65424767508503) (lf 140747018272782) (lf 65424767508503) (lf 65424767508503)) (lf 7315742765) (lf 963864884028997667)) (node (node (lf 810733704834072708) (lf 140754333892628) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12953575599) (lf 127556503011396) (lf 12953575599) (lf 12953575599)) (lf 2056427) (lf 7516520464)) (node (node (lf 1368227) (lf 138001864065092) (lf 1368227) (lf 1368227)) (node (lf 7852466197) (lf 972886382975057990) (lf 7852466197) (lf 7852466197)) (lf 3178809) (lf 83570400493592)) (node (node (lf 97318390243469) (lf 11812274184) (lf 97318390243469) (lf 97318390243469)) (lf 1892515) (lf 3473789) (lf 6715398563727063498796))))) (node (node (node (node (node (lf 286739) (lf 7084360466799689891884) (lf 286739) (lf 286739)) (node (lf 8707709976289488486540) (lf 127552476479496) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 1990819) (lf 3408255)) (node (node (lf 83572078723204) (lf 698139315229851656) (lf 83572078723204) (lf 83572078723204)) (node (lf 11437512781245968695318) (lf 11812372500) (lf 11437512781245968695318) (lf 11437512781245968695318)) (lf 15906726061) (lf 810743601377476654)) (node (node (lf 3691175955) (lf 137998776074262) (lf 3691175955) (lf 3691175955)) (node (lf 175926223011896) (lf 127556637229126) (lf 175926223011896) (lf 175926223011896)) (lf 3129462) (lf 94562832187408)) (node (node (lf 88255274414894044227608610) (lf 17181925552) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 65426915254295) (lf 1099005864239333480) (lf 65426915254295) (lf 65426915254295)) (lf 3522875) (lf 810733698323644444))) (node (node (node (lf 7158066364012550996100) (lf 94565516967980) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7010555477762724118670) (lf 96766150508552) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 16443613413) (lf 13087014928)) (node (node (lf 24740957888517) (lf 1130522262853320712) (lf 24740957888517) (lf 24740957888517)) (node (lf 35737953542169) (lf 118757322850326) (lf 35737953542169) (lf 35737953542169)) (lf 1990771) (lf 98966986162228)) (node (node (lf 963870385950048390) (lf 16845930564) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1630403) (lf 135256305746036) (lf 1630403) (lf 1630403)) (lf 3211529) (lf 963875879145439248)) (node (node (lf 88859811084653856798556166) (lf 1044942876092203076) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 9076798002144061571222) (lf 8560181070686570725444) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3342663) (lf 783712104586002460))) (node (node (node (lf 10000375941) (lf 7084369478396991160372) (lf 10000375941) (lf 10000375941)) (node (lf 12282388627) (lf 8707908112678497615880) (lf 12282388627) (lf 12282388627)) (lf 7986798631) (lf 878307490923020316)) (node (node (lf 11745222791) (lf 1044920335097200652) (lf 11745222791) (lf 11745222791)) (node (lf 1564843) (lf 127554355527716) (lf 1564843) (lf 1564843)) (lf 7986896983) (lf 13087146056)) (node (node (lf 118757524684948) (lf 137999715598372) (lf 118757524684948) (lf 118757524684948)) (node (lf 57730333745223) (lf 1153040262869221412) (lf 57730333745223) (lf 57730333745223)) (lf 3408159) (lf 83570400231448)) (node (node (lf 31338833158153) (lf 1130533263338471512) (lf 31338833158153) (lf 31338833158153)) (lf 23220338762) (lf 3195235) (lf 85769423945756))) (node (node (node (lf 9597689991) (lf 864791191529979958) (lf 9597689991) (lf 9597689991)) (node (lf 134702322458773) (lf 792716007318929422) (lf 134702322458773) (lf 134702322458773)) (lf 13282160193960348811304) (lf 4832387112)) (node (node (lf 3557007381) (lf 138000521658388) (lf 3557007381) (lf 3557007381)) (node (lf 499765) (lf 15973351534) (lf 499765) (lf 499765)) (lf 16577798361) (lf 774704900767711248)) (node (node (lf 8117414155484147122316) (lf 1130512369261789222) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1958087) (lf 1153051258119880742) (lf 1958087) (lf 1958087)) (lf 3375405) (lf 810731500642664472)) (node (node (lf 1417261) (lf 5534662808028219293704) (lf 1417261) (lf 1417261)) (lf 942181) (lf 3211639) (lf 100063074762792)))) (node (node (node (node (lf 1204357) (lf 810742498443296812) (lf 1204357) (lf 1204357)) (node (lf 61026049777679) (lf 6125057697579801018376) (lf 61026049777679) (lf 61026049777679)) (lf 7852597349) (lf 3539327)) (node (node (lf 10201669764) (lf 16845438984) (lf 10201669764) (lf 10201669764)) (node (lf 855784546461073558) (lf 129752305074196) (lf 855784546461073558) (lf 855784546461073558)) (lf 7584211051) (lf 963865983540641827)) (node (node (lf 100615582834835) (lf 1130531059885998102) (lf 100615582834835) (lf 100615582834835)) (node (lf 141300197728433) (lf 129756868477016) (lf 141300197728433) (lf 141300197728433)) (lf 3162371) (lf 810743593928343568)) (node (node (lf 99517413499013) (lf 118757658394680) (lf 99517413499013) (lf 99517413499013)) (node (lf 119311441748167) (lf 140753461706862) (lf 119311441748167) (lf 119311441748167)) (lf 3473729) (lf 6641602571436743295004))) (node (node (node (lf 2483101701) (lf 810743596881182766) (lf 2483101701) (lf 2483101701)) (node (lf 106114751783085) (lf 1062924286098341896) (lf 106114751783085) (lf 106114751783085)) (lf 16443547813) (lf 774702701744513048)) (node (node (lf 10537246853) (lf 1130534357481406472) (lf 10537246853) (lf 10537246853)) (node (lf 11511025036863824265240) (lf 792724803948953622) (lf 11511025036863824265240) (lf 11511025036863824265240)) (lf 16577880275) (lf 963870386754863158)) (node (node (lf 48929945346069) (lf 16846225512) (lf 48929945346069) (lf 48929945346069)) (node (lf 1630279) (lf 8560036937906308562980) (lf 1630279) (lf 1630279)) (lf 3162383) (lf 7516782608)) (node (node (lf 127005875364007) (lf 1130537660042870852) (lf 127005875364007) (lf 127005875364007)) (node (lf 1777753) (lf 1153051260133146692) (lf 1777753) (lf 1777753)) (lf 3293515) (lf 810733702350274588))) (node (node (node (lf 13221798021) (lf 7896071253637961613364) (lf 13221798021) (lf 13221798021)) (node (lf 31339638464533) (lf 8559955859918876213260) (lf 31339638464533) (lf 31339638464533)) (lf 15638257863) (lf 107212853477404)) (node (node (lf 149534722326536) (lf 16845488142) (lf 149534722326536) (lf 149534722326536)) (node (lf 2056371) (lf 17181212708) (lf 2056371) (lf 2056371)) (lf 13798700558169410289718) (lf 10939662432)) (node (node (lf 1286299) (lf 1130522264732368932) (lf 1286299) (lf 1286299)) (node (lf 48933166948361) (lf 96768163774502) (lf 48933166948361) (lf 48933166948361)) (lf 3178789) (lf 7084324427007554584600)) (node (node (lf 10920940896786378440740) (lf 140754334449752) (lf 10920940896786378440740) (lf 10920940896786378440740)) (lf 1827027) (lf 3342691) (lf 94564442800168))) (node (node (node (lf 10134610055) (lf 100063075106870) (lf 10134610055) (lf 10134610055)) (node (lf 1098977826827436180) (lf 11812323342) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 7315742795) (lf 10939662376)) (node (node (lf 86321931657349) (lf 1130512368053829652) (lf 86321931657349) (lf 86321931657349)) (node (lf 12953559221) (lf 15570108472) (lf 12953559221) (lf 12953559221)) (lf 17248887001) (lf 85768349646864)) (node (node (lf 2342926) (lf 1130533259983028262) (lf 2342926) (lf 2342926)) (node (lf 130856783495310) (lf 134152230699064) (lf 130856783495310) (lf 130856783495310)) (lf 3457327) (lf 819738701508034584)) (node (node (lf 11068316684945203691532) (lf 9002677715489687502856) (lf 11068316684945203691532) (lf 11068316684945203691532)) (lf 1925349) (lf 3449251) (lf 117653516124200)))) (node (node (node (node (lf 1204359) (lf 819749697698054188) (lf 1204359) (lf 1204359)) (node (lf 97318524510351) (lf 9002749773083725561864) (lf 97318524510351) (lf 97318524510351)) (lf 7315693637) (lf 94568939094032)) (node (node (lf 11476787339) (lf 1130494775062216712) (lf 11476787339) (lf 11476787339)) (node (lf 1107989974220062870) (lf 1098959680723943444) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 7449927727) (lf 819754099167117364)) (node (node (lf 118209782161559) (lf 11007123492) (lf 118209782161559) (lf 118209782161559)) (node (lf 1153027620231151792) (lf 129757942218856) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 3293443) (lf 95663954444304)) (node (node (lf 1026919682631049378) (lf 138004547862584) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 122610110881943) (lf 140750776483896) (lf 122610110881943) (lf 122610110881943)) (lf 3178821) (lf 7895981168451274506268))) (node (node (node (lf 4630618117) (lf 819750796135940142) (lf 4630618117) (lf 4630618117)) (node (lf 12886352046) (lf 8560172030501967134728) (lf 12886352046) (lf 12886352046)) (lf 7449944167) (lf 107212584845336)) (node (node (lf 1171471) (lf 1130484879725854732) (lf 1171471) (lf 1171471)) (node (lf 417835) (lf 140747555143702) (lf 417835) (lf 417835)) (lf 958579) (lf 107215269199936)) (node (node (lf 48929945329673) (lf 16846323828) (lf 48929945329673) (lf 48929945329673)) (node (lf 98531217821732469624815622) (lf 1098975077108449316) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 3211543) (lf 6346382606463792283672)) (node (node (lf 1035927981061849222) (lf 1044943975603830854) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 53332287348809) (lf 1153040265150922822) (lf 53332287348809) (lf 53332287348809)) (lf 3318163) (lf 864776895194464284))) (node (node (node (lf 2617319431) (lf 98962489540660) (lf 2617319431) (lf 2617319431)) (node (lf 93091568025198314593337380) (lf 9395699724) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 16577781927) (lf 107213926793256)) (node (node (lf 12013723795) (lf 1130512367651176462) (lf 12013723795) (lf 12013723795)) (node (lf 9224227824150015983770) (lf 127554489745446) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 16577781943) (lf 783709901133381648)) (node (node (lf 1279055281468375052) (lf 1130534359360454692) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 1486246156182241290) (lf 972868784883171366) (lf 1486246156182241290) (lf 1486246156182241290)) (lf 3162407) (lf 774702706307989528)) (node (node (lf 3154485291) (lf 140754334580840) (lf 3154485291) (lf 3154485291)) (lf 1126021967398977690) (lf 3309929) (lf 95663954444328))) (node (node (node (lf 13356032135) (lf 963875880890449984) (lf 13356032135) (lf 13356032135)) (node (lf 65424767508531) (lf 96766553161742) (lf 65424767508531) (lf 65424767508531)) (lf 1126030764565946538) (lf 810742501865848876)) (node (node (lf 702645114753925252) (lf 1130534358286712852) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 12685058205) (lf 2097208) (lf 12685058205) (lf 12685058205)) (lf 140753999036632) (lf 100059182333968)) (node (node (lf 352291) (lf 1130538757541249062) (lf 352291) (lf 352291)) (node (lf 1089988771729391762) (lf 972885283463430212) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 3424565) (lf 864774697781821464)) (node (node (lf 11068532865973856010252) (lf 1153003977105915912) (lf 11068532865973856010252) (lf 11068532865973856010252)) (lf 1925351) (lf 3391869) (lf 117655261069352)))) (node (node (node (node (lf 1335435) (lf 864785693971841068) (lf 1335435) (lf 1335435)) (node (lf 131403519221927) (lf 8560036922513145774088) (lf 131403519221927) (lf 131403519221927)) (lf 15906709733) (lf 105564055535632)) (node (node (lf 24740957888523) (lf 882790748243132424) (lf 24740957888523) (lf 24740957888523)) (node (lf 35737953558569) (lf 1153051256911921172) (lf 35737953558569) (lf 35737953558569)) (lf 131407344877742) (lf 98962489376803)) (node (node (lf 963853893275631750) (lf 1441947) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 581699) (lf 135255768875116) (lf 581699) (lf 581699)) (lf 3482023) (lf 98963563118608)) (node (node (lf 1368103) (lf 138005219033144) (lf 1368103) (lf 1368103)) (node (lf 135804116164759) (lf 140753326932024) (lf 135804116164759) (lf 135804116164759)) (lf 3162439) (lf 6715398554930970476572))) (node (node (node (lf 9463472261) (lf 864786793483468846) (lf 9463472261) (lf 9463472261)) (node (lf 92487031301390908245950482) (lf 9002902895471056437256) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (lf 7986864231) (lf 783715955829489692)) (node (node (lf 3154239499) (lf 1130511268005314572) (lf 3154239499) (lf 3154239499)) (node (lf 1548459) (lf 91270471270436) (lf 1548459) (lf 1548459)) (lf 16443662517) (lf 107215269396544)) (node (node (lf 119307280507017) (lf 2097403) (lf 119307280507017) (lf 119307280507017)) (node (lf 1035945575395639430) (lf 140748494667812) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 3391773) (lf 783709901133512728)) (node (node (lf 57727112241189) (lf 1130537660177088582) (lf 57727112241189) (lf 57727112241189)) (node (lf 5973286937) (lf 1153052360986968152) (lf 5973286937) (lf 5973286937)) (lf 3490145) (lf 85768350007324))) (node (node (node (lf 4764852231) (lf 98963563479092) (lf 4764852231) (lf 4764852231)) (node (lf 134702322573477) (lf 17181016076) (lf 134702322573477) (lf 134702322573477)) (lf 13282160193960349040712) (lf 100066497314856)) (node (node (lf 1946329107) (lf 1130485979774369812) (lf 1946329107) (lf 1946329107)) (node (lf 4362575901) (lf 1441848) (lf 4362575901) (lf 4362575901)) (lf 16577896681) (lf 963853888912556048)) (node (node (lf 846763051944411276) (lf 138000521805862) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1810573) (lf 1153029267886997542) (lf 1810573) (lf 1810573)) (lf 3326247) (lf 7895990173451506008088)) (node (node (lf 11611234443) (lf 1130538762373087342) (lf 11611234443) (lf 11611234443)) (lf 23623114840) (lf 3285391) (lf 98962489376808))) (node (node (node (lf 40134926016521) (lf 7516979272) (lf 40134926016521) (lf 40134926016521)) (node (lf 30239992635415) (lf 1153029266276384782) (lf 30239992635415) (lf 30239992635415)) (lf 7584194661) (lf 94568939520044)) (node (node (lf 810733705035423876) (lf 16845553686) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 12819292335) (lf 134153572876356) (lf 12819292335) (lf 12819292335)) (lf 208914994790460) (lf 783720896249823248)) (node (node (lf 1400995) (lf 138001998282822) (lf 1400995) (lf 1400995)) (node (lf 7852302357) (lf 1044943977013116998) (lf 7852302357) (lf 7852302357)) (lf 3211577) (lf 963853889584152600)) (node (node (lf 130304007577765) (lf 9127264264) (lf 130304007577765) (lf 130304007577765)) (lf 1990891) (lf 3506557) (lf 7084333445201925619756))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 810742495758942252) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8707709974640019669132) (lf 129751499767816) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 8929278100447367282850) (lf 3441023)) (node (node (lf 9195012228) (lf 1130484879457419272) (lf 9195012228) (lf 9195012228)) (node (lf 100617327796375) (lf 9932570644) (lf 100617327796375) (lf 100617327796375)) (lf 15906676909) (lf 819750800632234030)) (node (node (lf 3691175943) (lf 1130511268676403222) (lf 3691175943) (lf 3691175943)) (node (lf 21475369020) (lf 135253218738246) (lf 21475369020) (lf 21475369020)) (lf 3129454) (lf 963864884028997648)) (node (node (lf 88255274378863047984037892) (lf 107762541953080) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 65426781003799) (lf 1071986465498316908) (lf 65426781003799) (lf 65426781003799)) (lf 3350935) (lf 85768349745180))) (node (node (node (lf 1089541) (lf 6715425586424339398702) (lf 1089541) (lf 1089541)) (node (lf 8781505959783715651750) (lf 1044931879700856840) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 15906676933) (lf 7516479504)) (node (node (lf 9887652990688889487364) (lf 1044920334828765192) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 31339638497305) (lf 129752439291926) (lf 31339638497305) (lf 31339638497305)) (lf 7986913395) (lf 864791194952532022)) (node (node (lf 1253401) (lf 16845946950) (lf 1253401) (lf 1253401)) (node (lf 1728707) (lf 17181868148) (lf 1728707) (lf 1728707)) (lf 3293449) (lf 105559559241744)) (node (node (lf 88859811120682653817520134) (lf 1130531062973005892) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 9076770979996205891734) (lf 1153030369411907652) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3457353) (lf 7084360458003596869660))) (node (node (node (lf 11074117765) (lf 819754094670823476) (lf 11074117765) (lf 11074117765)) (node (lf 8929043885775664726162) (lf 1153051256106614792) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 6912794663) (lf 107212853280796)) (node (node (lf 95667109314694) (lf 140754333827084) (lf 95667109314694) (lf 95667109314694)) (node (lf 2056383) (lf 129753378816036) (lf 2056383) (lf 2056383)) (lf 7986896951) (lf 117660831187030)) (node (node (lf 972861642219094152) (lf 1130511269615927332) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 48933166964745) (lf 8707908128071660404772) (lf 48933166964745) (lf 48933166964745)) (lf 3440927) (lf 6420241640352802766872)) (node (node (lf 57728185999397) (lf 1130534362850115672) (lf 57728185999397) (lf 57728185999397)) (lf 1827037) (lf 3228003) (lf 810742494416699432))) (node (node (node (lf 10134560903) (lf 963870381587365942) (lf 10134560903) (lf 10134560903)) (node (lf 846776247694688404) (lf 675618013189423118) (lf 846776247694688404) (lf 846776247694688404)) (lf 13282160193960214593576) (lf 13086818344)) (node (node (lf 86321931657363) (lf 85222083723284) (lf 86321931657363) (lf 86321931657363)) (node (lf 4094009373) (lf 16510222454) (lf 4094009373) (lf 4094009373)) (lf 17248985321) (lf 810733698323546128)) (node (node (lf 19193315342) (lf 1130522264866586662) (lf 19193315342) (lf 19193315342)) (node (lf 1630351) (lf 1153052357631524902) (lf 1630351) (lf 1630351)) (lf 3391789) (lf 810731502253277208)) (node (node (lf 59926403964965) (lf 792711608869699592) (lf 59926403964965) (lf 59926403964965)) (lf 827427) (lf 3252619) (lf 105557948629032)))) (node (node (node (node (lf 1335429) (lf 7084369473998944649260) (lf 1335429) (lf 1335429)) (node (lf 1360112928808026126) (lf 738665109437841416) (lf 1360112928808026126) (lf 1360112928808026126)) (lf 7047258181) (lf 89620666875920)) (node (node (lf 1006739467) (lf 738675560167014408) (lf 1006739467) (lf 1006739467)) (node (lf 1107989974220161190) (lf 134150351650836) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 7584211047) (lf 95668451147822)) (node (node (lf 118207768879251) (lf 1130534358420930582) (lf 118207768879251) (lf 118207768879251)) (node (lf 106115624304816) (lf 134154915053656) (lf 106115624304816) (lf 106115624304816)) (lf 3187075) (lf 819750793317302288)) (node (node (lf 125906229502117) (lf 138003205521464) (lf 125906229502117) (lf 125906229502117)) (node (lf 135804250415315) (lf 140753864360052) (lf 135804250415315) (lf 135804250415315)) (lf 3506497) (lf 6715389547731715719196))) (node (node (node (lf 4630585349) (lf 810743597954924590) (lf 4630585349) (lf 4630585349)) (node (lf 105564995961004) (lf 140746615619592) (lf 105564995961004) (lf 105564995961004)) (lf 15369543845) (lf 783715955561054232)) (node (node (lf 11610988677) (lf 1130537656016338952) (lf 11610988677) (lf 11610988677)) (node (lf 11511056563710617518104) (lf 96767090032662) (lf 11511056563710617518104) (lf 11511056563710617518104)) (lf 16309182643) (lf 100062001020963)) (node (node (lf 31337759301641) (lf 15838961772) (lf 31337759301641) (lf 31337759301641)) (node (lf 12027736550504451858498) (lf 8707610890496253411364) (lf 12027736550504451858498) (lf 12027736550504451858498)) (lf 3244303) (lf 117654187327504)) (node (node (lf 819750800901554310) (lf 1130538759554515012) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 6510288983) (lf 1153052359644790852) (lf 6510288983) (lf 6510288983)) (lf 3424599) (lf 7084369465202851627036))) (node (node (node (lf 1105927) (lf 864790090944610356) (lf 1105927) (lf 1105927)) (node (lf 64325255864357) (lf 90169349013516) (lf 64325255864357) (lf 64325255864357)) (lf 15638257831) (lf 89620667564060)) (node (node (lf 1543675923) (lf 85221681070094) (lf 1543675923) (lf 1543675923)) (node (lf 1400987) (lf 11812519974) (lf 1400987) (lf 1400987)) (lf 16577880279) (lf 13087146080)) (node (node (lf 1269907) (lf 1044925283906158628) (lf 1269907) (lf 1269907)) (node (lf 57729259970569) (lf 1044931881714122790) (lf 57729259970569) (lf 57729259970569)) (lf 3195173) (lf 774702703623634968)) (node (node (lf 10920940896786378440712) (lf 1071984265065775208) (lf 10920940896786378440712) (lf 10920940896786378440712)) (lf 2056415) (lf 3178857) (lf 819750793317302312))) (node (node (node (lf 11208351879) (lf 963875879145504832) (lf 11208351879) (lf 11208351879)) (node (lf 1098981675319459988) (lf 9529917454) (lf 1098981675319459988) (lf 1098981675319459988)) (lf 7315742763) (lf 13087146024)) (node (node (lf 99516339658901) (lf 1130522263658627092) (lf 99516339658901) (lf 99516339658901)) (node (lf 12953559213) (lf 15838576696) (lf 12953559213) (lf 12953559213)) (lf 140753999134952) (lf 85769423388688)) (node (node (lf 19193315342) (lf 1071947981182058534) (lf 19193315342) (lf 19193315342)) (node (lf 712787) (lf 135251742343224) (lf 712787) (lf 712787)) (lf 3506479) (lf 819738702581776408)) (node (node (lf 11068532865973856059428) (lf 1153002877594271752) (lf 11068532865973856059428) (lf 11068532865973856059428)) (lf 1990885) (lf 3187075) (lf 6443040808)))) (node (node (node (node (lf 1335431) (lf 864785691287486508) (lf 1335431) (lf 1335431)) (node (lf 131403519221931) (lf 1153011673687425032) (lf 131403519221931) (lf 131403519221931)) (lf 7315693605) (lf 95668450738192)) (node (node (lf 765696608578928779) (lf 138000521560072) (lf 765696608578928779) (lf 765696608578928779)) (node (lf 35737953558581) (lf 140747420925972) (lf 35737953558581) (lf 35737953558581)) (lf 13503521126143666995246) (lf 819754092724666420)) (node (node (lf 118209782145171) (lf 16845668388) (lf 118209782145171) (lf 118209782145171)) (node (lf 140750441922736) (lf 135255500439656) (lf 140750441922736) (lf 140750441922736)) (lf 3326211) (lf 98960878764048)) (node (node (lf 1026915284114751620) (lf 130852286480440) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 135804250415303) (lf 140751984590904) (lf 135804250415303) (lf 135804250415303)) (lf 3195205) (lf 774704904257503260))) (node (node (node (lf 2483200005) (lf 819750797209681966) (lf 2483200005) (lf 2483200005)) (node (lf 12886352044) (lf 1153029265873731592) (lf 12886352044) (lf 12886352044)) (lf 7986815079) (lf 83570400190488)) (node (node (lf 1140973579) (lf 10403020812) (lf 1140973579) (lf 1140973579)) (node (lf 172627352502314) (lf 1153029266813255702) (lf 172627352502314) (lf 172627352502314)) (lf 7852679221) (lf 963875879145439267)) (node (node (lf 48932092846101) (lf 16510050422) (lf 48932092846101) (lf 48932092846101)) (node (lf 12027736550504384708614) (lf 140749300858916) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 3277079) (lf 702645109585575960)) (node (node (lf 8486322024707295297670) (lf 1130531063107223622) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 53332287348761) (lf 1153051260267364422) (lf 53332287348761) (lf 53332287348761)) (lf 3375457) (lf 7896071240443822080028))) (node (node (node (lf 4764803079) (lf 98963563282484) (lf 4764803079) (lf 4764803079)) (node (lf 93091568025198314593337364) (lf 129751768203276) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 15503777959) (lf 95668450738216)) (node (node (lf 14161207443) (lf 1130522263255973902) (lf 14161207443) (lf 14161207443)) (node (lf 1548349) (lf 134151559610406) (lf 1548349) (lf 1548349)) (lf 16577650871) (lf 810731499300257808)) (node (node (lf 156134677913620) (lf 1130537657895387172) (lf 156134677913620) (lf 156134677913620)) (node (lf 1810629) (lf 1044926379994841126) (lf 1810629) (lf 1810629)) (lf 3211559) (lf 6641611576436974796824)) (node (node (lf 7181017131) (lf 1130537662727225452) (lf 7181017131) (lf 7181017131)) (lf 1810589) (lf 3195245) (lf 819754091852234792))) (node (node (node (lf 1122313) (lf 105560633245760) (lf 1122313) (lf 1122313)) (node (lf 31339772698647) (lf 1044931880103510030) (lf 31339772698647) (lf 31339772698647)) (lf 1941613) (lf 819749701120606252)) (node (node (lf 810733705035423890) (lf 1130537656821645332) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 12684992669) (lf 108864805060676) (lf 12684992669) (lf 12684992669)) (lf 140753864818904) (lf 4832165904)) (node (node (lf 417827) (lf 140754334040102) (lf 417827) (lf 417827)) (node (lf 7852466245) (lf 1044942877501489220) (lf 7852466245) (lf 7852466245)) (lf 3359031) (lf 864774698855563288)) (node (node (lf 97318390292645) (lf 90169080578056) (lf 97318390292645) (lf 97318390292645)) (lf 1990887) (lf 3416479) (lf 7516979240)))) (node (node (node (node (lf 1597579) (lf 94564443029548) (lf 1597579) (lf 1597579)) (node (lf 131404458762415) (lf 8707610875103090622472) (lf 131404458762415) (lf 131404458762415)) (lf 16443580645) (lf 117653515821072)) (node (node (lf 15944059559941) (lf 1130511267736879112) (lf 15944059559941) (lf 15944059559941)) (node (lf 35737953558553) (lf 91269531746326) (lf 35737953558553) (lf 35737953558553)) (lf 62129856946281) (lf 98966986031156)) (node (node (lf 963870386017198226) (lf 2056368) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 614467) (lf 17181802604) (lf 614467) (lf 614467)) (lf 3514795) (lf 963870381587218448)) (node (node (lf 30239724216359) (lf 17181925432) (lf 30239724216359) (lf 30239724216359)) (node (lf 135804116066455) (lf 140753461166136) (lf 135804116066455) (lf 135804116066455)) (lf 3211591) (lf 7084333436405832597532))) (node (node (node (lf 10000343173) (lf 963865984212058158) (lf 10000343173) (lf 10000343173)) (node (lf 12282405043) (lf 1153030365385375752) (lf 12282405043) (lf 12282405043)) (lf 7449927751) (lf 878297595318222876)) (node (node (lf 3154239495) (lf 1130512367516958732) (lf 3154239495) (lf 3154239495)) (node (lf 1548443) (lf 11812503588) (lf 1548443) (lf 1548443)) (lf 16443547829) (lf 105564055928896)) (node (node (lf 119307280490633) (lf 747687708499165220) (lf 119307280490633) (lf 119307280490633)) (node (lf 48933166964805) (lf 1153029267752779812) (lf 48933166964805) (lf 48933166964805)) (lf 3490077) (lf 810731499300388888)) (node (node (lf 31338833174537) (lf 1130538759688732742) (lf 31338833174537) (lf 31338833174537)) (node (lf 53332287234073) (lf 1153055659521900632) (lf 53332287234073) (lf 53332287234073)) (lf 3514795) (lf 85769423749148))) (node (node (node (lf 2617434119) (lf 864791188845625398) (lf 2617434119) (lf 2617434119)) (node (lf 134702322573461) (lf 140749300662284) (lf 134702322573461) (lf 134702322573461)) (lf 13282160193960349040680) (lf 105564055535656)) (node (node (lf 29139004497941) (lf 16845537300) (lf 29139004497941) (lf 29139004497941)) (node (lf 532541) (lf 14496956504) (lf 532541) (lf 532541)) (lf 16577896665) (lf 83569326358544)) (node (node (lf 990878240020267148) (lf 91269867438118) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1941645) (lf 9002902911963730853926) (lf 1941645) (lf 1941645)) (lf 3457321) (lf 783709904489005080)) (node (node (lf 15772000427) (lf 140754334629998) (lf 15772000427) (lf 15772000427)) (lf 2883681) (lf 3375473) (lf 98963563118632))) (node (node (node (lf 79791760533807327459983364) (lf 117655261151318) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 65424633258023) (lf 1153049057485979662) (lf 65424633258023) (lf 65424633258023)) (lf 7584194605) (lf 107213927219244)) (node (node (lf 1237015) (lf 1130493676490096662) (lf 1237015) (lf 1237015)) (node (lf 1581121) (lf 135253084520516) (lf 1581121) (lf 1581121)) (lf 25502318652) (lf 810742494416699408)) (node (node (lf 1466531) (lf 138003206242392) (lf 1466531) (lf 1466531)) (node (lf 1761367) (lf 1044953872617767000) (lf 1761367) (lf 1761367)) (lf 3277113) (lf 963853890657894424)) (node (node (lf 6936768500368374268044) (lf 107761266884616) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 1925315) (lf 3539325) (lf 7895990184446622285868))))))
set_option maxRecDepth 524288 in
private def p19836 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x12c20d8c17b036105760a6815c82bf05340af4165829a05920cdc179033506660bc8198832b05e40ca419782f2065a23ac4fb08e90cf6192833c848f05fc1234375864e0dd20c9c179032533c617584fe984701c46114cbb88a632ea660c06f1981306e03a8c1a836700941fc81b2865f10e418e8c6b065d33be22c84f2834f10ec0b98c73034d097e12f82d4841301a40bd821b0365080e10182bd041133b606c814499d7127c22e4ce9846a2fac11b4bed85fa2fb207cc24901f115762c3855c998f07046634ce7827e00fc0444ce580860a52287c4390a1d32a60e08ca8811301a40444ce383823214639cc7308c5308e0bd828b1845338613d838910cd337e10580c099270f5c6494cd5863a335266ec173034d331e0b9843b198d167621c859c99b710e41994cd9805604d40404cd78186009266ac3830669327e0398c9e99770c94039839f0679171624b83e90bb617c42e245eb837e015465d45e589ae306229cc2711831001621e846b099a17942f585f10b0e171429c83e9000a042a2ebc5f10bad14b62f7852c8657108419545818c06160415b40f5816203d2198c31d0661334e13b8cb0999704fc6654c1982f6306265dc445190a129c2668cbb0ab9334626b8292999f04ec0444ccd85de07fa665c03f0111332626b83a68a6717bc29943e787ce0f8c663c277034d33161058496995f015c6578080990b05cc6424cc388d6120a64fc44d064a327a660c21b044132fe1fc83fb0049329e65385a2997b10fc1994cad80ae32b265dc5870bd532e62f885c507d106d60bd81b4996f05cc02a8c85888a3212195c323065532d629e85449967078c16a432b80960caa658c173088e069a657c5290b0e169463f4cad863a110c1c08334995717542314ca984ee094429bc57b0a6d329e2da855a872b102c2314391872a0e441ea4c6b88c6318c2e743a9864a31aa1d3c3a7079a0ea2255c4ab0856101a652c42b18d92f7e1918bde9947110c1c483349943323c02b85d50102149e2da8526852b04f462d429385260b0c14a4c5782e2315a29bc1730a6d14be2f3852e993f0e6419e4c9d801a002408d4c7782e606fc0d28c77010114de21d805f034d09be2ee853684db09bc15d826c9937141464ccbcf02d5306603a8c188247048c543813515d5048e09981391515047e0918015023d325e64b8c99158a07145764c998392072c5604c97940a27f40e389f6992b05e402381929927006c0548be2992317ec2b4c5e30ad1323e21c8462991b10bc0cd4c8b85fa0a32644c0d102390fb61f583ed0939182630482108a1f143c2e7418782e200cc0f581868c1b034407c40938126031a18cc2fb0631181e3068585856e164c2c245798c0e17b42bc4163829a058a643c2fb093907760be81dd0049321613c81a699070bec187459d8a46143e287859d0665320600b840698ff111c199c31d0665087e10f849c98fb0c74031833498f708fc16a4c7982f611442034c7797b6148a06bc0d707220dd263ac45100d206ca2a7c54f0be21492639cbdb0b9d31c62ce85ef0a4531be4cd824d11ed31b61918c6b80860caa256c40709f212b41ea45f582e2304c0c545198bea1464634c5b907b9319e16e830486530c6c1944c65863a0cba631c5ef0b39318655f8ae1037a2b3a62fc2790fc131760b8818698b7019c0424c5985ca13f262bc24d082200dc0c44c55881e0d2c2314c5382e6017c13b81a50af70ab42aac5550bde15ea628c0d101e9146e28d83dc989f04040b5454787be146e183838b8b7a16fc2c7431983b608b411443178716146c2a340fd87ba0dec0ab40f781ee003407e408d86320ae418b408b811a00240454c4d87be312e2838c498c0216da601c22d1805311e2118468988b10440c34c4382f606ca620c17b08ae06ca61fc2ff0a1508860bd844f0365025604a8221018d30f6192844d067930ee11f828e9873012c07c4c3785be0c1a61acc2b0af915fe2ee857e835f05ec0d74c3386ae0f52618c323065530be2318c2d985617422ccc5b50b3130ae2f8854e9853009404bc151012d307e10c821305a9150e60f8542984f122c1144c2582ca0f2c16a4c2388aa06d20dbc17b036d035606a811a9843034408d4c1f8c0616da60ec5af07bd30560a68c14983705ec22b81b68bb3179c2ec45978be2165a60cc4570369305e29e85b88acf17dc2b345af97b216e228dc51b0b5d30561eb82f102c5304e2cc85b50aa52f1e1eb8bc69823165c2f885d0981f11cc2444c0d8aea17b42fc4c0b83b6089a604c51f0bf9178604c847717f9147628e85e0980f0b9c5f74c058c0217ca601c2ef061d3006056816297ff05f40bf82d497fb076c1024bfb816a08aa5fcc1bd15952fde2c5853d8bee14f25facbe906052fce19383d497e311fc0f94bef88fe14025f6c23f17d7076c17982d497d32f642c54be785ea03bc0b04be5846a08125f1c16302be0bd407c4be1833e2b3a5efc42b06552f762a68bdb8bde1552536c0bb14d9164618185218a4216422e1c50f0b860fa2304c5070c1215b62f1856c8ad7180c2b54bd98bee17d25ebc30717ab05b45e9c58917a3180c2a14bcf8c16152e2df854a8c03180c3004bcd85da0c3a5e5c307179318043018588978f053405882f702c52f1616e8307014614fe2c781590a3f147c29f4161829a05825e1c2dd02ad) (ReplayFast.packedGroup 6 0x70444c48d9932e072c4e748cf91b2072c467488f927e223c44981b911310b2e6ea888b128610a46e781fd0092065415f82cb04d613ac495c921039624aa4afc9691bc1250e6f28dd9127f250c0e281bf127d250e4af81bb1285379648a81c91255378e4c881c91285253e0e5894e9bc326440e1895e92d3072c0df89689bbf071c0e5888e929f229c0e2894e9bbb04540a24ddb82a2086c0634dd784360db26eacdd71baa37662278dc49bab246449081b91ba9375e490892b038e375648a891d1ba701046e74d27883a349a6e8c3f50911373e0fe8d889b9b16fc1b6454f8a9e315a5eecbdd18b90cce1a183329b97102c0e184609b930bac2804dc797a60c12620c075188116362b4858c9b8b10742344dc3822a36fa6e0c03f028936fe26b82909b7b015c19a447388e631e208ec399023910de21b84629b73015c0e28db89b7706fc6dcc139010132fe0a78151197d36de13c87d69b6b127c22f45f58bea0ca26d9c397052106ce0bd81b29b6330ac2e8845e9a6f115c03a8d369b5f01e40664dad9b3236ae60b83dc9b5336646d3cc1707bd369603e80cc9b4702b40b242b382da07d62a183dc83e307d415981f09b4318045e8850702da122c05a836c9b3f0f641b64d9d8986366e07f8c9a9b330b9c0518158970f12445c34c0d81de09b212ccc0d04b10ff6212848907fa13026cbc3d906760db26c5c2f51b152f26261828e96db03fc05a816e96672f24282457796da34f459945738aee15ca6cac4550361364e17d82309b2300fc0434509899614226c7c2ed0625363603781ae9b1703bc0ae4d898852065a6afc0d91abd181e30385048a1304242848bcf02dd309e05a8c269b0f16042b281ee842315bc1084b89966e2e246c2c429032915be2a5856e9b070bc46a64d81981a09526bfc2f1062535f6196836c83e707540f94d7b847635e625d8256991706ac6454d778a2a16aa6bac2f9061d35ce17284bb09fd35c624885069adf08fc1354be997d213fa6b6c427186135ae5fa84fe9ad3130c07f829286070c0c6b3cbe90a0115e614285790a09359611d825785ca095c27f4d6388a206c26b0c0ef04d50c56177822d0629357e259826a9abb14145e7816c9ab7037c0ab4257981a095a6acc2c50401355e60284fe862b0bec18a4d55899614126a9c0490325354607f84c30521353e21181949a9b0be41894d4b827632226a4c4231a8f01040cb4d459a56093c61a4d43888e0692111c06f0445350621d84629a7f011c0cb4d3d885a065269dc30b05a910be2108468872710bc1c940f9883603e269cc009033134de217804d1a190996024842d04ca066269ac02b026617725e6c2f9179934ce10d82309a630e642f34393809a30c21c6c393071a0f52655c527195533661068cd89a5f0da41ea4bdf80962f7a695c24f1a5534b62ff85029a5710640c44d2988360ca2693c44d08d1349611f8290986b30d41564c7188820692295c29304ee1f82014c029019214360288cb118e201fa053c50d0a56029a691c039049a0622690c0410529347e02f827719b934761a080611879346e21681989a2700ec1a08d130311341668285d09a3308fc17e829097fb0bcc5fe4d17821a077268ac423032d344e61585d1191d3446622854c9a1f093462b8c35056134360da8c4303322fb40cb4d0b885e0662684c1fb032d341e0208192985f315c2088c2e8a2f145c2d283369a0b30ac0c44d0380d6021a680c043010d33fe07782f507ae058267ec46119f717442cb832899f310ec60040f9807603e40c44cd98876070c0d245eb80aa070c66c4223844617aa66ac06119a933de1ee85710b7133d611f826699c711546214cd3899a16b42e94cc783c6101a608cc1108b9328e1eb89489943082c1184c778a7a2f0a635c05f198d31166318c7e987b10e4199840f18d53006207846297e3103c0d34be3881a118a232c0350651030623280c092930bc40b0452f807a021a288c069010d119e1eb815e88cb14bc2884327843a0c9a1f1c46707c61192301c06b187917de4a4894b07a917c617e828e8bdf09c426c45ed843a17ae2288c428bd3139c04645e788ae0cf22f1c05518ed17761a48ca08b9b05345f145cb8876338a2e4c2e917e1171e01e80828b7f112423445bd84f217aa1f3c05f07cd12ae19184aa8b6b0c7465145b380c6334a2d8c1711889164e1eb8c00830b05c40c2418b82e2062a0c4c171031106a60b981a8834305cc0d04335863a0cd20d2c1730349068e0b981a2866f0c7419b45418b2615022c3c5bf0b79145e2c385168a53161c29445618b6a158228ac5b50a29168e2da85a28b4f178c2d3455f8bc6157a298c5e30a6115d62f685748ae317dc2b842b78bee0ada1e2c603078915de3018576847b177411e45ad8bba17a21aac5e706a9144e2f385128ac717c42b1450d8bde14321f4c5cd07d116ae2e583e88b5317241f445838b8e0fa21e2c5b1078915c62d983c486ab16ac1aa45638b520d522b0c5ad06a90ade2c182b6847b15c411e41d98ac60762289c56103b1001e28980068a231444003450d8a1a001a28ac515000d145e28b8006997b0ff42444cb180ba32f2656c063196132361a38cac98eb05e4646432782f631d20c3c417030d035e19380d698ff018c63f4c57838e315a601c2fb180533ce2278c46812b01bc04a44b189f2)) (q (ReplayFast.packedGroup 6 0x35540848c9884830bcc1208a6f033e2b4448d8a9f04f62b6427084e315aa051455ec1c71cba2af2537ce4910d9090617982411cbe03a460e812500da29bc730c9f903ee0b5444681bf1235397e179826b04ce139c0fb82d51236248c0e0892c84830904092806700da37cc537c0bb14dd37ce50284ed0296096c4fcc9f9038a06fc55e49f993f206e44fb4a059be607040df8a049be72b540e589f89a471f5472487f689ab0bcc11f81df051e388c26a84d109b637cc24e826902f207dc69182d50d2212444994e5d83ee38fe12d82d4984b2af40e384e715a929a6179814d01de099c0fd81f71849299e1e08e4293cb279453381cb14d12cc617980671c7e020a511cb5b144607145984e5b838e2af272cc2f3011238fe0c68e3e9caf14144d286049cab01fc4654e5387820522728c0710bd9384e17982d51c2603c40ee422583b6089460580b50916393e5e7816c9c9b01a40da4e4b89f237b2724c4911bca2f3e5e785069a670bfc6994e4786ee2e4a722cd63183636346cf43bd877a280a721cd95183606bc03883a69c8301e403d87ee9c6b08fc7118bed09f238d2699c50b127624f45748d330d5e142c71e8af49c7f00fc1334e3d9c7a0aa414f87e29c7b1db414e87428ef301e403e87789c770b7c27f4e398116282a108c491042138de65a8de49c6b08fc5f682fd09f6356a719c3d90bcd38c60c082689c5f03640ab4e2b81761f52023c04702b91abe35782371c1b142c5744d3f90da35843d84be985be2fa418341659952099c21683d71a7e0592705c5891aa32f4430085051aa205aa1e4c3c906c12f9670687c08d6305fc6f746af8162142c49d8be51c560b7c183858b0a7a16243008bd10a160bcc0f28be504162bd4717829d10da1ec435786b11c16239c0ab816d0a0e00c404d816b017212340ec80cf0a2938be46187e2984f141c613816c9c5b24ec715c93d17d938a660488e697fb2f6429e88e70a02026423b8bfc9c2b24745f64be58a16373c16f82f3060e162c70f8be51c2a1e8a5f2cbd90a7a0bcc4d288e70a020b245f24e2780de310a712c3c10526310466441df89f6077c16a4e2385e6063c25f82689c430c1c2c48bd11bc916462f985ff11861642058c0ef05e602c270fc0bb17aa30da0a3c1471c3b01940434e1b900235843d14e19904a36643e24e178176210a70ac0ef016302c40ae4be5813211dc5f24e1385e60b54133818d03b938460c784bf04d9383e2598ca89c1b3664410430186022f4c0b54e0b8b1616244d28cd784721602062c0c519ad2fae0a7824117d538261758e0302ad381e0c680f104d9368e0798da294eb29d46c68b4c9c0b29bc6c68ad09c0730246784e0181d603cc0124dff97ee0c1a6fecbd3060d03d62c58308808b011407a4dfb80e2310a6fcc0790fed37de5918b19093e2c7a167c2c9057a0b3c66344b185920af41344243848612c26fac26904d601240cb4df38d9a1b3c2034df1896613fa6f7c241004937b61798beb17fe090c2034deb97b21402663cbff198e0b5268ac0471a2937a65fb83089bcf090c16a4de5817605b20b3c10902cd378e16a8bff03be101a6e3cdc7189d37862e78c631961377e1eb835f02c5376e4fd8acf1bab01a40d74dcf84662ba26e5c23715d1081617b80b1040936ee11a8ae888eb077c23a4d09808e34226dcc10902d535866038c091b31357e15483089ab7101c69181ad051d352e23f8b1e9a87096c1034d3397da08d2698c4b5197134a6101820703b608d2691c4d109aa101a2eec3410bb9228e22388a29a2710ec6e5430385be0c0a675c0551b75337e1a38db88837106c68948a78696229a61ec3411879324e0058c92919f10d44674cd9881a10da199c057066532a617a8d60994f0b8c6ad45eb86a217aa640c05519b108f60bb823c83b305d40ec451382ea144a1aac31f06a9158e18f85628ac30c7c2b04c75825632a2297c06b0a5d317601d8d289893018c6a1442f889a10ba60ec0671a95304e0398d308b6b01842da4bf197ea31622c9c14d0b25179e03a85e6939f013463a49c197a21804282816b098603fc1d249b58bfe148461b49a585d614f45ec81571abe33c24c8c0e1131b0bac0ab498785b60c02461cbd10c0205ac13d85049183230c46083d4862f0c5c0b54969820605aa18cc3df189a16dc2458bd1063202d40b6495f87ba253e6248504928705642a085ff0a0124fe1eb816291cf0bac0ac4473884a11ca2eec02f081e177421c840f191e173c63183b31b79236601684110bb903e661580f8919f102c67548c588420ea2453c1c117e1048603380d102760482451ccd5194e347a44ec277034d221620d803b1109226601d841b18b9223e00c8c80910b0ca46098c5c8dcf106c69146d18da21b5c07086e68da3039407186d08a5b1534299810a8a47103c194450d983a1402165c5af0a01014648e892f00a20b2c6ec893f083a07f46e88dc4859737646ea82cb111e01246e742cb9baa0b2c447804d1b9d0b2e6ea88850596228c1bc889c80a30144497407f80de376a028cdd500a201fc4a78de280ff22646ef88a680a3375444982cb1b9e07f402480470012009c02685ed1a66222c6ea8893119e236402888e71382264446289a5069a04e404780c900fe143429189b50a5a337c62048e78396239c4c383791319224e4af88a71126) (ReplayFast.packedGroup 6 0x313a598c429091112f611f84bf097a356a570c4fb1965126e174823f1be235442f944998932126c20342818a0a0a040b54ad789f2379a55ec77500f21fa255ac75300f21f32550c3d705ea368a53fc37307a929be16d830693cb0674146495d813224fa228ca6f0016142c4ae89e514fe0be453f81d508a129fe54182e903aa02ec6f28d5d0a8a152415b856d04fe083a4f2c00b12ba29bc285884305d211fc4f2823f05f2354453dc5f30a012796421800b12ba11fc17489e519fe29ec6f5854494f71d7c627883488a302ec2284a7984ce10b4135404785ea03cc023826c94ef0a843f449e78ace279c15b4a6f801629bc6e74473876611ca108c0bb04223792537c08d001608c24aec95d1001299613484291be9298e11f8dbe8a0715a42fd8502943b026460a4a1b833a0a3a506c429181d281616e83070b1614f412049e980da046a0f6c1d503d9279e11c8e3103d9279600589e51c36210a119c2331c192796005895d09aa39243e2495d9c922092228c1ad1bca067422848979c0636622b7cd3f102515062a08d2c89ab38dc6cc44518ade083a188ca1b141a071c50e425d940a27f456881c315d9090e60c836c848303840ab4221837a2b420efc111191507466ac83108363114424e41ad847e0a3c6ce895c8017002c0d682fb1a660bf443182c30fd206c43ba807902020a845508b3113f906c60d6800b05f606c410c8e0c836334cc00581ad05f61fa417e886305860bcc2858adb14ea2bd40e881c116521ee458c84dd195106b669981ad1076392443b41ad80160be40d881ad1baa08840ef422986e2133c25e824283a3395c4d28283112d06c600582f91a462a0c0d6808d15ba2b3c13c81c115ce138457041ad80160be41858d23035a306c0d88d631b1a375422784d4835b002c17c8a8300160be4691830b05860bcc56d825d15ea29d413b81c1037e2ca41208b191416137409d826a812b03c4043400b94de27a469989e50d761af40058229047e06b470a8a650fd2063c0e8850b012908a64f28d330452218a239c36f062d08a64f28d3314de27a435e800b03b60bcc285893b14ee08a42458451093229a42838a63020218141f7818f0eea279c10087b908e6303253bc0b502da15144f38bc70f7129be0058d3313ca1aec35e850b127638d44f28d3310c62f1c4f28d330016142c3f489e904361ee41758a7315ea230c150853b0be61dd44738df10192381c2888a0a93d3002c11289e51a6629dc24589e910c6257407f8a699932141a4f4ca7714de2794699848b0016141c49d86050c1614f42a58c4f02d61dd407f81090932126c43986bd078229e453480ef059a27a253cc7b905d633b40ab4a7793ca34cc00581db045602d453b8863047e0a3c2618d5c94ef002c0ed822b14de02d46ae8a7595b609e457a4a6f93ca142a532ce1509f213ec2034a639c9631e24f9c3c1074d27a67088dec93cf0bac5fe49e59806002a4aec23f051924ae04185c7007e05721e3c5f30c02355212dc3c706d9077e0ce81b11b2a06bc6c6844f00e2077c3ea88350ebe01e4150810113e5077e0ef825a83a30bcc0e848978a8a05aa268c89712f2072c4c04221833a06c46c6844f0442299c731425b8fc638ac5328a7504f629e2110cd2303bf02ec4f38a75039629da0c6c97912ba06fc44b400b9a66002c0ef82f3061e20ec35e87e9123e2b7448e8221047e0b540c6829108aa310c0378a6c831b2b74110823f00e2310c2278ae1038e072c55f89fb031a345c5984221833a06c46ed844f03962b820efc2f3061e20ec179830f0d7a1fa45f0891f15ba24745678863037e08fc14689fb00ce2cc40868e1283a3063c20f8268812b267c4ea81c712b5002e11a81d104b6348c1798313047e0bcc711800b0522115426884e1188601a444781df00ff24ac445400b847e05ec1798071044217b4621800b00fe396464b818d03ee07f465f82d514c624c44968933093e385a03fc3f9047e043404a807f192d0256179813b04ce01fe0c681fb03ee30a2005c071044201fc04a80c705aa002c491892d0396021c446489388aa389a26ac4d51b3e398a26ac0bb09a9096e0e8819d1b2a36340d7807113d206c42278dd505e6325c0fb8dd50362113c64b81af00e236346ca819d04b6224c3af883500f20a844fe489394de02ec4f288931c09096e0a481410782096c73180bb14c7395446682d493d338ac3f18e0514c6224e13d8a7089ab27a453f81cb14f5074611a81d11a460bcc189823f051e135c14682f309c2136c26a826b183a224a54fc065010e002c06341d183a2348c12ec25d150729bc41a425d84ba1d7c03c86918542040455089fd193a316a12ecad715a20a84724878083a3074411a4241956a05ac13c854b0c1614120e8cd8f1a4609041e081d1028a0364077825d106a1e8c17581570a762f4430088c302d614141418ad084bb0bcc5378ad715a2246c48c8a9f04f62b642708abd15a907466918241078203fc087811315062b5c348883502d615242a5855f0c16141426182791242248c70981d1029627f412d81bb1581074603b813b03a209b456084e7037a2bb20e8c18104ba33bc0e84ad7833e29ba541c2f315a224645698a831be63982541c91915a204ec72f8a8315ae30941364ad784ba0dec56b42419cc629bc120819f1231398e41a883f1cbb))) (q (q (ReplayFast.packedGroup 6 0xdb2039c0730679004e00980090165150e2a183de980b115c20346db87721b6a5fec3bb0da52fce61183a097cb37844674431897e063c2184bd785ce055a4a7c94f07bd0b0e16182b904d12f3e0bc8bce81d703ac55f4bb387020cba5d4c2ed19051b6e1dd86da97472e8c5d4834317652f3e0be820094732e8c519834114712e8e1a4834f17452f3602b8c3c978b0eec1d7877296d70b7c28d46b185ea1ac4135826902f238025abc2df06092d3e07f81f4965b10a46a3416182c22b02595c2f31bc528ae0358a278082021a2a1c54302d507d60fa816a9423010470e4a0f80be2272188ca11144e283c0de81c90621289e50881cb03820c42507ca0f03862caa508ca11144e06e40e28310944f2d5c0dd8a2a94232ce459681bf142128965e28638943328945a68b4f03962862512cb6b144e07045124b6b838606fc5b540c581d203c40624b8983722afa576c2f5029a2b8e5ff8def05a92af61ef854302d9159600a800901f507ce0f986910ac92ad61088732954f03dc54249ed94ee1812257c2eb0a7a2f644738501013212ba4f4cc050a01044608881ab0525223e64a8d5302b91a7643c869d080d1de613b8aaa8037006c4f44215842a1f8c3ee82970fd11b1e25d80e513d9020e02080828037006c00a80c68d3b223c00f80c68bc310ac260415f87ae03b40af4211801608442f0885d178e002c724882d0d421a743d582eb0bbe213c5eb8307017202dc2c4858b17a2180429e8bd902d61414283877902ae33c428080cf094e1234247809f08fa35da2f0c211178e17843638a8385b20c1c2c58a7797b235ca363c3c30f71178610882ef062a353457a8a830532348a06ac07101a9084610882ff1b95150617e85e08423002c363884f0a8229dc1084a659b260c4a363c00b0d8e29943f4823710ee206c0c18ab494cb2a9c6c18a6510260a6457a4a658016060c50e8a64954f348c53bc2fb1afd095e11d829b04ad1b1e36383c30f2d1b1e53b86c703062a9a55ac47f17112a9e0058acd1b0a352a53bc6c700161f1441280a30306299652e8c9515990846005821110b9133e0c18abe895b1624537415f815a057a1b8c4cf06e20e82229c4530959286e3b685f28423002c4058211105927ee23f82e91bd508460ea821093cf15142a482b70ada08e450d820e93cb0a946f48ca692572b04228c45102ad21e600e8017018d0ad615a823913ca083a257c4770405091e2578373048d177e11682fb05de177a12ac23b04a91de647387aa8edb2f443008c2684af12ec07182568d8f1e1c00587dd07870f0c6048d728d7b091414846bb97a218040b68507016a1aea2f1c347088e178a35dc48b04551abe22684068d2318046b8449b85d6126a0ccc423033117865e886011aa20b2461345df83b6085c3028545184d15be26b81151c49150600587ab1016358442e449b8a7a2f640ab825119e111461298cf087870b8c0728156844303946bc421785d614f45ec88e70bc21402026c04d1a15085610a88470546218a10ac299053a213a0d6ce4910b90596175854111cd05861108aec81d707ac571404984d601241344095807a1442036c2f501d5002e0b0809508a201b417e823f00160854228823f05fa002c0b282e905ea053422882fd047e06b46a881ab0b1224ac1838abd13f6223460f421582ca3544174853b0b12366418387b882cb206c16f8e0b060d058604a806d0d5e1aec35e845105fa08fc0b087b9029a0bd46548ae109790586357800b1036114417e823f1b32354429d409582c20bb4036845105fa2f3411f800b012a05345708a6502ca06b40a681ab183e24ac498888d08fe30720b2c451047e0bf40a68ae1001619fc33e8ab5097a06b40238c1f011222320b0c2ed00da08fc005809501d703bc0b2409585da01b422882fd047e002c6a8849b0a763264135406d80da025400580eb046e2b72075ce3d10c629dc3ba406d8ade025400585df05d201b443687e30eda11fc28085fb0a62305404c8dae80db002c04a845105da0bec2ef82e90ade1a4424580eb01fe05ac2a28bd91be230541eb809902c2279c61081d300da01c411540eb812a114417682fb061e15bc00585df0d22122c72e814d182a164c1eb8c9302c203ac10a817f059a0f0c06282168d230ba42838bcf0c0a11fc6f543c38d8e0ef61ec8bf2842f0ef41af83c2842b0f5c0b080eb029a324c2c98e5d08a2002c5708a650d222ffc16a8217042a0f0c1dec3d907790f0e43f877d08fe040455343bd97e60db4012852f0ef20cec1e18879077a1df2348c93111fa11fc08087808bbf1a44409456f812a002c2b78691001615bc3bc808b0bbe230c4fe4243848608aa348c7530f9a2ad4348409599fe002c2b7809501fe05ac2a28bd10a9614f45ec860b0a0a35542618c9d07822ff400582eb185237c4136814b1a9213ca04ac00b17ca14146aa84c3193a0f041d38149028a01ac04a4c9d8f8221fc6b0882097cb002c302860b0c0214f42a5816b02122f941e08145193330a45fecbfd0f2d30a61758e2e94cb0644532449b8966114417e823f0016126c6a887970be633c2612c1e10152025a60ecdf90f01177e29d85df1b3238643c387bd08fe303e22d84a297fb0ba4005853b0be62fbc70c47799c821de43a14191884a1222079c0f3032209b25f0c1e1012d2f3e4368781179e) (ReplayFast.packedGroup 6 0xa5c27084dd084610840aa8075063616642be8c2b0a5e2d0c5bc833f00762e546958bb88b33166418d8155084213742708b010c070cfc40b452f966e061c2978a5e8b33112c14b860309ae393465d831b00ea108c26e84e116a62acc5b88b37171e04c413b824f05590c6e27284e117060a5c18d836383a208d41b1823686370c6c27084e517690c6e27084e5172e138427284dd177e1384272842303a201d414b844b08422eac18d854d17b62e0c5a2803b011608d4093820b1a8a3124138887a8637138427284dd0846108403a8bab063616622fac03b1a5516665a2803b16e234ac5c0431b89c21394211842103a201d45d5823703ca22645a24297884213942708297175613842728297148613842728155052e2e5c03a842309ba00bc1a18b451a462efc6a2827113e90a5e03a81550842108c26e84e114920d1c1a68b9302722e9c5d88b3f197600b455b8d4504e209dc60c8b5c80eb05542108423089613942708599052e28dc3e4834d067e33bc50b84d70372288c51f807503690a5e27084e509ba107421085f517560c6c2cc8297084610242258b45177e2eec0b881b90076093c23c847f17062d840c583271c9a15345de84d70c062ed425a843f0b8517d62cc82970842108c20484dd089613843f3847f0bea2ec459f87eb03722de45ae8cc1012a0c9c6118e4d14fa29845d78ab709ae0164019860303162e9c2a68383087e318c19b45f58b320554210842309ba112c27284e11096135c7268b690be9212e19f8603102f0ddc5dc47e782aa108420e8423089613845d68b65067e01a40da8bb709ae180a3dacac115a206ec4fe436383b61074211852f06ca0d8c10347718076062a2facb3f16960ddc5a242b1891e170a0aac29709c2139426e8423083a10840e88155057e130c42589ed0a09055620482bf0562217c3f3826d01b212c412484c30bea0a843b88c0d0f6a0bac523847f102e0bcc103809902aa14ec300850485631f9c26b823f10de388c1348817056211fc5dd8bb716ca0e0c6118aba857f130c15f45f597262e7459e847f007617d23facbc30a7a162c61b477b875e0f7215fcb33186d0a5e0e8842309ba130c14b826d01b2166415f87f110e20aa43bd8c0d0f7e14145178604857f13842108b010b32108c26e829704da138421087f5057e0cfc1a68377152e28f450a8cef0372135c60c8a20952f3644034806b16be06e45a042bf8fea166414b84e109ca137421181d108960afa517c53d13190afe517823f04d20b0415f82c319d22e0a517cb450f9206e443dce4d16c11fd63fa887a93eb2ed465d8c19157209dc5b0487b89c2139458947f587721fda2ccc4e109ba10842728b971c8e2e8214bc2970fbe074442884e109ca108c21087f50b32391c5cb459990ae0a7442484d710b60ec45d58b450b320df40dc8a4315322d8401f85108feb0a5c42b87df03a2214427084e509ba28bc14e884909ae2a5c42d429789c213740e882970fe221c415184bb17411fae5c9824f167d0a5e27084e509ba074443d87eb09761fd43f28297145d1fd626b8a970fe921ee27084e509ba074443d84bb13ea0a6443284d710ea2a5e1d88bbe93eb2e5c1dc887690f7138427284dd08420744211887b05462e5c19f834d13ea28be27084dd174127d65178b3d172a094c0358d91152d21ee25d8bab17220ec4151829910ea135c43242b185720aec65d85e70519074615884e103a2342c4fa42b189c2137421181d1056233b425d88568563138426e8423056207446768857156a27d41d7887b1742135c14c88689a170ee455a4a379a2e28da677ccef142e06e45174cef944628dc2f3833f147d291e6858bc08acb15946c8425b8f020ee43bd41d189c202342708423083a0ac40e88cef148e096c5b24b6983720ddc5b44d2d9c3a0db20e8c4e109ba108c20e89f51a5a07446998377164d34ce15884210846138459f8b93037207145ae825b146d34b623f8d2d0986253a696c2110e11345e59f81c51725292651b837714912d965ce8b4903722d92677cb49038a2e722f2c5e50bcd1f265cb87c9168927d6158842309ca13845cb8b45038a06e45218b611706096e2258069036a135c3018421083a3304193809504b60d823e4c1c514851bde6e085108b332d140e28b9683a30bbc0e84553824e022c2a98139069a2e4a2a9ca37145e0cfc0988a3f197627d2158c4e109ca1374211841d0842102468b82b119de11fc2a983b90f921bdc72483190fa1154e10886f885632efc5d584bb172e2d1417f803b031215442a9857f0b32317415881271a46022c5214d23868604bc5da8cbb1571345e27084e509ba108c3f887f707722efc25d8ced0fbd33be6778bc09a172eec677c377175933b61618d8e96872d0c19f8b3e86c70af415c836706c6090c11584d70bcd2fc616c847f17e1337e08081f4997f0f6c2d78cf0996b263465a816a97ab329c65a896886132f541844cb385be11fc6b38a6e832b064c0ca800907d606d246cc1c911b12f860168cde8187030c5f04073873201ca3a0c3bb07721d02654cbdf04cd327617484fe99330b9c0ac4c93822a3322165c2cb07b926d64da850099130ee41d786c099071b0472e86aa867b0f0419e4c4b98960f7261ec0bb056530a60388c88984f20c472e88388a7f0b7c29f8308983b0f641d143cd879a)) (q (ReplayFast.packedGroup 6 0xc9c4d588cf0b9e318c66a8907184628dc4d7412186f200e2044c18d011224b2041c0670276020a044c1210072137421c831b19aa2444020899b038225cc4c18c2314420c9c4eb8089034e276a18dc4dd0b4617544cd81c112e6260c510832713ae233c4ed41218242074648d81c11245048601c83ad102e04840c684f2834f205c02084dd05820b34467849f196211ac2e885d7034e04ec135819303ca120a0d3c2c7059a0a44464821b1ba9048621c803909ba1154611812119aa240c1938209121e32c44644121807210e426e85a30baa1174090837714c1048624f837713560c9c4bd403989ba00e418d88d507b6268c4c789cb0242072c0e088a512ce25fc22a8a21064e08244e289c717ca235a090c98f1396103421c8be30b9e2f6c631837d066623bc452812112ce308c68e890a8243018c63581a703a2242c138837f024113be02b8cda87b7235401c84dd127a0f6c271899d0396070445887eb12e90f6e4af87ee863700e418d83db12690cce21c833287b700e41ed402b80ae00ac099808089bf318c27d84f90cce101c22a8c7f12c50f6e26f89388637272c4e484db1399088e25d87d88073137401c831b09de088c4d189ab09d2205c1ed81b112f5088e277831b0072137416082c7044624cc285830f0362172c4b0889b0386143c3f345cb881e172c48d42239266103c26182c7059a088c69082911246137469085cb0fe209ec47e47f189860f3c1e8832d0756219c1c48901064e240a277c0390986063419684dd079e0b1c16683d1138627444c984ef1a4224341d5829119c113be4c984c3058e0b3445484ef12d616d614781bf18bd0f6e4b185cb1311088e20784dd131e16d43f385cf18c6172c4b3822307b5172e03185ca8b6b07044bf81b112cd13be0d8898087b713742da8cdb00ae017446b88831a4223220d8c4fb043a06c218dc039031a27544ef89b1130a103c26e84fb06360fac24e836b043a236c4bb805d0b96267a18dc40f09ba0c6c29185950b2e318c2e885b5191e244c1ed8e5112ed0f6e0e0899e8637009c01a819703f6231a01cc8d507b600e424f89851442276201cc18d07b6130c27788d507b6110c26e8265136223ec207803906350f6e1ed87f110e121f667d8c0090e30f6c261818d09e60f6c26e88d5138a233c2e885971346103c13288ef00720ca21edc8d508861374274850b102e21c4484845d0b9e318c2da8cb110fa0f6c2db8bd102d1242624f893091ab0634496487185820b1c43848b3944224c23f8ca2112fd0c6e6088328844f06fc65b418d9166235418d84230b7e01dc26e82d1058e33cc113818d0fa31fc424887d091ab108c2df8932916722cc211832d079e16fc508836c91672354457889f116613b41bb88a491ab227c13284eb110e0de445244dd872613722aec3471251137626e855d124e22341a1892486370f2c510831b06c1234e4938349111921c6510830e89bb15740208a2709ba06640268d1b11a626dc4de8899011601a443880671212259403288d5058e0b34093813f1316291c47648d38aba137402680410332346c513806500ce01a446983411259234e0458127058e0b344d3896311a6241c4d68871113204fc4c488eb148f094452f44dd8116289c03283cf0032157427d84f902f2137453e89b70846291c2034a7d944e019c2ae890900d2259403288d5024e092416382cd10e2262c52fc1c104ee0a3437a80bb18a5137651381270492019c0348a5f068a0d0453e8a9909ba0b04166890b152e241a54cc2c1059a259c4b18a97827e2a5a26ec2770382137253ec2c1059a29f409f8989152f32941354a7d8aba0e4c44c4a5f925a289c032855d079e108c6e64a4788920db22aec55d1456291a2aec55d08a6297c1c989a694bf15741a8839703960e4c4c443978726268c52f89ad152e258c60c85e704e20d941bf8397135626bc21a8a7d094e334a54bc43b06ca26ac53e85cf17b632041b388d294fb285c530c9a9144225ea52fc4e91361291e2ae8393113d1576523834f14910fa60b984a705060fa42ae81a8949328ac4464a47925a114e0bc842308a5290e60c8db30bcd28fe1b289da947b13ec27c8325180928de1c08c64945f0e6c511c4f908aa0a2c26c46af86ca26aa229c4fb09f20c9435742d389f60b4c1e783cb135e268419284528a1f0d2402a850e944313ec0fe8b30942f102c6da4a1593860d2445249f593ea22944d98343134527d64fa889f068e26824fac33f069a22824f6c98f068a262a451c927068a24a244cc89906820d144d1489993660d2c4d0487b86b2275a438c43908762592437c3591371217e1ac899490970d644e24817881e10344d647eb80d2289a3f3c40f0682323a0aec2f102b90cde0308389066d1f262488c4c8c0702ec55e45f585d211fc28640fd81fa33c22bdc0e1131a305c3bd45538372228a297c067007e333a26ec57b195901d603a844b08d10d8e51181bf0372285a18dc1fb1a2907462238c7c82ab138457a407589c210840aa831b06c601d45ca833f172501d61b1852f06360a5c03a815503a21084211840909ba112c2708b43046a08dc2a9820b03ca180c5d38bb1049e06142a6855117b615fc62482ad16ba16661388e4c86c714bc1b182968a5f01d4210841d0846137427085990afa30ac2978b9d16922eb42fa8bc08a5f) (q (ReplayFast.packedGroup 6 0x1fb43f084cb0072272c4ce897507fe04e42f14223806a0b3416084e704d213b427d83b105621074693848913ea0794111888513590ec60e289228563139c2768035059a0b0413482970b9624d40168171058e0b3412784191a56088c32d87df0a9a27d425a8365056204e41bb83b10e7e26bc3ed85bd1b8630644b142b1938a271c23c82b08c67262412789ac8b97266c111898f13120d3444d429f853e371a2b1c24f1269155601a8555128a255c12888e08aab31bc127825311d111c62278e4c88bb00d44ac824d11f1112e1e783cb07a223041a588bc8887061c1ad8880885b00d4208840d12ad100e01a891687ff082c3e843f9885628f21f8c24f0fb10e5e16382cd09860a3c62f43259bfe0562152c2c9057a099a14bc44b052e11a20cdc18303e1065e0718396803f2f1443983b30ee9004600885b707be066a008c325054a00440cd86010a0a130c5e8816b01fe27cc283801f0d82320c362838509221a2c68c869b05b2146a00fc01f032d0ef623884970ac6176a00cc23f1aa1004600f82a500221ae41e084028023007c1de819b029a0fe41f883250032004472e83af0d5207d44af80ff0712130c149892716062c2468684ed0cde1982152c2a503350ef600f8554854b110c00f8b6b0b962dac00f83dd0b6e2f442168645029a142c152893d07790c8e63b85b883670b640d942a5803e18cc4b486b883670a9418241978a160c8a00fc1b308ba1ad40cb801f102e066c3e483fe83672f1c0cb402385f2349200fc1971806008c00c8011003e06ca40bc2fb045a302a31acad916420834538424185ce0902221c3ad088618d232ac4ed1651065e00883f1032e066c1fc865508d20064008866f810e325a32ac6550bea19ba3f8ca6501190d8e1b18af48fcf146418d46cf85e235d2361c035129a251c1bb89568d6b19fc0cd4635877618d233fc48b189919ae4f485068ca30bc4187464d97a630da31fc2dd0a8d137e16f854686470c8c26f8b0088bb10b432843ff885a18fa1c5c38b0609066e367864d0cfe1174124801107e2066c1ff848908fe19ac563464d885a2f1c326466b830619aa355c2ed1add1a8e06c8ca28ccf0b7c6b5466585ca2fd46b9466397ee055a323c2f90519137e1928b0909be0d0458c45b58bae0f7a201c5b50492110c1f8832508061b0c26084bb15e22c3c6448c930d56230c2f98d728b6b110c2da844319fe1a6a312c379152517be4fc87b48baf29dc2dc458f986e163c2e9c5870ef5172e1eb85548b6b10b43234555885a1912291cc8504f215541554483886a285a221c0110032021c241433788860cda241c323064a120c26f8ba3068e0d441a68ba48907120c19183251472137c520448387e20fe41928523067e120a291c323064a0fe41f88a3114660d142348a3489070d2c2348a3a88c30eec159442d885a0c9400c80110646137c2308af715f60d2404389fe88c310b4291833f08c216e41f084828a4710b419284df160a0d3c50080190022021a287c0871415137e1fc83f108d1114e229898c89bb05d40bb82b689070f0c22ec62500161a8a229cc091b9110b6361842d064611742298af888c314f45ec898d06fa33c222ec3db0d8510b61d6842c88a70f7465f85b90a7a0df44c6442d8d860bac1f08cbf0b6e16e42598bd10a7a263406c83c304821a6c31a83c10d8236e4355823f04d60bb428d86b487b70f6c20ac5b907bd102e7148dc887b72f6429e8cf106f626321cbc78501c21cfa199c053005a04bc0e2808086370ba45f742d3882a1192113c22715460e14583422787060e04554412182422a241bb8a8e82430dec1bc8afc806b0e4c01a408985d62fd46e44039937627741c089c6806b00d401c8089024226dc51588a88243108c22988a10b7e04844dd4089807200d404489b7006a137462381a793160b1c166844b089e26fc2da89648113114c4968039807202220c6c067199d022601a892706ca24ca01cc089086a00e424f84dd149206342cb81a7044e0eb449181cb06660e5a113c039081600d426e81790636072c23085cf17b60f6c4d6842d147a0b4c113896287b71374199c02f0a450c6e4c4898f13360de413288e8834f00e4044843514920634235840b09ba248c0e586630cca34c20c6c435093e11ac20584dd0ba2176c2308d13039625846628c408243010424583cf1a59022601a8926810717442cb8522807322cc48f403589ba00e401a88d50872020c132892518aa0de42e78c6319aa237404488f9184631fc4714089887228da041c8d5087200d401c84dd09f205e440b8089135a118c2e785d318c615fc66a890706f623ac041889f044632346de8249135e0dfc1d9898909be0ab41f585ee8113235401a80390bba10e426e837706f222bc47b808318aa24442e78c6319a900d601c818d006a269c044826506f223c2044c18d006a269c01c837713a500d621c803500721374044889f0386258c4bd81b1144226ac4d488cf0b9e318c6468cd5135e308c48340898112063401c803509a228840908377133504861e581208113063401c80350796072c2688a21011204862168d0906c1022644f8377115d00d60c684dd008202242168265032e24b40d3840f024223a40e088e311ca288419381fb11e623d445a88cf006a33ea0d3c4dd031a00e44968439131229840e0896312f6) (ReplayFast.packedGroup 6 0x24c3ec40f98076024c01c803505820b344a6898f0822071c0c489b3191e17446158c5711de2f7c07c4189807200d44a6898f038e00ec049800102f60b041668a3d085603e613483ff0fb100ee0498001007200d401d894d131e268c07c81a70a4a17440e48cbb12160ccc0c441c9806a25344c781c7082210dc4e541a7806a07244a640f9806a25344c781c7082207cc4d9403b8126000401c893d0076100c20880f9131226840e38439191e17442e785d51856318c2938c5719aa2f8447589070a5e227a07cc9230822071c1bb80f9055a17744de81c9034d0ab620888a103e7323c2e881c98b2e317207cc0f9124d069e2e8843709b626fa07cc1c706f2104421c8c8f0ba2173c2cb8c6319aa03e404a81a681f303e447e41a788ca22d207cc0d1027600fc07c403b880600040bd8a3d012600e40d381f303920ab40d88925038e00ec1bb8409055e10944ed843510f90abe4848932855b05ec51e81f30392071c20483e30ba2165c492803b065107264c4889b039200ec15684090362266421a8cfc855b06c44cc849f06ee2654212899a834f25e400880010bce024c0bd803908b213ec1e782c707a2071c60c8c4109ae13cc4e084bd0be635cc3ec4093800200e40498899034e0d441a581f3113d069e44c89a3069e06260f988a4812700e40008189012600d40bd81a7129a071c1568a3d084e27140f98035129a071c4528365005a271c6958435185a285a156c9b30872212c1568c2b0ba2285c4e381b112fd0ab64d98459142a00d44a683cf07960f440c380951181069e0c4803506a20d140d3894b1142071c1ac89b9055a26ec21a8a170ba230ac0c38095117d0ab60d8897c834f0d440d3836503e622b20d3c17b147a109c1a881a703e622aa0d3c43506a2062401a81f31122071c50b85d11856110a0c4c9ed03e6069a049c17b0126263c4f6899b069628f42158988812705ec0c4834506960ab404982af056228f44378898856310ac21289a8855f21ec4d642ad86960d140bd82ad147a1abc2158a3e855b004427d84f9113226f44dd842b18f1024e0c48345006a10d40498899137a252c5ef81c711da285c09ccc2d18ad024e09c809303e7179c60c808b022a1bda0c4c139012605ec01a894d1392071c0c4889908ae28f41b28425138e271421a849f08d607cc2ed8c2b030e025422541f380d2125c1058c428313004401a894d038e10440bd84fb09f210ac5ef8c79080e23bc42589c70866315c24f8db0827305ec1a88349069e27244d983f91345024e0bd88a5115e0d141a588a107f2227a000c039006a0b4416082cd03a200040498189034e04e41568891114a22bc1a5889f17be0d641ad8267110e22ac440820703e50ab601a82d105820f3c1e582cd07a20d441a7894d1392268c5ef835906b6099c47789c5040e23040f9c24d03d61f1a0d3c98f06a2226a0c4c89506a2259a09cc035059a0b04259826903a20b1c09c8891114a093c1a282b1114232ec146888904ee1f5a09cc035059a0b04259826903a20d441a4894d136600b41ff8d2b07e2153465d8bdb18d6242a049c039006a00040e8893d1246024c452894d12ce069c1cb8188812700d40e8888d1236245c09c88d9072e1044493893919761572000c039127a00042018553012614bc49481f312c2238c09b841c83e7248c049852f080624a42a988df0876104462b8137049a0de42a88c2b0afe17441568d4104f20d1426d89bf135e0d641b28b1d142e27720c4c4db1395024e494891b0806154c49188fd026209dc63585590afe30fc1574001807200d41e783cb07a210b40008945129a25040e0843b0126155429788ff04ee017c63588a7113a2f6c4a383450b9e17dc22f836506b2255424f8950812700d44a289410382253404988ff026209dc29b4093806a255c4a6852f06f62382000c03908b224f404985630a5e15542798cbb000225cc1bd88e2800300e421d893d0126158c2a9842d006a0b3416082690b96350442b85d10b9e30ac5ed8189030a00cc174847f000207cc0d245cb91320d1402189bd18b604ec1bd88ec8ac7154c22c898f07fe13cc65d89b30836268c0218c5b024e04ec477841d987e343a049c039083a248c0498553085a157648d8a0f11f9024e035855306ca24a41a5855d12c226644c4890510be10ec02f8a170ba2173c6158bdb030e069445d820b041a024c468455d8aa6246c47e843b026209dc68f855917b615fc2e782ad0c66093c1ac89db142e275a20ec41d0071154e0e381bd12c110764518927124624a448d855311f900e649e892d09ce00e420cc3b108050ffe4c7824f13910ec62b18922844726f4127898a807324b401c8223052f10846364223925a24f401c84e109da139c14b82cd058e0a3c01a82c104d21b0c1d883f106ee266c4b9822313c10fc616682c7051e263c4b3822313950ec616682c7051e26244b18223135d0a5e1e5844f012a3764234842106c100e6496893d006a0b0416680391136224427688a5052e139c13488af049e0ac4227846908420ddc44f42b1916200d4448889b058e0b3444a828f044706e46db4039925a00e449e41a7806a0b341608269131e27240e283f0807300d448b829709da00b41118421085e16fc234844f034e00e40e281bb12c1069e2ae892680730b34163844f051e0f441e783a1034e))))) (q (q (q (ReplayFast.packedGroup 6 0x93c33986811ae2182c2a58de50c29093e20083f309120fec0758c8705f612ec34280a181422e1c35240eb923e0c3c16b82ed05e203ac33a863b02f219f41ba841482cb05ec0bc82b081d70c5c075847f0cd903ae48e8bff062e0bc417686530cb218e420083f302f212245778ac701d6093c0b2438187f60fcc0bd8179159a2b6c0de846916310afe5668af5049a0afa1bac53d17b2126c495432f82f605fc2f8431188fe18ea181c46f03b10bfe0bd817f0c8d06360c68d72857f093c704428f822a3342129c3a10746130c07f8578845f05ec0bc83110c7106362ff85210365056e1268c57026e30d2050c47f0d49024e05080930ca6003c00e83030166056c4918add06ea08da0adc00f003a02cc329817b002e05e44fc832f0b8e19e467f82a30ce9024e050817d02fe05e40c6815b1172293c45b8a550126197c17c837505aa18e41768659049e225a049c0a102b629540c682ff14a608bc17e8a2502f2293c45c83f3001e05f400b8405003a024c32c824f098229620adc18d07f60fcc0bd800f02fa005c202817f02f20074059814d057e248c5608add06ea08bc17e806f051e024c0ad8659150e094c57884db15e90dd60a68380857f003c00e80b3029a06341fd83f302fa005c202817f02f20afc48f8abf06ea0bf4037809302b619641268a8486eb195c43c8a6c857f003c00e80b3065e197c117817f02f60bf415f828e865f053417c82f100022ffa0c6c0a102f6003c0bf8179003a0c0c059814d07ae0c5c11b82f905e225241468bff031a27e44914317865e2b72181c17b02f2293c52881b914a902860bc831701420e5c1d882cf06ea0bc4117865f07060c0a1d8c39701420c5c17e809902f605f41678c150cbe261c35d8588872f0c5c32940a1862e0284329438383d62afa050c317014202640078021059e0f5c2e64375813224fc16740a1862e0b3c18b8383013205340bd817f024e0284010840502f209c46a2891707ae0e5c0b189f7057203241468a6b022a0dd4697439782f605fc1eb846702c604ec15c828c870702646c583f3080a13042008179159207ac2448b1a862f0dec18b438185f20bc45ff437b801e005c0bc817b010e27e2197c17b02f22e24567431782f6003c00b8179010e1ed2167c653014618e2163c00b0e550b063b685b68563318432942af847e322a119cbc704650aae43682ab055b137c43242ab8e4621b415583dd077221a2155c5bb0a621f9460a80991b4a21a214dc3b7020607d2145c4c3062d088e16f89b483e714646b941dd85ba198c63341d797a205aa0e8c10308e5072601681bb00aa2f7466e41b784f609dc5a841b1956209e455641af88920fcc234403b87ea08fc1fb83eb0075069e2b081d880230044358418980222caa062c011018904e60088ae2812700445764073802212f2038c011093101be0088cc680b70044167404f802238d201dc0111ab500e600881dc8067004420340258022009200ac43b00aa10440e2802d002a33740198081053634146a04033882232aa00ac43b082207146394001800224f4271893d0002005401c8033059a0b1c14781d1006a0b042748269085a142c48d8917124624e449a836b05fe05cc21d83b104f2129c499884905561a5c2468cb90af900ce01c8015000224f427484e303a200d401982ff1236245c49188cd12720ec402d8522806713a42168035059a0b0413482c709c60a3c0e8891b122e248c4668939126a05cc21d83b100b609e42538c85108a1a5c2ab8bdb186e30ac65c85cf0b1634ac0c281d708be159c01985c8802b013c00082c7059a01bc00a8071127a00e4000803b09d200d42aa8459012628bc64b8072812700d416682c104ce050447e8765111a04a446f4073806a01cc4c5894b137a26fc476813919b101ce2168035191e17442e78c2b18c613bc448889b18ae221a00ac93d000200d416082cd19ce00542748268802b24f401c8001009e0054274803b08b200d464b8927122e24941d8841a802b00ec16382cd009630c41f580731872005406881b709c60a42039c035024e249c48b88d9111901c60278039000200ec46982c7059a01be0348071027a022a027c00100760f3c48f821d1bad00ee16682c708ae01cc5214001809e00ec000803908b2024c27985e500de06c426880f980d23402037c3cf06da01bc449821b1a021342049c03509f20b04166842b17be099c260407199c60a440d7404f807600040bd804f147a10ac01a82cd058209a404987d902f628f42158418809f004407c803b012600040bd803908b200d427d84f9079e0f2c1e880710bee10e40c481a70492072422a8407095610242aa8c8f0b9e318c66a8dbd066a23fc448804f051604ec61041c989f2178427941a7800203e403883d1006a0f3c1e585f7031200e401d809308b20b0416681a709860e844298ca909e5069e008800101f201c41e88035079e0f2c2fb81890072024c0bd84fb09f2256422a840708120cba0c4c03506fe0e041c18959144623fa038c03b012600d416082cd00e22f7c13387d9002200e42088001012613e427d817b007601c4215840717be115407c81891766262c12688ec831311744ce40718072104400080f90076024c0c482230aaa10e4647804b0b9e1754631852719aa248c1278be1122222bc0388cce831300d416682c104d2) (ReplayFast.packedGroup 6 0xbc1a1834d160e2c4464f8367155213ac13b8b251a5615345ed81a106ca18d2029c37d164900b619a801506fa2bfa014c44f002a2bfc234841f164a2ca41bb84ed1621005600a802906562c5a015c1cb15e500a600a804b17be2c94206802915e600ac5048393159600b46958c2b0ba235b458e84831642015c647805280af0d24029c365160d00ae00a802b006f04fc045402b88b200545ef84f2805300ac579401580522c5c57980150057071c06b4015802a2c1c01b8aa900a62bcc0148b17152200ac59281b718ea282407c8ad8805700545838af300522c5c5488ca514120e4c1a4802b0a9e2b2a01bc03700a700a458b841101ad00de00a8b0715e6015c0148b17152206dc6728a08802b035c02b8af300522c5c5488037038e00545048043194a2c9414a8aa918ea04ac56c8d4508ae166200ac06715e600a458b805315b2017400a405395e62a440998029162e315c2a6853300ae304c2f38aa906fe014c06785390215019e579805715ce00a458b8a91126e10e421d8435160e2b6459081b31826179c193821d15962aa41bf8a091836315c0298129019e09c4296405d80522c5c02a8349160e0d6458e806703d60172033c029162e06f45488037033a16c42a68bdb034a0d941b3863480af2bcc02b8b0700522c5c588806714120d445738a91039604d45658015185e056c56c843504e22c8410e8c1a826b00a458b8b1100ce28240e58057160e0d44548893703662b6421d85eb0a4e17541ca83591639015e5488b1100ce28240148b1706a2015c57981cb0b3a00aa033cb1107262b2c09a8b0700522c5c21c806715222bcc0e38c2e826b2c441c98acb152200a458b806715e6071c12687d909e612fc1d44067808600a458b83451a062c1a032cc7f15b101761ad8a5a805319540328a7108422a4458880291412231402185bf160e2c8418e805d087e0d6c2888a5b15b2021c018808f02e6019c5548227019e145a014cb1100ca2a4409a8a7108420d6c2df842f14b62c8458383470051019603280d787262b2a032ca9100ca2b646608ae680cb01941b38b0680cb019450481bb006e05c449b8939063a111c1ad8a5b06d62c841cb839b068e2c445798359163a105c0f5818708d607242a685c304ee1294554836901ae30ca1cdc1bb195d0e5e0998af287173114583406580ca34021c2c36516410cf6695833589d62c92168c3a7044e1fb2162c37915210a0e1bb8b2480eb13c403a84f6843f033c13d812b021508362248c46825b0b742c4858b17a214f40b5812d02ad06de0e58d34836700d469b41a985f230ea02dc2c500b5068e15587b2831b121423a418b806a25420c2c03512a9055601a895a824b0b8c228407385fa01ca02dc2d100b5031e1c583dc81130bf430d4021841610041fd8021093a2c8a010c17b15b6005c00e820d018e29ca001c17b15b6022459480210506000c17e83f080432bd40448b29043e05ec56d844102f22b340dc82790346155c2ac8c2b0b5a000c17e868902d600845e8837f051e1624266862f14de06cc1f281848007022459486870d4e000c0104089843e05ec56d844102f22b341fd8405024a055413884d90112062c3bc408982f62b6c0bc8acd024a022432f4155843e05541d8839682ab00840aa84d70d0d055616f820b00062f2c2824089843e122c15c8155163237dc24f8ddf011204ea0c5c37f07360e7c5898b0900c631242ad85a3066a01d41a28b18824b06f40dc81551631000e0bd84c3036e0bf416f821f02f62b6c22080031bfa05aa001c37f02f22b340bd8adb00be06a42ab8559185609bc2d684cd07ca129c59380030c6205e456683f3001e30c40c68b0119661dc2001c37f07e61014093810b0982000c1248cb3031500860bd8adb07f6005c010840507e20bf409284d915562ca414186ad02060e141c4863116260cf458443f18702195a10fc21f1646087c285830b15c9087e1f1850b043d0f8e20083fb190d087e574840107f6087a1e7cbf915b10b6616c8546876f193c6cc868087630bf435343978d7e124434443838616142a16bc3af03e906c60d88698851b0bbc127c17b02fa05fc48c8adb123634ea0ffc65305d605f40bc82ef0cae08b40ff8bcf013211dc4a1422f870a14120d8c13b0c7e0fcc20284c10042003c07d813b0d3e12ec072866905462a5209dc13b0c56192c0b2c3bb16d504ee0b2813b0c8605ec0bc8639053a05540b041658276190c0d884b302c906de53a8b28836330fc27883ad16d6192a0b2c667053a18e209dc64b02f60a3c32482df02f605fc0bc83af07ba07d42dc80ff17b20a3427f8d73057212cc134864081d70eec1ee40a181d60be405082b902fe05e41348267027605940bd81b109b6023209dc0d90966005c010811b027603bc04684e71c1208ba0d8c24f036e06c455741b7850606dc5a6424f96de06dc558413b802e008409d811a82cb03ac05082f90cba0ae40bd817f02f209a42f48c60814303ac17d8165014219ca0b2c2e902ca093c07582fb01421a1432b823b03060a646c08c9c8143059412780eb05f610041fd849d0141059612780eb05f205ec0bc86770d2a19740c18b37166a139c63040a188020fcc2448165014208ec16b416582ca1a042488b8d09ce2e2a16bc2e503aa16142ff8c9c856308ec0ea85850bfe35ca127c0eb05f6)) (q (ReplayFast.packedGroup 6 0x86001817b02f20b7c0108653157e2b3c111830703ce16242c582b717a205ac308827d01261972010c2df000605e4111830708ee162c5e784af05ee18e200ec0a1003a0bbc5e38201013218e423b840a803b000c0be8179199a028200bc0cf00620052007c31f06420f12001c003001e0bac174864f178e1a02007c0030d9a000c00b840107e605ec2a386bf001e05341788bc70912024c34086b3049e00745ff830b15ea29d413b8c9a803b100c49881e7124609e41398606801f000c2a386bf002e05ec0be817f02f2193c010800f045a19b4349801d0132081c23b824f0a02067c2f986b30c020be45e48504803b38dc473400f8006193c00b800f003a02cc34080a3116e22e45ff830b14b90086001864f0a8e1afc00b840107e6003c0bc801d05da0bbc35284890166024c34083b70d66028c29d823b14ae293c0f385808007014c285805500a6015c1c0865f02f224f449d83fb07e610140bf813b0042000c0c482bf0361015e5e38055846e014e02982ef001e007417880b3061a005c57a8a5d06f60b3a029c05508020fcc02b820b045a12240298bff049e100c498892308fe06e4329405382f20534497831108fe093c48a805303fd015e02a801708020fec1f984050d3a015c05d88cb119a2ffa02bc17b02fa05e434783df0bea16e42dd867317b214c432b85ef00ee033404c820708ee37245e3863c80ab10141f9840107f60bec34e83e30616005c3f8828d00aa02ec2488a8080ab05e432b8af503722b3200bc611002e187416f8179046e015417b82f302761864151837501e9015600b8055046a187402b805d0706100c5ff405d87f60fcc202817f02f2055459e806f053a022202bc01700aa08d411b861d00ae2bd400b823500aa187411b80570706248c5ff405782f605fc0bc82a3053a06e430c861b04d20cbc5f684db12ed01560bd8179122a2464029c1b91241005e3148053061a0c2c00b86190c220154116861708020fec0bd8179093a124402b8bff132e25bc0dc895280af06144cc81b912e10156314840107e6122430a847f030624bc0c58bfe802f0c2c186862908020fcc0bd800f02fa005c00e80550912185423f892f0272062c4ca896d0372184202ac30b061a18a420083fb001e05f400b801d045a185c24e849100aa265c4cc813880ab185c308817f02f2099c314840107f6124424e8055033e06e40df861b142614bc17f405582f6003c0be8017003a25bc4b8813880a718a40bd805305da0c4c1f182f905f6186c30b849116ce067c30840538c221864314817b02f2014c5ad8b3d037a060c5cd8615035e08b45cf84910c2d014e0bc82990c36353417882bf0c1d00de5e8860102d635a4282402f826204bc501402d85be0a7a015cc1917e500a6144828705a9005602c808f0181004e00a8aff00522c5c0098341069e0d2c5838a09162200ac573802d14560f3a015c029162e005457f8013069e28241a08b07005628ac565402b95e6004c00a8aff00522c5c1a08b0700a60d2c588834f141200ac09e813f15522a4462b854d17b6347c56c802d15cd00ae5798013002a2bfc0148b1706822c1c029834f141201ac1a58b1115ce00b456c8ccb010a2a440068c570a9a2f6c68f811d1551004e0098a09005e00a40158b16805f005457f8029162e103c02a8b07005e00dc231402f802a2bfc0098a09005e00a40418b1680ab005457f8013141200a45e68b1680a700a458b8037886a0e12009c03700262b640348ccb1522005457f837d164a13a459440379622014c01b801515fe0b4429782c480a700a458b80531596071c579405380261fac56c403795ce004c56c85e71c6601a40bd801515fe025462080c3005a2c44162803f0a5e009406983a4805b025462080c3043230641388457041229c42f3837f00d205ec0148b1719ce0e645488aa9019e01645798a430256091408580250a6a01046158c571595004e0168acb00262c746e98ae6802700b4565804100522c5c00a8aff15ce28ac0458b07010e00dc2cb82d314b607ec0098cff032500de031859f19b500b60148b17037a019c2e8801519f22bfa014c02d159600a456c8af3037200dc548805700aa2824297852b155100de0148ad9005a2b2c02b801515fe2bcc0dc86e706f215345888c6300a603e2016c05d162200dc0168a90806f0154504805d006e2c4202ec08100ba2a42040c01506f22bfa02ec01515fe0994141405780aa282400a8aff0caa2c4419f8b07089a11a4681841f007e0482029c01515fe0154504806b199613ac0298a9080ab2bcc0148ad900aa005457f802f037e015c02e855b0a4e168c6758081162204bc5548c9f01f1015e02b8acb002a2bfc1a18b0700cb1134623405d80522b640df8055002a2bfc017805d0b2a166c2948ceb01022c440978aa9193e0e2a02ec02915b206fc00a8aff005e017455483e70651017600a8aff00ba2c1c02b8acb193e2c441bb8b2504ca0b1202ec02915b206fc02a801515fe00bc2d98c49195a2aa4105827100ba16942948081024e006c02b8acb00522b640df8055041a035a02ec02900c9015e02b805d0a4a019e2cb806681f331fc58340d795b22c8431a8c7080cf005462e8afe80bb00a456c801515fe015c0df802f19d60ccc5888aa9193e2c1c0148ad91a220cf202bc02915b206fc02a801515fe) (q (ReplayFast.packedGroup 6 0x29ca064c0c90a1d02ae07d8147015504f605783671626010c52e8a7316020324505803f0c490186285806102860e7409e41438a1601841ec8371030a062c03a4061873e0ce40c2404b829e29fa021c0430096050a01dcbc701ee00ec368850b152500ee0008bc701ee0f641bf81a50a162a4c49d803b03522aac0d78b0900c22ca4272838f16320f541a083571601018603083370b4209bc10f8af4835f24ec000838d06ce0d745398a5d019238e20d4c93b00020e641c88b0906ae2c041a18e38834b2f1c07b850b16262a4c1dc803a830f03dc36d86d1151502ae0c380ab003906861648d42833f121c2428020830f061c00e419d806a38fa0c9c33909a60e9a0c5c3eb0981061e01c8096830b13c427a841f08d105fe1e68c1c82f3045468c410f8226043a0aac4c702f104f61ec8c1d1b3a0e82087c10f003902b608780ac824b09ec2a1410b87761dfa003c10b04de001a07cc3ef197900de00b803701f2137c01b40f980162a0c42c40e38a1636ea067c083182900de01b80f9002e033c005887f10b204f44108d6108fe1f0417884bb0fe6223c0c18ac907fa2b1a067c0e3002e0c6409280ce825315840bc40cf87be16dc2dc8bd10c0214f45ec81291b32239c4c68dc919e219ec411809b013e11f423c894f02da05ac28384a7087a02e4067813582e205e2094c7c30bea1e52092c319041633fc1ef85b917b2049418d86c9027504966b9880881f321cc01b801710ea17d41ef88190b7214f45e387b711ce026c04f820b01f20f0c42640f987be16e429e898d00de11e417585c110321adc17989a50472150c55e858500b2033c0b881d8806f055400b80f9002e00dc094813505d2210436480bb1bca07546ae85450a92182415b8bd90ada125424984a90a02083c240827f02fd00de00b81e5178e06140c98081030e062c1758e490a1a31341ef882b093e16dc2dc85bb006e14f45ec849b0abe067409281cc83270bac0c986031081064e724850d189a2af44a783df0d1a20cc23e8479091e02dc26385b70142144c0bd418b8786216a0aac87302aa005a0c4c1f703f20b520c3c7f30c061f4a0c2c6030f4105fe26685ad02e500562ec817a801f003c00a417d801e0fa2003c00f000d0016007800482f7003c2c14179801e16aa0b9c00f0b5105c60078514819701ec065415b89763162070c10101c232d20aac603107104fe02e87c282531ffc3e4882281c7005c071807309be038c09487730a1621d449d893d0bea0f7c40c85b70b722f445ec8c4f10c22fb46b9884c8277003c17483df189a16dc2dc860117b2141464e8501094e10f4209847b0b8904a600b8129178e04ec41c863f0f4104ee05d8e1f027d04a600b813b05d204a43b98e210eb904a61748155025220e20aac2e91c4202ec09fcbc5056504ee3ff8e1f103104a61dd851a81c7005c0718129027604f62ef8bc70f8104ee3be800b10b2208443f8d610f820bc43f9888f054e060c5604129802e03e641f8e4910fd038e07180f90efe17d418c875081f3038c17d80f903b608b416080ea81f3005c0718129027617d407c413b85f6305408e8bd1189e21ac09cc6010a0a130c5e8816b01fe0a4c0d58d51048a020a097c2fb0ca104a618c801701f217d409c87c28243085c2dc40e381c6005a07ac23f1349038e07a8bc701c503d609780f50f42253c1ef84c30b6e16e45e8853d02d604a465380ff024104e61dd8dac826b180c2fa87fe825f1d74724877e8253379462788328243008c415411d8b6e03aa07cc8230f9601e44a783df189a130c2db85bb17a2157c0b58c4f01fe204468c82931012067417282a7039e127c28640e381c617d43bf884101eb02ec23040e38ffe392441140d79bca02ec0ea8d5d0986279a069c023185206a2066cd71018b180406240bd80b202f4053c53d014d0316175853b0b6e17cc07e40178c3e03140f28731002e1c4c2488a691ae2181429e860b0a9605b405f80bd014e2f1c37540a7801e0bac4c68159019e00c405340c58e0e005c3898731018335c4059c9fb0c0902865e8860105021602040c2ed047e269404040178142005c38c872505b21cba04ac88f157d005e39780a10e320b9400b8731012a17d438340ad81ce051204ac2fb03b608b4102876d08ee29ea00bc0a10e321bac171820b0c3e025439287f5186e2fa42c582510a7a0c2429f801706010256375820b0c3e177c04a87068143028439740a585fa0062050c0a10e62029426f8724814b024c383831b0be62f645e8808107ae1c7c5f38c4f0db9028637580a10e0e082c30f80958e62003c173831b08fe17cc2fe840b17a2147c052816b02da02540ab40a18416187c049872505ba0c1c2c4858b17a214f40b5816d002e239a04ac0cf0029005e00780171785024e1168ba881130ae46a840818a8a1814282816b098603fc011407789ae008a007c081001e17cc6b98076810b0cec041c0a9015a0072040c321063e0f142db83de80ef1a84005862280e7142c108407185da31ea037c2eb0a1901ae6b985fd0b0e03aa034caeb04f62a92033c1e9064901764c883bb1b55015e163885480ab0a646bd403b8076038c072873680771ea407087648007000c01d405380060312027c00300e500ce0018070804b000c0274021800600ca00ec0250007000c18b800302fa05e4010801d0cbd) (ReplayFast.packedGroup 6 0xacc2dc81070a7a029c04788e682fb137c0be40a185960f742db85b9014214f40f488e682fb1ff42fa883c82ef0ebc1b782cb12be0acc67b848108f6131426480b7025105ce67f879c82e32f9c1e580ef029a0bb417c823f0d9e062467a409d85d20f742dc853d17b226940ac8501047207a415b400785ce326404e81570062001a055c0ab105e02ac3ab8171053620aa0b8c0ab001a17d43fc40ab82e605dc0b8800d129e0f7c055817582ea16da0bbc3bb19be05dc14d803a82ef0f742db8bd112be05ac26180ff004620dc2fa87fa82eb0be400c417382e6137c3ad417384660eec26f817505e61e7c0b980f518d105d628c883d06361ff20b9c3dd0b82148466f88311abe1f3a0b8c7610bea1d1a0b0c7a50bea1e2a0a7c78d0bea1eb20a3c7bb0f221edc18d85af0ef5050e3dd857b10e904f63c787e7034504de37780c10dc904c6377831b0dc904b6006812d018a35c402e8754825b04b41ee8dad189616e4248853d04821b82096cda90db504ae6aa883682370efc1f0411985b607b208bccd71aa103a664a80e8821f35cc25d80e504b1043634885f281fb043435e40fb9b0e092c28181ee81ef03dc07d81c703722d8a07dcb4703822cba07bcb99167606f45ac40f381e603dc0e081cb143d03de5b181bf148903ce5cc8a2d03862d62078c7dd04761f8a074c9cf1b0a0d82003c0dd000d038e60c83cd07820f64015817e81ab0454729406d847e01b2065c0e901e20072064c17502ee1602063c48b0cd502ae3ac84cb0eb9025e0ed876c811b11fc18d8c91033501ee0f0807e80cf08f40b94021895a0b7c2c880a100ce3722001c4d705fa053417a8003047e08a468c806115c2008408b804f14f203cc00e826903c2018a02fc2dd00f60f74063805f03e9021e16d829e80ff0bf463d407b85ba01ec09683050a7604c40eb407b97860b740968137060901c6025801c80cb0f646d0405f82560c8a01cc05f0071018e130819c80870be40384041850e035201dc00d006d000e17e8002807311140be401b8776337a009c0df196900360068c030025003600982ef003600e46a68e45001a00ec04683c106fe2b6c57a8b13038206fc0dc8b1914162b3414b806503fa07ec5808b09163e2974031833f021e0cc201cc00d00360f0401c804315bd00e6006801b07822f1c01c803b00f60f6402084e70286381c03f8a9f1a060db203fc0430231010604b825d03fa2a7c020403b978e00ea03dc56f14cd00e606480ab0f920ee40f9870c803700e400982ef003600e40068adb00f62bd40df8e3880f71bec3788bfd00eb12446254039801a004c01c82ef01161b6c03a8d751c8a28642768ade80eb1bec3e486f080771bec37880cd0dc500e601c80b5001a1b6c1594039801a004c5e3830b05de022c36d800107ba16dc03d807509ae00ec276825d192e31040fb803900fe00a201dc4d7001a1b6c045818715d6280c61d81cb00762c2a03ace4500ea13b412e407b8da60174371407595d6280c56981bf11861bd2026c0b9016e05c201cce451b3e34942f683ed1a71003600980fd062a004c07e82ef001a006e6a68e44801b03f400982ef1a9a004c5e3803900ea0f0407e808d01160eb422c83d900f6013427284eb001a33b41ec81fd03f60e4c10683c906da006c1d5407b827a0f8404385bb0a62169c28e84a109161f4403d80cb06a602d46be400d802600e41e080fd178e01d4046808b075a0034071404d8672051a006c3d90782022c272836303fa07ec6238199009a0f2419c800d0012046c1d540e381ee038a03ac0fd00260bbc6a68e4500720f0404583ad00e9038e07180fb032e01ec4f7414987761cea087c59f0b2e0b4a04bc161012e070472d4097958a06e456a404183ee07ec515839300820f2404b810f183903f60098c0301f901d65a7807481fb03f427683c101160f641d683e10b6e36841e083ad0732310403ac25d19a201d43018cdf0f9d048e09189eb13fa04dc501413d8f1201743a2411995d6280c0df8ad2808b0f4c02240fd8026300c01cc039016a2af2057c2eb0a8a2f4429e8bd90b6e03f2043c7c90e7900e601c867f0232365c043803f015e051208cc149015f03fc2a140398002004c177811907b204f40a1836d1b2e11342348dc50846080c10080af06ba012c01c413d80262f1c045811905de35d4721825d027904660458bc70232050c09e83d906da31042268147988e17ba0a1c3ed0b7d04660458bc707b204f412e8e43188233241b681190bd904f603a860300ba1e0a07dc1f30fb1038e39f874103e501de07f807680eb180c39e406183560464668404587a2091c16a403b988213b42278dfb1991004e28580e3007608a4179837f127a01d41d683c107c216dc0458a0b00c213942758af500262c9c2de8adb19e6113c161826904da067c5f5804480c30f64114806105e6063c243843106b634a203ac03b01c6142c1ec822907be16dc03a84bf00c300cc0c6802106723682024c23f09ae0bf40bc8d2504d601246284045808a0682021c3b900c100ee285803b0782010c5e38b13077202aa064c71d07861bba055c6e907861c5a030c7110f921cb2021c03b0782018401d83d9178e064c05583710746067c1b9804301f60512021c0af00860f22055c0610a1600ec1ec8bc70676000409e80ab00960d7452e80c906ce)))) (q (q (ReplayFast.packedGroup 6 0xdc1d68087015a00140448d730be601940428c14811317d442b4039803600141dc8039011e17d4044408f87861ba2044cda90f7d00e63d48da90e2d006e043801b007200141e081f30112023c1f085bb182a14c404c835f1b4a2c3423f87de8073001401b8069006e00e4047c7e710ad00e61748038811317d438e401b83e6006a03ec07d08b60d4a00dc01b000a0f04044808f15d62b0c0e281b9038e280c5698b0b0aca3774238408f9aa6341c0a5401b800a00dc3bd85b917b2053c6d6801a81131bcc6d4878481030b840c18080810f0f7c04384df000a175c402408787be137c00285b917b217d46b9885081030a6412a407b82be119c06180e7003901be30285450b7201bc1ee4039876a00e2038cbd1019201c203acbd10c0201be117816a80d3175c3bd401b8e3a301c37f4005801a33fc00d8249000a001c1d782e900730b2c240804e803709240028007075e006c01c83dd16d616e42db823f0f22013604480f48073092400280cd000d006e1248005000e008c1d78e5d00ea205200ccc370b1a0462002c00519fe0032002c019000a1b9431f80050032006c1dc870480370bac1ee85b90a7a2f640ab84ff01b212cc3098703014e1aac380401980320f742dc8bd9000a04c417483dd0b7214f45ec850117ae32640f485b7049203744af8c4b0142006a00cc005077217d43964005803201ec1ee85b717a20034002895f02d6130c07f8d190f1e042401b83c100d1001603d8005006e0f742dc8bd900de33c41758413009d001631f801900f60034105837f00ee020417683dd0b722f6429e85b717a200340938cf11b920bac47389a50826027c04d82390072257c625816d02d612d405c800480730f742dc85b703ea0acc26e8581020a0134181401980f60f742e0852114de36b42db8bd1007200dc0a38db905f6006409e403980f600341e080771b5a04f40fa83dd0b722f642db820b05d2327428084b908f6257c03288c3007230645aa407b80f60f6c1dc87928103142c4078af5024a253a03dcda90bea02c203bc4d702f101c60b5800f02d900ae1ec8c1904360f340154067847e077c065805f82a201ea00fc26304bd003600682490156024c00f80250a1624ea00fc24901560034049803b00b20ebc3bd85b717a22dac00f4059801a092405580930a1638b412480ab001a024c285805906fe040c08f8aaa80b300ec006404f87ba16dc5e885b91896257c0b6816b09ba11ac21e84c5070e05ec67b809106a9006e21e8bd919e2129c5ec82eb1b9233c426e8581082611ac033400d80be006c02c84df0019006e02f8059006e006c370875505d218dc0bb401b8036017c02c8037154201c412480ab05f60bd40a6823f15c2013c35580c501a6078426180111b36322a038c2d7021217d43a5405980be006c55082490156082c02c863702761d5202cc05907be16e45ec831b07721d3a02cc3d700b20f7202fc05f053600da02fc01b1542092405583d7077603ac02cc3d9056616dc6d080b506763094000807080370924055801b00b2017c3aa873b0eee12b401080a50edd017e02c801b00ee017c14d87c280bf017c0a1407780b2006c12480ab00ba1e643dd82e9010e135c68c80ff0f120aa4180405980b2006c2fa84df0e99016600d805d0bea137c3c8401b803601643aa873b05d202043b7825b0141016600d8059053604fa02cc01b00ba052466f81f500ee068a00dc01b0bea1cd431682eb0216369c0ac874f006202bc1dc80dd157a01bc6268cbf02d6023c23e846b091e12d402c8134803717d412480ab05f6006c11f8d510239042e175810a8037017400d878e810f017c0d180870f31031611f807f006a09a205fcae1009d02ae04e8007015602fc0624129875e01d2062c0c5019b0be411f8d5101990316062811797a203362db877a818b36e46f286d8817f0a6c00340ab800e027414d858f0eee0dfc062401f9b721daa006c7770e9a0c6c2fe8587003e0f72003c037013a02ac67f800d019a045c094870b0c4e02bc0b6816b017e001c1dc872c825302bc6f241178c061bba066c00d0c06033409b410b9b4e055a055c0ab013a04b41ec800d0c061b6c1ee85b70b722f64000813107ae3054025808306763682003c05d05d60f7405080070b7102ae055811710ea042c31f87c282170b7c67f810b0a35045e055809d09be045c06687b6822f33fc062c01f00e902c61dc87be8157027405884df018a0034055881c818b0034394881d1bca30f40ea82e90a8a0eec15b8bd90eee08e470784fe8163137c04e800d0c06030438140ab8e5213543dd409d81560f7c2dc809d06de15c204ec0230e1a20bc04e84df10522f1c3cd83df0b7214f4473809b00de11e417580ab0b6e2f446dc882705f207940d38116815700ec04ec0230ff2008c34185f50275001e29e8006804702ac058809d0076008c17583af06de1dec06282b31896257c1658cf70b7205d421e84c508da024426e812b08fa04a2011c03b1cba0ebc0fa895f01fe130c0118172813b05fc176809d018a141c282843d05d619c437e88031b4e12341ef8abd0a1a239c4c6817508fa00c406e817d009a055204ec09d077236a4388417f99fe05820bec7fb0e1e358441b40b1815605f40bf82f3007600343bd8c270b7203d4058879e82ff163c01d41078c9a36e2053c3dd03ea) (ReplayFast.packedGroup 6 0x7c10981e3032203dc27383128093012402d4063859a13ec4ca819104d1016e17682fb06260024136812709d2022c0914049805208b406c80b705d201ac60a85010be62f440248c4f023900a61168062801308b40048c951a9e354c683805b024a0c34447802901e60214058807300ba028c07280f8810b34f40798d071aa6353c0c0847f013a037404284bb0d8e03940e58a9a81f3293452581cb13c503ce043847f014100a611680091a0e353c6c280f3010e016c092822d001236141868d531a0e04a407c802881e7281c57781cb162900a66c2892f1a0e354c6a78035014204840798141032a084c01440f9911e341c6a78d8501f203cc096cd61011103e66c2892f111e341c6a98035032a084c0148d61028202e202dc22d00b6018e05b847f0215016e00480cd010608b469e8d071aa6353c6c2803501e60654109805b173a2a741288bc080b724bc18681290052050403d4009830208b417d80090016042c05b847f05d224bc02d808d0a0217ec2b481f103de02640e9806302b9016e005810b045a02dc041847f1b9217ec28e84a30087116c0364009801608b4095842908ee28346c48009165a00d404180510086086c6e2825c80870bec07c812b00b608ac02181b48233046c0058055025a2f1c08c412d83ca08c2095c3eb1ba1041e06682a70105020608e80cd178e02dc25d8d730bf215d40408082807f041c12b807c807b00fc01e815c82532bbc5038133151901ae00584530119013e027806a81e30a8c0434001800203c202bc00100ad04960008210824300043a9411f8002188208ec0010e41046e000871482330004400411780021d7a087c0010d95042e0008732821300043934107800220d2082c0010f6103d6000884681d7000443b40dd8002202a066c0010e35032e00087668193000442740c580021e0205cc0010e7102de00087088167000440940b180022092057c0010e8502ae00087f2814f00043ee40a580021f52050c0010f99027e00087e2813b00043cb409b80021ee2048c0010f79023e00087aa811b0004376408980021e1a043c0010fed020e00086f880ff00043f7407b80021b7a03ac001108501ce00087c480df0004436406d80021caa035c00110a90196000881e80bb000442e40558002015202cc0010f8a0f0c42e40558f460f0c03e404f80020f0c3de404b895a2f44300816b02da141428384c9070e0f1404883bc80770004003871b0cca008e0008022801b00046b9871a800b33fc000800d000a217401d8847020e213c601804e80770004006800510ba0bf401d8c03101611fc174804b0a0100ee000800d00e61c6a006c059001a017403283d7182a252404c80d900760154034c08d055500ee00082e500761f8a032c00105ca204c01dc4bb007501760028c0300190166002800d05f635cc025c5f30c021414261811101fa033a006c001001a01cc0008733178e1c2425d800117e2008e15186f8801b12ec0118bc70002218c084823b1036132c10a800d0fd1008e0028d730be60bf43008505098603f4088808300f500160008005004601f438a800b8002002a011c0050046012a027cd550166202a025c0010096002c0008e5d0e41012e000871b108e02ec284849110b900ee1e384fe80470014011803b02e201b201dc00100361c6a011c00519fe000438d8e1f109d006e00081ac800b2a0c002400d810215cc14240058002001441d8d730be618046aa88350d9e2f1c11840058002001405d82e5178e001c6b985f317a218040b3800d1ae221b2006c2f9000217cc2ff8bd10c0215ac0b780ff056a16140ea8d711049001e0008072800b000417287150e6612ec6ab8d708003006c002800d000e024c000803b0046397403782ad17b2137c3d782eb00ea372201dc007003600140ed809305e6142c49d893d00fd006e01d8059007616d400083dd0b7214f44c6804f0096006c3688dad00ba1d22027c03b0b6a017402784df0ec5013e01d83dd0b720bac1658bd919e2104c0278022807716d40008007029e00ec1d78b6b18061e9a02cc5b507760ebc011803b011236a43a4404b800e08b4177812107b90006034816500d601a402c829b007600dc02580eb000216da025c8510bea2012000c3d907ae0194000833b0096033a035c06b00d32f1c2da808e804700ec00d400780d2008c0038087022e3792043c08700d2001c72e8723047e1dec2db85c11aa2148417c8c370e51021e03480070252008a034c09b010e01a404e803b0036027c3b0409d875e0dbc4af82b3189633dc26480b70779021e04d8069014200ec01b801b07be16e429e80a502c2027416c80a705e20f5c626848b157a02d41ec8d970002012c04340a7813a01ac3ad40a5803602746538da90e8d028604d809d05ca143403ac3df08fa16dc03a804e8137180c034c09b00d200ec00d86d5013f01ac04e406980d2027204dc09b0e3a35c43058587013e00ec00d871702361b5a04fc5d30c15026e034803b00361f2403586e0811f006c00287490bea1da2044c00d0dad021e0418162810b0b8c087407d813a20b202cc12700b1001e124800680470924011404985fa04e2001c0030091006e00d85b5000a203437f83df129e16dc2dd85a70f8e01f45e8816b065a0e24032880880fb201c1dc807c8073060c22d8ac48037006c1dc8039075e)) (q (ReplayFast.packedGroup 6 0x2412480070016003c006c3c30011002e178801c8013002c00680c90002032c01280dd002a358400482f1002e007c6ba85f301ea230c56e400d987e0492000c0070002049c00c800d001600540198aa68033001c00b86ce8003001c00581270032005472480010016049c097802e802f2f1c00b401d982a328c2c980a901a2183400e81130009005e6508000801b003c06f800c801f005c007808e802f0024541809a8013002400b80010046023c04482a715b9005e00a8e490005002605c8025013a02240018017001208c200bc025013a0224011808f030612ec00b4019803202e41e180ca803300a407a80e1011d005e55f8d4f1a0e34f42bb8a2903962e12009c153002635840904013800602e472485df022d00460088017002600645bd401b815e032c09080e9099d0016002803680232ddc5be801116fd005e5ba801716e500661a58030802f0d140184013868200c2008c33f0061003e0058002801b002c00a802b001600340a9800f007e01f2007c00b003500360058a050191000e0098109000612cc71d85ff0a42004c61b810880070084013800d005a08fc00782f5008e09a40c08003023625740098109003202da001c00d005a003c17a823f04d200d403d805f00060bf40088017055e06ac1d9836f01fe0a2c61d4013805a0be400680130076009401c8015006e124453480ff14c500ee00980b70182005201cc07b001e040c1bf800d005a0bd40b581d10a8a152c2618bd90c16034c6b784b3002a00346b88c9d0236024c05b402d801e00b4009801501822f1c05b402d801e003467f802c804f003c67f800d801a00ec084400d801e009c1788d75000200340868014806301b4018803900da002c02b82f1178e019400a8e49000202540c1807e8073001c03640318016013a013c081001d00965e3800f00722f1c01e8031004a0bec0ed802700820bbc72e803f044a00dc14c823b18320f0402283d904a501062ef810480632f1c0128055178e00c4007403f8bbe023a01ecbc7001e0bbc6ba8039802a00ce7248000804f2f1c044800f004e00c67248014804f177c0524025978e008e005800e80432f1c007c00f011a009c08d80130212008c01280b71966012c010803700ee0472012c1090062142c49d8025023a0a7404140318a162bd2011c10905d60334011853f18ce07742c4803101b601c2011c0cd00460422009c11b00020bec5d4830f057a286c006400f811a01ec17580130212279414f80cd001e0472009c013019a009c08d80011751009e08f810b0182009a009c013194e2f5407f81010a7600dc08e860105f2135c14882bb1aea000428384910029003e0078c670552020a016c109023a00b403d4015802a042c003810b00ea000417d865100e6002c01c40158216002c02c805d05ca00540378bc7056202c200ac033002a03ac02e8d730bfe14840788b5680730f0c02e401585f200cc02e810b002a01cc3678bc7000202c417080d6802b042c17c803300ba043c00a8075000215042ef853b1b3202c200ac2e31bca02ec06b85451c9e2f6424984951b9233c42098cc3096e0052019c00b021500a61e18029017100be01f81168057358406e402984ae0412013c4911ae229a472780bd0c09003e11f8589009a162a000c119045a003c000802700120484014802b01ba12ec0028037005e02cc14c86a31ac900be14780d5007a1442015c22d001202741e180dc8053002c00740098016002402e847f003e17ec28e8c0f00ad002600580270012060c5608299005200ac1e180728057009c005800903062b0414c822d005211fc6b08ac7025602446e28038805300a401580c4805300a450e80688057032c23f8c150132066c2b485fb1ae500a600283d7006e25240738061019d009e0048125061a01e409280291116009a014c1270115009e093888d192e17bc4fe84ed183e00bc02089f0803f0c6c02e40018232003c1168087014211fc1748001015e3584044800b014e12ec17d84fd0be62f446278969013e02ac0308d51048a033a000c119001e000400580a6800308b405082e9010e11fc092830d05f6092400f8027013e000472e80ab07820f640ad85f30cd62f443008581091614140e984c304f601141d0816f18322fea00fc22d0142021c00f809f004f009c05580050259009e03080d5022a0f046c88144803f08ec1108d7b0d460222007c119001200a400f822d016e0ba4019808300a200ac0068119003e0024041802900a208b405b82e9006600ac066818301f6074c083807b05f617cc2fd85fd17a218042b4851f0a0a141c0cd84c30916026407e811101860074021821b02d6003c04680ed02b9003e013811f14d6003c06d898c808708ac5b682928067020c17d811d054201ec28085f317a218046aa80170cd61414245827b04ea05a42c080b503a6038c115402b85f60bb411f80bf04d1007e0148009045a02dc041801f019a060c59d812b0106042c6e280431671007e17682fb062608b405b82e90012007c13684b305f6020c014805105da0a9456b8cf5009201ec27e85f317a2180408e8d5509d212fc00b8145006603fc0158bfb02d1007e024807b045a002401482ed00c602dc08582fb01de019c04682e7003e12c460385f30c0204746aa801707b2014c0638242803f0bb411680090052018c041805105f6) (q (ReplayFast.packedGroup 1 0xf5c6b985f30c0235c408b82fb012e006a005c001000e004c00a4005801a002c0038125001e005c00283c1015a3054067833b074e13841ad80108017) (ReplayFast.packedGroup 0 0x3000e00241248001002a0014005800f002e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19836 : (runProg 6 (evenMask 217) (s19836,get4 s19836 0) p19836).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1.H4 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h15 h16 h24 h42 h62 h63 h64 h80 h84 h92 h102 h103 h104 h106 h124 h126
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u29 := Z1466
  have u93 := Z1467
  have u31 := (R u63 (R u29 (R u15 Z1569 15) 29) 63)
  have u38 := (R u102 Z1924 102)
  have u39 := (R u103 Z1977 103)
  have u40 := (R u104 Z2030 104)
  have u100 := (R u104 (R u103 (R u102 Z2057 102) 103) 104)
  have u112 := (R u104 (R u103 (R u102 Z2058 102) 103) 104)
  have u120 := (R u104 (R u103 (R u102 Z2059 102) 103) 104)
  have u72 := (R u104 (R u103 (R u102 Z2060 102) 103) 104)
  have u45 := Z2295
  have u109 := Z2296
  have u46 := (R u62 (R u45 (R u42 Z2335 42) 45) 62)
  have u47 := (R u63 (R u45 (R u15 Z2398 15) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u127 := (R u63 Z3211 63)
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have u101 := (R u109 (R u103 (R u102 Z1899 102) 103) 109)
  have good : Claims4 f s19836 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5426 u112 112),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1143,(R (R Z6784 u16 16) u80 80),Z1143,Z1143⟩,(R u113 Z2517 113),Z3880⟩,⟨⟨Z165,Z5956,Z165,Z165⟩,⟨Z1376,(R Z7169 u64 64),Z1376,Z1376⟩,(R u62 Z2752 62),(R Z4354 u120 120)⟩,⟨⟨(R u15 Z518 15),Z6244,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R (R (R Z1627 u16 16) u24 24) u31 31),(R (R (R Z7452 u16 16) u64 64) u80 80),(R (R (R Z1627 u16 16) u24 24) u31 31),(R (R (R Z1627 u16 16) u24 24) u31 31)⟩,(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),(R Z4801 u72 72)⟩,⟨⟨Z883,(R Z6472 u24 24),Z883,Z883⟩,⟨Z2197,(R Z7670 u24 24),Z2197,Z2197⟩,Z3589,(R (R Z5047 u112 112) u120 120)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5494 u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1186,Z6815,Z1186,Z1186⟩,(R u113 Z2551 113),(R (R Z4029 u72 72) u112 112)⟩,⟨⟨Z259,Z5996,Z259,Z259⟩,⟨Z1421,(R (R (R Z7296 u16 16) u80 80) u92 92),Z1421,Z1421⟩,(R (R (R Z2865 u24 24) u40 40) u64 64),(R Z4451 u112 112)⟩,⟨⟨Z562,(R (R (R Z6306 u16 16) u80 80) u92 92),Z562,Z562⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z7484 u16 16) u80 80),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,Z3339,(R (R Z4844 u72 72) u112 112)⟩,⟨⟨Z957,Z6536,Z957,Z957⟩,⟨Z2236,(R (R Z7731 u64 64) u92 92),Z2236,Z2236⟩,Z3647,Z5109⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5573 u120 120),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u93 Z1286 93),Z6863,(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R u49 Z2588 49),Z4138⟩,⟨⟨(R Z323 u39 39),Z6074,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u93 Z1488 93),(R (R (R Z7400 u16 16) u80 80) u92 92),(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R (R Z2997 u106 106) u126 126),(R Z4568 u100 100)⟩,⟨⟨(R (R Z612 u80 80) u92 92),Z6352,(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨Z1821,Z7536,Z1821,Z1821⟩,Z3458,(R (R Z4942 u84 84) u100 100)⟩,⟨⟨Z998,Z6630,Z998,Z998⟩,⟨(R u124 Z2278 124),(R Z7847 u64 64),(R u124 Z2278 124),(R u124 Z2278 124)⟩,Z3764,(R Z5178 u112 112)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z5657,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1350,(R Z7000 u64 64),Z1350,Z1350⟩,Z2651,(R Z4272 u84 84)⟩,⟨⟨(R u42 Z472 42),Z6180,(R u42 Z472 42),(R u42 Z472 42)⟩,⟨(R u29 Z1505 29),(R (R (R Z7428 u16 16) u24 24) u80 80),(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u124 Z3083 124),(R (R Z4747 u72 72) u120 120)⟩,⟨⟨(R Z720 u80 80),(R Z6408 u92 92),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u102 (R Z1975 u101 101) 102),(R Z7617 u64 64),(R u102 (R Z1975 u101 101) 102),(R u102 (R Z1975 u101 101) 102)⟩,Z3521,(R Z4975 u120 120)⟩,⟨⟨(R u93 Z1082 93),Z6704,(R u93 Z1082 93),(R u93 Z1082 93)⟩,(R (R (R (R Z2461 u16 16) u40 40) u46 46) u64 64),Z3829,(R (R Z5353 u84 84) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5437,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1147,(R (R Z6791 u16 16) u80 80),Z1147,Z1147⟩,Z2522,Z3884⟩,⟨⟨(R (R Z191 u84 84) u100 100),Z5968,(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,⟨Z1403,(R (R Z7192 u16 16) u80 80),Z1403,Z1403⟩,(R (R Z2782 u120 120) u126 126),Z4378⟩,⟨⟨(R u15 Z531 15),Z6260,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R (R (R (R Z1631 u16 16) u24 24) u31 31) u64 64),(R (R (R Z7460 u16 16) u64 64) u80 80),(R (R (R (R Z1631 u16 16) u24 24) u31 31) u64 64),(R (R (R (R Z1631 u16 16) u24 24) u31 31) u64 64)⟩,(R u63 (R (R (R Z3237 u31 31) u47 47) u61 61) 63),(R (R Z4808 u72 72) u112 112)⟩,⟨⟨Z907,(R Z6496 u92 92),Z907,Z907⟩,⟨Z2209,(R (R Z7681 u24 24) u64 64),Z2209,Z2209⟩,Z3614,(R (R Z5084 u84 84) u120 120)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5510,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1198,(R Z6826 u24 24),Z1198,Z1198⟩,(R u113 Z2555 113),(R (R Z4034 u72 72) u120 120)⟩,⟨⟨(R u102 Z282 102),Z6008,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1430,(R (R Z7305 u16 16) u80 80),Z1430,Z1430⟩,(R u49 Z2908 49),Z4472⟩,⟨⟨Z567,(R (R Z6324 u16 16) u80 80),Z567,Z567⟩,⟨(R Z1735 u38 38),(R (R (R Z7488 u16 16) u64 64) u80 80),(R Z1735 u38 38),(R Z1735 u38 38)⟩,Z3359,(R (R Z4855 u72 72) u120 120)⟩,⟨⟨Z962,Z6552,Z962,Z962⟩,⟨Z2240,Z7748,Z2240,Z2240⟩,Z3663,(R Z5117 u100 100)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5594 u120 120),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1307,(R Z6882 u64 64),Z1307,Z1307⟩,(R u113 Z2602 113),Z4166⟩,⟨⟨Z354,Z6108,Z354,Z354⟩,⟨(R u93 Z1493 93),(R (R Z7408 u16 16) u80 80),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u63 Z3016 63),(R Z4677 u120 120)⟩,⟨⟨(R (R Z616 u80 80) u92 92),Z6366,(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨Z1828,(R Z7560 u64 64),Z1828,Z1828⟩,Z3464,Z4953⟩,⟨⟨Z1005,Z6644,Z1005,Z1005⟩,(R u109 Z2314 109),Z3771,(R (R Z5317 u84 84) u100 100)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5668 u100 100) u120 120),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1355 u92 92),Z7062,(R Z1355 u92 92),(R Z1355 u92 92)⟩,(R (R (R Z2677 u84 84) u100 100) u120 120),(R (R Z4294 u84 84) u112 112)⟩,⟨⟨Z488,(R Z6192 u92 92),Z488,Z488⟩,⟨(R u62 (R u29 Z1509 29) 62),(R (R (R (R Z7433 u16 16) u24 24) u64 64) u80 80),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,(R u124 Z3090 124),(R (R Z4758 u72 72) u100 100)⟩,⟨⟨(R (R (R u15 (R Z746 u13 13) 15) u16 16) u47 47),Z6426,(R (R (R u15 (R Z746 u13 13) 15) u16 16) u47 47),(R (R (R u15 (R Z746 u13 13) 15) u16 16) u47 47)⟩,⟨(R u104 (R u103 Z2012 103) 104),(R Z7631 u64 64),(R u104 (R u103 Z2012 103) 104),(R u104 (R u103 Z2012 103) 104)⟩,Z3531,(R Z4987 u120 120)⟩,⟨⟨Z1105,(R Z6747 u64 64),Z1105,Z1105⟩,(R u49 Z2505 49),Z3855,(R (R Z5368 u84 84) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5448,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1172 u24 24) u31 31),Z6800,(R (R Z1172 u24 24) u31 31),(R (R Z1172 u24 24) u31 31)⟩,(R u49 Z2526 49),(R (R Z3986 u72 72) u84 84)⟩,⟨⟨(R u1 Z207 1),Z5976,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R Z1409 u92 92),(R (R Z7200 u16 16) u80 80),(R Z1409 u92 92),(R Z1409 u92 92)⟩,(R u63 Z2796 63),(R Z4404 u112 112)⟩,⟨⟨Z546,Z6284,Z546,Z546⟩,⟨(R Z1654 u92 92),(R (R Z7472 u16 16) u80 80),(R Z1654 u92 92),(R Z1654 u92 92)⟩,Z3321,(R (R Z4816 u72 72) u100 100)⟩,⟨⟨Z929,(R Z6510 u92 92),Z929,Z929⟩,⟨Z2219,(R Z7694 u92 92),Z2219,Z2219⟩,Z3619,Z5091⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5521,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R (R Z1250 u72 72) u84 84) u120 120),Z6839,(R (R (R Z1250 u72 72) u84 84) u120 120),(R (R (R Z1250 u72 72) u84 84) u120 120)⟩,Z2574,Z4074⟩,⟨⟨(R u102 Z293 102),Z6024,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R Z1439 u60 60),(R Z7341 u24 24),(R Z1439 u60 60),(R Z1439 u60 60)⟩,Z2942,(R Z4495 u112 112)⟩,⟨⟨Z575,(R (R Z6332 u16 16) u80 80),Z575,Z575⟩,⟨(R Z1787 u39 39),(R Z7500 u64 64),(R Z1787 u39 39),(R Z1787 u39 39)⟩,Z3395,(R (R Z4890 u72 72) u120 120)⟩,⟨⟨(R Z984 u84 84),(R Z6568 u64 64),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u42 Z2244 42),(R Z7767 u64 64),(R u42 Z2244 42),(R u42 Z2244 42)⟩,Z3733,(R Z5133 u112 112)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z5604 u120 120),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1323,(R (R Z6933 u16 16) u80 80),Z1323,Z1323⟩,(R u113 Z2614 113),(R Z4176 u120 120)⟩,⟨⟨(R u65 Z434 65),(R Z6128 u92 92),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1497 93),(R (R (R Z7412 u16 16) u80 80) u92 92),(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u124 Z3029 124),(R Z4733 u72 72)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z6384,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1838,(R Z7576 u24 24),Z1838,Z1838⟩,Z3493,Z4960⟩,⟨⟨(R Z1015 u24 24),Z6660,(R Z1015 u24 24),(R Z1015 u24 24)⟩,(R u109 Z2323 109),Z3794,(R (R Z5330 u84 84) u100 100)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5713 u100 100) u120 120),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1360,(R (R Z7080 u16 16) u80 80),Z1360,Z1360⟩,(R u49 Z2693 49),Z4313⟩,⟨⟨Z499,Z6212,Z499,Z499⟩,⟨(R u93 Z1529 93),(R (R (R Z7441 u16 16) u80 80) u92 92),(R u93 Z1529 93),(R u93 Z1529 93)⟩,(R u124 (R Z3101 u92 92) 124),(R (R Z4785 u72 72) u84 84)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z6436,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u109 Z2121 109),(R (R (R Z7642 u24 24) u64 64) u92 92),(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z3559,(R Z5002 u100 100)⟩,⟨⟨(R Z1118 u24 24),(R (R Z6764 u16 16) u80 80),(R Z1118 u24 24),(R Z1118 u24 24)⟩,(R u113 Z2509 113),Z3868,(R (R (R Z5378 u84 84) u100 100) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5458,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1179,(R Z6806 u24 24),Z1179,Z1179⟩,(R u49 Z2531 49),(R Z3998 u72 72)⟩,⟨⟨Z247,(R Z5986 u92 92),Z247,Z247⟩,⟨Z1415,(R Z7277 u64 64),Z1415,Z1415⟩,(R u103 Z2829 103),Z4426⟩,⟨⟨Z558,(R (R Z6298 u16 16) u80 80),Z558,Z558⟩,⟨(R (R Z1658 u80 80) u92 92),(R (R (R Z7478 u16 16) u64 64) u80 80),(R (R Z1658 u80 80) u92 92),(R (R Z1658 u80 80) u92 92)⟩,Z3331,(R Z4832 u72 72)⟩,⟨⟨(R Z933 u84 84),(R Z6520 u92 92),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z2224,(R Z7718 u92 92),Z2224,Z2224⟩,Z3639,(R Z5098 u120 120)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5536,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1254,Z6849,Z1254,Z1254⟩,(R u49 Z2578 49),(R Z4126 u84 84)⟩,⟨⟨(R u15 Z305 15),(R (R Z6044 u16 16) u80 80),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u93 Z1484 93),(R Z7382 u64 64),(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u62 (R u42 Z2963 42) 62),Z4532⟩,⟨⟨Z585,(R (R Z6344 u16 16) u80 80),Z585,Z585⟩,⟨(R u103 Z1808 103),(R Z7516 u92 92),(R u103 Z1808 103),(R u103 Z1808 103)⟩,Z3430,(R Z4916 u112 112)⟩,⟨⟨Z991,Z6584,Z991,Z991⟩,⟨(R u42 Z2253 42),(R Z7795 u64 64),(R u42 Z2253 42),(R u42 Z2253 42)⟩,Z3759,(R Z5143 u112 112)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z5638 u112 112),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1333,(R (R Z6943 u16 16) u80 80),Z1333,Z1333⟩,Z2628,(R Z4262 u84 84)⟩,⟨⟨Z459,Z6146,Z459,Z459⟩,⟨(R u29 Z1501 29),(R (R Z7421 u16 16) u80 80),(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R Z3051 u127 127),(R Z4739 u72 72)⟩,⟨⟨(R (R (R Z695 u13 13) u16 16) u46 46),Z6396,(R (R (R Z695 u13 13) u16 16) u46 46),(R (R (R Z695 u13 13) u16 16) u46 46)⟩,⟨(R u104 (R u102 Z1962 102) 104),(R Z7583 u92 92),(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,Z3503,Z4967⟩,⟨⟨Z1065,(R Z6688 u64 64),Z1065,Z1065⟩,(R u109 (R u103 Z2419 103) 109),Z3813,(R (R Z5342 u84 84) u100 100)⟩⟩,⟨⟨⟨Z158,(R (R Z5774 u100 100) u112 112),Z158,Z158⟩,⟨Z1369,(R Z7116 u24 24),Z1369,Z1369⟩,(R u62 Z2736 62),Z4326⟩,⟨⟨(R Z509 u106 106),Z6228,(R Z509 u106 106),(R Z509 u106 106)⟩,⟨(R u93 Z1580 93),(R (R Z7446 u16 16) u80 80),(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u109 (R u93 Z3150 93) 109),(R (R (R Z4794 u72 72) u84 84) u112 112)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z6452 u24 24) u92 92),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u42 Z2151 42),(R (R Z7651 u24 24) u64 64),(R u42 Z2151 42),(R u42 Z2151 42)⟩,Z3575,(R (R Z5016 u100 100) u112 112)⟩,⟨⟨Z1132,(R (R Z6780 u16 16) u80 80),Z1132,Z1132⟩,(R u113 Z2513 113),Z3876,Z5418⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5427 u120 120),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1144,(R (R Z6786 u16 16) u80 80),Z1144,Z1144⟩,(R u113 Z2518 113),Z3881⟩,⟨⟨(R (R Z188 u72 72) u84 84),Z5960,(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,⟨Z1380,(R (R Z7189 u16 16) u80 80),Z1380,Z1380⟩,(R Z2757 u38 38),Z4369⟩,⟨⟨(R u15 Z519 15),(R Z6248 u24 24),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R (R (R Z1628 u24 24) u31 31) u64 64),(R (R Z7454 u16 16) u80 80),(R (R (R Z1628 u24 24) u31 31) u64 64),(R (R (R Z1628 u24 24) u31 31) u64 64)⟩,(R u62 (R (R Z3183 u46 46) u61 61) 62),(R Z4802 u72 72)⟩,⟨⟨Z894,(R Z6484 u24 24),Z894,Z894⟩,⟨Z2198,(R (R Z7672 u24 24) u64 64),Z2198,Z2198⟩,Z3591,(R Z5074 u84 84)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5495 u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1193,(R Z6817 u64 64),Z1193,Z1193⟩,(R u113 Z2552 113),(R (R Z4031 u72 72) u112 112)⟩,⟨⟨Z261,Z6002,Z261,Z261⟩,⟨Z1424,(R (R Z7298 u16 16) u80 80),Z1424,Z1424⟩,(R (R (R Z2866 u24 24) u40 40) u64 64),(R Z4452 u112 112)⟩,⟨⟨(R Z563 u79 79),(R (R (R Z6308 u16 16) u80 80) u92 92),(R Z563 u79 79),(R Z563 u79 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z7485 u16 16) u64 64) u80 80),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,Z3351,(R (R Z4845 u72 72) u120 120)⟩,⟨⟨Z958,Z6544,Z958,Z958⟩,⟨Z2237,Z7734,Z2237,Z2237⟩,Z3649,(R Z5110 u112 112)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5577 u112 112) u120 120),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u93 Z1287 93),(R Z6868 u64 64),(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R u49 Z2589 49),Z4142⟩,⟨⟨(R u103 Z342 103),Z6076,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u93 Z1489 93),(R (R Z7404 u16 16) u80 80),(R u93 Z1489 93),(R u93 Z1489 93)⟩,Z2999,(R (R Z4572 u100 100) u112 112)⟩,⟨⟨(R Z613 u80 80),(R Z6358 u92 92),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1822,(R Z7538 u64 64),Z1822,Z1822⟩,Z3460,(R (R Z4947 u84 84) u112 112)⟩,⟨⟨Z999,Z6632,Z999,Z999⟩,(R (R (R Z2290 u100 100) u106 106) u112 112),Z3765,(R Z5179 u120 120)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z5658 u112 112),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1352,(R (R Z7053 u16 16) u80 80),Z1352,Z1352⟩,(R Z2652 u60 60),(R (R Z4273 u84 84) u100 100)⟩,⟨⟨(R u42 Z475 42),Z6184,(R u42 Z475 42),(R u42 Z475 42)⟩,⟨(R u29 Z1506 29),(R (R (R Z7429 u16 16) u24 24) u80 80),(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u124 Z3084 124),(R (R Z4752 u72 72) u84 84)⟩,⟨⟨(R Z721 u80 80),Z6412,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u104 (R u103 Z2008 103) 104),Z7618,(R u104 (R u103 Z2008 103) 104),(R u104 (R u103 Z2008 103) 104)⟩,Z3524,Z4980⟩,⟨⟨(R u93 Z1083 93),Z6714,(R u93 Z1083 93),(R u93 Z1083 93)⟩,(R u49 Z2490 49),Z3830,(R (R Z5358 u84 84) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5438 u112 112),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1148,(R (R (R Z6792 u16 16) u64 64) u80 80),Z1148,Z1148⟩,(R u49 Z2523 49),Z3885⟩,⟨⟨(R (R (R Z192 u72 72) u84 84) u100 100),(R (R Z5970 u16 16) u80 80),(R (R (R Z192 u72 72) u84 84) u100 100),(R (R (R Z192 u72 72) u84 84) u100 100)⟩,⟨Z1406,(R (R Z7195 u16 16) u80 80),Z1406,Z1406⟩,Z2787,(R Z4384 u100 100)⟩,⟨⟨Z536,Z6268,Z536,Z536⟩,⟨Z1641,(R (R Z7468 u16 16) u80 80),Z1641,Z1641⟩,(R (R (R (R Z3314 u112 112) u120 120) u126 126) u127 127),(R (R Z4809 u72 72) u120 120)⟩,⟨⟨Z908,(R Z6500 u92 92),Z908,Z908⟩,⟨(R Z2212 u47 47),(R Z7682 u24 24),(R Z2212 u47 47),(R Z2212 u47 47)⟩,Z3615,Z5088⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5515,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1200,(R Z6833 u92 92),Z1200,Z1200⟩,(R u113 Z2556 113),Z4050⟩,⟨⟨(R u102 Z283 102),Z6012,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨(R Z1435 u60 60),(R (R (R Z7306 u16 16) u64 64) u80 80),(R Z1435 u60 60),(R Z1435 u60 60)⟩,(R u113 Z2921 113),(R Z4476 u100 100)⟩,⟨⟨Z568,(R (R Z6326 u16 16) u80 80),Z568,Z568⟩,⟨(R (R Z1762 u100 100) u106 106),(R Z7490 u92 92),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,Z3372,(R (R (R Z4863 u72 72) u100 100) u112 112)⟩,⟨⟨Z979,Z6556,Z979,Z979⟩,⟨Z2241,(R Z7753 u64 64),Z2241,Z2241⟩,Z3665,(R Z5122 u112 112)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5598 u100 100),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1311,(R Z6906 u92 92),Z1311,Z1311⟩,(R u113 Z2603 113),(R Z4170 u112 112)⟩,⟨⟨(R (R (R Z378 u16 16) u24 24) u40 40),(R (R Z6110 u16 16) u80 80),(R (R (R Z378 u16 16) u24 24) u40 40),(R (R (R Z378 u16 16) u24 24) u40 40)⟩,⟨(R u93 Z1494 93),(R (R Z7409 u16 16) u80 80),(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u63 Z3018 63),(R (R Z4693 u112 112) u120 120)⟩,⟨⟨(R (R Z617 u80 80) u92 92),Z6368,(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨Z1832,(R Z7565 u64 64),Z1832,Z1832⟩,Z3465,Z4954⟩,⟨⟨Z1009,Z6648,Z1009,Z1009⟩,(R u109 Z2316 109),Z3773,(R Z5321 u84 84)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5694 u120 120),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1356 u92 92),(R (R Z7068 u16 16) u80 80),(R Z1356 u92 92),(R Z1356 u92 92)⟩,(R u49 Z2682 49),(R (R Z4296 u84 84) u112 112)⟩,⟨⟨Z491,Z6196,Z491,Z491⟩,⟨(R u62 (R u29 Z1510 29) 62),(R (R (R Z7437 u16 16) u80 80) u92 92),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,(R u124 Z3092 124),(R Z4762 u72 72)⟩,⟨⟨(R (R (R (R u15 (R Z747 u13 13) 15) u16 16) u31 31) u47 47),Z6428,(R (R (R (R u15 (R Z747 u13 13) 15) u16 16) u31 31) u47 47),(R (R (R (R u15 (R Z747 u13 13) 15) u16 16) u31 31) u47 47)⟩,⟨(R u104 (R u103 Z2013 103) 104),(R (R Z7637 u24 24) u92 92),(R u104 (R u103 Z2013 103) 104),(R u104 (R u103 Z2013 103) 104)⟩,Z3536,Z4991⟩,⟨⟨Z1114,(R (R Z6749 u16 16) u80 80),Z1114,Z1114⟩,(R u113 Z2506 113),Z3857,(R (R Z5369 u84 84) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5449 u112 112),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1175,Z6802,Z1175,Z1175⟩,(R u49 Z2527 49),(R Z3989 u72 72)⟩,⟨⟨(R u65 Z221 65),Z5978,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1410 u92 92),(R (R (R Z7201 u16 16) u64 64) u80 80),(R Z1410 u92 92),(R Z1410 u92 92)⟩,(R u63 Z2802 63),(R Z4406 u120 120)⟩,⟨⟨Z547,(R Z6292 u64 64),Z547,Z547⟩,⟨(R (R Z1655 u80 80) u92 92),(R (R (R Z7473 u16 16) u64 64) u80 80),(R (R Z1655 u80 80) u92 92),(R (R Z1655 u80 80) u92 92)⟩,Z3323,(R Z4820 u72 72)⟩,⟨⟨(R Z930 u84 84),(R Z6512 u92 92),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z2220,(R (R Z7696 u64 64) u92 92),Z2220,Z2220⟩,Z3620,(R Z5092 u100 100)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5526,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1251 u72 72) u120 120),Z6841,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,Z2575,Z4080⟩,⟨⟨(R Z294 u72 72),(R Z6028 u64 64),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u29 Z1470 29),(R (R Z7342 u24 24) u64 64),(R u29 Z1470 29),(R u29 Z1470 29)⟩,Z2946,(R Z4498 u120 120)⟩,⟨⟨Z579,(R (R Z6336 u16 16) u80 80),Z579,Z579⟩,⟨(R Z1788 u39 39),(R (R Z7501 u24 24) u92 92),(R Z1788 u39 39),(R Z1788 u39 39)⟩,Z3422,(R (R (R Z4894 u72 72) u112 112) u120 120)⟩,⟨⟨(R Z985 u84 84),Z6576,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u42 Z2246 42),Z7776,(R u42 Z2246 42),(R u42 Z2246 42)⟩,Z3735,(R Z5134 u120 120)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z5611 u100 100),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1327,(R (R (R Z6934 u16 16) u24 24) u80 80),Z1327,Z1327⟩,(R u113 Z2615 113),(R Z4254 u84 84)⟩,⟨⟨(R u65 Z441 65),Z6132,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1498 93),(R (R Z7416 u16 16) u80 80),(R u93 Z1498 93),(R u93 Z1498 93)⟩,(R u124 Z3033 124),(R (R Z4735 u72 72) u84 84)⟩,⟨⟨Z671,Z6386,Z671,Z671⟩,⟨(R Z1843 u40 40),(R (R Z7577 u24 24) u64 64),(R Z1843 u40 40),(R Z1843 u40 40)⟩,Z3495,(R Z4961 u112 112)⟩,⟨⟨Z1042,Z6664,Z1042,Z1042⟩,(R u109 Z2324 109),Z3797,(R Z5334 u84 84)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z5738 u112 112),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1362,(R (R (R Z7081 u16 16) u64 64) u80 80),Z1362,Z1362⟩,(R u113 Z2708 113),Z4314⟩,⟨⟨Z502,Z6216,Z502,Z502⟩,⟨(R u93 Z1531 93),(R (R (R Z7442 u16 16) u80 80) u92 92),(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u124 (R Z3102 u92 92) 124),(R (R Z4786 u72 72) u84 84)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z6440,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u109 Z2122 109),(R Z7643 u24 24),(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3563,Z5006⟩,⟨⟨(R Z1119 u24 24),(R Z6768 u92 92),(R Z1119 u24 24),(R Z1119 u24 24)⟩,(R u113 Z2510 113),Z3873,(R (R Z5403 u84 84) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5459 u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1180,(R Z6807 u92 92),Z1180,Z1180⟩,(R u49 Z2532 49),(R Z4002 u72 72)⟩,⟨⟨Z249,(R Z5988 u92 92),Z249,Z249⟩,⟨Z1416,Z7280,Z1416,Z1416⟩,(R u103 Z2832 103),(R Z4432 u100 100)⟩,⟨⟨(R Z559 u79 79),(R (R Z6300 u16 16) u80 80),(R Z559 u79 79),(R Z559 u79 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z7480 u16 16) u80 80),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z3333,(R (R Z4833 u72 72) u112 112)⟩,⟨⟨Z934,(R Z6524 u92 92),Z934,Z934⟩,⟨Z2225,(R (R Z7722 u64 64) u92 92),Z2225,Z2225⟩,Z3641,Z5102⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5537 u112 112),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u29 Z1255 29),Z6850,(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R u49 Z2579 49),Z4130⟩,⟨⟨(R u15 Z308 15),(R Z6060 u92 92),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u93 Z1485 93),(R Z7391 u64 64),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u62 (R u42 Z2965 42) 62),(R Z4534 u112 112)⟩,⟨⟨Z593,(R (R (R Z6346 u16 16) u64 64) u80 80),Z593,Z593⟩,⟨(R u103 Z1809 103),(R Z7517 u92 92),(R u103 Z1809 103),(R u103 Z1809 103)⟩,Z3451,(R Z4917 u120 120)⟩,⟨⟨Z992,Z6588,Z992,Z992⟩,⟨(R u42 Z2255 42),(R Z7826 u64 64),(R u42 Z2255 42),(R u42 Z2255 42)⟩,Z3761,(R Z5144 u120 120)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z5639 u120 120),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1341,(R (R Z6944 u16 16) u80 80),Z1341,Z1341⟩,Z2647,(R Z4263 u84 84)⟩,⟨⟨Z465,(R Z6168 u64 64),Z465,Z465⟩,⟨(R u29 Z1502 29),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u124 Z3079 124),(R (R Z4741 u72 72) u100 100)⟩,⟨⟨Z714,(R Z6400 u64 64),Z714,Z714⟩,⟨(R u104 (R u102 Z1963 102) 104),(R (R Z7587 u64 64) u92 92),(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,Z3505,Z4968⟩,⟨⟨(R u93 Z1070 93),Z6692,(R u93 Z1070 93),(R u93 Z1070 93)⟩,(R (R (R (R Z2456 u40 40) u46 46) u47 47) u64 64),Z3820,(R Z5346 u84 84)⟩⟩,⟨⟨⟨Z159,(R (R Z5775 u100 100) u120 120),Z159,Z159⟩,⟨Z1370,(R (R Z7127 u64 64) u92 92),Z1370,Z1370⟩,(R u62 Z2743 62),Z4345⟩,⟨⟨(R Z510 u106 106),(R Z6232 u64 64),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R u93 Z1581 93),(R (R Z7447 u16 16) u80 80),(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u109 (R u93 Z3151 93) 109),(R (R (R Z4795 u72 72) u84 84) u120 120)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z6456 u24 24),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u42 Z2152 42),(R Z7653 u24 24),(R u42 Z2152 42),(R u42 Z2152 42)⟩,Z3581,(R (R Z5017 u100 100) u120 120)⟩,⟨⟨Z1133,(R (R (R Z6781 u16 16) u24 24) u80 80),Z1133,Z1133⟩,(R u113 Z2514 113),Z3877,Z5419⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z5432,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1145,(R (R Z6787 u16 16) u80 80),Z1145,Z1145⟩,(R u113 Z2519 113),Z3882⟩,⟨⟨(R (R Z189 u72 72) u100 100),Z5962,(R (R Z189 u72 72) u100 100),(R (R Z189 u72 72) u100 100)⟩,⟨(R Z1383 u31 31),(R (R (R Z7190 u16 16) u24 24) u80 80),(R Z1383 u31 31),(R Z1383 u31 31)⟩,(R u102 Z2770 102),Z4370⟩,⟨⟨(R u15 Z524 15),(R Z6252 u92 92),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R (R (R Z1629 u16 16) u31 31) u64 64),(R (R Z7455 u16 16) u80 80),(R (R (R Z1629 u16 16) u31 31) u64 64),(R (R (R Z1629 u16 16) u31 31) u64 64)⟩,(R (R u63 (R (R (R Z3234 u31 31) u47 47) u61 61) 63) u64 64),(R (R Z4803 u72 72) u100 100)⟩,⟨⟨Z905,(R (R Z6492 u24 24) u64 64),Z905,Z905⟩,⟨Z2199,(R Z7675 u24 24),Z2199,Z2199⟩,Z3596,(R Z5075 u84 84)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5499 u112 112) u120 120),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1195,(R (R Z6818 u24 24) u92 92),Z1195,Z1195⟩,(R u113 Z2553 113),(R (R Z4032 u72 72) u112 112)⟩,⟨⟨Z264,Z6004,Z264,Z264⟩,⟨Z1425,(R (R Z7300 u16 16) u80 80),Z1425,Z1425⟩,Z2893,(R Z4454 u120 120)⟩,⟨⟨(R Z564 u79 79),(R (R Z6312 u16 16) u80 80),(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z7486 u16 16) u80 80),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,Z3352,(R Z4853 u72 72)⟩,⟨⟨Z959,Z6546,Z959,Z959⟩,⟨Z2238,Z7735,Z2238,Z2238⟩,Z3651,(R Z5111 u120 120)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5587,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u93 Z1292 93),Z6869,(R u93 Z1292 93),(R u93 Z1292 93)⟩,(R u49 Z2590 49),Z4148⟩,⟨⟨(R u103 Z345 103),Z6078,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u93 Z1490 93),(R (R Z7405 u16 16) u80 80),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u63 Z3011 63),(R (R Z4576 u100 100) u120 120)⟩,⟨⟨(R (R Z614 u80 80) u92 92),(R Z6360 u92 92),(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨Z1826,(R Z7551 u64 64),Z1826,Z1826⟩,Z3462,(R (R Z4948 u84 84) u120 120)⟩,⟨⟨Z1003,Z6636,Z1003,Z1003⟩,(R (R (R (R u45 (R Z2312 u13 13) 45) u46 46) u47 47) u61 61),Z3767,(R (R Z5183 u112 112) u120 120)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5659 u120 120),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1353,(R Z7056 u24 24),Z1353,Z1353⟩,(R Z2653 u60 60),(R (R Z4275 u84 84) u100 100)⟩,⟨⟨(R u42 Z478 42),(R Z6188 u24 24),(R u42 Z478 42),(R u42 Z478 42)⟩,⟨(R u62 (R u29 Z1507 29) 62),(R (R (R Z7430 u16 16) u24 24) u80 80),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,(R u124 Z3086 124),(R Z4753 u72 72)⟩,⟨⟨Z722,Z6416,Z722,Z722⟩,⟨(R u104 (R u103 Z2009 103) 104),(R Z7626 u64 64),(R u104 (R u103 Z2009 103) 104),(R u104 (R u103 Z2009 103) 104)⟩,Z3527,(R Z4981 u100 100)⟩,⟨⟨Z1095,Z6732,Z1095,Z1095⟩,(R u49 Z2492 49),Z3852,(R (R Z5359 u84 84) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5439 u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1167,Z6793,Z1167,Z1167⟩,(R u49 Z2524 49),Z3886⟩,⟨⟨(R (R (R Z193 u72 72) u84 84) u100 100),(R (R Z5972 u16 16) u80 80),(R (R (R Z193 u72 72) u84 84) u100 100),(R (R (R Z193 u72 72) u84 84) u100 100)⟩,⟨(R Z1407 u92 92),(R (R Z7197 u16 16) u80 80),(R Z1407 u92 92),(R Z1407 u92 92)⟩,(R u63 Z2789 63),Z4397⟩,⟨⟨Z541,Z6272,Z541,Z541⟩,⟨Z1647,(R (R Z7469 u16 16) u80 80),Z1647,Z1647⟩,Z3317,(R Z4813 u72 72)⟩,⟨⟨Z926,(R Z6506 u92 92),Z926,Z926⟩,⟨Z2217,(R (R Z7684 u24 24) u64 64),Z2217,Z2217⟩,Z3617,Z5089⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5516 u112 112),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1229,(R Z6834 u92 92),Z1229,Z1229⟩,(R u113 Z2557 113),Z4061⟩,⟨⟨(R u102 Z291 102),Z6016,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R Z1437 u60 60),(R Z7320 u24 24),(R Z1437 u60 60),(R Z1437 u60 60)⟩,(R u113 Z2933 113),Z4490⟩,⟨⟨Z569,(R (R Z6328 u16 16) u80 80),Z569,Z569⟩,⟨Z1765,Z7495,Z1765,Z1765⟩,Z3382,(R (R (R Z4864 u72 72) u100 100) u120 120)⟩,⟨⟨Z980,Z6560,Z980,Z980⟩,⟨Z2242,(R Z7762 u64 64),Z2242,Z2242⟩,Z3668,(R Z5123 u120 120)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5602,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1321,Z6911,Z1321,Z1321⟩,(R u113 Z2604 113),(R Z4172 u112 112)⟩,⟨⟨(R (R (R Z379 u16 16) u24 24) u40 40),(R (R Z6112 u16 16) u80 80),(R (R (R Z379 u16 16) u24 24) u40 40),(R (R (R Z379 u16 16) u24 24) u40 40)⟩,⟨(R u93 Z1495 93),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R Z3023 u60 60),(R (R Z4694 u112 112) u120 120)⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z6376,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1833,(R (R Z7567 u24 24) u92 92),Z1833,Z1833⟩,Z3488,Z4955⟩,⟨⟨(R Z1011 u24 24),(R Z6652 u64 64),(R Z1011 u24 24),(R Z1011 u24 24)⟩,(R u109 Z2318 109),Z3774,(R (R Z5322 u84 84) u112 112)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z5698 u112 112) u120 120),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1357 u92 92),(R (R (R Z7070 u16 16) u24 24) u80 80),(R Z1357 u92 92),(R Z1357 u92 92)⟩,(R u49 Z2687 49),(R (R Z4298 u84 84) u120 120)⟩,⟨⟨Z496,Z6200,Z496,Z496⟩,⟨(R u93 Z1527 93),(R (R (R Z7438 u16 16) u80 80) u92 92),(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u124 Z3095 124),(R (R Z4763 u72 72) u112 112)⟩,⟨⟨(R (R (R (R u15 (R Z748 u13 13) 15) u16 16) u31 31) u47 47),Z6432,(R (R (R (R u15 (R Z748 u13 13) 15) u16 16) u31 31) u47 47),(R (R (R (R u15 (R Z748 u13 13) 15) u16 16) u31 31) u47 47)⟩,⟨(R u103 (R Z2029 u101 101) 103),(R (R Z7640 u24 24) u92 92),(R u103 (R Z2029 u101 101) 103),(R u103 (R Z2029 u101 101) 103)⟩,Z3540,(R Z4997 u112 112)⟩,⟨⟨(R Z1116 u24 24),Z6761,(R Z1116 u24 24),(R Z1116 u24 24)⟩,(R u113 Z2507 113),Z3861,(R (R Z5376 u84 84) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5450 u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1177,Z6803,Z1177,Z1177⟩,(R u49 Z2528 49),(R Z3990 u72 72)⟩,⟨⟨(R u65 Z232 65),Z5980,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1411 u92 92),(R Z7245 u92 92),(R Z1411 u92 92),(R Z1411 u92 92)⟩,(R u63 Z2805 63),Z4422⟩,⟨⟨Z548,(R (R Z6294 u16 16) u80 80),Z548,Z548⟩,⟨(R Z1656 u80 80),(R (R Z7474 u16 16) u80 80),(R Z1656 u80 80),(R Z1656 u80 80)⟩,Z3325,(R (R Z4821 u72 72) u112 112)⟩,⟨⟨(R Z931 u84 84),(R Z6516 u92 92),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z2222,(R (R Z7704 u64 64) u92 92),Z2222,Z2222⟩,Z3632,Z5096⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5527 u112 112),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R (R Z1252 u72 72) u84 84) u120 120),Z6842,(R (R (R Z1252 u72 72) u84 84) u120 120),(R (R (R Z1252 u72 72) u84 84) u120 120)⟩,(R u49 Z2576 49),(R Z4084 u100 100)⟩,⟨⟨Z300,Z6036,Z300,Z300⟩,⟨(R u29 Z1477 29),(R (R Z7352 u64 64) u92 92),(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u62 (R u42 Z2952 42) 62),(R Z4516 u100 100)⟩,⟨⟨Z580,(R (R Z6340 u16 16) u80 80),Z580,Z580⟩,⟨Z1789,(R Z7509 u24 24),Z1789,Z1789⟩,Z3424,Z4906⟩,⟨⟨(R Z986 u84 84),Z6578,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z2247,(R Z7781 u64 64),Z2247,Z2247⟩,Z3756,(R Z5138 u100 100)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5612 u100 100) u112 112),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1329,(R (R (R Z6935 u16 16) u80 80) u92 92),Z1329,Z1329⟩,(R u113 Z2616 113),(R Z4256 u84 84)⟩,⟨⟨(R u65 Z446 65),Z6136,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1499 93),(R (R Z7417 u16 16) u80 80),(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R u124 Z3034 124),(R Z4737 u72 72)⟩,⟨⟨(R (R Z692 u13 13) u16 16),Z6388,(R (R Z692 u13 13) u16 16),(R (R Z692 u13 13) u16 16)⟩,⟨(R (R Z1894 u38 38) u39 39),(R Z7581 u92 92),(R (R Z1894 u38 38) u39 39),(R (R Z1894 u38 38) u39 39)⟩,Z3498,(R Z4962 u120 120)⟩,⟨⟨(R u29 Z1044 29),(R Z6672 u64 64),(R u29 Z1044 29),(R u29 Z1044 29)⟩,(R u109 (R Z2328 u101 101) 109),Z3799,(R (R Z5335 u84 84) u112 112)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5739 u120 120),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1364,(R (R Z7107 u24 24) u92 92),Z1364,Z1364⟩,(R Z2731 u101 101),Z4318⟩,⟨⟨(R Z507 u106 106),Z6220,(R Z507 u106 106),(R Z507 u106 106)⟩,⟨(R u93 Z1532 93),(R (R (R (R Z7443 u16 16) u64 64) u80 80) u92 92),(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u124 (R Z3103 u92 92) 124),(R (R Z4787 u72 72) u84 84)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z6444,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z2133 u106 106),(R Z7645 u24 24),(R Z2133 u106 106),(R Z2133 u106 106)⟩,Z3566,(R Z5007 u112 112)⟩,⟨⟨(R Z1121 u24 24),(R Z6778 u64 64),(R Z1121 u24 24),(R Z1121 u24 24)⟩,(R u113 Z2511 113),Z3874,(R (R Z5404 u84 84) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5460 u120 120),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1181,Z6812,Z1181,Z1181⟩,(R u113 Z2549 113),(R Z4006 u72 72)⟩,⟨⟨Z255,Z5990,Z255,Z255⟩,⟨Z1418,(R Z7286 u64 64),Z1418,Z1418⟩,(R (R Z2835 u120 120) u127 127),(R Z4449 u112 112)⟩,⟨⟨(R Z560 u79 79),(R (R (R Z6302 u16 16) u24 24) u80 80),(R Z560 u79 79),(R Z560 u79 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z7481 u16 16) u80 80),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z3335,(R (R Z4834 u72 72) u120 120)⟩,⟨⟨Z936,(R Z6528 u92 92),Z936,Z936⟩,⟨Z2231,(R (R Z7726 u64 64) u92 92),Z2231,Z2231⟩,Z3642,Z5103⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5538 u120 120),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1278,Z6853,Z1278,Z1278⟩,(R u49 Z2586 49),Z4134⟩,⟨⟨(R u15 Z314 15),Z6064,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R u93 Z1486 93),(R (R Z7398 u16 16) u80 80),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u124 Z2976 124),(R Z4536 u112 112)⟩,⟨⟨Z600,(R (R (R Z6348 u16 16) u64 64) u80 80),Z600,Z600⟩,⟨(R Z1815 u100 100),(R (R Z7521 u64 64) u92 92),(R Z1815 u100 100),(R Z1815 u100 100)⟩,Z3452,(R Z4938 u84 84)⟩,⟨⟨Z993,Z6592,Z993,Z993⟩,⟨(R u42 Z2257 42),(R Z7829 u64 64),(R u42 Z2257 42),(R u42 Z2257 42)⟩,Z3762,(R (R Z5152 u100 100) u112 112)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z5643 u112 112) u120 120),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1342,(R (R (R Z6945 u16 16) u64 64) u80 80),Z1342,Z1342⟩,(R Z2649 u60 60),(R Z4266 u84 84)⟩,⟨⟨(R u42 Z466 42),Z6172,(R u42 Z466 42),(R u42 Z466 42)⟩,⟨(R u29 Z1503 29),(R (R (R (R Z7423 u16 16) u24 24) u80 80) u92 92),(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u124 Z3080 124),(R Z4745 u72 72)⟩,⟨⟨(R Z718 u80 80),(R Z6404 u24 24),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u104 (R u102 Z1965 102) 104),(R Z7596 u64 64),(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,Z3506,Z4973⟩,⟨⟨(R u93 Z1076 93),Z6696,(R u93 Z1076 93),(R u93 Z1076 93)⟩,(R (R (R (R Z2458 u16 16) u46 46) u47 47) u64 64),Z3823,(R (R Z5347 u84 84) u112 112)⟩⟩,⟨⟨⟨Z160,(R (R (R Z5779 u100 100) u112 112) u120 120),Z160,Z160⟩,⟨Z1374,(R Z7136 u64 64),Z1374,Z1374⟩,(R u62 Z2745 62),(R Z4350 u112 112)⟩,⟨⟨(R Z511 u106 106),(R (R Z6236 u16 16) u80 80),(R Z511 u106 106),(R Z511 u106 106)⟩,⟨(R u93 Z1590 93),(R (R Z7450 u16 16) u80 80),(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R (R u62 (R Z3180 u61 61) 62) u64 64),(R Z4799 u72 72)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z6460 u24 24),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u42 Z2156 42),(R Z7654 u24 24),(R u42 Z2156 42),(R u42 Z2156 42)⟩,Z3582,(R Z5042 u112 112)⟩,⟨⟨Z1134,(R (R (R Z6782 u16 16) u80 80) u92 92),Z1134,Z1134⟩,(R u113 Z2515 113),Z3878,Z5420⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z5433 u100 100),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1146,(R (R Z6788 u16 16) u80 80),Z1146,Z1146⟩,(R u113 Z2521 113),Z3883⟩,⟨⟨(R (R (R Z190 u72 72) u84 84) u100 100),Z5964,(R (R (R Z190 u72 72) u84 84) u100 100),(R (R (R Z190 u72 72) u84 84) u100 100)⟩,⟨Z1400,(R (R (R Z7191 u16 16) u80 80) u92 92),Z1400,Z1400⟩,(R u102 Z2779 102),Z4374⟩,⟨⟨(R u15 Z529 15),Z6256,(R u15 Z529 15),(R u15 Z529 15)⟩,⟨(R (R (R (R Z1630 u16 16) u24 24) u31 31) u64 64),(R (R Z7459 u16 16) u80 80),(R (R (R (R Z1630 u16 16) u24 24) u31 31) u64 64),(R (R (R (R Z1630 u16 16) u24 24) u31 31) u64 64)⟩,(R (R u63 (R (R (R Z3235 u31 31) u47 47) u61 61) 63) u64 64),(R Z4807 u72 72)⟩,⟨⟨Z906,(R Z6494 u92 92),Z906,Z906⟩,⟨Z2205,(R Z7678 u24 24),Z2205,Z2205⟩,Z3613,(R (R Z5083 u84 84) u112 112)⟩⟩,⟨⟨⟨Z35,Z5509,Z35,Z35⟩,⟨Z1196,(R Z6823 u24 24),Z1196,Z1196⟩,(R u113 Z2554 113),(R (R Z4033 u72 72) u120 120)⟩,⟨⟨(R Z270 u38 38),Z6006,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1427,(R (R Z7302 u16 16) u80 80),Z1427,Z1427⟩,(R u49 Z2895 49),Z4470⟩,⟨⟨Z565,(R (R Z6316 u16 16) u80 80),Z565,Z565⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z7487 u16 16) u64 64) u80 80),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z3357,(R (R Z4854 u72 72) u112 112)⟩,⟨⟨Z960,Z6548,Z960,Z960⟩,⟨Z2239,(R Z7740 u64 64),Z2239,Z2239⟩,Z3656,Z5116⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5593 u112 112),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1304,(R Z6877 u64 64),Z1304,Z1304⟩,(R u49 Z2591 49),(R Z4152 u100 100)⟩,⟨⟨(R (R Z347 u72 72) u79 79),(R Z6100 u64 64),(R (R Z347 u72 72) u79 79),(R (R Z347 u72 72) u79 79)⟩,⟨(R u93 Z1492 93),(R (R Z7406 u16 16) u80 80),(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R u63 Z3012 63),(R Z4676 u112 112)⟩,⟨⟨(R Z615 u92 92),Z6364,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1827,Z7552,Z1827,Z1827⟩,Z3463,Z4952⟩,⟨⟨Z1004,Z6640,Z1004,Z1004⟩,(R u109 Z2313 109),Z3769,(R Z5314 u84 84)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5666 u100 100),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1354 u92 92),(R Z7057 u92 92),(R Z1354 u92 92),(R Z1354 u92 92)⟩,(R Z2654 u60 60),(R (R Z4276 u84 84) u100 100)⟩,⟨⟨Z486,(R Z6190 u92 92),Z486,Z486⟩,⟨(R u29 Z1508 29),(R (R (R Z7432 u16 16) u24 24) u80 80),(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u124 Z3089 124),(R Z4755 u72 72)⟩,⟨⟨(R (R (R u15 (R Z745 u13 13) 15) u16 16) u31 31),Z6424,(R (R (R u15 (R Z745 u13 13) 15) u16 16) u31 31),(R (R (R u15 (R Z745 u13 13) 15) u16 16) u31 31)⟩,⟨(R u104 (R u103 Z2010 103) 104),(R Z7629 u64 64),(R u104 (R u103 Z2010 103) 104),(R u104 (R u103 Z2010 103) 104)⟩,Z3528,(R Z4986 u112 112)⟩,⟨⟨Z1102,(R Z6736 u24 24),Z1102,Z1102⟩,(R u49 Z2494 49),Z3854,(R (R Z5363 u84 84) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5443,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1169 u24 24) u31 31),(R Z6795 u92 92),(R (R Z1169 u24 24) u31 31),(R (R Z1169 u24 24) u31 31)⟩,(R u49 Z2525 49),(R Z3978 u72 72)⟩,⟨⟨(R u1 Z195 1),Z5974,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1408 u92 92),(R (R Z7199 u16 16) u80 80),(R Z1408 u92 92),(R Z1408 u92 92)⟩,(R u63 Z2792 63),(R Z4402 u112 112)⟩,⟨⟨Z542,Z6280,Z542,Z542⟩,⟨(R (R Z1653 u80 80) u92 92),(R (R Z7471 u16 16) u80 80),(R (R Z1653 u80 80) u92 92),(R (R Z1653 u80 80) u92 92)⟩,Z3318,(R Z4814 u72 72)⟩,⟨⟨Z927,(R Z6508 u92 92),Z927,Z927⟩,⟨Z2218,(R (R Z7686 u24 24) u64 64),Z2218,Z2218⟩,Z3618,Z5090⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5517 u120 120),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1248 u72 72) u84 84),(R (R Z6838 u64 64) u92 92),(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,(R u113 Z2558 113),Z4066⟩,⟨⟨(R u102 Z292 102),Z6020,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R Z1438 u60 60),(R (R Z7332 u24 24) u92 92),(R Z1438 u60 60),(R Z1438 u60 60)⟩,(R u113 Z2939 113),(R Z4493 u112 112)⟩,⟨⟨Z573,(R (R Z6330 u16 16) u80 80),Z573,Z573⟩,⟨(R Z1786 u39 39),Z7496,(R Z1786 u39 39),(R Z1786 u39 39)⟩,Z3385,(R (R Z4889 u72 72) u112 112)⟩,⟨⟨(R Z983 u84 84),Z6564,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u42 Z2243 42),(R Z7765 u64 64),(R u42 Z2243 42),(R u42 Z2243 42)⟩,Z3719,Z5127⟩⟩,⟨⟨⟨Z88,(R Z5603 u112 112),Z88,Z88⟩,⟨Z1322,(R (R Z6932 u16 16) u80 80),Z1322,Z1322⟩,(R u113 Z2605 113),(R Z4174 u120 120)⟩,⟨⟨(R u1 Z408 1),(R Z6126 u92 92),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1496 93),(R (R (R Z7411 u16 16) u24 24) u80 80),(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u124 Z3028 124),(R (R Z4696 u112 112) u120 120)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z6378,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1834,(R Z7572 u24 24),Z1834,Z1834⟩,Z3489,(R Z4956 u100 100)⟩,⟨⟨(R Z1014 u24 24),Z6658,(R Z1014 u24 24),(R Z1014 u24 24)⟩,(R u109 Z2320 109),Z3793,(R Z5328 u84 84)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5711 u100 100),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1359 u92 92),(R (R (R Z7071 u16 16) u80 80) u92 92),(R Z1359 u92 92),(R Z1359 u92 92)⟩,(R u49 Z2688 49),(R (R Z4300 u84 84) u120 120)⟩,⟨⟨Z497,Z6208,Z497,Z497⟩,⟨(R u93 Z1528 93),(R (R (R Z7439 u16 16) u80 80) u92 92),(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u124 (R Z3100 u92 92) 124),(R (R Z4764 u72 72) u120 120)⟩,⟨⟨(R (R (R u15 (R Z750 u13 13) 15) u31 31) u47 47),Z6434,(R (R (R u15 (R Z750 u13 13) 15) u31 31) u47 47),(R (R (R u15 (R Z750 u13 13) 15) u31 31) u47 47)⟩,⟨(R u45 (R u42 Z2084 42) 45),(R (R Z7641 u24 24) u92 92),(R u45 (R u42 Z2084 42) 45),(R u45 (R u42 Z2084 42) 45)⟩,Z3542,(R Z4998 u120 120)⟩,⟨⟨(R Z1117 u24 24),(R Z6763 u64 64),(R Z1117 u24 24),(R Z1117 u24 24)⟩,(R u113 Z2508 113),Z3866,(R (R (R Z5377 u84 84) u100 100) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5454 u100 100),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1178,(R Z6805 u64 64),Z1178,Z1178⟩,(R u49 Z2529 49),(R Z3994 u72 72)⟩,⟨⟨(R Z244 u101 101),(R Z5984 u24 24),(R Z244 u101 101),(R Z244 u101 101)⟩,⟨Z1414,(R (R Z7247 u64 64) u92 92),Z1414,Z1414⟩,(R Z2810 u39 39),Z4423⟩,⟨⟨Z554,(R (R Z6296 u16 16) u80 80),Z554,Z554⟩,⟨(R (R Z1657 u80 80) u92 92),(R (R Z7477 u16 16) u80 80),(R (R Z1657 u80 80) u92 92),(R (R Z1657 u80 80) u92 92)⟩,Z3327,(R (R Z4828 u72 72) u100 100)⟩,⟨⟨(R Z932 u84 84),(R Z6518 u92 92),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z2223,(R (R Z7717 u64 64) u92 92),Z2223,Z2223⟩,Z3633,(R Z5097 u112 112)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5528 u120 120),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R (R Z1253 u72 72) u84 84) u120 120),(R Z6847 u64 64),(R (R (R Z1253 u72 72) u84 84) u120 120),(R (R (R Z1253 u72 72) u84 84) u120 120)⟩,(R u49 Z2577 49),(R Z4105 u120 120)⟩,⟨⟨(R u15 Z302 15),(R (R Z6042 u16 16) u80 80),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R (R (R u29 (R Z1483 u13 13) 29) u31 31) u61 61),(R Z7361 u64 64),(R (R (R u29 (R Z1483 u13 13) 29) u31 31) u61 61),(R (R (R u29 (R Z1483 u13 13) 29) u31 31) u61 61)⟩,(R u62 Z2953 62),Z4529⟩,⟨⟨Z581,(R (R Z6342 u16 16) u80 80),Z581,Z581⟩,⟨(R Z1791 u39 39),(R (R Z7511 u24 24) u64 64),(R Z1791 u39 39),(R Z1791 u39 39)⟩,Z3427,(R Z4911 u100 100)⟩,⟨⟨Z988,Z6580,Z988,Z988⟩,⟨Z2249,(R Z7790 u64 64),Z2249,Z2249⟩,Z3758,Z5142⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5613 u100 100) u120 120),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1330,(R (R Z6941 u16 16) u80 80),Z1330,Z1330⟩,(R u113 Z2617 113),(R Z4258 u84 84)⟩,⟨⟨(R u65 Z447 65),Z6144,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1500,(R (R Z7420 u16 16) u80 80),Z1500,Z1500⟩,(R u124 Z3035 124),(R Z4738 u72 72)⟩,⟨⟨(R (R (R Z694 u13 13) u16 16) u46 46),Z6392,(R (R (R Z694 u13 13) u16 16) u46 46),(R (R (R Z694 u13 13) u16 16) u46 46)⟩,⟨(R u104 (R u102 Z1961 102) 104),(R Z7582 u92 92),(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,Z3500,Z4966⟩,⟨⟨(R u29 Z1051 29),Z6680,(R u29 Z1051 29),(R u29 Z1051 29)⟩,(R u109 (R u102 Z2364 102) 109),Z3811,(R Z5340 u84 84)⟩⟩,⟨⟨⟨Z141,(R (R Z5743 u112 112) u120 120),Z141,Z141⟩,⟨Z1368,(R Z7112 u24 24),Z1368,Z1368⟩,Z2734,Z4322⟩,⟨⟨(R Z508 u106 106),Z6224,(R Z508 u106 106),(R Z508 u106 106)⟩,⟨(R u93 Z1534 93),(R (R Z7444 u16 16) u80 80),(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u124 (R Z3104 u92 92) 124),(R (R (R Z4789 u72 72) u84 84) u100 100)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z6448 u64 64),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u42 Z2150 42),(R Z7646 u24 24),(R u42 Z2150 42),(R u42 Z2150 42)⟩,Z3572,(R Z5008 u120 120)⟩,⟨⟨Z1122,(R (R Z6779 u16 16) u80 80),Z1122,Z1122⟩,(R u113 Z2512 113),Z3875,(R (R (R Z5408 u84 84) u112 112) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5468 u100 100) u112 112),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1183,Z6813,Z1183,Z1183⟩,(R u113 Z2550 113),(R Z4025 u72 72)⟩,⟨⟨Z258,Z5992,Z258,Z258⟩,⟨Z1419,(R (R Z7294 u16 16) u80 80),Z1419,Z1419⟩,Z2841,(R Z4450 u112 112)⟩,⟨⟨(R Z561 u79 79),(R (R (R Z6304 u16 16) u24 24) u80 80),(R Z561 u79 79),(R Z561 u79 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z7482 u16 16) u64 64) u80 80),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,Z3337,(R Z4843 u72 72)⟩,⟨⟨Z941,(R (R Z6532 u64 64) u92 92),Z941,Z941⟩,⟨Z2235,(R (R Z7729 u64 64) u92 92),Z2235,Z2235⟩,Z3644,Z5104⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5572 u112 112),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u93 Z1281 93),(R Z6855 u64 64),(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R u49 Z2587 49),Z4136⟩,⟨⟨(R u15 Z317 15),Z6068,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R u93 Z1487 93),(R (R (R Z7399 u16 16) u24 24) u80 80),(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u124 Z2987 124),(R Z4538 u120 120)⟩,⟨⟨Z606,Z6350,Z606,Z606⟩,⟨Z1820,(R Z7530 u64 64),Z1820,Z1820⟩,Z3456,(R Z4939 u84 84)⟩,⟨⟨Z997,Z6596,Z997,Z997⟩,⟨Z2260,(R Z7831 u64 64),Z2260,Z2260⟩,Z3763,(R (R Z5153 u100 100) u120 120)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z5653 u100 100),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1343,(R (R Z6981 u24 24) u64 64),Z1343,Z1343⟩,(R Z2650 u60 60),(R Z4270 u84 84)⟩,⟨⟨Z471,(R (R Z6176 u16 16) u80 80),Z471,Z471⟩,⟨(R u62 (R u29 Z1504 29) 62),(R (R (R Z7427 u16 16) u24 24) u80 80),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,(R u124 Z3081 124),(R (R Z4746 u72 72) u112 112)⟩,⟨⟨(R Z719 u80 80),(R Z6406 u92 92),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u104 (R u102 Z1966 102) 104),Z7602,(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,Z3512,(R Z4974 u112 112)⟩,⟨⟨(R u93 Z1077 93),(R Z6700 u64 64),(R u93 Z1077 93),(R u93 Z1077 93)⟩,(R (R (R (R (R Z2459 u16 16) u40 40) u46 46) u47 47) u64 64),Z3826,(R (R Z5348 u84 84) u120 120)⟩⟩,⟨⟨⟨Z163,(R (R Z5853 u112 112) u120 120),Z163,Z163⟩,⟨Z1375,(R Z7162 u64 64),Z1375,Z1375⟩,(R u62 Z2749 62),(R Z4352 u112 112)⟩,⟨⟨Z512,Z6240,Z512,Z512⟩,⟨Z1606,(R (R Z7451 u16 16) u80 80),Z1606,Z1606⟩,(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64),(R Z4800 u72 72)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z6468 u24 24),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z2189,(R Z7667 u24 24),Z2189,Z2189⟩,Z3585,(R Z5043 u120 120)⟩,⟨⟨Z1142,(R (R Z6783 u16 16) u80 80),Z1142,Z1142⟩,(R u113 Z2516 113),Z3879,Z5425⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19836 ok19836)
