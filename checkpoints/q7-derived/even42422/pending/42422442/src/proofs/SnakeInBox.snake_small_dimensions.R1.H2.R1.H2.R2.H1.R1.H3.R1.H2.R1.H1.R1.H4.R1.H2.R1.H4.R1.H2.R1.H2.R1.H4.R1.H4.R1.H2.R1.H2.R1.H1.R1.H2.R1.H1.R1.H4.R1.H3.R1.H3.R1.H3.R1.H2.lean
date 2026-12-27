import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1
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
private def s37734 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490073) (lf 8560117995003019984918) (lf 57349)) (node (lf 57728185999399) (lf 1135006073083625524) (lf 57728185999399) (lf 57728185999399)) (node (lf 17248559295) (lf 8264952087519248678956) (lf 17248559295) (lf 17248559295)) (node (lf 1135030266232406172) (lf 1130534359494672422) (lf 1135030266232406172) (lf 1135030266232406172))) (node (node (lf 110512261111941) (lf 3490125) (lf 129757942218856) (lf 110512261111941)) (node (lf 11745452199) (lf 1008923977362178134) (lf 11745452199) (lf 11745452199)) (node (lf 128106595147973) (lf 8264961099116549947444) (lf 128106595147973) (lf 128106595147973)) (node (lf 7047274567) (lf 78074452492296) (lf 7047274567) (lf 7047274567))) (node (node (lf 12013723795) (lf 3506559) (lf 8560262128882793775160) (lf 12013723795)) (node (lf 65424767508503) (lf 900805693018800156) (lf 65424767508503) (lf 65424767508503)) (node (lf 7449665551) (lf 9298122895628379537484) (lf 7449665551) (lf 7449665551)) (node (lf 909419) (lf 8560181037701221892104) (lf 909419) (lf 909419))) (node (node (lf 846763051944411276) (lf 783718705078321192) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 516139) (lf 7896125284738862252062) (lf 516139) (lf 516139)) (node (lf 8191327264458147414166) (lf 16845537300) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 135805928259798) (lf 108861181181966) (lf 135805928259798) (lf 135805928259798)))) (node (node (node (lf 1597587) (lf 3227941) (lf 114360350015526) (lf 1597587)) (node (lf 11342749833) (lf 900825483422752832) (lf 11342749833) (lf 11342749833)) (node (lf 46734412128261) (lf 7896107278036934131756) (lf 46734412128261) (lf 46734412128261)) (node (lf 141302345441489) (lf 1130517868833275972) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 3020136461) (lf 3359067) (lf 1153012775078117412) (lf 3020136461)) (node (lf 1581231) (lf 9297870667660967264284) (lf 1581231) (lf 1581231)) (node (lf 128107668906121) (lf 1135006070466052148) (lf 128107668906121) (lf 128107668906121)) (node (lf 15503777959) (lf 6789077433839769534472) (lf 15503777959) (lf 15503777959))) (node (node (lf 2080563219) (lf 900805692213452828) (lf 1153040265016705092) (lf 2080563219)) (node (lf 100617327796375) (lf 7379454321087469649950) (lf 100617327796375) (lf 100617327796375)) (node (lf 14027432137) (lf 1130504670667014152) (lf 14027432137) (lf 14027432137)) (node (lf 15906709713) (lf 1153049057083326472) (lf 15906709713) (lf 15906709713))) (node (node (lf 319523) (lf 1135014319756378152) (lf 319523) (lf 319523)) (node (lf 2056347) (lf 8264925063722461151272) (lf 2056347) (lf 2056347)) (node (lf 5973385289) (lf 1130531059885998102) (lf 5973385289) (lf 5973385289)) (node (lf 1693418338862694456) (lf 9076626824669780443150) (lf 1693418338862694456) (lf 1693418338862694456)))) (node (node (node (lf 11074117765) (lf 3375413) (lf 135252279214136) (lf 11074117765)) (node (lf 11745452171) (lf 1135012667535679552) (lf 11745452171) (lf 11745452171)) (node (lf 127007083520135) (lf 810743596075876398) (lf 127007083520135) (lf 127007083520135)) (node (lf 1892547) (lf 1130531063778312272) (lf 1892547) (lf 1892547))) (node (node (lf 918828892453707908) (lf 3228003) (lf 9076843009546522525732) (lf 918828892453707908)) (node (lf 16308920467) (lf 7527046286976412385308) (lf 16308920467) (lf 16308920467)) (node (lf 59928551661581) (lf 7896125297933001785398) (lf 59928551661581) (lf 59928551661581)) (node (lf 15906726091) (lf 135249057988616) (lf 15906726091) (lf 15906726091))) (node (node (lf 963870386419851410) (lf 1134992876326379548) (lf 9076770976141740277840) (lf 963870386419851410)) (node (lf 3825655861) (lf 6641611579735509680158) (lf 3825655861) (lf 3825655861)) (node (lf 102762974726248130400632900) (lf 16845471756) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16577880275) (lf 114358605185036) (lf 16577880275) (lf 16577880275))) (node (node (lf 99517145063557) (lf 1008900885470511148) (lf 99517145063557) (lf 99517145063557)) (node (lf 12685058221) (lf 7527136365566029725736) (lf 12685058221) (lf 12685058221)) (node (lf 1827037) (lf 16845946950) (lf 1827037) (lf 1827037)) (node (lf 9445872513899808129212) (lf 129752305074196) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 13355786375) (lf 3547567) (lf 134153707094086) (lf 13355786375)) (node (lf 95119232770189) (lf 112163272949836) (lf 95119232770189) (lf 95119232770189)) (node (lf 57729259986953) (lf 7527172397661583638574) (lf 57729259986953) (lf 57729259986953)) (node (lf 7852564549) (lf 1130538761970434152) (lf 7852564549) (lf 7852564549))) (node (node (lf 95668115988618) (lf 3449251) (lf 7674728341350577111096) (lf 95668115988618)) (node (lf 134702859493557) (lf 7527082315773431414812) (lf 134702859493557) (lf 134702859493557)) (node (lf 121509793800333) (lf 963875879145603136) (lf 121509793800333) (lf 121509793800333)) (node (lf 16980484331) (lf 7305739390291907379208) (lf 16980484331) (lf 16980484331))) (node (node (lf 1261056277933637640) (lf 900827138461597726) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 466985) (lf 7527091324072197799966) (lf 466985) (lf 466985)) (node (lf 12618104419007622332438) (lf 140754333827084) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 138554908754100) (lf 8707800028486463782924) (lf 138554908754100) (lf 138554908754100))) (node (node (lf 96218610196615) (lf 1008901984982138926) (lf 96218610196615) (lf 96218610196615)) (node (lf 516127) (lf 9298122875837170237480) (lf 516127) (lf 516127)) (node (lf 6510321749) (lf 2097307) (lf 6510321749) (lf 6510321749)) (node (lf 3449251) (lf 101165136543766) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1138821) (lf 3440925) (lf 101166076067876) (lf 1138821)) (node (lf 57727112224777) (lf 878307492667850806) (lf 57727112224777) (lf 57727112224777)) (node (lf 1153027620231151800) (lf 7527091331768779194412) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1843297) (lf 1130511270958104632) (lf 1843297) (lf 1843297))) (node (node (lf 900812293645844612) (lf 3539279) (lf 130857722298476) (lf 900812293645844612)) (node (lf 11745419407) (lf 1135030262339436640) (lf 11745419407) (lf 11745419407)) (node (lf 128107668906183) (lf 864790090139303988) (lf 128107668906183) (lf 128107668906183)) (node (lf 7986798663) (lf 7305550239107557474312) (lf 7986798663) (lf 7986798663))) (node (node (lf 3557007381) (lf 756694358065217564) (lf 1153049060304551992) (lf 3557007381)) (node (lf 93694038668630720082395158) (lf 918820091528314908) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1504262753647902734) (lf 1135030259721961556) (lf 1504262753647902734) (lf 1504262753647902734)) (node (lf 909359) (lf 7969930263337716285448) (lf 909359) (lf 909359))) (node (node (lf 8117414155484147122316) (lf 878307491728326696) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1564861) (lf 1008893184392724510) (lf 1564861) (lf 1564861)) (node (lf 1777753) (lf 1130517865612050452) (lf 1777753) (lf 1777753)) (node (lf 135805122822326) (lf 129751902421006) (lf 135805122822326) (lf 135805122822326)))) (node (node (node (lf 2483101701) (lf 3326247) (lf 130853024677926) (lf 2483101701)) (node (lf 128104447385737) (lf 918841539252813888) (lf 128104447385737) (lf 128104447385737)) (node (lf 125907840344261) (lf 7896125292435443646508) (lf 125907840344261) (lf 125907840344261)) (node (lf 1153045214564942032) (lf 1130534361507938372) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 95118293049483) (lf 3490139) (lf 1153022670682914852) (lf 95118293049483)) (node (lf 1581225) (lf 7084306414808068325404) (lf 1581225) (lf 1581225)) (node (lf 8560262138234951729288) (lf 7379562420672666271798) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7047258153) (lf 8559964864919107715080) (lf 7047258153) (lf 7047258153))) (node (node (lf 5838921751) (lf 918841536836894748) (lf 1153055658179723332) (lf 5838921751)) (node (lf 135802505322663) (lf 8264898036627138740254) (lf 135802505322663) (lf 135802505322663)) (node (lf 5839167571) (lf 1130522262853320712) (lf 5839167571) (lf 5839167571)) (node (lf 1941713) (lf 78074720927756) (lf 1941713) (lf 1941713))) (node (node (lf 1368227) (lf 864785697394393132) (lf 1368227) (lf 1368227)) (node (lf 4362575917) (lf 7379508369780556333096) (lf 4362575917) (lf 4362575917)) (node (lf 794713) (lf 11007123492) (lf 794713) (lf 794713)) (node (lf 2056435) (lf 9076734911060837531662) (lf 2056435) (lf 2056435)))) (node (node (node (lf 13221798021) (lf 3424567) (lf 118760409858116) (lf 13221798021)) (node (lf 24741897609229) (lf 109962102210632) (lf 24741897609229) (lf 24741897609229)) (node (lf 8486466154191170060422) (lf 7084369475098456277038) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1925283) (lf 1130538760359821392) (lf 1925283) (lf 1925283))) (node (node (lf 3154239495) (lf 3211625) (lf 7969822193439333613606) (lf 3154239495)) (node (lf 64325255864357) (lf 9297933718055750565916) (lf 64325255864357) (lf 64325255864357)) (node (lf 100344827939109294114947084) (lf 8265105215404137693238) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15772246187) (lf 7305649318299359805448) (lf 15772246187) (lf 15772246187))) (node (node (lf 3825393685) (lf 774706001822973982) (lf 1153049061915164752) (lf 3825393685)) (node (lf 3825655849) (lf 783713202218582046) (lf 3825655849) (lf 3825655849)) (node (lf 102762974726248130400518164) (lf 1130511268005314572) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 8389566579) (lf 130851279847436) (lf 8389566579) (lf 8389566579))) (node (node (lf 8412490009117514285188) (lf 1135001672419401772) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 16980091053) (lf 9298023796645367906344) (lf 16980091053) (lf 16980091053)) (node (lf 1810587) (lf 14496784472) (lf 1810587) (lf 1810587)) (node (lf 210014640652350) (lf 17181081620) (lf 210014640652350) (lf 210014640652350)))) (node (node (node (lf 11208417415) (lf 3293509) (lf 127557308317776) (lf 11208417415)) (node (lf 12684992653) (lf 1135019264605519939) (lf 12684992653) (lf 12684992653)) (node (lf 57730333745221) (lf 7896125293534955274286) (lf 57730333745221) (lf 57730333745221)) (node (lf 16443580645) (lf 140754334613612) (lf 16443580645) (lf 16443580645))) (node (node (lf 5435940877) (lf 3375485) (lf 1153029269094957112) (lf 5435940877)) (node (lf 134702859460773) (lf 7084369465202851627036) (lf 134702859460773) (lf 134702859460773)) (node (lf 8117504253868195217548) (lf 9298122889031309770816) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 130307900154029) (lf 8707691939896383438856) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1286299) (lf 86867056287774) (lf 1286299) (lf 1286299)) (node (lf 106115288703145) (lf 9297978755151535980574) (lf 106115288703145) (lf 106115288703145)) (node (lf 122610110881991) (lf 1130504671069667342) (lf 122610110881991) (lf 122610110881991)) (node (lf 2023543) (lf 1153051256375050252) (lf 2023543) (lf 2023543))) (node (node (lf 127005875364007) (lf 1135002771931029550) (lf 127005875364007) (lf 127005875364007)) (node (lf 12819292335) (lf 7084333445201925619756) (lf 12819292335) (lf 12819292335)) (node (lf 6241820749) (lf 891802896575283236) (lf 6241820749) (lf 6241820749)) (node (lf 3383707) (lf 130851950936086) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1138823) (lf 3359007) (lf 127554355527716) (lf 1138823)) (node (lf 11342766245) (lf 963877534855512118) (lf 11342766245) (lf 11342766245)) (node (lf 680003) (lf 7379562415175108132908) (lf 680003) (lf 680003)) (node (lf 193520556802128) (lf 1130531062167699512) (lf 193520556802128) (lf 193520556802128))) (node (node (lf 11476770955) (lf 3473749) (lf 17181818990) (lf 11476770955)) (node (lf 16040452239) (lf 6420178592157042720796) (lf 16040452239) (lf 16040452239)) (node (lf 128107132035269) (lf 900818887158333492) (lf 128107132035269) (lf 128107132035269)) (node (lf 16577798375) (lf 1152999579059339272) (lf 16577798375) (lf 16577798375))) (node (node (lf 99516339626131) (lf 878296495806578716) (lf 8560181070686570725444) (lf 99516339626131)) (node (lf 101717107957911) (lf 963856087936303132) (lf 101717107957911) (lf 101717107957911)) (node (lf 663629) (lf 1130480481410842632) (lf 663629) (lf 663629)) (node (lf 16040960233) (lf 9076734907762302648328) (lf 16040960233) (lf 16040960233))) (node (node (lf 1288063580369010702) (lf 918841537642201128) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 2056381) (lf 7379472340983537303592) (lf 2056381) (lf 2056381)) (node (lf 5973401685) (lf 1130534358286712852) (lf 5973401685) (lf 5973401685)) (node (lf 7986913337) (lf 17181032462) (lf 7986913337) (lf 7986913337)))) (node (node (node (lf 2483200005) (lf 3440941) (lf 107764488110136) (lf 2483200005)) (node (lf 128105521160329) (lf 963875884313002048) (lf 128105521160329) (lf 128105521160329)) (node (lf 8412634141899923931268) (lf 1008900880974118956) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 106994141370981130044981282) (lf 1130517868967493702) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 112710479093893) (lf 3408225) (lf 8560181053094384680996) (lf 112710479093893)) (node (lf 7717953587) (lf 7895963154052764991516) (lf 7717953587) (lf 7717953587)) (node (lf 15772262603) (lf 8265006136212335362102) (lf 15772262603) (lf 15772262603)) (node (lf 15638257833) (lf 107761266884616) (lf 15638257833) (lf 15638257833))) (node (node (lf 118208171532435) (lf 963859940924637212) (lf 9002947965552190685254) (lf 118208171532435)) (node (lf 9076653869361651925158) (lf 6715389548831227346974) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14430134419) (lf 1130537656016338952) (lf 14430134419) (lf 14430134419)) (node (lf 2105553) (lf 9076464693983683182604) (lf 2105553) (lf 2105553))) (node (node (lf 29140078370853) (lf 918828892922937388) (lf 29140078370853) (lf 29140078370853)) (node (lf 4094074909) (lf 8264952085320225423400) (lf 4094074909) (lf 4094074909)) (node (lf 15034163414) (lf 12348489755) (lf 15034163414) (lf 15034163414)) (node (lf 1711436585662906428) (lf 7969669061156398088212) (lf 1711436585662906428) (lf 1711436585662906428)))) (node (node (node (lf 4764803079) (lf 3506491) (lf 134153572876356) (lf 4764803079)) (node (lf 59926403915789) (lf 963880277192015939) (lf 59926403915789) (lf 59926403915789)) (node (lf 48933166964805) (lf 8264961095818015064110) (lf 48933166964805) (lf 48933166964805)) (node (lf 1876069) (lf 1130533263338471512) (lf 1876069) (lf 1876069))) (node (node (lf 385039) (lf 3244397) (lf 7674728331454972461094) (lf 385039)) (node (lf 93091568025198314593222676) (lf 7379481341585722294300) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 130305886871749) (lf 900825484228100160) (lf 130305886871749) (lf 130305886871749)) (node (lf 59930564993069) (lf 6789149491433807593480) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 5973155863) (lf 810734798842003486) (lf 1153056758496673872) (lf 5973155863)) (node (lf 4362543157) (lf 7084360459103108497438) (lf 4362543157) (lf 4362543157)) (node (lf 48934106488855) (lf 972862741059141644) (lf 48934106488855) (lf 48934106488855)) (node (lf 8389566549) (lf 6789140486433576091660) (lf 8389566549) (lf 8389566549))) (node (node (lf 30239724216359) (lf 864786790262095907) (lf 30239724216359) (lf 30239724216359)) (node (lf 4362592303) (lf 9298059825442386935848) (lf 4362592303) (lf 4362592303)) (node (lf 1826971) (lf 16846258284) (lf 1826971) (lf 1826971)) (node (lf 17249050849) (lf 7305793440084505690132) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 1122313) (lf 3342663) (lf 135253889826896) (lf 1122313)) (node (lf 8707709974640019669132) (lf 117660831105108) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 48933703852041) (lf 1008901980485746734) (lf 48933703852041) (lf 48933703852041)) (node (lf 15906676933) (lf 1130538762775740532) (lf 15906676933) (lf 15906676933))) (node (node (lf 1225023080049508360) (lf 3473789) (lf 9076689898154307928120) (lf 1225023080049508360)) (node (lf 9002857885867424759956) (lf 9297978754052024352796) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 8707854109071898083468) (lf 9298077857433082495048) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16980484301) (lf 7305793433487435923464) (lf 16980484301) (lf 16980484301))) (node (node (lf 1286173) (lf 1008895937332641822) (lf 1286173) (lf 1286173)) (node (lf 101717040857256) (lf 7896071241543333707806) (lf 101717040857256) (lf 101717040857256)) (node (lf 135804250415255) (lf 1130531059349127182) (lf 135804250415255) (lf 135804250415255)) (node (lf 974903) (lf 82472901722126) (lf 974903) (lf 974903))) (node (node (lf 8486285992611741450374) (lf 900818892459933748) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1581121) (lf 7895990184446622285868) (lf 1581121) (lf 1581121)) (node (lf 6241755165) (lf 1130534359360454692) (lf 6241755165) (lf 6241755165)) (node (lf 3457297) (lf 6125057705276382412822) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1204363) (lf 3490079) (lf 135250937036836) (lf 1204363)) (node (lf 11342766217) (lf 1135007172595253302) (lf 11342766217) (lf 11342766217)) (node (lf 1728707) (lf 8265006130714777223212) (lf 1728707) (lf 1728707)) (node (lf 141302345490641) (lf 1130538758749208632) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 13624500363) (lf 3408215) (lf 6789149506826970382372) (lf 13624500363)) (node (lf 12953444525) (lf 7526983236581629083676) (lf 12953444525) (lf 12953444525)) (node (lf 128106595131529) (lf 7896125296833490157620) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040911047) (lf 7969660047360073564168) (lf 16040911047) (lf 16040911047))) (node (node (lf 98966516703378) (lf 819740898585133084) (lf 8707800059272789360708) (lf 98966516703378)) (node (lf 135802505339063) (lf 9298122869240100470812) (lf 135802505339063) (lf 135802505339063)) (node (lf 5436448841) (lf 10402988040) (lf 5436448841) (lf 5436448841)) (node (lf 17248936145) (lf 8707908112678497615880) (lf 17248936145) (lf 17248936145))) (node (node (lf 999903581552459926) (lf 1008898686447255592) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1466539) (lf 7084333443002902364200) (lf 1466539) (lf 1466539)) (node (lf 729175) (lf 16845553686) (lf 729175) (lf 729175)) (node (lf 7852597337) (lf 8560036925811680657422) (lf 7852597337) (lf 7852597337)))) (node (node (node (lf 10000343173) (lf 3408175) (lf 127555697705016) (lf 10000343173)) (node (lf 7181033515) (lf 1008911880586788928) (lf 7181033515) (lf 7181033515)) (node (lf 5839069255) (lf 9298167914032467279916) (lf 5839069255) (lf 5839069255)) (node (lf 1876163) (lf 1130534361642156102) (lf 1876163) (lf 1876163))) (node (node (lf 918820095354028164) (lf 3514795) (lf 8560262117887677497380) (lf 918820095354028164)) (node (lf 12148170899) (lf 6641602571436743295004) (lf 12148170899) (lf 12148170899)) (node (lf 59928820162629) (lf 7896107283534492270646) (lf 59928820162629) (lf 59928820162629)) (node (lf 1049465172316979368) (lf 127552476479496) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 118209782210711) (lf 1008895937198424092) (lf 9003056051943247773766) (lf 118209782210711)) (node (lf 9076653868811560468630) (lf 774706002963824670) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 64327403610181) (lf 1130481581190922252) (lf 64327403610181) (lf 64327403610181)) (node (lf 13651122103080490516530) (lf 91268860657676) (lf 13651122103080490516530) (lf 13651122103080490516530))) (node (node (lf 88255274378863047984037892) (lf 107213927120940) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8389107741) (lf 7527091329569755938856) (lf 8389107741) (lf 8389107741)) (node (lf 761931) (lf 13154607172) (lf 761931) (lf 761931)) (node (lf 139104664527037) (lf 108861583835156) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 4765048839) (lf 3440961) (lf 118760544075846) (lf 4765048839)) (node (lf 11068532865973856010252) (lf 1135017065582231619) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 57729796874311) (lf 864786791604420654) (lf 57729796874311) (lf 57729796874311)) (node (lf 7047258149) (lf 140754334449752) (lf 7047258149) (lf 7047258149))) (node (node (lf 96217938911367) (lf 3252619) (lf 8560262118987189125158) (lf 96217938911367)) (node (lf 134702322573477) (lf 8264925057125391384604) (lf 134702322573477) (lf 134702322573477)) (node (lf 130306155323589) (lf 918839882737614912) (lf 130306155323589) (lf 130306155323589)) (node (lf 13429788191944845590572) (lf 8560036922513145774088) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 5973155849) (lf 864777994370547742) (lf 1153055660595642472) (lf 5973155849)) (node (lf 466997) (lf 8264952079822667284510) (lf 466997) (lf 466997)) (node (lf 12618104419557713788998) (lf 1130534357749841932) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 139104664576181) (lf 7674674273965792755724) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 88859811084653856798556166) (lf 900815587818102830) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 4228309023) (lf 9298077839840896450600) (lf 4228309023) (lf 4228309023)) (node (lf 2056395) (lf 16509747227) (lf 2056395) (lf 2056395)) (node (lf 141304157438144) (lf 7969930269934786052116) (lf 141304157438144) (lf 141304157438144)))) (node (node (node (lf 335881) (lf 3375437) (lf 130856380121176) (lf 335881)) (node (lf 11142112669538808283150) (lf 138549404860500) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 99135164195684672269221896) (lf 9298167915131978907694) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15369543845) (lf 6789032397843495747592) (lf 15369543845) (lf 15369543845))) (node (node (lf 1204243) (lf 3383707) (lf 8781587028970692018232) (lf 1204243)) (node (lf 1499191) (lf 7896071240443822080028) (lf 1499191) (lf 1499191)) (node (lf 7449747527) (lf 963882476215369804) (lf 7449747527) (lf 7449747527)) (node (lf 130307497500845) (lf 9076680864566774104072) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 10478164998020038606860) (lf 1134993975838007326) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 499763) (lf 900806792530427934) (lf 499763) (lf 499763)) (node (lf 135804653068487) (lf 1130537656418992142) (lf 135804653068487) (lf 135804653068487)) (node (lf 7986798679) (lf 90169483231246) (lf 7986798679) (lf 7986798679))) (node (node (lf 31338833174565) (lf 98961684193332) (lf 31338833174565) (lf 31338833174565)) (node (lf 175926223028284) (lf 7379508371979579588652) (lf 175926223028284) (lf 175926223028284)) (node (lf 15101304989) (lf 1130512369261789222) (lf 15101304989) (lf 15101304989)) (node (lf 3375385) (lf 7305658333195195957270) (lf 3375385) (lf 3375385)))))) (node (node (node (node (node (lf 548871) (lf 3522841) (lf 9076626829067826954262) (lf 548871)) (node (lf 57727112241161) (lf 1135006070465912884) (lf 57727112241161) (lf 57727112241161)) (node (lf 12953559225) (lf 9297969755648862617644) (lf 12953559225) (lf 12953559225)) (node (lf 15101321431) (lf 1130537658029604902) (lf 15101321431) (lf 15101321431))) (node (node (lf 92368171745412) (lf 3359055) (lf 134155988795496) (lf 92368171745412)) (node (lf 11745452175) (lf 1135024764781297750) (lf 11745452175) (lf 11745452175)) (node (lf 110514274869385) (lf 9297978767246163886132) (lf 110514274869385) (lf 110514274869385)) (node (lf 7047274535) (lf 6051171642093026263048) (lf 7047274535) (lf 7047274535))) (node (node (lf 14161207443) (lf 3539327) (lf 9002983986652628320312) (lf 14161207443)) (node (lf 65424633258023) (lf 7896107269240841109532) (lf 65424633258023) (lf 65424633258023)) (node (lf 1504262754050588742) (lf 9298167931624653324364) (lf 1504262754050588742) (lf 1504262754050588742)) (node (lf 7449960495) (lf 9002902895471056437256) (lf 7449960495) (lf 7449960495))) (node (node (lf 990878240020267148) (lf 810740302842593320) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 516123) (lf 8265060166213724373022) (lf 516123) (lf 516123)) (node (lf 9076798002144061571222) (lf 1130494775867523092) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 135805928259766) (lf 114358739402766) (lf 135805928259766) (lf 135805928259766)))) (node (node (node (lf 7158066364012550996100) (lf 3162407) (lf 118758396592166) (lf 7158066364012550996100)) (node (lf 15637749925) (lf 900827140743299136) (lf 15637749925) (lf 15637749925)) (node (lf 97926681115943860034904130) (lf 8265042159511796252716) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 9445746397716005191888) (lf 1130522266879852612) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 5167620109) (lf 3391835) (lf 7305739405685070168100) (lf 5167620109)) (node (lf 12953428137) (lf 6346436651858344083484) (lf 12953428137) (lf 12953428137)) (node (lf 8560262142083443769540) (lf 8265105214304626065460) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 9076870068535266164902) (lf 7231799291609604079624) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 2080563207) (lf 900827138327379996) (lf 8707908145663846449220) (lf 2080563207)) (node (lf 135801968418983) (lf 7527028273677414498334) (lf 135801968418983) (lf 135801968418983)) (node (lf 15101206733) (lf 1130511267736879112) (lf 15101206733) (lf 15101206733)) (node (lf 1941737) (lf 9076897037348888281096) (lf 1941737) (lf 1941737))) (node (node (lf 352291) (lf 783720904101576748) (lf 352291) (lf 352291)) (node (lf 9224227824150015983770) (lf 9297942731852075089960) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 729173) (lf 1130534358420930582) (lf 729173) (lf 729173)) (node (lf 1693418338057388088) (lf 7969876223440722624526) (lf 1693418338057388088) (lf 1693418338057388088)))) (node (node (node (lf 13221601413) (lf 3391797) (lf 17181376568) (lf 13221601413)) (node (lf 15772016811) (lf 1135014321366990912) (lf 15772016811) (lf 15772016811)) (node (lf 1035945575462789314) (lf 7896017207143898185774) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1892515) (lf 1130533262801600592) (lf 1892515) (lf 1892515))) (node (node (lf 1171471) (lf 3309923) (lf 1153049058962374692) (lf 1171471)) (node (lf 8929043885775664726162) (lf 774704903452196892) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 100344827939109294114947140) (lf 8265060179407863906358) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15906726059) (lf 17180983304) (lf 15906726059) (lf 15906726059))) (node (node (lf 963870385950048390) (lf 1135014318951071772) (lf 1153040265822011472) (lf 963870385950048390)) (node (lf 35737953558569) (lf 7084333437505344225310) (lf 35737953558569) (lf 35737953558569)) (node (lf 102762089264516544363790356) (lf 1130494775330652172) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16577880243) (lf 118756651761676) (lf 16577880243) (lf 16577880243))) (node (node (lf 99517413499013) (lf 1008900880973979692) (lf 99517413499013) (lf 99517413499013)) (node (lf 12685058205) (lf 864783493069537320) (lf 12685058205) (lf 12685058205)) (node (lf 1810643) (lf 13959913552) (lf 1810643) (lf 1810643)) (node (lf 9335178535360133824700) (lf 130851816718356) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 10134610055) (lf 3178821) (lf 135253218738246) (lf 10134610055)) (node (lf 12684992677) (lf 963882476215304259) (lf 12684992677) (lf 12684992677)) (node (lf 48933703852101) (lf 8265042160611307880494) (lf 48933703852101) (lf 48933703852101)) (node (lf 7852564517) (lf 140754334580840) (lf 7852564517) (lf 7852564517))) (node (node (lf 95668115988614) (lf 3539321) (lf 8560172056890246201400) (lf 95668115988614)) (node (lf 101716973625493) (lf 810733700471226396) (lf 101716973625493) (lf 101716973625493)) (node (lf 130305886822541) (lf 1008911876090396736) (lf 130305886822541) (lf 130305886822541)) (node (lf 15906726093) (lf 7674674271766769500168) (lf 15906726093) (lf 15906726093))) (node (node (lf 1261056277933621256) (lf 918823944785068062) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 106115288719541) (lf 819741999237611550) (lf 106115288719541) (lf 106115288719541)) (node (lf 119311441748167) (lf 10403037198) (lf 119311441748167) (lf 119311441748167)) (node (lf 134706416615604) (lf 1153035863212032012) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 127005338443943) (lf 1008901980485607470) (lf 127005338443943) (lf 127005338443943)) (node (lf 12953575607) (lf 9298167911833444024360) (lf 12953575607) (lf 12953575607)) (node (lf 6510321741) (lf 2097403) (lf 6510321741) (lf 6510321741)) (node (lf 3482023) (lf 108861718052886) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1204357) (lf 3473693) (lf 108862657576996) (lf 1204357)) (node (lf 57728185999369) (lf 100061195821110) (lf 57728185999369) (lf 57728185999369)) (node (lf 565315) (lf 819749695819005996) (lf 565315) (lf 565315)) (node (lf 1585320401323098192) (lf 1130512370469748792) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 109962438189190) (lf 3375445) (lf 135255768875116) (lf 109962438189190)) (node (lf 16040452263) (lf 1135030259721961539) (lf 16040452263) (lf 16040452263)) (node (lf 119310502125705) (lf 7896071253637961613364) (lf 119310502125705) (lf 119310502125705)) (node (lf 7986798631) (lf 7969633025762309292040) (lf 7986798631) (lf 7986798631))) (node (node (lf 5704491029) (lf 878294296783290396) (lf 1153056756886061112) (lf 5704491029)) (node (lf 93696104730989123407855654) (lf 7896125283639350624284) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1712209) (lf 9298167937122211463254) (lf 1712209) (lf 1712209)) (node (lf 16040943791) (lf 8560226073697495678984) (lf 16040943791) (lf 16040943791))) (node (node (lf 1302559) (lf 900812295390167080) (lf 1302559) (lf 1302559)) (node (lf 1548467) (lf 1134993975838146590) (lf 1548467) (lf 1548467)) (node (lf 53332287348821) (lf 1130522263658627092) (lf 53332287348821) (lf 53332287348821)) (node (lf 1112522164304265398) (lf 130851414065166) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 4630585349) (lf 3457321) (lf 134151559610406) (lf 4630585349)) (node (lf 12416524425) (lf 105564055699520) (lf 12416524425) (lf 12416524425)) (node (lf 112713432342661) (lf 8265060173910305767468) (lf 112713432342661) (lf 112713432342661)) (node (lf 1153045214564909264) (lf 1130537660042870852) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 112710479093899) (lf 3539291) (lf 8560172045895129923620) (lf 112710479093899)) (node (lf 105564794618024) (lf 7379454319987958022172) (lf 105564794618024) (lf 105564794618024)) (node (lf 8560262142083443769480) (lf 7527136373262611120182) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7047028777) (lf 90169080578056) (lf 7047028777) (lf 7047028777))) (node (node (lf 47832447049751) (lf 89620667334684) (lf 7969930297422576746566) (lf 47832447049751)) (node (lf 135802505322647) (lf 9297915704756752678942) (lf 135802505322647) (lf 135802505322647)) (node (lf 7718215763) (lf 1130531058946473992) (lf 7718215763) (lf 7718215763)) (node (lf 17248886993) (lf 6789041407241773760524) (lf 17248886993) (lf 17248886993))) (node (node (lf 1400995) (lf 878307491996762156) (lf 1400995) (lf 1400995)) (node (lf 4362575901) (lf 7527082322370501181480) (lf 4362575901) (lf 4362575901)) (node (lf 729161) (lf 16845668388) (lf 729161) (lf 729161)) (node (lf 2056427) (lf 1153035863346249742) (lf 2056427) (lf 2056427)))) (node (node (node (lf 1105927) (lf 3359035) (lf 127556503011396) (lf 1105927)) (node (lf 59926403964965) (lf 109956800512067) (lf 59926403964965) (lf 59926403964965)) (node (lf 1035945575395639430) (lf 7379517380278345973806) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1990851) (lf 140751448268880) (lf 1990851) (lf 1990851))) (node (node (lf 122887) (lf 3228009) (lf 8560118003799113007142) (lf 122887)) (node (lf 64324987297813) (lf 6641611578635998052380) (lf 64324987297813) (lf 64324987297813)) (node (lf 100344827939109294114897932) (lf 9298122883533751631926) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 9224444023324234301610) (lf 7969732104954111623176) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 5972877333) (lf 783715955963707422) (lf 9003074071839315427408) (lf 5972877333)) (node (lf 3825655849) (lf 7895990176750040891422) (lf 3825655849) (lf 3825655849)) (node (lf 1761367) (lf 1130512367516958732) (lf 1761367) (lf 1761367)) (node (lf 7852679253) (lf 134149814779916) (lf 7852679253) (lf 7852679253))) (node (node (lf 8412526037914533249156) (lf 1135014320024813612) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 16980091037) (lf 7527172394363048755240) (lf 16980091037) (lf 16980091037)) (node (lf 1827027) (lf 16846094424) (lf 1827027) (lf 1827027)) (node (lf 25636552766) (lf 7674674278363839266836) (lf 25636552766) (lf 25636552766)))) (node (node (node (lf 13355901063) (lf 3162439) (lf 129756331606096) (lf 13355901063)) (node (lf 15906218125) (lf 1135019269370642508) (lf 15906218125) (lf 15906218125)) (node (lf 48933166948361) (lf 8265060175009817395246) (lf 48933166948361) (lf 48933166948361)) (node (lf 15638241477) (lf 1130537662861443182) (lf 15638241477) (lf 15638241477))) (node (node (lf 5435940873) (lf 3391869) (lf 7674737348549831868472) (lf 5435940873)) (node (lf 134702322458773) (lf 7379517370382741323804) (lf 134702322458773) (lf 134702322458773)) (node (lf 8707800064226900869260) (lf 9298167925027583557696) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16980484325) (lf 8781478916191355863048) (lf 16980484325) (lf 16980484325))) (node (node (lf 1302683) (lf 107212987596830) (lf 1302683) (lf 1302683)) (node (lf 864792845495992488) (lf 7379562407478526738462) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 122610110881943) (lf 1130511268139532302) (lf 122610110881943) (lf 122610110881943)) (node (lf 974963) (lf 1153052355886694412) (lf 974963) (lf 974963))) (node (node (lf 127005875298439) (lf 819754099167117364) (lf 127005875298439) (lf 127005875298439)) (node (lf 12819292319) (lf 7379481350381815316524) (lf 12819292319) (lf 12819292319)) (node (lf 8389369941) (lf 1130512369127571492) (lf 8389369941) (lf 8389369941)) (node (lf 3375377) (lf 134150485868566) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 1204359) (lf 3408159) (lf 129753378816036) (lf 1204359)) (node (lf 101716168335525) (lf 1008906383028650038) (lf 101716168335525) (lf 101716168335525)) (node (lf 1614019) (lf 7527136367765052981292) (lf 1614019) (lf 1614019)) (node (lf 193520556769360) (lf 1130533261190987832) (lf 193520556769360) (lf 193520556769360))) (node (node (lf 13624254603) (lf 3490133) (lf 135256305746036) (lf 13624254603)) (node (lf 96218744414351) (lf 6641539521041959993372) (lf 96218744414351) (lf 96218744414351)) (node (lf 114912455598217) (lf 8265042163909842763828) (lf 114912455598217) (lf 114912455598217)) (node (lf 15638257863) (lf 5534689829625983565832) (lf 15638257863) (lf 15638257863))) (node (node (lf 99516339626117) (lf 783715955829489692) (lf 1153030369411907652) (lf 99516339626117)) (node (lf 135802102669491) (lf 1008892084881096732) (lf 135802102669491) (lf 135802102669491)) (node (lf 6510223433) (lf 1130481580922486792) (lf 6510223433) (lf 6510223433)) (node (lf 1958125) (lf 1153035862943596552) (lf 1958125) (lf 1958125))) (node (node (lf 10551816850382935736334) (lf 92369916166184) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1564851) (lf 7527046293573482151976) (lf 1564851) (lf 1564851)) (node (lf 6510288983) (lf 1130537656821645332) (lf 6510288983) (lf 6510288983)) (node (lf 7986815065) (lf 6125057700878335901710) (lf 7986815065) (lf 7986815065)))) (node (node (node (lf 4630683653) (lf 3457325) (lf 108863999754296) (lf 4630683653)) (node (lf 8560118005452542083208) (lf 963875879145463872) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1026930679425286276) (lf 1135001672419541036) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1892581) (lf 1130522267014070342) (lf 1892581) (lf 1892581))) (node (node (lf 112711552835717) (lf 3440993) (lf 8781541981979301953572) (lf 112711552835717)) (node (lf 3691405331) (lf 8264898035527627112476) (lf 3691405331) (lf 3691405331)) (node (lf 13758980235) (lf 9298023804341949300790) (lf 13758980235) (lf 13758980235)) (node (lf 15638241481) (lf 108860778528776) (lf 15638241481) (lf 15638241481))) (node (node (lf 118209782145171) (lf 963856087936163868) (lf 1153035867104346182) (lf 118209782145171)) (node (lf 9076653869361651925142) (lf 7084324430306089467934) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16309182611) (lf 1130538755527983112) (lf 16309182611) (lf 16309182611)) (node (lf 1153052362330144976) (lf 1153002877862707212) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 24741763391493) (lf 918841537910636588) (lf 24741763391493) (lf 24741763391493)) (node (lf 8389107765) (lf 9297969753449839362088) (lf 8389107765) (lf 8389107765)) (node (lf 14564376776) (lf 12349300792) (lf 14564376776) (lf 14564376776)) (node (lf 1711436585126035516) (lf 90169885884436) (lf 1711436585126035516) (lf 1711436585126035516)))) (node (node (node (lf 2617368583) (lf 3350935) (lf 135253084520516) (lf 2617368583)) (node (lf 11068316684945203691532) (lf 963880284506996808) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 57729259987013) (lf 9297978763947629002798) (lf 57729259987013) (lf 57729259987013)) (node (lf 7315726437) (lf 1130534362850115672) (lf 7315726437) (lf 7315726437))) (node (node (lf 2080497675) (lf 3309933) (lf 8560181054193896308774) (lf 2080497675)) (node (lf 101716973740197) (lf 7527055294175667142684) (lf 101716973740197) (lf 101716973740197)) (node (lf 112713566560397) (lf 7896107289032050409536) (lf 112713566560397) (lf 112713566560397)) (node (lf 59930162339885) (lf 7305658325498614562824) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 3825377289) (lf 819744752982736926) (lf 1153049062452035672) (lf 3825377289)) (node (lf 4362543157) (lf 7379508364282998194206) (lf 4362543157) (lf 4362543157)) (node (lf 65426915254295) (lf 1130522263121756172) (lf 65426915254295) (lf 65426915254295)) (node (lf 8389566517) (lf 1153011673955860492) (lf 8389566517) (lf 8389566517))) (node (node (lf 56628003282983) (lf 864786796906020910) (lf 56628003282983) (lf 56628003282983)) (node (lf 4362592287) (lf 918826688598081576) (lf 4362592287) (lf 4362592287)) (node (lf 1728715) (lf 16846274670) (lf 1728715) (lf 1728715)) (node (lf 17249050817) (lf 7674728321559367811092) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 73735) (lf 3375433) (lf 17181573200) (lf 73735)) (node (lf 1433647) (lf 123156241842260) (lf 1433647) (lf 1433647)) (node (lf 57729796874249) (lf 1135002771931168814) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906676901) (lf 140754334679156) (lf 15906676901) (lf 15906676901))) (node (node (lf 149538950201356) (lf 3506557) (lf 1153030368606601272) (lf 149538950201356)) (node (lf 9002839869819446395028) (lf 7379562406379015110684) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 5436432455) (lf 1008916274136907848) (lf 5436432455) (lf 5436432455)) (node (lf 16980484269) (lf 7674728314962298044424) (lf 16980484269) (lf 16980484269))) (node (node (lf 10478020865789331144716) (lf 1008893184392585246) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 105565532897448) (lf 8265006123018195828766) (lf 105565532897448) (lf 105565532897448)) (node (lf 135804116164807) (lf 1130533258372415502) (lf 135804116164807) (lf 135804116164807)) (node (lf 7986667575) (lf 6789077437138304417806) (lf 7986667575) (lf 7986667575))) (node (node (lf 8486322021408760414342) (lf 900818886352986164) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1441187619047702584) (lf 8264925065921484406828) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 8389369885) (lf 1130538757407031332) (lf 8389369885) (lf 8389369885)) (node (lf 3490065) (lf 6789140491931134230550) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 1335435) (lf 3522847) (lf 17181212708) (lf 1335435)) (node (lf 15637749927) (lf 1135007169977540662) (lf 15637749927) (lf 15637749927)) (node (lf 1613893) (lf 9298023798844391161900) (lf 1613893) (lf 1613893)) (node (lf 123709890961617) (lf 140754334187576) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 7453250302387237781643) (lf 3424599) (lf 7305658340891777351716) (lf 7453250302387237781643)) (node (lf 1433773) (lf 711654508668895260) (lf 1433773) (lf 1433773)) (node (lf 128107668971721) (lf 8265060178308352278580) (lf 128107668971721) (lf 128107668971721)) (node (lf 16040911015) (lf 1153002877594271752) (lf 16040911015) (lf 16040911015))) (node (node (lf 98966046916740) (lf 864780749122306076) (lf 1153035866970128452) (lf 98966046916740)) (node (lf 101717107859607) (lf 9298167905236374257692) (lf 101717107859607) (lf 101717107859607)) (node (lf 6510223437) (lf 16845438984) (lf 6510223437) (lf 6510223437)) (node (lf 2105583) (lf 8781695088973470040072) (lf 2105583) (lf 2105583))) (node (node (lf 999903581552459918) (lf 1008898681950724136) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 2056371) (lf 7379481348182792060968) (lf 2056371) (lf 2056371)) (node (lf 6510288981) (lf 1130494776001740822) (lf 6510288981) (lf 6510288981)) (node (lf 7852597305) (lf 7305739393590442262542) (lf 7852597305) (lf 7852597305)))) (node (node (node (lf 11074084997) (lf 3457327) (lf 129754720993336) (lf 11074084997)) (node (lf 11745468587) (lf 1008911876090257472) (lf 11745468587) (lf 11745468587)) (node (lf 98531217821732469624815622) (lf 7084360467899201519662) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1876131) (lf 1130537660177088582) (lf 1876131) (lf 1876131))) (node (node (lf 918828891447050372) (lf 3539297) (lf 8781623046772594769956) (lf 918828891447050372)) (node (lf 16308936883) (lf 6715389547731715719196) (lf 16308936883) (lf 16308936883)) (node (lf 44535388872717) (lf 8265042165009354391606) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449976939) (lf 129751499767816) (lf 7449976939) (lf 7449976939))) (node (node (lf 118209782145159) (lf 1008892084880957468) (lf 1153049061244076102) (lf 118209782145159)) (node (lf 1515577) (lf 7895981169550786134046) (lf 1515577) (lf 1515577)) (node (lf 48933972254741) (lf 666609712476880908) (lf 48933972254741) (lf 48933972254741)) (node (lf 16577896691) (lf 101164465455116) (lf 16577896691) (lf 16577896691))) (node (node (lf 88255274414891845003001860) (lf 963864884028997667) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12953559221) (lf 7896026211044618059816) (lf 12953559221) (lf 12953559221)) (node (lf 761883) (lf 16845930564) (lf 761883) (lf 761883)) (node (lf 9445872513900345131228) (lf 114359142055956) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 9597689991) (lf 3473729) (lf 127556637229126) (lf 9597689991)) (node (lf 11611234469) (lf 1135017070347386952) (lf 11611234469) (lf 11611234469)) (node (lf 44535120453641) (lf 7896071250339426730030) (lf 44535120453641) (lf 44535120453641)) (node (lf 7852630117) (lf 1130533264412213352) (lf 7852630117) (lf 7852630117))) (node (node (lf 783713206178758790) (lf 3375481) (lf 8707908129171172032550) (lf 783713206178758790)) (node (lf 134702322573461) (lf 9297942725255005323292) (lf 134702322573461) (lf 134702322573461)) (node (lf 114912724033677) (lf 7896125303430559924288) (lf 114912724033677) (lf 114912724033677)) (node (lf 13429720636300764741676) (lf 8707610875103090622472) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 1261038683465875464) (lf 878307491057238046) (lf 1153056760107286632) (lf 1261038683465875464)) (node (lf 4362543145) (lf 9297969747952281223198) (lf 4362543145) (lf 4362543145)) (node (lf 12617969311018801217558) (lf 1130537656284774412) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 139104664461493) (lf 1153022669072302092) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 88859811120682653817520134) (lf 918829992434565166) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 516151) (lf 1008898681950863400) (lf 516151) (lf 516151)) (node (lf 1663131) (lf 16510050422) (lf 1663131) (lf 1663131)) (node (lf 3187075) (lf 8560226080294565445652) (lf 3187075) (lf 3187075)))) (node (node (node (lf 598025) (lf 3391821) (lf 134154915053656) (lf 598025)) (node (lf 11142328842320922066958) (lf 138546787287107) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 99135754527523827993837576) (lf 7084369478396991160372) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 1892455) (lf 7674476113383164837896) (lf 1892455) (lf 1892455))) (node (node (lf 10134659219) (lf 3408255) (lf 9002947957855609290808) (lf 10134659219)) (node (lf 31339772796967) (lf 8265006121918684200988) (lf 31339772796967) (lf 31339772796967)) (node (lf 5436399631) (lf 1008918473160163404) (lf 5436399631) (lf 5436399631)) (node (lf 139104127393965) (lf 1153029265873731592) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 85837127663780156267462668) (lf 1135014319085289502) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 499755) (lf 8265042151815214858270) (lf 499755) (lf 499755)) (node (lf 135804653068439) (lf 1130538755930636302) (lf 135804653068439) (lf 135804653068439)) (node (lf 7986667575) (lf 91268994875406) (lf 7986667575) (lf 7986667575))) (node (node (lf 22542605918217) (lf 1008905283517022260) (lf 22542605918217) (lf 22542605918217)) (node (lf 175926223028280) (lf 7527082324569524437036) (lf 175926223028280) (lf 175926223028280)) (node (lf 16980353229) (lf 1130522264866586662) (lf 16980353229) (lf 16980353229)) (node (lf 3408153) (lf 8560036930209727168534) (lf 3408153) (lf 3408153)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3375389) (lf 1153035863883120662) (lf 77978150488493595035746308)) (node (lf 31338833158153) (lf 864791194952532022) (lf 31338833158153) (lf 31338833158153)) (node (lf 141300197728441) (lf 7084369473998944649260) (lf 141300197728441) (lf 141300197728441)) (node (lf 15101321375) (lf 1130538757541249062) (lf 15101321375) (lf 15101321375))) (node (node (lf 109960357789828) (lf 3408207) (lf 135255500439656) (lf 109960357789828)) (node (lf 16040452267) (lf 1135024762163740739) (lf 16040452267) (lf 16040452267)) (node (lf 119311039013063) (lf 7379562419573154644020) (lf 119311039013063) (lf 119311039013063)) (node (lf 7986864231) (lf 6124958618387998687240) (lf 7986864231) (lf 7986864231))) (node (node (lf 7748434236364146507923) (lf 734173611149213724) (lf 9076770962947600744504) (lf 7748434236364146507923)) (node (lf 65425170161703) (lf 8265042150715703230492) (lf 65425170161703) (lf 65425170161703)) (node (lf 1504246260973486094) (lf 1008923970718318676) (lf 1504246260973486094) (lf 1504246260973486094)) (node (lf 909415) (lf 9076689871766028861448) (lf 909415) (lf 909415))) (node (node (lf 990895282651873428) (lf 819747502097350696) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 417835) (lf 9298077834343338311710) (lf 417835) (lf 417835)) (node (lf 9076770979996205891734) (lf 1130504671472320532) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 135805928128694) (lf 118756785979406) (lf 135805928128694) (lf 135805928128694)))) (node (node (node (lf 1089541) (lf 3211559) (lf 127554489745446) (lf 1089541)) (node (lf 101716168319113) (lf 918839888039215168) (lf 101716168319113) (lf 101716168319113)) (node (lf 97926681079912863791333380) (lf 9298059827641410191404) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1013431976714764496) (lf 1130531062973005892) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 5167751181) (lf 3440987) (lf 7969822192339821985828) (lf 5167751181)) (node (lf 1417385) (lf 6420223628153316507676) (lf 1417385) (lf 1417385)) (node (lf 7969930299079227113608) (lf 9298122882434240004148) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1908841) (lf 7305586267904576503816) (lf 1908841) (lf 1908841))) (node (node (lf 3691241495) (lf 918823944650850332) (lf 1153049061109858372) (lf 3691241495)) (node (lf 135801968418967) (lf 756691604454309918) (lf 135801968418967) (lf 135801968418967)) (node (lf 15101206729) (lf 1130512367248523272) (lf 15101206729) (lf 15101206729)) (node (lf 17248919761) (lf 1153055654153191432) (lf 17248919761) (lf 17248919761))) (node (node (lf 417827) (lf 810742501865848876) (lf 417827) (lf 417827)) (node (lf 1548349) (lf 6715425583125804515368) (lf 1548349) (lf 1548349)) (node (lf 6510288969) (lf 1130537656955863062) (lf 6510288969) (lf 6510288969)) (node (lf 1693417238545760312) (lf 7674737325460087685134) (lf 1693417238545760312) (lf 1693417238545760312)))) (node (node (node (lf 11074183301) (lf 3424565) (lf 108864805060676) (lf 11074183301)) (node (lf 8633859947400709554314) (lf 918844280247222339) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 963880284776317062) (lf 8264952088618760306734) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1990891) (lf 1130534362313244752) (lf 1990891) (lf 1990891))) (node (node (lf 3154239499) (lf 3342691) (lf 9076870031144286797860) (lf 3154239499)) (node (lf 1482805) (lf 7895981168451274506268) (lf 1482805) (lf 1482805)) (node (lf 100344237589254090412032012) (lf 1008906378532257846) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16040943819) (lf 6125057697579801018376) (lf 16040943819) (lf 16040943819))) (node (node (lf 963870386419851398) (lf 756694358199435294) (lf 8707908152260916215888) (lf 963870386419851398)) (node (lf 4362543159) (lf 7379481342685233922078) (lf 4362543159) (lf 4362543159)) (node (lf 102762974726248130400632852) (lf 1130504670935449612) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 9224480056519836713138) (lf 127552744914956) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 6641602578041397330052) (lf 1008913530458210348) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 16980091061) (lf 7896071247040891846696) (lf 16980091061) (lf 16980091061)) (node (lf 1810635) (lf 16846028880) (lf 1810635) (lf 1810635)) (node (lf 7986864191) (lf 134150351650836) (lf 7986864191) (lf 7986864191)))) (node (node (node (lf 11208351879) (lf 3195205) (lf 17181491270) (lf 11208351879)) (node (lf 11611185293) (lf 1008918477656555596) (lf 11611185293) (lf 11611185293)) (node (lf 57729796874309) (lf 9298059828740921819182) (lf 57729796874309) (lf 57729796874309)) (node (lf 6778560549) (lf 1130534364192292972) (lf 6778560549) (lf 6778560549))) (node (node (lf 783713206178758790) (lf 3187075) (lf 8707746009480191049784) (lf 783713206178758790)) (node (lf 134702591025317) (lf 8264952078723155656732) (lf 134702591025317) (lf 134702591025317)) (node (lf 130306960629901) (lf 1135012667535818816) (lf 130306960629901) (lf 130306960629901)) (node (lf 15906726061) (lf 7969822176946659196936) (lf 15906726061) (lf 15906726061))) (node (node (lf 237595) (lf 918821190502998046) (lf 237595) (lf 237595)) (node (lf 101717107974313) (lf 7896026205547059920926) (lf 101717107974313) (lf 101717107974313)) (node (lf 135804250415315) (lf 16845488142) (lf 135804250415315) (lf 135804250415315)) (node (lf 1135041812513980596) (lf 9076770938758344933388) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 100616656707719) (lf 1008913530592428078) (lf 100616656707719) (lf 100616656707719)) (node (lf 12953575599) (lf 6641611587432091074604) (lf 12953575599) (lf 12953575599)) (node (lf 8389402717) (lf 1130494776941264932) (lf 8389402717) (lf 8389402717)) (node (lf 3514795) (lf 118757322850326) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1335429) (lf 3490077) (lf 114360215797796) (lf 1335429)) (node (lf 10920724715757726105608) (lf 963870386754863158) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 581699) (lf 8264961094718503436332) (lf 581699) (lf 581699)) (node (lf 1585320401323098192) (lf 1130517868027969592) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 109962438189188) (lf 3391829) (lf 17181802604) (lf 109962438189188)) (node (lf 12819226767) (lf 1135030264486920288) (lf 12819226767) (lf 12819226767)) (node (lf 128106595147913) (lf 8265006135112823734324) (lf 128106595147913) (lf 128106595147913)) (node (lf 6912794663) (lf 8559928836122088685576) (lf 6912794663) (lf 6912794663))) (node (node (lf 5704687637) (lf 774708756574732316) (lf 7674737355146901635140) (lf 5704687637)) (node (lf 93696104730989123407855638) (lf 8265060165114212745244) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 5436448841) (lf 137997836312584) (lf 5436448841) (lf 5436448841)) (node (lf 16040911023) (lf 8707800026287440527368) (lf 16040911023) (lf 16040911023))) (node (node (lf 1288046537603203086) (lf 900827139132686376) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 1548459) (lf 9298122870339612098590) (lf 1548459) (lf 1548459)) (node (lf 48934106603593) (lf 1130531059751780372) (lf 48934106603593) (lf 48934106603593)) (node (lf 7986913385) (lf 134149948997646) (lf 7986913385) (lf 7986913385)))) (node (node (node (lf 2483134469) (lf 3375405) (lf 135251071254566) (lf 2483134469)) (node (lf 15637881001) (lf 105558753960000) (lf 15637881001) (lf 15637881001)) (node (lf 1026932878649893058) (lf 9298077842039919706156) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1153045214430691536) (lf 1130538759554515012) (lf 1153045214430691536) (lf 1153045214430691536))) (node (node (lf 112711552835723) (lf 3318163) (lf 9076680879959936892964) (lf 112711552835723)) (node (lf 1466419) (lf 7527028272577902870556) (lf 1466419) (lf 1466419)) (node (lf 8560262142083443753096) (lf 864791189650931766) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 13282128667113555558440) (lf 91268592222216) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 84023517546408279781031942) (lf 85767544659996) (lf 8560226107782356140102) (lf 84023517546408279781031942)) (node (lf 135801968320663) (lf 6420241643651337650206) (lf 135801968320663) (lf 135801968320663)) (node (lf 5839151123) (lf 1130533257969762312) (lf 5839151123) (lf 5839151123)) (node (lf 2105577) (lf 1152999579327774732) (lf 2105577) (lf 2105577))) (node (node (lf 1466531) (lf 900814488306475052) (lf 1466531) (lf 1466531)) (node (lf 8389140541) (lf 810740297540993064) (lf 8389140541) (lf 8389140541)) (node (lf 123709622509769) (lf 11141341222) (lf 123709622509769) (lf 123709622509769)) (node (lf 2072701) (lf 82473304375316) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1543577607) (lf 3391803) (lf 129755526299716) (lf 1543577607)) (node (lf 33538124849165) (lf 109964249694280) (lf 33538124849165) (lf 33538124849165)) (node (lf 1646665) (lf 7527091332868290822190) (lf 1646665) (lf 1646665)) (node (lf 1990819) (lf 140754334384208) (lf 1990819) (lf 1990819))) (node (node (lf 3154370575) (lf 3178861) (lf 8707691956389057855526) (lf 3154370575)) (node (lf 93089501971846011145191444) (lf 6715398554930970476572) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 114912724082885) (lf 9298167919530025418806) (lf 114912724082885) (lf 114912724082885)) (node (lf 1941613) (lf 8560027915313891016712) (lf 1941613) (lf 1941613))) (node (node (lf 3825393673) (lf 783713201077731358) (lf 1153052360450097232) (lf 3825393673)) (node (lf 466999) (lf 8264925058224903012382) (lf 466999) (lf 466999)) (node (lf 48934106587207) (lf 936833944040112140) (lf 48934106587207) (lf 48934106587207)) (node (lf 64329148440629) (lf 135249326424076) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 8412526040113556504708) (lf 810743601377476654) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1564735) (lf 900812290088566824) (lf 1564735) (lf 1564735)) (node (lf 1827019) (lf 16846225512) (lf 1827019) (lf 1827019)) (node (lf 25636487230) (lf 7969822183543728963604) (lf 25636487230) (lf 25636487230)))) (node (node (node (lf 13356032135) (lf 3211591) (lf 130855843250256) (lf 13356032135)) (node (lf 103915460010125) (lf 117658683621460) (lf 103915460010125) (lf 103915460010125)) (node (lf 57729259970569) (lf 9298077843139431333934) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638241445) (lf 1130538762373087342) (lf 15638241445) (lf 15638241445))) (node (node (lf 5435924489) (lf 3416479) (lf 8560181064089500958776) (lf 5435924489)) (node (lf 6936804533563976614036) (lf 819740899725983772) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 8707854109071898132620) (lf 918844280784126024) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15906676941) (lf 9076626821371245559816) (lf 15906676941) (lf 15906676941))) (node (node (lf 1269907) (lf 963859941058854942) (lf 1269907) (lf 1269907)) (node (lf 864792845495992488) (lf 7527136360068471586846) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 135804250415303) (lf 1130512367651176462) (lf 135804250415303) (lf 135804250415303)) (node (lf 974951) (lf 81373390077966) (lf 974951) (lf 974951))) (node (node (lf 6715398561535624495238) (lf 864790095440904244) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12819226783) (lf 7527055302971760164908) (lf 12819226783) (lf 12819226783)) (node (lf 6241820701) (lf 1130531060825522212) (lf 6241820701) (lf 6241820701)) (node (lf 3408145) (lf 135249997512726) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 1335431) (lf 3440927) (lf 130852890460196) (lf 1335431)) (node (lf 92919941079177) (lf 1008906378532118582) (lf 92919941079177) (lf 92919941079177)) (node (lf 1630403) (lf 864785692092792876) (lf 1630403) (lf 1630403)) (node (lf 123710025179345) (lf 1130534360702631992) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 11476787339) (lf 3539285) (lf 17181868148) (lf 11476787339)) (node (lf 8781505959233624260750) (lf 7084261378811794538524) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 128107668906181) (lf 9298059832039456702516) (lf 128107668906181) (lf 128107668906181)) (node (lf 15638257831) (lf 81372987424776) (lf 15638257831) (lf 15638257831))) (node (node (lf 810733704834072708) (lf 810737553593761820) (lf 7969930296323065118788) (lf 810733704834072708)) (node (lf 105015777091751) (lf 1134992876326518812) (lf 105015777091751) (lf 105015777091751)) (node (lf 663625) (lf 1130484879457419272) (lf 663625) (lf 663625)) (node (lf 17248936169) (lf 8560262102494514708488) (lf 17248936169) (lf 17248936169))) (node (node (lf 855771350710796430) (lf 92364614426664) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1564843) (lf 8264916056523206393896) (lf 1564843) (lf 1564843)) (node (lf 6510288983) (lf 140754333892628) (lf 6510288983) (lf 6510288983)) (node (lf 7986815033) (lf 6789140487533087719438) (lf 7986815033) (lf 7986815033)))) (node (node (node (lf 4630814725) (lf 3506477) (lf 114361557975096) (lf 4630814725)) (node (lf 1400875) (lf 963877535526600768) (lf 1400875) (lf 1400875)) (node (lf 1026932878448541828) (lf 8265105209906579554348) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1925349) (lf 1130531063107223622) (lf 1925349) (lf 1925349))) (node (node (lf 112711552966797) (lf 3473761) (lf 9002902910864219226148) (lf 112711552966797)) (node (lf 7717969971) (lf 9297915703657241051164) (lf 7717969971) (lf 7717969971)) (node (lf 1053954476615417994) (lf 7527172402059630149686) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 15638241449) (lf 114358336749576) (lf 15638241449) (lf 15638241449))) (node (node (lf 100615985488007) (lf 963877533110681628) (lf 8560262136579375169606) (lf 100615985488007)) (node (lf 9076626847213796245654) (lf 7379472335485979164702) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1089988771729391762) (lf 140747891343368) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 7986913395) (lf 82472767504396) (lf 7986913395) (lf 7986913395))) (node (node (lf 55528894341157) (lf 94568939421740) (lf 55528894341157) (lf 55528894341157)) (node (lf 4094009373) (lf 7084369471799921393704) (lf 4094009373) (lf 4094009373)) (node (lf 15034163400) (lf 16845832248) (lf 15034163400) (lf 15034163400)) (node (lf 14020088509751603462204) (lf 101165002326036) (lf 14020088509751603462204) (lf 14020088509751603462204)))) (node (node (node (lf 2617434119) (lf 3375425) (lf 17181474884) (lf 2617434119)) (node (lf 11068532857727317475340) (lf 1008916280780783688) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 40136939708425) (lf 7379562416274619760686) (lf 40136939708425) (lf 40136939708425)) (node (lf 7852597349) (lf 1130537661385048152) (lf 7852597349) (lf 7852597349))) (node (node (lf 3154370575) (lf 3482023) (lf 8560226090190170095654) (lf 3154370575)) (node (lf 101716973740181) (lf 783712102706954268) (lf 101716973740181) (lf 101716973740181)) (node (lf 130305886871693) (lf 8265042170506912530496) (lf 130305886871693) (lf 130305886871693)) (node (lf 68726792233005) (lf 7674593206973476683784) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 5972860937) (lf 819741998096760862) (lf 1153055659521900632) (lf 5972860937)) (node (lf 3825639465) (lf 7527082316872943042590) (lf 3825639465) (lf 3825639465)) (node (lf 65426781003847) (lf 1130531059214909452) (lf 65426781003847) (lf 65426781003847)) (node (lf 7852433461) (lf 7674593209172499939340) (lf 7852433461) (lf 7852433461))) (node (node (lf 56628540203047) (lf 864786790463569966) (lf 56628540203047) (lf 56628540203047)) (node (lf 532543) (lf 7896125290236420390952) (lf 532543) (lf 532543)) (node (lf 2056403) (lf 16375832692) (lf 2056403) (lf 2056403)) (node (lf 141304224555201) (lf 8560172037099036901396) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 73733) (lf 3408201) (lf 127557845188696) (lf 73733)) (node (lf 61026049810471) (lf 123151745450051) (lf 61026049810471) (lf 61026049810471)) (node (lf 57730333745161) (lf 8265105211006091182126) (lf 57730333745161) (lf 57730333745161)) (node (lf 16443547845) (lf 140754334695542) (lf 16443547845) (lf 16443547845))) (node (node (lf 149538950201352) (lf 3539325) (lf 8560226100085774745656) (lf 149538950201352)) (node (lf 9002857884217955877012) (lf 7527136358968959959068) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 7449747531) (lf 1135017065582329928) (lf 7449747531) (lf 7449747531)) (node (lf 15906480301) (lf 7969876220142187741192) (lf 15906480301) (lf 15906480301))) (node (node (lf 10478164980977407000588) (lf 1008913529518686238) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 105565532881064) (lf 9298023791147809767454) (lf 105565532881064) (lf 105565532881064)) (node (lf 118211661586583) (lf 1071941932995690510) (lf 118211661586583) (lf 118211661586583)) (node (lf 7986896983) (lf 7674521152677973508110) (lf 7986896983) (lf 7986896983))) (node (node (lf 8486322024707295297670) (lf 918833290969448500) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1441187619047702584) (lf 9297942734051098345516) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15101305037) (lf 1130504672680280102) (lf 15101305037) (lf 15101305037)) (node (lf 3522833) (lf 8560027923010472411158) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 1597579) (lf 3178789) (lf 101166210285606) (lf 1597579)) (node (lf 101716168335497) (lf 1135014320695902262) (lf 101716168335497) (lf 101716168335497)) (node (lf 46734412161093) (lf 7527172396562072010796) (lf 46734412161093) (lf 46734412161093)) (node (lf 141302345474265) (lf 1130512371275055172) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 1155085) (lf 3473751) (lf 7969741127546529169444) (lf 1155085)) (node (lf 12953444521) (lf 7895918118056491204636) (lf 12953444521) (lf 12953444521)) (node (lf 119311039013001) (lf 9298077846437966217268) (lf 119311039013001) (lf 119311039013001)) (node (lf 16577781959) (lf 82472499068936) (lf 16577781959) (lf 16577781959))) (node (node (lf 98966516703364) (lf 864776894858919964) (lf 8560262135479863541828) (lf 98966516703364)) (node (lf 135802102669479) (lf 6420223629252828135454) (lf 135802102669479) (lf 135802102669479)) (node (lf 6510223433) (lf 1130493675550572552) (lf 6510223433) (lf 6510223433)) (node (lf 1958097) (lf 9003056017858387312648) (lf 1958097) (lf 1958097))) (node (node (lf 8191210140077751713934) (lf 1008913530189774888) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1400987) (lf 7527055300772736909352) (lf 1400987) (lf 1400987)) (node (lf 6510288981) (lf 1130504671606538262) (lf 6510288981) (lf 6510288981)) (node (lf 7852466233) (lf 7674674275065304383502) (lf 7852466233) (lf 7852466233)))) (node (node (node (lf 13221568645) (lf 3506479) (lf 130854232637496) (lf 13221568645)) (node (lf 11611234443) (lf 1008913531800387648) (lf 11611234443) (lf 11611234443)) (node (lf 127008023060679) (lf 7379508373079091216430) (lf 127008023060679) (lf 127008023060679)) (node (lf 1925351) (lf 140754334302278) (lf 1925351) (lf 1925351))) (node (node (lf 918828892453707914) (lf 3162467) (lf 9076770951952484466724) (lf 918828892453707914)) (node (lf 12282388627) (lf 7084324429206577840156) (lf 12282388627) (lf 12282388627)) (node (lf 59928820162573) (lf 9298059833138968330294) (lf 59928820162573) (lf 59928820162573)) (node (lf 7449960491) (lf 130851011411976) (lf 7449960491) (lf 7449960491))) (node (node (lf 819742003734659206) (lf 1008913529384468508) (lf 1153055658313941062) (lf 819742003734659206)) (node (lf 35737953558581) (lf 8264916051025648255006) (lf 35737953558581) (lf 35737953558581)) (node (lf 64327403610133) (lf 1130484879725854732) (lf 64327403610133) (lf 64327403610133)) (node (lf 16443662547) (lf 107761535320076) (lf 16443662547) (lf 16443662547))) (node (node (lf 88255274414894044026257412) (lf 963864889196724268) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12953559197) (lf 8264961092519480180776) (lf 12953559197) (lf 12953559197)) (node (lf 680011) (lf 13288128539) (lf 680011) (lf 680011)) (node (lf 9445872513900345131196) (lf 118757188632596) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 10134560903) (lf 3506497) (lf 129755660517446) (lf 10134560903)) (node (lf 11611234445) (lf 112155823800355) (lf 11611234445) (lf 11611234445)) (node (lf 57730333745223) (lf 8265006131814288850990) (lf 57730333745223) (lf 57730333745223)) (node (lf 7315693637) (lf 1130534363923857512) (lf 7315693637) (lf 7315693637))) (node (node (lf 86871016292486) (lf 3408249) (lf 9076843010646034153510) (lf 86871016292486)) (node (lf 103916265447589) (lf 7084360458003596869660) (lf 103916265447589) (lf 103916265447589)) (node (lf 121510062301325) (lf 8265060184905422045248) (lf 121510062301325) (lf 121510062301325)) (node (lf 13429788191944845393964) (lf 1153012773199069192) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 1261056275651919880) (lf 900809546275553310) (lf 1153056760912593012) (lf 1261056275651919880)) (node (lf 4362543145) (lf 7084369466302363254814) (lf 4362543145) (lf 4362543145)) (node (lf 12618104419557713788950) (lf 1130538755796418572) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 138554908754148) (lf 1153029266142167052) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 88859811120685952352403462) (lf 918829986596020270) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 4228243487) (lf 1134999473396285480) (lf 4228243487) (lf 4228243487)) (node (lf 9224371956932425629850) (lf 16846340214) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3293443) (lf 9002947938064399990804) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4899282953) (lf 3440973) (lf 135254426697816) (lf 4899282953)) (node (lf 11142328850567594852366) (lf 138551552344148) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 114912455614661) (lf 7379517383576880857140) (lf 114912455614661) (lf 114912455614661)) (node (lf 7449944167) (lf 1152998479547695112) (lf 7449944167) (lf 7449944167))) (node (node (lf 12013707411) (lf 3441023) (lf 9076734934150581715000) (lf 12013707411)) (node (lf 31339772698647) (lf 9298023790048298139676) (lf 31339772698647) (lf 31339772698647)) (node (lf 7449747471) (lf 1135019264605585484) (lf 7449747471) (lf 7449747471)) (node (lf 9298226494919463764140) (lf 7674737322161552801800) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 103914386137229) (lf 774711505823563816) (lf 103914386137229) (lf 103914386137229)) (node (lf 499739) (lf 9298059819944828796958) (lf 499739) (lf 499739)) (node (lf 135804116066455) (lf 140754333843470) (lf 135804116066455) (lf 135804116066455)) (node (lf 135805995245751) (lf 101164599672846) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 57727112241189) (lf 1008905279020490804) (lf 57727112241189) (lf 57727112241189)) (node (lf 175926223011896) (lf 810742496564248620) (lf 175926223011896) (lf 175926223011896)) (node (lf 14832738461) (lf 1130531060959739942) (lf 14832738461) (lf 14832738461)) (node (lf 3424537) (lf 7674674279463350894614) (lf 3424537) (lf 3424537)))))) (node (node (node (node (node (lf 1106053) (lf 3391773) (lf 91270471270436) (lf 1106053)) (node (lf 57728185999397) (lf 864791188510081078) (lf 57728185999397) (lf 57728185999397)) (node (lf 17248559289) (lf 7379517379178834346028) (lf 17248559289) (lf 17248559289)) (node (lf 14967038111) (lf 140754334040102) (lf 14967038111) (lf 14967038111))) (node (node (lf 900812293645844612) (lf 3457359) (lf 17181769832) (lf 900812293645844612)) (node (lf 12819226791) (lf 1135024766928781398) (lf 12819226791) (lf 12819226791)) (node (lf 114912455614601) (lf 7527136372163099492404) (lf 114912455614601) (lf 114912455614601)) (node (lf 7449927719) (lf 6789041405042750504968) (lf 7449927719) (lf 7449927719))) (node (node (lf 1220629) (lf 711654507528044572) (lf 8707908139066776682552) (lf 1220629)) (node (lf 65424633159703) (lf 9298059818845317169180) (lf 65424633159703) (lf 65424633159703)) (node (lf 1504262754050588686) (lf 1135024762163740756) (lf 1504262754050588686) (lf 1504262754050588686)) (node (lf 7449927727) (lf 1153030365385375752) (lf 7449927727) (lf 7449927727))) (node (node (lf 990895282651873420) (lf 864783498371137576) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 11584834534455200006170) (lf 963857187447930910) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 9076798002144061472918) (lf 936830091722448916) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1112522164304265398) (lf 127552879132686) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 872488965) (lf 3309863) (lf 129753513033766) (lf 872488965)) (node (lf 128105521160357) (lf 918839882200670272) (lf 128105521160357) (lf 128105521160357)) (node (lf 97926681115941660810297348) (lf 918828887621337132) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1153045214564942040) (lf 1130533261996294212) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 42334217805837) (lf 3473755) (lf 8560118002699601379364) (lf 42334217805837)) (node (lf 1581229) (lf 6641584557038233780252) (lf 1581229) (lf 1581229)) (node (lf 8560226109437932765320) (lf 9298167918430513791028) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7047274537) (lf 7969669054559328321544) (lf 7047274537) (lf 7047274537))) (node (node (lf 5838725143) (lf 918820090991370268) (lf 1153051260133146692) (lf 5838725143)) (node (lf 105015642742935) (lf 7895963155152276619294) (lf 105015642742935) (lf 105015642742935)) (node (lf 1728595) (lf 1130517864806744072) (lf 1728595) (lf 1728595)) (node (lf 2105581) (lf 1153056753664835592) (lf 2105581) (lf 2105581))) (node (node (lf 1351843) (lf 819749701120606252) (lf 1351843) (lf 1351843)) (node (lf 4362575925) (lf 7084360464600666636328) (lf 4362575925) (lf 4362575925)) (node (lf 6510288969) (lf 1130538756467507222) (lf 6510288969) (lf 6510288969)) (node (lf 2072827) (lf 8781587005880947834894) (lf 2072827) (lf 2072827)))) (node (node (node (lf 13221666949) (lf 3359031) (lf 114362363281476) (lf 13221666949)) (node (lf 1417261) (lf 918844288233209928) (lf 1417261) (lf 1417261)) (node (lf 1035937878814244998) (lf 9297969756748374245422) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1925315) (lf 1130537660848177232) (lf 1925315) (lf 1925315))) (node (node (lf 122891) (lf 3178857) (lf 7305739406784581795878) (lf 122891)) (node (lf 31339638464533) (lf 8264916049926136627228) (lf 31339638464533) (lf 31339638464533)) (node (lf 100344827885064449117683724) (lf 1135007169977679926) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16040943787) (lf 6789140484234552836104) (lf 16040943787) (lf 16040943787))) (node (node (lf 1543675913) (lf 774708756708950046) (lf 9003056057440805912656) (lf 1543675913)) (node (lf 4362543159) (lf 7527055295275178770462) (lf 4362543159) (lf 4362543159)) (node (lf 102762974708232082422267924) (lf 882790748511567884) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 2007157) (lf 129751768203276) (lf 2007157) (lf 2007157))) (node (node (lf 8412526040113757855906) (lf 1135001675037114412) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12684992669) (lf 8265006128515753967656) (lf 12684992669) (lf 12684992669)) (node (lf 2056413) (lf 14496235547) (lf 2056413) (lf 2056413)) (node (lf 25636552814) (lf 135249863294996) (lf 25636552814) (lf 25636552814)))) (node (node (node (lf 13355835527) (lf 3227973) (lf 118761215164496) (lf 13355835527)) (node (lf 15906218149) (lf 1008918479804039244) (lf 15906218149) (lf 15906218149)) (node (lf 44535120437257) (lf 918829987132964910) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906709733) (lf 1130537662727225452) (lf 15906709733) (lf 15906709733))) (node (node (lf 1006739465) (lf 3219847) (lf 9002893914660080746552) (lf 1006739465)) (node (lf 134702591025301) (lf 9297969746852769595420) (lf 134702591025301) (lf 134702591025301)) (node (lf 8707854109071898132676) (lf 8265105220901695832128) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 139104127639757) (lf 8560117987306438590472) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 253979) (lf 89620801552414) (lf 253979) (lf 253979)) (node (lf 106115288719529) (lf 8264961087021922041886) (lf 106115288719529) (lf 106115288719529)) (node (lf 119311441748119) (lf 1130494775464869902) (lf 119311441748119) (lf 119311441748119)) (node (lf 138554908639412) (lf 1153049057351761932) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 100617059360903) (lf 1135002774548742190) (lf 100617059360903) (lf 100617059360903)) (node (lf 12953575583) (lf 6715398563727063498796) (lf 12953575583) (lf 12953575583)) (node (lf 6510321693) (lf 1130504672546062372) (lf 6510321693) (lf 6510321693)) (node (lf 3547567) (lf 127553416003606) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1597573) (lf 3522845) (lf 118758262374436) (lf 1597573)) (node (lf 10920940896786378440740) (lf 963870381587324982) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 614467) (lf 9297978762848117375020) (lf 614467) (lf 614467)) (node (lf 193520556802136) (lf 1130522266074546232) (lf 193520556802136) (lf 193520556802136))) (node (node (lf 9597722763) (lf 3424597) (lf 135255903092846) (lf 9597722763)) (node (lf 16040583343) (lf 6346391615862070296604) (lf 16040583343) (lf 16040583343)) (node (lf 119311039013061) (lf 9298023803242437673012) (lf 119311039013061) (lf 119311039013061)) (node (lf 16040927463) (lf 8781289765007005958152) (lf 16040927463) (lf 16040927463))) (node (node (lf 46732801187861) (lf 774704902311346204) (lf 7969885260326791331908) (lf 46732801187861)) (node (lf 101717107957927) (lf 9298077833243826683932) (lf 101717107957927) (lf 101717107957927)) (node (lf 6510223437) (lf 138005084799003) (lf 6510223437) (lf 6510223437)) (node (lf 131407344877742) (lf 9002947931467330224136) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1288063580369010710) (lf 918826693899681832) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 1548443) (lf 9298167906335885885470) (lf 1548443) (lf 1548443)) (node (lf 5973401685) (lf 1130533258775068692) (lf 5973401685) (lf 5973401685)) (node (lf 7986913369) (lf 135249460641806) (lf 7986913369) (lf 7986913369)))) (node (node (node (lf 4630618117) (lf 3391789) (lf 17181229094) (lf 4630618117)) (node (lf 15637749897) (lf 107215269298240) (lf 15637749897) (lf 15637749897)) (node (lf 918844288368394372) (lf 963864884029325356) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 876645) (lf 140754334285892) (lf 876645) (lf 876645))) (node (node (lf 95118293049477) (lf 3375457) (lf 7969885242734605287460) (lf 95118293049477)) (node (lf 3691421747) (lf 756690504942682140) (lf 3691421747) (lf 3691421747)) (node (lf 630859) (lf 7896071254737473241142) (lf 630859) (lf 630859)) (node (lf 15638257865) (lf 101164197019656) (lf 15638257865) (lf 15638257865))) (node (node (lf 100615985488019) (lf 107212853379100) (lf 8707800060372300988486) (lf 100615985488019)) (node (lf 7010591510958326464662) (lf 6641602572536254922782) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16309215443) (lf 1130534357481406472) (lf 16309215443) (lf 16309215443)) (node (lf 1908945) (lf 81373255860236) (lf 1908945) (lf 1908945))) (node (node (lf 1351717) (lf 900827139401121836) (lf 1351717) (lf 1351717)) (node (lf 4094074925) (lf 7896017203845363302440) (lf 4094074925) (lf 4094074925)) (node (lf 123159866687688) (lf 16845684774) (lf 123159866687688) (lf 123159866687688)) (node (lf 1711436585663037532) (lf 6789077440436839301140) (lf 1711436585663037532) (lf 1711436585663037532)))) (node (node (node (lf 2617319431) (lf 3473723) (lf 130855037943876) (lf 2617319431)) (node (lf 59927477723173) (lf 963880282359513160) (lf 59927477723173) (lf 59927477723173)) (node (lf 44535120453701) (lf 7896026214343152943150) (lf 44535120453701) (lf 44535120453701)) (node (lf 8929278100447367282850) (lf 1130531064315183192) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 253967) (lf 3195245) (lf 1153022670817132582) (lf 253967)) (node (lf 93091568025198314593337364) (lf 7084333436405832597532) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 114912724082829) (lf 7527172407557188288576) (lf 114912724082829) (lf 114912724082829)) (node (lf 68726792478765) (lf 1153011673687425032) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 5972877321) (lf 810737553727979550) (lf 1153055658985029712) (lf 5972877321)) (node (lf 35737953542185) (lf 9297942726354516951070) (lf 35737953542185) (lf 35737953542185)) (node (lf 65426915254343) (lf 1130517865075179532) (lf 65426915254343) (lf 65426915254343)) (node (lf 8389566565) (lf 17181016076) (lf 8389566565) (lf 8389566565))) (node (node (lf 1368103) (lf 819750800632234030) (lf 1368103) (lf 1368103)) (node (lf 4362592311) (lf 8265042157312772997160) (lf 4362592311) (lf 4362592311)) (node (lf 2056415) (lf 15838961772) (lf 2056415) (lf 2056415)) (node (lf 210014640652350) (lf 9002839851673342902292) (lf 210014640652350) (lf 210014640652350)))) (node (node (node (lf 7305658333200028598407) (lf 3293511) (lf 134154378182736) (lf 7305658333200028598407)) (node (lf 130303739076749) (lf 117653516222531) (lf 130303739076749) (lf 130303739076749)) (node (lf 57730333810761) (lf 963865983540953134) (lf 57730333810761) (lf 57730333810761)) (node (lf 16443613413) (lf 140754334629998) (lf 16443613413) (lf 16443613413))) (node (node (lf 149534520999944) (lf 3441021) (lf 8781541992974418231352) (lf 149534520999944)) (node (lf 9002857885867424759972) (lf 8264961085922410414108) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 8707854107422429315212) (lf 8265060189303468556360) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15906676909) (lf 1153022668803866632) (lf 15906676909) (lf 15906676909))) (node (node (lf 1269899) (lf 963857187447791646) (lf 1269899) (lf 1269899)) (node (lf 105565532897460) (lf 864777995511398430) (lf 105565532897460) (lf 105565532897460)) (node (lf 119311441649815) (lf 1130517865209397262) (lf 119311441649815) (lf 119311441649815)) (node (lf 974935) (lf 8559955861018387841038) (lf 974935) (lf 974935))) (node (node (lf 8486322024707362447522) (lf 878307492533633076) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 864796144030826654) (lf 783720898799976492) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 8389369933) (lf 1130533259848810532) (lf 8389369933) (lf 8389369933)) (node (lf 3440913) (lf 17181098006) (lf 3440913) (lf 3440913))))) (node (node (node (node (lf 1597575) (lf 3473695) (lf 134151425392676) (lf 1597575)) (node (lf 12416524455) (lf 1008913531129298998) (lf 12416524455) (lf 12416524455)) (node (lf 1663171) (lf 7896071249239915102252) (lf 1663171) (lf 1663171)) (node (lf 141302345490649) (lf 1130537659237564472) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 13624270987) (lf 3359063) (lf 17181884534) (lf 13624270987)) (node (lf 11745468585) (lf 7379409283991684235292) (lf 11745468585) (lf 11745468585)) (node (lf 119310502109321) (lf 918833285667848244) (lf 119310502109321) (lf 119310502109321)) (node (lf 16577847527) (lf 6789068426640514777096) (lf 16577847527) (lf 16577847527))) (node (node (lf 85771907383428) (lf 819744752848519196) (lf 8560226106682844512324) (lf 85771907383428)) (node (lf 105015777091735) (lf 8265105201110486532124) (lf 105015777091735) (lf 105015777091735)) (node (lf 794705) (lf 1130485978969063432) (lf 794705) (lf 794705)) (node (lf 1958121) (lf 1153040260990173192) (lf 1958121) (lf 1958121))) (node (node (lf 999886538786652302) (lf 107213658685480) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 2056383) (lf 6641611585233067819048) (lf 2056383) (lf 2056383)) (node (lf 5973401673) (lf 10403102742) (lf 5973401673) (lf 5973401673)) (node (lf 7986683961) (lf 8560027918612425900046) (lf 7986683961) (lf 7986683961)))) (node (node (node (lf 9463472261) (lf 3359023) (lf 118759604551736) (lf 9463472261)) (node (lf 3154485291) (lf 1008911876090232867) (lf 3154485291) (lf 3154485291)) (node (lf 1630279) (lf 9298122878036193493036) (lf 1630279) (lf 1630279)) (node (lf 1990885) (lf 1130533262130511942) (lf 1990885) (lf 1990885))) (node (node (lf 774704907278172292) (lf 3490145) (lf 9076689887159191650340) (lf 774704907278172292)) (node (lf 12282405043) (lf 6420241642551826022428) (lf 12282405043) (lf 12282405043)) (node (lf 1679437) (lf 900819986669961270) (lf 1679437) (lf 1679437)) (node (lf 15638012073) (lf 118756383326216) (lf 15638012073) (lf 15638012073))) (node (node (lf 118208171532423) (lf 1008892084880695324) (lf 1153040265150922822) (lf 118208171532423)) (node (lf 9076653869361651826838) (lf 7527046288075924013086) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 46734814781461) (lf 140754333794312) (lf 46734814781461) (lf 46734814781461)) (node (lf 7986896947) (lf 90169349013516) (lf 7986896947) (lf 7986896947))) (node (node (lf 88253503491431971867082756) (lf 94563637682220) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8389107757) (lf 7379517376979811090472) (lf 8389107757) (lf 8389107757)) (node (lf 761939) (lf 13153894427) (lf 761939) (lf 761939)) (node (lf 141304224719085) (lf 107762072190996) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 4764917767) (lf 3408193) (lf 114362497499206) (lf 4764917767)) (node (lf 11068532865973856059404) (lf 1135017068199903304) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 48933703852103) (lf 7527136368864564609070) (lf 48933703852103) (lf 48933703852103)) (node (lf 7047258181) (lf 1130538760896692312) (lf 7047258181) (lf 7047258181))) (node (node (lf 96217938911371) (lf 3539315) (lf 1153035864956862502) (lf 96217938911371)) (node (lf 134702591025331) (lf 7895990175650529263644) (lf 134702591025331) (lf 134702591025331)) (node (lf 121510062301381) (lf 9298059838636526469184) (lf 121510062301381) (lf 121510062301381)) (node (lf 13429788191944845590604) (lf 7969741112153366380552) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 5973155861) (lf 864780749256523806) (lf 1153056759033544792) (lf 5973155861)) (node (lf 3825639465) (lf 810734799982854174) (lf 3825639465) (lf 3825639465)) (node (lf 65426780905495) (lf 1130533258238197772) (lf 65426780905495) (lf 65426780905495)) (node (lf 68727329169461) (lf 1153012773467504652) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 88859811120685952419553314) (lf 878307492130979886) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 4228309039) (lf 8265060171711282511912) (lf 4228309039) (lf 4228309039)) (node (lf 1728667) (lf 16846323828) (lf 1728667) (lf 1728667)) (node (lf 17248821441) (lf 8560181044298291658772) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 2751537157) (lf 3457353) (lf 129756868477016) (lf 2751537157)) (node (lf 61026049777679) (lf 123158389325908) (lf 61026049777679) (lf 61026049777679)) (node (lf 99135754527527676485877828) (lf 9298122879135705120814) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16443547813) (lf 76974940848136) (lf 16443547813) (lf 16443547813))) (node (node (lf 149538950184968) (lf 3359103) (lf 8707800052675719594040) (lf 149538950184968)) (node (lf 9002857885867424645268) (lf 864776895999770652) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 5436432399) (lf 8265105225299742343240) (lf 5436432399) (lf 5436432399)) (node (lf 139104127590605) (lf 8560172030501967134728) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 10478164998020038606868) (lf 1134996726899245086) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 516157) (lf 7527172388865490616350) (lf 516157) (lf 516157)) (node (lf 135804116164759) (lf 1130534357884059662) (lf 135804116164759) (lf 135804116164759)) (node (lf 7986896951) (lf 8559964868217642598414) (lf 7986896951) (lf 7986896951))) (node (node (lf 1384489) (lf 98966985932852) (lf 1384489) (lf 1384489)) (node (lf 1441187619047702584) (lf 7084360466799689891884) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16980386013) (lf 1130511269750145062) (lf 16980386013) (lf 16980386013)) (node (lf 3162391) (lf 6789149499130388987926) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 1335443) (lf 3195173) (lf 108862791794726) (lf 1335443)) (node (lf 12416524453) (lf 900825489529700416) (lf 12416524453) (lf 12416524453)) (node (lf 55531042086981) (lf 900814489111822380) (lf 55531042086981) (lf 55531042086981)) (node (lf 141302345474257) (lf 936856485035114564) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 3020005381) (lf 3490135) (lf 8560036937906308562980) (lf 3020005381)) (node (lf 1433769) (lf 8264852999531353325596) (lf 1433769) (lf 1433769)) (node (lf 128107132035209) (lf 1008905279020630068) (lf 128107132035209) (lf 128107132035209)) (node (lf 16577781927) (lf 6124994647185017716744) (lf 16577781927) (lf 16577781927))) (node (node (lf 1237015) (lf 878307490923020316) (lf 8781623064364780814404) (lf 1237015)) (node (lf 135802102669463) (lf 7084306415907579953182) (lf 135802102669463) (lf 135802102669463)) (node (lf 123709085556937) (lf 1130494775062216712) (lf 123709085556937) (lf 123709085556937)) (node (lf 17248919785) (lf 9076842994153359736840) (lf 17248919785) (lf 17248919785))) (node (node (lf 303139) (lf 1134999476013858856) (lf 303139) (lf 303139)) (node (lf 2056363) (lf 783718699776720936) (lf 2056363) (lf 2056363)) (node (lf 5973385289) (lf 1130512368188047382) (lf 5973385289) (lf 5973385289)) (node (lf 7047159865) (lf 8781478919489890746382) (lf 7047159865) (lf 7047159865)))) (node (node (node (lf 10000375941) (lf 3522863) (lf 134152767569976) (lf 10000375941)) (node (lf 15772000427) (lf 1135012670153392192) (lf 15772000427) (lf 15772000427)) (node (lf 118210990497927) (lf 7527082325669036064814) (lf 118210990497927) (lf 118210990497927)) (node (lf 1990887) (lf 1130522267685158992) (lf 1990887) (lf 1990887))) (node (node (lf 7527046286980775231620) (lf 3195235) (lf 8781695104366632828964) (lf 7527046286980775231620)) (node (lf 16308953267) (lf 7379472334386467536924) (lf 16308953267) (lf 16308953267)) (node (lf 59929625468997) (lf 918834385179476022) (lf 59929625468997) (lf 59929625468997)) (node (lf 16040960235) (lf 134149546344456) (lf 16040960235) (lf 16040960235))) (node (node (lf 963857191810515078) (lf 1134996726765027356) (lf 8560262142076933308496) (lf 963857191810515078)) (node (lf 3825655861) (lf 9297933719155262193694) (lf 3825655861) (lf 3825655861)) (node (lf 64327135043605) (lf 10403020812) (lf 64327135043605) (lf 64327135043605)) (node (lf 16443662515) (lf 108861046964236) (lf 16443662515) (lf 16443662515))) (node (node (lf 99517413531813) (lf 1008900880973791267) (lf 99517413531813) (lf 99517413531813)) (node (lf 16980123837) (lf 7379562412976084877352) (lf 16980123837) (lf 16980123837)) (node (lf 1558296054108602394) (lf 13288824902) (lf 1558296054108602394) (lf 1558296054108602394)) (node (lf 9445872513900345000124) (lf 127553281785876) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 11208302727) (lf 3522881) (lf 130855172161606) (lf 11208302727)) (node (lf 15906218155) (lf 112155823800387) (lf 15906218155) (lf 15906218155)) (node (lf 48933166964745) (lf 9298023799943902789678) (lf 48933166964745) (lf 48933166964745)) (node (lf 7315693605) (lf 1130537662458789992) (lf 7315693605) (lf 7315693605))) (node (node (lf 95667109314694) (lf 3424633) (lf 1153049059096592422) (lf 95667109314694)) (node (lf 103916265447573) (lf 7379508363183486566428) (lf 103916265447573) (lf 103916265447573)) (node (lf 130306155323533) (lf 9298077853035035983936) (lf 130306155323533) (lf 130306155323533)) (node (lf 13429788191944442740780) (lf 7231952413996934955016) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 1261056277933637652) (lf 900806791725080606) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 532537) (lf 7379517371482252951582) (lf 532537) (lf 532537)) (node (lf 12618104419557713690646) (lf 140747891376140) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 1135041812513980596) (lf 8560226075896518934540) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 100617059377319) (lf 963865983540813870) (lf 100617059377319) (lf 100617059377319)) (node (lf 516143) (lf 8265105207707556298792) (lf 516143) (lf 516143)) (node (lf 1810525) (lf 2097179) (lf 1810525) (lf 1810525)) (node (lf 3326211) (lf 1153035863748902932) (lf 3326211) (lf 3326211)))) (node (node (node (lf 110512261111943) (lf 3457357) (lf 17181638744) (lf 110512261111943)) (node (lf 11142328850567594819598) (lf 1008923970718318659) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 119310502125765) (lf 819754093865517108) (lf 119310502125765) (lf 119310502125765)) (node (lf 7986815079) (lf 5534662808028219293704) (lf 7986815079) (lf 7986815079))) (node (node (lf 14161191059) (lf 3473791) (lf 1153035866164822072) (lf 14161191059)) (node (lf 65424767508519) (lf 7527172387765978988572) (lf 65424767508519) (lf 65424767508519)) (node (lf 7449698375) (lf 8265105227498765598796) (lf 7449698375) (lf 7449698375)) (node (lf 1957999) (lf 7969885227341442498568) (lf 1957999) (lf 1957999))) (node (node (lf 121506572181645) (lf 878296496611885096) (lf 121506572181645) (lf 121506572181645)) (node (lf 516147) (lf 918821191039942686) (lf 516147) (lf 516147)) (node (lf 9076798002144061571270) (lf 10403086356) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 135805189939383) (lf 107761669537806) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 31338833174537) (lf 1008913530995081268) (lf 31338833174537) (lf 31338833174537)) (node (lf 12953575609) (lf 7896017206044386557996) (lf 12953575609) (lf 12953575609)) (node (lf 16980353181) (lf 1130533259983028262) (lf 16980353181) (lf 16980353181)) (node (lf 3473689) (lf 7969822184643240591382) (lf 3473689) (lf 3473689)))))))
set_option maxRecDepth 524288 in
private def p37734 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1cec33a864ea5ab14ec21352d38cea49a2968c41323154b3e02e8088866f1a740308448866b0cd41c98336a59b00dc949524f833e493a965c00b000e04f2964c007027d110e20a8442846308c4963c4a101150bde033844685e70bdc1c582f2a58b180c31251eb80da47aa961c56d0885300e6018c8f076e2fda601c3ad074e0ea460152c1806e020c00880ba828b05147da8155206d05160a981591f7905060a2801302814af695e92bf2022081481c52bf8412082c80452bd9d723abc1038eaaa577425480d82cb1f914ae674a8ebf05963aaa95bc1a70082071295ad2b51f7a40dc0a48fe4a56b4ad47da81511f594ad60ab814b1fc11d9e07d81148ec31d9c31b8760a56700640559190a56317dc29292af8fa218a2956c5ef014a491436a825711e220ce46a8832a5571d4c3aa8ce4a553060c07d9190a54f19e40e652a5811e02da951c73b0ebd066e1c783890c0a066a950c31906260e8a7b0c0a51ec14a7e1f4832ea53b03ec09f529b814a2c320dcc19f005a09440dc529981f6046a94bc08f01bd4a5604780daa527023c05d47898f4e1f623c2c7850c7e1e228d3c16b234e1772316c4130bea10d2315c62d0b8218aa948c8fd10932384424528f882619d421a432d8f061e041968580a51b0c7c2c0418782d2061a945c6050c494a260b7816901714a1e04780dca50b06ac11e8022a5070bfc0ed5281802a193a93fc40d00b210ea93ec2b7074549ee0238116a4f306a434d864ea4ef040c2b38534a4eb038c46348f791ee23e444552738026006406e527188e61164692526f8ea2364a936c54124d723bc447c8e1111d49a6209849724cf00f421952658c9e1ea43a085dca4c7067c0168659037949861a6835f1951497e1c3885511f2212a92ec3d107e9496e458860ea4b323bc46fc7a10fc31f8446f47af8bca1eba212c40b084921ae472886aa4af0bfc5db5255833e06e2929c05d01091cf63d4873ca4a3102c32b846508491cf639e85dca49f0b1c32c80310375493607d8116818312bc2f184c4817b02f400480c0a4834904307524b82ce0f64092818ea493059c1ee80d5032148661e89218a48f1dbc3e35245876e1b543d952438c2249061fc84cb916e22e442e419982d60662263c4c70b72132a91fc167024e063491ec55d0f83477440a42258bf61f0208ec7a70f7e1f0439d866f0c9d046608c800b023902360d3803b0cee0b9411281ca81170234003808aa47701740455239808e10ba91bc6c5096948d604984cf017548ce2bb85dc889701ac22552318c2248be3e6922da2ea22ba915c8b30ffb23843fe444b882a15f434e844aa45319ac21652278cb206e2912cf871f0a1e7c7be520d882a4832911c56d0891086e0d48695043607c2910c0950526036a90fc2bf0745487615b8330a437011c08d5219875a0fe290bc0fb0285485616c82e9074535d66bb8d750bb9484e33c8049086121a64568868903f239c40f5211858a0dba907c693240948362b784850891482e07e83a2a4130114175811a8f0f15b43c3409b82de026a143c28705020e8a903c09701b9111620a8444a40b105422351ff882a4812408d1ff1021462628287e3102d221e8c48886a40b1a84223520381f604f2900c51f0c4945ae2fc916a9107220c8ffc8f9115d47f634e91fb882a112a8fcc4150d42112a8edc16923b507d60d486a103e9479e37a91e6a3ef17d428f84e8a3b305a48ec48d991f2220a468c8d911a147d62fb85f9161d47ce39d875ca3e317d427451ef8bee0f148f6c7a70f8121964738864a3d71a840f951e991a22364433489791f2225a8f3c52109d5479640388b08fc71f8c443482f91da20ba8f1c8eb1161478644b88f911d1477e35b84ac913f22e444f51dd8fc2226a8b8c16922e1476e2fe91d9877a061a8b6c5fd22d9475e42288e1101145c62ff9170a3ab219447388c8a3a705ac0b780dca2e30f2c0c348cd8c6245c446651d18ea60ecc3d851cf8c661e0a8e6d1cd0f321e6c81b51cda0721e7483a51cba07e41ec3cf9082a393459c47951c78f9647168ba88e8a3670ec48d951c3867247061cc8294a37f02c40c351bd835606b41d151bb87ee45bc3e651b98f4e0f2437d87c2a36f1e3c3c69074a36b07f480c47e98fd2211c18651b38be61d4c3d8518f879e463a8d8c7e30fe203ca8d7c857100f23b440351ada3260fd23f9c85d01e61f963f287f2a3570eb41d48c24a35303640cd51a7820606628d2c2cf2347215c421c8ed1085468620b84190bb9467e15782cea33b163c2948544a3370adc8cb5199875a0eac583517d819e45f28cbc23b07820e8a8cac1650be605da8c9c8eb10ad46460c381830786046a8c7c2af061946362f987b0a31719d42194823903a038e472882281c3038400880e2917b240c42fc3f50fcf1f9c42f483f8fce20fa3edc7db117a18c28c4c8d511fd461e3e6918584fa460e47f883b91aa20ea41bc8f9106d460607d8022a2ff05ac0cd48eb91da23aa8bec16707a60fe40c8917b90aa45e647c8810a2ef240440cc8b9103145d647c88f6a2e718c4463917191ca22f28b7c8f711f221528b6c169016a45ae1e38186a2d30eac0b283f9014221740bc91678fca20321fec80711da1fb20c2c16903090fee1fe837707f545960b285e7075605da8b1c16707a6063a8b0c4b109cd457e1a283cf07f5) (ReplayFast.packedGroup 6 0x13f485f91fb0f261a7434c90c4a15b40443cf9008a157162496b90b3094642ac030879323fa42b2859d2d7201a120c85887930f3242dc85a939321654e8e4039164a7430c440a1531180aa4c4285dc4fd23f61a6485d539f878e06229cec03701054e6e34c91faa733231c9ae53978bea139a85fc4fd23f61a6485f539582ae403a999c02f26654e4e39d9342a7231984213538f825210ea9c6c38906714e2e3358430a7131734314536580be4d929c3c4fb20194e161de8184a7070f9c0ca52d7a5ae3de29c0c2b902094dfe34892f2a5af4dcc96b900ca6fb0af4082537b8bfa060a973d2e708754de62e68624a6ef086402f91be9037206c2df53758c0a065a9b9c061088942f62c990bca16713ec85953718966026a6f4cde91bd617728e1c3e923854dbe8ea935ca6d74d7432b803311922194213535d8cae1ab2971d2e325e14cce25d9250a5af13ec80552d58ce210c2956d00f0f3e4042954c3eb244f18148bf51cd8786061a8e5c5f9030542ce27e90b2a37f0a2c8d4c69b03e146463508448a31f4684999432d8d3e0cb20f9c21703e523e60b492a891db05a48c848e1876e4ab246bd1cd23952356209936a918b01949b248c3806e4d72460c05b26b922e620992d6833f067c91340c18a1e03020bbc16502ed06460b38190916f17f48df41bd833e06f20dbc19f036d06ee0cf81ba82f305940bc417b82ca05ea0b9c16502e505d60b281748847102c21148ad867a463a0c9c1670325063e0b3818e831b059c0c641dd8342077221dc40d087507660d081d883af06840eb48ab87da46a2430c46925a9206e430881a901f2184407480390c2200a3fac8610fe9214645c8850912722e445b48819172224a429c8b91101200645c88008fbf214c3ef4005915a0012437c8ad10dd21fe46a887e90ef235443b482b91aa20aa3f8c8d50fe121164708844909f23b442747dd91da1f7243dc8ed10f5228647c88a0908f23e4423473991ae1ce2318c8c50c6122a64618630914f230431845bf915616fa452c8a50b7d228e45385be914322842df4851915216fa427c8a30b7d0e1e4288386909b213c1c347dd909a0e1a002c7dd00091f7e3ef8004a6db17e494552f180b24bc217bc41505ed4a9e0d392a68373197c0dc5277883249da91bc417246d08963d38224a49f081c9275239882648e2914c41324514836035920ca4430194910516b82d245aa8fac5f523e904160b681048e8b1ea43a24245835609120f8c1a903e107be0d481ee896b105c25a418182d206020c1c169030506260b48188839b069c0e641cb834e072a0e3c1a7038d07260d381c883db06a40f6442f882610ba21ac41308691b2e3d586ca8f7f1e9c3df47bd8f4e1ef23ddc7a70f75112620a8448858706b41614535883214d20e2c1a70389065e0b58196833b05ac0ce419582d606523e1c7a70f8546361dc918c8863104c218442d882610b2991c69d26450ca60d58328a613019498441f580da07d2909c413242546e62fd91b8a6d7136c2185369804619040f8536780120a2406f53658432021a9b1c22b24754b9607d92e4a6c3017c0d48219051207c29afc48b24094d761158082a6b701848fd53598d3a481296ac03325a94d5e34c9204a3ff122c03091fe866f122c20a856d066d4d5602f821901054d4e041803d0945466e1f4919a901b20341c388b910a14d4602f821d25f920a64298828a69f08ac2038374a6230804988534d8b8615fa9a5c4b309d90c3e18783a2a693036c1559295012a1c9c1385347889a4baa9a2c64d0c861e0299fc05b267d4d0e34b8780a4eb49d435652cf807a125c9675341812e037a99fc083267b002406f47f78fee231a99dc1a9063a1a7c0f741f3835207cc0f8830f050d4ace2fe92b2a5fb06a497e52c38d3a4b0a99cc8b1111b23b444652d58816195c96a5337842e47aa99ad1af07e54ca62069328a6671cf42ee81030a694cc61449296a3f301b48fc44278816109a0edc1a103b54c460d0868326210ca63618328a65f0f141d1532d842e0c6c1b9532b84e64a5a8f5c1a923d54ca62a8843a913716fc44d88e1114947ae18d91eaa64f019c8fd52838e7619d494152fd8d3e4bf2981c69f0f0115e62bc9302a64b019c9435323882a01ac2be844891cf1a4c223c41500c2111a467c8e7119d4c8601c8088a5db19ac976484b91f2212c1c3531f854a02da98ec0b5022d4c6e13982aaa63308bc04553178072021298ac4150d2612342235313835247aa472c039010510ce20984328fef23943fb531185fa076a987c2df05aa0e8a986c6bb0db54c2e189831925d14c26144821aa60f0c441d1530584e6037a971d2e310dd138627084d30bb94c0e2b985dca4471054348848924450ca6141825f012a0912191c32306520e8a45fc8e7117e18c2980c1a903e54bfe34984810cd61ae2941c2e70ec51a2e0d0804f0d164a0a97ec31d03e54bee205802b084d4bb620992eca5f3201c40952f784860e8a97ac1a10d160c1c0ed52f38e761e02976c04725d94bc60d0868d03b54bbe209866b25db125421952eb8456022a8c5c007002e462a974c26904ba0e8a973c86510d94b96173811aa5c722b441352e18b9a139a96fc26b09c602ea96ec6450e1d15ae2b592db8ace1772933c6450eb9161e20a848324cd16162c285cb0b0d4b6603691fea5af)) (q (ReplayFast.packedGroup 6 0x105c273551f8bc61322370c6eb0dc2193aa8ec7590eb6193a8b9d435245a183a369c07901ed1b4636986d122e5544e11b80d12a25546e1f5860702720662a8cc63f0c661d8aa8bc5e729f954563b784390ab214143f1889caa270f7c3849186aa230fac09a8194aa1f1bc4277550d8bce53f48f2860eaa17145c2f394fd2a1347943085507819e145c0c888110c2554163fa88baaa0719d49f584332a0302c40c454ff83220966408860e84ab09641bd8254a9fb0ed40508178a9f7445c7858455225953e622784671dc145ce8b986aca9ef0f2c3df54b38bfe52caa73c5ff29cd53d61d494b4a9e717fc1e587bf0e4e1f0aa78c677039949162f19244a8bf178ca2f9244a9df1bc427354ed8046192425a546b8f9651041a9946aa9d71f9c2df54e98ede52b2a73c3cb0309137e1e5917109be0892a72c70904f9538e1fa94e1a2de1f2aa6fc5f3238d53763a9875519e9534611b80cd0e125342a63c5f7298d461638491850f9d536e34f81eea9b317948e854d7846e2382a6ac2ad0745534e1df91eca9a30f8413e883b11fe5332a67c06503d95296a5288eea99b0f843e654cb875e06c41ab82d0a99319cc0e4483f84fa20fc2835469820e51a2a63c7d523d907860f081e706e153163a08534a4070c6c0349202a9871e84a2087caa98301a40f654bf8ce6071a41ec819107905ee41a916702f53bae3848eeaa97b17842cd860aa97719dc33987c2a9731dbc1ac88df116552de2cd8544a96b08dc12b54b3879647b2a58c5ef248920c612b82cf108a20c2a57c37f059d52b6294858f0ab952ae3018628a9530fd442a917528e9529ea258856a94b223c2a254a383ce4a7aa50c00511511bbe3b091548dcb1bbc372864ea93f1dbca4ec3d50f95526e1a7925ca93323d4a235497913e1572a4ac7710f4123de294858f0ede151447b87caa9270f84a3a5479879251e2a48c1bf05d9523e15b82f0a91b1734276548b8ce210caa44c85111e5521e0f2832ea90b0eb48d687b0a85f17ac3d0942f0f6122f645e9434a5231dec18692910f95520e25784c2a8e70ecca3954798bee51e2a40c69b03dd51fe2fc8184a8fb45d4a19547b901e2252471c7e711c551e63e89460a8ef46b4a2c54758ede1f2aa39c2cf108a51c647787b0a8df45c42ff826b23d951b60df82eea8d71d543d054698e8e0bc2a33c1d1061532e63b78771197151969bc84eca8c71d443a98c90a8c31bcc8f6545f91e6224c305545d8ee2510ca1a545b869a1dc4a1a87510b46510aa2cc5eb23a1515e1738760a8ab164c309545387c21f2c8bb8190a8a31a74221544f8e121f32a22d4450a0551360848176a89723ac8e848878f9a221c28354498bd61d443d844c9895e1322a23c7512319511644387cea38b47143d854438f4251063f088fca87f223c2a0543d8e121f3aa1dc5f9270950e63bd87caa86f45d4a1ac3db28671dc43e55431855e212a9f4d3e9098550b6a1684c4a38f0f6c3b891c723a1222634a81ee907f20fc444542f8fc223baa16c87f1015227e44f8900a8571a7422354298cee071aa13c8ef0fc21e92a12c4b50bb9508e40387faa5ab011c96a5421808a0712a0fc11f0ed20ccaa0ec7e30a09506e2fc91d8a83317e40c34ff980d61112752c7f1102d3a7e1f4830f052901360268ea500b2015c74f4ea5809a3b4c02a8ea4809b013402780511ff1505e3369415807607228c0c0632301504e34681d8a8231d8c3ae932f856e4cba41cc683009e13c40ed82af07ae1f7441c827ca81f019c9ab53918a7e4e4290ac009012a48540e5540d858a06eaa05c84b105a095aa04c04103914fce33c93f2a7cf01149f354078c0e45fa161c73f05854c0633c80492601501600381c8a807011433b82eb0395500644c8558a7ff010c21753fd8cf2012421a53fb90ae0fda9fcc24507451b1e12d86c704894fde32286350ec54fd610991eaa7e7012421953f1899a135c9f7c5690ac617729f6c27709e11246335849111a94fae02392d091ab010c46a53e990fe228a9f3c2270cda4f9617181caa7c30b249f053e38cca10929f0c66303754f7e25886caa7bb0adc19953db85fa2eda9ecd3d703e618cc0e581c905a6096c14383a3062a07b29ebc26305ba07129eac6a103e14f4e12d83a2a7770b749dd53d1878606029e7c42523aa1ab2982c05b011e4c129e6c05505fa076a9e5c88f11494f2633b81caa78f0adc1f48332a78b17042c153c38c6648129e0c66d03914efe2e58624a77b14ec21353bb84da0712980d30103e2072c8cd81c8a77319e40e553b78cf207229dac26503914ece02e8082a76300ec0e253af903e06ea246c061091a021a98ac06126294eb601e8499010d4eae1e193a98bfa06129d3c0350cb21ab44648865103e109492a84b7048e4b32278c68304060762275c4eb0b8a13c2982c68d00b2038c98281d8a74b008c09780daa6df4dbc999539987d60cca994c05726513fce2a88ff28f731cec3dc875ea7271b0c85a53878c1e213c45852d7856e0bb2862c69f03e142fe121864ea17721ac9cc440585c210141ba50b78d8e42d60488244a15742ac7bc4ff18aa23fc2855d00d09f642aa859c72d203542ae96b90ab091a402a855d00d09f642aa857c4b924a142ae85592d7201a42bc245900aa15f42bc03090baa1574b5c8068589270e42ac20d84a300c2) (q (ReplayFast.packedGroup 6 0x59d654f80cd15b146c68d888168fcb1f9441a5673ab5a30d2b38cb3d2b5a2a7ab37cbf32b5a2b62b2ad655181959b623090f4acd7145421c8504aca7211c41b81d10686594ab34c38504ea0c2ab33c16d0572465ab32c5f30772596c0bb562b81b258aaa17c7510b4650baa80c1132a01598e62e8cb1178e533cb30c3492cb9597e7be94cf203959760e8901cacb747248c656599066202ab2bc0e12bb63df2b2ad5ad15dd594ea33838504f15946ac28c70ac9f2bbcabf8cc2ac9b2b64abf8c6aac974a540039292ac9345fc04795d4ac8f1d741785645a3d21b6ab21c1110226008ab20c35d068e2ef2b1fd1af07f158f61e9835f2a965632b1dc35f1e7558e68bd8190ab8317bc36a95c0ac6f19f4b1ac53f26d558ce1e883d3169958c609b8198ac5f45e4924531d807e4c72b16d58517110e761cc838d073a42fab15c0d70045469e0cc91a7028558a63a89094ac4f0bbc178804503912006400885cac4b13bc24784ecac470ae401148f18bde1b544785621876e17ccad691c90f6523c605294b111e2587e43f84c8ac3b17f40c4561b90ae201cad656198e8e0bd2b0bc5fd078622dc0c288ab256658560888022ac274d6c003803d23f612aab08c7e510b9583e1208294ac1b17242ed955909d9582e834900d03fa4082b04cf7b1ef207f47c35607808612b2afec1852bfa061a85fd1bd217e0e8ab02c3d3079e2d9a9e0c041278157a61e895e8ac07215c4759584ac030eb46068c31079e46b4ac255ff87a656da97ec06525f957f601f80baabf70f0cafcc187030a00fc94955f7ab5a57d68d783faabe72e544708bd6abe3033c7c155ef81a23e42af6c1d11ef557ae7bc8f87041207f474095cb1ef557a61e78c5085770aec1d155e78826105425155e5819a0642af1cf871f1e1e4c7c24cfb962655fc67d55a7ab4e0bd2af0c0e12bb63e42931c2471f163e1c7c18f891ac61aec32995d31ef2082407784bd24c61b6caefc8d1104157761d191bd047e193aaedc0d1019e2d32aeccbd72afe2acaaebc23d01bd57560cc917f00c6037aae9c3c105a64f4aae8c0430869573e00c81428e831d0432755cd8eba42529adc4ad26b6128aae5c05f03d9572604a8244ab8f0b4c1d155c581a2144407a55c386be410aae0c0a50993144426455bf814a03caadec23f27bd208e0dd882303b556ee42b88072afd56e60668125032556de067819091c30eb4a5888e111ea0e04adac7e707f156ce1f583a2a76b01049da55b18fce354aad7c5d309cd56b62f994fcab570d6c1fd55a9856e4fb2ad3c39904e156960e890c8a7330adc9cc5573878606129ecc511242b0294369470b8e161c34327416f82de4852109c21327b14b9e22992e6aaab1a0caaa54ed882e53b2a5bc5e1296d4dbe232936ea567002495955038cea540aa8fc6632ae5543e287951ea8df17eca87546d879251baa26c3b128994fb61e0946ca77b013c9f653a180664ef2080c10127414b7e02192deaa5f0ed4a97543987b650e2ac1c3b92b054cc60329330a7c700d49f1541380b2504aa98c6772a614e460199390a77701049dd53d7843e4f5a961c415258555ee1f39226916f05a445b48ab82d622aa161c2db058553de33a957aa76f01249db54c7877e531aa0bc5ff29ed08a61149416a32301b48c852a780924a9aa97c5f12a5d568e2f383b10b52183c8f2952aab43061ca9480baab3f0f843e55469877217cc40388eb02ee51a48c6559d8bd6042c1dc8176ab37077c94f559987aa1dbca708d52ab2f17d42918622ab2b0ea41f95503885a17f4a8155938bda53f2abfc5f12afd15ce34e8573089156462f3860e9aa70d7c1fd4d519aa635442ee523da47a063aac7c1911d4a03d2ac6c127031d562e30287d70c5156263079587a45a1f2a2dfc4af0bd216faac2c3ad2891560e2f98178ab0317f40c346fb8df60892abfc0a302f115562aa884e870f0f3c11b83f3070e0bec13c557d80760884a6452e78d0200ac32b85a30b324b9c21342c381fa0b0a278c04f09e155ee023843491cf12644735579806a1994213556b82da05bcab555778ada1e12abacd3f01ce358aab9c2cb0375136633884d8aae3001c902556fa316481293ad27503b137266dc8dc908a236faab6c0350cca4952940c017250155ae0d38041004555a632b8424aa7711f4a9d426f808209ba6d6cda903f636b2ab3c0452991559602494c8aac7553c6e75547808e551a137c67304de0722ab0c483010d532613394c8aabf244c05089a2aa8719d4aa1555d807e02daaadc29101c155662ed81690b9205bc05e80b70086139aaa8c2892aa1555e343846503fa4dbaaaac65304061ab2aa8c16f02d65542aa9c2892aa30194072554f8e4e3782aa6c5f307721ecaaa5d17b07ed4f5603693d4aa9320cc42d554782da05a408b5545a86a45dc925540f8906503aaa1c48f0859548e022952289b3123c26c842caa83191437e553f80a210ea93cc6bf24f154ee338953aaa7b0c743c1553b89b210c2a9cc63d0df954de55f80a3183954d62429356aa671a540f84e1f8ada0cca6a6c3d307ed351e6a684bd0972351a6a6cd4d0982387a0c6c127031954c617281c6aa5f029c0bc552d8dc61bb432741e383c61a8aa95c5e7289954a68b8803f29cd04de09881370045549e0b285e7109d54962da8584aa470baca7855218826) (ReplayFast.packedGroup 6 0x8fc74783e507da2dcc1f4954519615a26b448804a7a70ee4abf4e8f847e0f341c282a71d1e073c9e98c5cacf31c247c54e7f978e073c62e83eb196207bca6d94cf03da572c34a806901a239fa747c2a51d1e0e141538c5d047e2f1cb3c83eb196207443ec902eacf331745b980cd0fb201e476196ed1f213a3e15282a7070a08fcb3c83eb196231745e381d11d1d59e61c282a718ba08fc1e6839316e60fbcaf28819054a24045e380792cf20cd4b268eaf2db21cb4761570387724652b80cc512a8a2d32af6c0cd2bd948f6294923c847f0a6c11f56ff8b8e55ca664c76f19915bf62298efcadf70adc19756f9965255145de567b877217ccb3d56f7a2f2492ab7ac0d11f1d5bce0cc806322fd5bc61e08113015e0602b77c083273a00e40c0569da52e0652aa8c75d05dd05be0b780daa4432ef4b478b290ee2514a12fc037010908fe11f825f042e4f5499d838507820a9c62e8bc72aa20adc18d80792d3a3b047598d191a363a742ab83a319ce546c5b99221019a3a02b4ecc5d1eee2dccb7680cd0fb23e42aa8c217178e31740e781ed299e01a40ca8b73019a3594aa895d32d395ac6b588edc84bf0e1411f96ef06ca0d8c5e38079056e0f0412382c52de23ab468c8d1b25d2574c1d18e771d56097c01681fd1d763ae432f872f0e2e06f475a8ebd104212f435d88d10db55bc61c2823f2dde0d8c1b28bc7056e0f0404587d91bc2378c81792e92ba60e8c7a7901b04be07f4843872f093241cc82a84eb09763372b77c2a5047e0a9c1b956979eee4ecc02e800900165a5c0a156ed80b6036c00488c0add71a7c03281f0add301e41a48eae9cff39fcb2f83011f1d5b96066807906c23df4757805b2dca020ab73c10705d952661dc9195101e5262b72c00901b55b8eac183fd01dd5b8640c89012b3d5b7eb6f820503fe401ab6fcead03f23aaab6cd6d9040207fc75c56d9a04a082c75656d387be51d211fc2a7047d0ae615c83a2ad2f181caea4f77a67e065211fc2a5070a08fcb314e7f9cfe3dcc1058f76acc731745b980cd178e0f0403c9663039e5544b4b82b72dbe346cb6c8e80ad2f2f1c65883492cbd598e1e09663056e0cbcb268d1b1d0234641d18063047a036ab26c3c100ba59340415663978e317465896632bd94f4eb4b9183289d3bae10390069d1f1f641a590ce847f05ac1c282a5178e31741e080792da63bac15b823f2dbe4f4c199869f03e20194387870901a23a3a9e9c2b72dbe05ac1e081350436346c9e992bcadbf0f049aa964d83865932775cbc718ba32c4a4095cb06923baab69c385054a2f1c03c8c5d147a5b4c1e083df2dbe0adc198832f0ed204d409796e115f61f2ca3488faadc305ac1e096e101064a1468d83a2adc30f040e1811305d95b7e1c282a518ba2f1cb30d66119615546aa88d62adbb166483f56db80ba050ab6cd22107455b5e44687faadab002c0a156d3870a0a9c67556d186964072b67c01101715b3601c82f2870b0fc41c25487826a521aadad5b511e95b2e2d08162870b0a6c1c256c987da465ab63c35b13395b1640b80cd107609e2b4bc7092d2d594609c83329a0704941864385854a59445f1807918f20d7c1fd88590ffa216c3f883851a06168c6844d038782058c083961d2b8a340ab61c07b0b56058ab28c3ad07aa0fe442b88eb2ca25b061d696bf87aa5af61fc96bb90aa5ae68ba944ead6f536c0fa81ed00d21612b5ac07900f62f3ab58cecf03fa3c82b56c51501e95a5e068827eacaf0f3c1a283f6abc359045e7808b00f63aba1c2c29b07aa0e14af08c791aa6566442a8d0b22f2546caf28b8eabc3594c1c287d91bc257841ea833b075a0fcc42b88eb100e378c15b83c12a360facae996572b322c5ab2bd195231a58660839618870b594c1528372861309e41c28308aca71f64ae1564f819e563ab26c03905d957661af9656a4c72acc93180791d5d56e663c8b8f2b723332a33c3fb07f20eac931c34515dd24deb4b8ccc90570eb43d847c9858a0384aed92628dbf1f6482146dd8f12378a354c833102d1a9e59e95e517e50ace1d496ac841f03bc0ff8278841b0eac1d48ac68193544c56340c582f217b43e58771198901deb2083fb10aa211c36e885b1056215c4039175020e0f141ea81af05d646e43e185df2c9a593caec81772ca607443b8893712760314064820f041a1f24a3386a90d4e01dc38182b28dbb59041d58ad92d622bba317c6df0c5e1b72b59c347286559a6b3487c8ad630f541bc83ab15661dc4a33543387f621548ba83d52865594e42b880710aa0f54b2995d8917b0f541a388bcad5f027405281890bfa340ab56c2ed074606bc11a8252ad57033c8d855498bd2215ca50c87b09910ace15982b5294153d6aa494f4ad5358fcac956a7a5f255fab52d59317b55a8e0e082ecad4306bc177569f878209c43db82f2ad3b57ac4448f7aad370fccaca83ab158d08963788224ad330eacabf569797c6074463c569587aa22f2b49d43710a95a460749072aca71dc4b29568f97420334594568d875a45f2b45c8552d1345e4adb568784820e8ab42d43518195a0eacf9177031d5a06acf941f031d59fe0d782f2ace759cc58b567d835a588a1a1c343142559ee3d991c92b0552362e0948c847f1eac11f83a2acf31da4a1e5603875a580c1fc567780b6021ab0ec0b52c39)))) (q (q (ReplayFast.packedGroup 6 0x30341a683d700ee26fc4e185f3077205943b896b9232a4f4c08382f1055a59a4474918d0f661d3c3a4944f11f623f43ee884904720c2c36d81d5119959a61eb9175108e59a442556b987ae5ae4402570581425b3e11b8252ad435a84129569bae3a05cab3fc1072cfd58ee02d80829db30eec0b7807718f22fccb3783b701422014405917510663b641f3943518a20adc17781af04a60e041c3d4750f9631d43b496508567010c952416f80ee1d1c0b782b315f62b641e88b1306be168cb4d903710aa21642d891790fc20f44af287a1153e1dc4b9342b580ee02f460c8c2b014658ea159c2b5078a1e9c0b78077058a1c1ca7280a12d9e09f41e896a9056e5c14b4d8db31e763df41c38857254a0fac417803f05655c161af827d81420ed40b28ce304fa1f22b67c0d10e0d5aa6050835f0189594e068827ca9cb01dc3838c1918620eac1e883f9235e1f22383cc5d17e631c41d583d52d510e1e79d8f7d252a001c95242b582de1d1c03b94e52e0a5b3c05083b502ca0b1413e95ad2ca633aa13ec3df046e2014405880722ce20dc42587f11066215c13e8279034a03bc12b82530e0e1c0c02781fb0cbe00a40dd881d01c6076c15a838714761f6aa72cc1918722fcc1d583d107f221368c9918c841f0f7c06894e482df21340b783e70776083ab94c4b927c55c9ea8d8aeeae370f9c8bf56e7856e3332a4cc10b29313d461b08160909b5c6c03b80c92e360eec0b28f51046e0ed405082a92d9e5c9c5f183df00f203bc3f887ed101621344178173055a5b9c12957278e8e5c7ab67c0d12e3559d630381390339501634e87829ea301dc61c83df0e8e4634b5c88e8841f1f4c204416f841e5b3c3ad83bb00ee0f7c11b87a70fa6089405e972705525ca454f9675161a2accaf280a5102e1fc441d80ef04f207fc0fd8f2b1ea250140b75729844a0f7c11b83b5014233ec402880b22f220dc3f8883304a6579459495db04f207ec0775727817a0f8cb938aef161a029479d834b05522acab93c3e3017a0f7c11b8165076a028479d972719f6201441b82792e2a2d9c17d884a99f70ed4ac98cfaae4f03345b3834b05525a3ab67c20f18e22b64ac9880522f22d341f096ceae4b1dcc294858f02561572107c077158e0eec3e98225017a01dc1dd87d3044a30ac5f98b3d07ba57941548813100e205c41d87f1014601dc5f98b3d07ba03345ca820f1e755c8eac9916712015c860e78278907b5a0caf281cf10795c7eb2d95acae3b596412956858d4e20644809684ae371d1c03b9704adc70284b71570598f22b64b2d966eadd70adcb7d96eb06653b6603b9704907b20f413c4ed19872028458d4ec59da23b141038ed8ae332cf40508a9eae0b2d341f097049d0f03b47435655999a59545b3962fac5e2012b8ad1792bc95c2eb6c8eaf203a080c81c570598f22d34b3788052dcb45e4b67d5db0321587e08f815eabb331c42d18162a37314440de515f85ce539a46fd61f101508fe5898aef0b46457c3b888df10b103161d583f710aa215c8ba8807018901de15280768387202c3f881bd81a203ca03bc23f00ee06f437981c2837b0f04a7382e70379070e14d81c287fb576457d423d87fa03da0e1c07706760a9c11f83c106e608f48dc87c30bbe070c5e38afb19c6337403c85a302160e14b31d42302c508f6153807706760b9cb3183fb10ae201c11e8ab32e2e2f6a3e4c5ed2e2908f61538077047e0b9cb31833b07825b3c37d83fb10b61fc439687310e360b941b982b70f4e5b9411e92e902d61f2211ec23f07821bec39687310e3617ec03b87a704e213b411e87c90b9a5752b72c39507d609c404e80792bb603bab67c2a700ee0b9cb3183730676070e1fd885510ae45e440381c315b20f44af29599153e546c58b41c38756070c2f68cfaacc70dcc19d8bc715f6338c03c85a30bda042c0b18e951f7a1fec04585b1093a201ca8d8fbb02ea5bb40748f6cac834e7401b96ceabc317fca7382e70f8557660858ce29cff4ecc9ce805f0671070e1d5971519f506f62ff917104d61f0a03bc29b054e08fc3d387ad0782091c16286f300ee39fc0b581c3056e0e8c974970504b60bbcb86903b037a3cea0e1c23f054e1bcc3d6824728fa40ec0e18bc71742578422690430e361cb481e90390d761c1c32986d911971ab446888ca83870a9c11f947d1cfe01dc82187310e5a070c81a8eaf257a03b41328f3aa8fb5904b8541bda01200b432f81bd1042234431784b7098253dc8184e7f854e01dcaec966280ef0a9c1e696e507d639fc03b8bbd1aa651f442a4077847e0a9cb728e7f06be0fac37983c100ee17fca73946d0f860bac39692bd201240e4ae5971080ef08fc15386f32dca39fc1af83eb07260f04821871b07f640f442c87e12e320bbc03b82f0ae330d7c3a387092cc15c5e2f683ab2e2b042c0bb5661ae1e314273fc3eb178e317473f9660ae2745ecaf2571183fa4072b72c2a72bb22f1c62e96e516e507aea8e802303d604d4b7d56e7835e5b9ab87cc710b465252b74cbc72dd232c2b86c35f2e170d845e3420faafe028c1bd820eae13042c8ce5707869a2ef2b4fc00f0042045ab26c3e70811070e7bb964d00ba0e649ce8083038600e4b4f570587820e8c12d82ecaaeb55d468c568387c20adc19896fb1d1f1da408f9682870b028c0ba423f870a) (q (ReplayFast.packedGroup 6 0x1d72064c6a701920c0c2ff87a7078605a403b94e722e254a4088815b056e0faca8d91bd07464e4c04887c3048a1d64323863d00461e0409a833282b75bac064830302b658542ff83c32a26317462883d506be5b9442c87270fc259843e156eb80ee5854b758bf2ae43227c2ac570f8a621772b51c3c302265a8ab75c0772d363062b28c2b707d65942b30c7472e1d1a9eb3095130d4d5b961d483f88d4f59841ef80772c2a306435396a1a2f221546a95661ac2a01dc5f98b4d18ba0f841d483f92dca2152b0ac3030fa6056aa6dc815107b1ff40af4387878605a42fe88b725665854ab9430380ee0c0c41e83032a260e1a532ca6514ce008a200c77b287216442948129292d0e1e1818401019201dc1ef838729b60adc1e1951b18620aa461a85eb0ea223dc08381812bcb570ca0482ec870f0c0c03b83df070e536eb908c18870f30343b882a9172a0d2c0e8904129b64072181c40102b601dc63c8bf3076e0c0c3ec83eb2a3631c41548c752892163c3b7852911d2225c2ae811f2dd60652181c077080231e45f983b7070e314463882a90ea251245d088ef06961f84b30427982ce0334af294531026205c3ee883b060609e2200c15b08021f62b42c3c317122e0c2f585fd0f62061c3a3809d2d41576eb1983a907f221548bc9513169a492c628440180ee5a14aed8401107b544c61c440182b61004a89883cabb7576c63c5685ae020f7ca899684907b0f7c15b8077167a30c441e96810bd61d441bd88e90f615a061f09680ae2b23a4a2456bb8ee250baaedd5db00ee2fcc5a683b707c2064440988eb289231c2b40d17922ea5a02af5c3df2d09570e176867705e11fd63fa80f682b757acae1815aad370f54b5d8d52ac4f0fac198415b82b6317403b8c19046e03241e182252dce3372af5d69b2c4e056cb8a96c12bd55c86b5d9218ae2b056c675962919c55c4e0759034ad37589c03b815b2a265a6ab83d51b1a155b9e1ef80d10e121444257883ead371d1c60c8c39075a486442b88eb0f6217ac618548787d6521aad9c2b72b650e1e03b8bf318ba0ea476c885522ea0f54a1a8c51056e0fac1c3562782b6570c62e55ebab8633aaadfcc1918720eb476c917b0d4d56e6b898ed8856b1444adf415b81920f0cb2682b502b6505c3ac94b30f4e05a403b82252b721024a5983e32bd62e0c5b380a5069a3cec154872316524b0413792bcabd70f8ca599417019a0aa439194e722e2548cb2595eb2e0e3df2adcc3df0cde2cf461886a70b46205c40a883b0ffa56e41f19411046a083aadccc0d024a0d340b0807905522e5215ac15b01920f0cb26807717e62d341f0822518d6029415482b51741559e08394e6a47b164491e51239f023e0c46fc4f91f151f3e17786732c4d056e46f815b055203241e1964d00ee10245948b4d07260f8cb138b670c6607441a481ef2039056e154815a86130edca24415b81920f0c204815b019a03241e1964d07be0c2411b88df07260f8c17795e52b7206bc4098817102a0edc417883b10921f3c12996e721cb02748ed415b91be0aa406483c3174201e40ad84088f9f029436a825482b70e4c1f182f118a2041c092924b069220543fe815a861301dc06488df17e60f0cb268b3d07ba03343538817102a20ec42487cf05520f745ca8309181a0adc177956705e11f3e06483c32c9a237c154807717e62cf41ee86a71032240440a8849102e20ec06680c907865a6c5ca809d00f20c24ac78c0d0a160adc1779627276e19b4275873318561bfc25e84bb0f9e43943ca9122ad8b01e45f148df91be544cb6256e797ae0c2466156c58192237c1e1964d07be1d1c03b8c39167a30c406686a70bd6204c40b88eb10765a141f187b12d060decb904309824a07441a48308ad7b07445b3483d819a20f2b5cc0cd07be5c5491087eb00f203baadccb8f2b7224dcb62569b87be2cf45ca80cd0d4e01e40b7567f998655145c1566f819a514a46fc8df18f126fe9c983a291bf01dc06483c32c9a237c63885eb17e60294635809d076e2d343a380e12bb626fc12887b511d2513e8bc8ea587c256da4dfc5fd0312548c7bc48df85522e8406483c32c9a2d341f082b580f22d34aed95b702df3a9407740c982de03220eac039022d05be46f816f03aa513c0b283c5232a26fc15a51958bf64652a27c8df00ee1c1a8cac6f10f8526fe1da80a1046e513c4df9194acd3240440c958ca94345d4acf48df83aa0f140b787d30f7a089436688df294233ee1da80a1046e33ec12bd65904ad528646f816f03aa0f143e987bf0bbe1ef4366822500ee0f7ca5088132c9a1a9aa50c0771856028ca5048df82de07541e287d30f7e177c3de86cd044a01dc5f98c6b0142237c67d41d583aa032656c8077019120de41b820e83ab0754b3483d107565af2b34c077075631e4b379653900e215c76cc3d507f107560b28077058a07546758c5d18320ee405096532b59075676c83bb02ca05bc03b81d518723b441da8237232a0ab4a2796e7187208dc1eb884aa89f0ed4402882d02e659fc1295195876a0bbc17881af020e5a6a0eaced9077605940b783b903aa028411b95ad100a202c4198253035e0bbc4dfc2ad07be212a0eaced9077605bc0ea82b7137e0bc24e1c36100f2058a4dfc3b9020e465440288cda2ea0c2e1ef944e83ab01dc76c83bb02de) (ReplayFast.packedGroup 6 0x3ac290907289ef5af48ba84f707f60f5442b880728ea59ca27bd5bf15f63b0c0508f771e9d06ceb0a823500ee06cca8d96008367585403b80c706764882065c3ed2ce1031e01382352caa0adc8af829f018e5854675807718722f8cb62835b1d5e4e740418f3b00723b441e196ae818f009cb2a82b7046a457cb0a83ed02d601dc06383c301960a7cb7795eb03663abca728079133a0e1a0d9c0772d8e0d6c1c395f28197009cb2a82b7046a031cb75915f2c2a5a42063d6eb004e595415b823522be01dc063829f01960d6c03c96b881970edcb0d8ab2818f5bac1db82352caa546cb0a8027146e28ec6738afb02ca0284ad685f3100a202c8ba87f110665c7cb10865b0d9e0a7cb4795bf178e032c06395e101ee1f1c3e684f70ef21dd41c088a10c62094c29681b30fbd5bae11a96552a36585403b9600ad733abcb3f9043273a020c01e87270e6213aab48c8f1147a28e41c38cdcacc30d34b30568fab7e5b8c57d5671adde036402e8194846b08d4b0a8ceb171e01dc61c917d875245f2b16d68b07e533ee67d803b05d908d603b96152d6a08d43ec9671167a2dcc1db8ed910ae23acb1656719bc21b7401383e9056e59c41e183a305065a160678f90ace3378436e807706ca009c1f482b707c259c4b5e917922ea06440c7959f023e1da419c828705be3f240a3814b1d8641fc0458f77093a5a447a75671ad1a3062b29c08b2e1a5a3a11ac027053e585401396b507d20adc03b965302d20f0cb388b3d16e62ca41db8ed906b6238442b8db5105e23ac1d182352d0959c601382b707d201dcb5c83b7078605a401383e9056e5a0cb4081e710aa5bbc76c95bf1a360a1ab29d6eb167a2dccb3883b72ca55baeb5c96812d7b0edc40288552b5a3b6457d56b998320eb41e983f92d022152679c5ab0b4633cab5ad6552c2a009cb4bc29f06e5586eb0d8ed8ad1f5ad4757567f817a1a9c79d566186be32c2b2ad6552cb70a7c0135655ac2a51f436f563781d203ac79d8f771d5d58561508026ac1f190434b960f0045580660c9599186957ae0068a39237a2664041835b00f2348276ec2011db915762db855cabc303dc27e80eeabb710f425554e580f257ca9b8c24101564dc2a11c0bb03114bde336866905e54a6e11482f2a443580460c515f826a528a756c67509dd33ee17695c303912f6e59e954518191c1e3d592f689bb04d4097802285771ea415d43698ee22bba064d65b2b05009e03b80c9004e0d8c1b282aa85c33ae475681fd1d5508fe00380de804f01dc0138369047e45c467d95130e0d09f61e28077044a1a9c7a7423f80ee009c1e280c905c21c9caf0836900ee032401382e10e361c9c398809d09ba087c115822d03ee0f143d6833b058a02f425b91950e8e0b9c5ed8cfb0e0e09f411f8afa84fb0f7c06283fd04fa03ac7dd47078e0e2b6267dc07729ca2b1a5edceab1d723aec75e8e950cb21aec01886d72bbe06ea170c3c504f20b8226ed5db06d3032420380c906d2009c1e28077067609e4a1182e109ba58ccb0a80a1044a33ec36687bd05ce3cbc085807917b5137617083ff044a1374353d29b158e028c61544dd8676508c73b96972b963ce4b768f29019a5af4b4743038012020a170c225017909e68af9416804f032401382dd07760b7c170827903ee1f6480d8fc9212a00c4331951f042e08b4115881d103e40bc8438ec301c62324027868303b60554af586ac84f3032401383bb06e5009e06482c504f20c0c26e81f70fb23d3c10b822d0456087c81790871d86406c3418659004e06ec40f88c900f61ab226ec0c906e60c0e13c807701920da418183e709ba48842e096f303da1a9cb1980ed01420294203902f20e6585439785fd210e080c5eb46a784f20c0c1f380c906d21a9a910c4dd030e4884b1980a12c2b01e4559522187ce1a9e20396971d8513762038f4e860701dc91086a72e020284052967f23b65954aa28a9e84f30324162809d04f20c0cb0a963703ee1f6410b822d0456087c81790871d86406c3418659005206ec40f88c90d5a1134239846d20e6415426e93feac6f576cb0ac5c107ce5922181c0c9058a0c0caed81f70fb2085c116822b043e40bc8438ec32036013c3418659005206ec40e881f01c623240ed86ad08ea57ae230877120fe4194abb9096abb70dcc06455bf80f22f1a7bbd39d006e004405b4303813a09e406483e7060655cc1738407212a592430387850b62425c3c7907e8607027413c80c906d20f9c7bb84071d86585403b809d04f203241b483e71eee101c761963302d656fc05e830305aa0b5c1698fc9212a406caed87130e46138c3949091210e4154af59072abb70324169901b055a56fc11b8ddf00ee0f7c8469649049e181c4258785100a576c84b43039bc601dc1d18091016e001c01f804103da0bd4181902eac6701e45ca561580f22ef2af5c467041258daaedc7732ce6342a181c74706053dde7bb95d980ba4e72adfc0c9067601dc63c8bf318a20edc3b8942f18e109e603b922104f258ccaed95be84f3317460c8ceb19622dcc1ef8237076e09e2910c0c906d25c0491096b916ce1dc40e88407212e4cec81755018b46341294dc0a12535508e56c8bf3174231c403c810b2b26508caec53938e921f6a49bc5fd07865402353d5eb17e50c0e49b81d12e3e2aca0adc73b239e))) (q (ReplayFast.packedGroup 6 0x5b5632586390ec515762ae91d0a97f4edca5f92b709d50c360af87f90ff6211c403830d06f21f220f5c75503d55b1e15787dcad8b4adca108180ad4b19dc3af4d09ad4a342465356a58ea65a927add0ff1eb603b47775675acaa59d432756bd80c604faa11c0190016508a181c05b0606037211fc009047d5ae6004800701b95ad601d8082ad5f006400980da8e8346843a085dcaceb4a0400e80daa8830344b3a518383622f1a3d1d4410f4509ee8c1827aac63181cb18561d878e5872b54c1fd1e155a9e066958e9627042458956a58ea2327ab48c1b120355a3e79d92b720115a261d382cead0f0eb43d956838a5e1772932c69d24c959fe3b487a09a071d8484a4849821a467240ad24b102a212468147dd846e0ebc3ee4d038ee20abc19f8d02aceb1c2428347b587661ed296ec63f25b959a61f0966928e959ce0048019023526fea73952902350b0ea59941707961e9c0b483e72c9a45c4a73836705860a7415189beaabb030caae4e8f87d2077c1f0959b1d1e0cc237dc3c90df558b61e9962cace35a9cadb565b8cea1d8a0f5c3b103d6233ab2ac01b002a036ab29c0190026037a684c7551a1150c61eb9430a35f46bcaf242bf857e0cc28ddc3d523751d1624380848a6714cc3a25637803202e2b19c7570bd60434a3942cd867e0b32b0dc3a72bc956eeadd95e4962704345895615821a3f22b00c8cf23925162af9c351266a5132283c4af0a22141a0f5c10f03d546ce09491b2818f17cc06355eb9da22152af2c3d524c557663f983faa52345e494855bf8826105c296946e831b033c0c6555d823e1da437f91c2aab3475c0b954e58aa2063aa50c755059d519e349864ea7730f4411b9595106e21529b2c3eb2ce94afe11b96e6a5232154aca483d907a2022931c35307ed48861e79594901b20340b951b387b64a42768d179036509fe1f0968884f709fc1c0827a99931b342754a1783625c12063c0c72365233e1d885ed021e05da3efc2af11f623f442188490fc20b3c186814b0f411f3e01c81148ef31d4cb8f43fd900e05da1b4c2092211083602493b883d7475c16740c791e6459ca2640c58016004c04140778036003405c402780ee009c06387a7078a031415b83e9041a05a42ff94e707460904ad081eb05ce46520f5c027053e01dc06383c5041a17fc01380c507d20adc3d3816907460904ad0917129ce1f3ca9181eb2e1a4024a72872d050e233c13ed711207107aea7382b70bfe1f3ca9183c507d21e9c0b483a3048256840888707237a54a48b880cb050e5bec0f588cf201240740fd95d91d5d07aeb7d82b706621f7ca8e802303d61a4402e96d92d062ca2106c027018a0fa415b80c7078a1e9c03b82a104fa1de419d83fd142e52841ea820d07f6215442b917922ea201ca3a8cc906d2546c0508b16999356dcb8c4a179a7e0e8c38d873105063d247a084fd1e510ff603b8027018e031413e83e9056e0f143d380bd0bf61bc41fe816b0746090405b80430e620a0c27385cd22fd0ff606383c500ee02f48ca827d004e0a84062877906ca3ddc17383fd06760fec42c87e10eb61d643a386f10a5a0fa415b87a70e5a1c6c3989559074642fc1438241050602dc00580070086285c19c86a3027e10f42b78cf320ce3adc0758f84942f1da434e87a1094e33ca1fec3fd2b7e3a523bcc027053e1de40638027054203141f482b7078a1e9c03b970d2ca636cc29083a3050640d4b1b8f7c8ef301dc01382a12cfe0a7cb8646a783fa3d1213ec077018e0f1411286a704f302f47a740cb878a09e420440c584fa031ca7381112a52009c06283ed078a1e9c0b591bd054259843bc829f142e0dcc065962b1d5e3df439897128ef3009c06382a104fa59848b883c500ee09e414f94e484fb009cb0a969704fa5854b308779004e031c03b967f1e761bc4a50903b041a0fec42b829f0e62201c2758369276e0944804427d8ef209f40634779ac2a598403b80bd004e031c1e291950e8e3b44b4b8077041a031c05e83c5232a5854b30822507f6215c4038369004e03141f6816b0f4e0a7c3968f770ef240e4757926305b24afcb524bdb8ee233221b4cac70f9230c2062c0c726ca45c403b80c524425c64b028bdb28ce02841b454a19832028457d48cf896e0f143d387ad04e60b6ca9187b7050e0e8c804903b203a0a0c142865f1efa40f402986bb0d0e076441288cf0dad51f613c9042a6cb596c9b240c5ac2a598403b8bdb244258140629595153e0da61b494a110a94886b0a9220a6cb585406383c50f4e009c03b947d26ca05a42ff94e706e6539439690392df21c9c3e182db2a460a1cb889008a9cb54a4a5982250e524b0494990351d5e03ac7be5365ac2a51f403b8f7706e65ba4757960524c65aa4b19522196e62bec65883d90ee201dc60c87cb2e46338a3bcd6870ef13d667ac8ee301ce3e728afc7752daa02ea768cce31962168ca2e4a17947a5984a198a16946f4a1c033805b094d20ce00381168f9f0f143e787c28fbf0d844ce4779aaba57923bac011000e02ea367c785221514b600e800f016d13de1f0818e846b00dc9b241b387c20642063d615004e0a7c0d98ceb018e08d41b995992e0d06ce0139615046a031cb5a86dd00ee0d94a8d82b703660cec1f6816b0fb213dc1e180cb074616c4761828320fe56fc7c88cf329ca) (q (ReplayFast.packedGroup 6 0x13c0fb87ab0bb20e842e785c7034e104c33c92651c16573cc02c8c7271f038c435938f25e1573e1108d21044638446d381f70f521e9cc028e172b9e06fcb5258058d06195435655cfa54e0e443d3839b2a46573a6d3c46d08c23824705869d2fd5209e110804d1a4236741118e11054a1e3470b9523028e361217ec4c108490136111804d05fa369c413580388ce3904bfec7311cc5369e3ca804c85fb088c11087951a550136111839b072e0cbc11087a9009a0bf4a028d3285fb366c34e82fc9b3f11349f94d9b882a1eac3d481a70c9e19dc41397fd0f1615b43d485cf0baa1e0c2c14827829a3682026c39b072e0cbc110804d104d21be230846d1c39209e3d488270f0634ca413c14d0f521e0c6d3404d8442013468f814d1b350136110804d0d2e34cc17ec14d1b4d0136110804d04460e6c1cb832f0d46209c17e8da10c661ea43d3879b0eba3692413c67b044608840fb81db104e21bc3c2854b3006367c0a68d24b007088421d844d300611849f997e0b00711341108d2b08a64fcc69158018ede313abffce2f08aa34da508c76f14215f8ebf18e192ffb1e6c73857e38f2a5f8abfdce492ff31e5470657f78f2a3822bface1b0f2a39d2bf9c56f1ff15fc6bf8845908ca3872bf8ce3108a63882bf7c6770eb95fb63198780afd71eac3d481a7082619e432757e98cb614e425c8422afcf1e5473657e58f36399abf1c78d1c2d5f8671a8e2508aa34aabefc6570caa38aabd9c3bf2f655f7602f821d010d085602f803b042a021abedc61b27dd5f661de8180afaf1aec12886daafab0b8c95b52758d0649d2be9c4651d615f4617082090406401a41ec10b107a1f22bd7c3d50bca5ebabe7c59b2f9b178430756e7819e145cb7357cb8c0a0f9c0cc57c9824a492c19f94daaf8f00ac32e8426af8b5f14783911308d644dabe2d7c51e2e115489057c588a2117c77d434393320d0c51c57c3930a261c19e8982af83016c04257bf844649fa9e0c265276d49fe13293c08d1b1a3493f57bda01240740fd8eaeaf77094475d54e187aa5384bb04833802620cabdcc3bf0f795ede2d48612ac630f9cb1857b5824a0f6412c57b38faa1efabd8c5f30c16478c8c64cc99162201c47595832a9a027466452f9ae064be40c751b3855e46caaf5d5eb07f55ebe1d6860f2b1222c445d88eb0fce20ac3c883f6a4b3496441557ad87ee132c30957ab877e1f4c11257a9867a0fd2bd3c1b120195e963498442aeeb0e9c1a994a88dcf1b9c9ef45938b26183aa52d4590eae52922afc76f0abd4b9e1ef9588870b17c41c2405180a24b9a959c169256559361d5977482570f64095552b877a5932a8fc0312a3d14ce1d8952a85830b042994839840620e29d2c063274951ae1ea946aadff05a417196ff1dad5e8e1ed8c48af2f0eacbcb522fa45e183abadc41503525d6abd0cef508ca3c52bcfc019022d5e761da8178af370e241995775876a5dd29b4c1a926d15e66a978c04af2f4cd40bc57958cd65daabc9c92f0ea2250abc8d1c9296156361e9958caf1f004400380b6af1b1a84327578b8eea061aae8c4e32ba1435610481fb21a9569ead3842eaf135d94bb3cef52ece3c52bc3c3c50f85561eac38610af0b0e4c1c482eeaf070f5492157818c26132c1fd577f8032002c05d577d89823d02bbdc5ff0f855de625384130852193abbbc3d524615dd61dc8c1aaee701ec0b0577188da4452ad9c16b2b655dbe9f9826509d55db6b218184aed7010c21946d9abbe1b62bb4c3ab02f15d96bb2911d08aa44d2bb3c4531dfd5d96230846d221d5d8e2f185e119b15d861d68ed8aebf19cc37e575da6ba4754ab4575b8d4254b2bacd213085a48e433a82f2aeaf17fc8b8808f2b41499e33792670df95d562f09172ae835d0421757538cd610caba8c5e50bc23392ba7c3ad07522cfaba6d17b2dc95d2e1ea95b4ae93478c3d8488191022172ba3c5e70bc6178458455a78092569aba2c5e30bc22982ba1c3c52a3a1f0aba0c3c30226010c0c0573f8bf6139aaa0c6372a8159f61e1967d05e20bbc0d39642ae7b17f4273573b834e06a4119573981462a3ab9bc431001a193aa9cc6332a715cd62f285e70bc62c3a13ec27d20115cce004800701b55cc617982f107820722aeec3c12bb95cbe2f285e70bc22c52b96d12b227e1184784572ba012094481d57278ce210b2ae8c6712ba158e601c82f4ab8f3df481a80e91e75429e85395c71e82039c75a55c781d203ac73b50cb80c200ec04350a79f063ca40768e8084b309640c7509f814a028454c509987a658e276bc2dd2b8d3b36602950d15d13b1676690991dae07f41048ec4a1333b3410582011d893b5e763820321313b367668ed703f208147624ed7a19607ec7734ecda14e427c0ff8ecc9d975c9c76581fd04123b5a765cecb04064272b93d0b91e2a07ec86c57238cea1d72ad3c3c10086011cad3571987a256d2b89c399071a0bd2b88c57d03315c3603180652df55c1e0518abcae0b03344e957018bca178c66f56f9878605a4b11d1bd2c460e8ab76c63f0c661d72aa8c1a7035a5542b75c7472b6b0eb4ada882aaaa3193431d9550a35b56141d691acadd323aca5856e787a65b6630888110321591e2f285e30bc233f2ae7c2f10e76570cb2345a78b4e01ec28e847883270044ae7412b8256064aa54c3d52951) (ReplayFast.packedGroup 6 0x1e6c72044f38e3e393217fc05905fe12e425d868f09e51a56336804d276a355a347c045009a19b49da804d2992355a279c4bb09720134a0184f30d1e0134a01826f1c265f9472d468f9a8a356c3cd8d5489e70134a018051086e0c1c3d393e505c619cc73384f330510bfe02c8051303a10dc183804d17962f4c17f93e709e7609c25342ff80a2607402687a717b21d4402c804d00a260743d38bd90bd60c1ca018d0f05fe397c34084f31cce09bc9b78d5a89e7195c34086ad1192231c432886b215e0004279843b065b14a49e5919c85ff385c02689910f561ea41cb839b034e19b432786950d220cc47018e7105fe2ee202cc051303a01346c4832d00b22f4c02687a717b20b94937432d809a12e425d8d8f04de34f202cc051303a362402c87a90f4e1d740288d89086e0c1c02687ab0f520e443d3839b034e364c17898290396003c01d864f094e13e43478d9080b301341c887a7073619cc33b95c31b1e364c25c8bd317b21d5c5d54051b042519c02c8589301201642c49467065a1cbc21b8307009a01446c68da1179a12a401d980f0f321a046c9886110c621ac6d24da18a7214ec698980f1b253636c1194668cf71e64c0f432d8e5e0cb471280590b1210dc6c684a9060e1e9cc108e5f29ba1e7429c878f1922384473082e30cf50cb66c680590b1210dc3d485cf0baa1e643c998211a6239c4101832d1c053636c1080590e5e4e8472f8d8d0f3a38426c6d80f1b1a5f7c0a58da0afbf00ec02693b2a743016401d8307009a1a04bef97ff1c564e846d2d32927663692c11d7ff303e01629d0c30710da21949d08d93301e607e3cf8e16b01f0134c1357ff8f320162328c79b1c1d0166a33865100b236563988d949c3713fc4504d958f36386a6a8c8d928811946c108dd683bb01342ec85cf0b8e17543948d5080b35ffc3978307009a608c17281dd1cbe39c434097df2a7a380c02c88c70d5a080cc0f8d3080b354f470180590d02038c435843b0a961e1417c92f1040634c424e92ea83bb5ffc73a98230e5e0c1c6ca81dd0ca236320eec1dd1c493656a9e8d950e62381a328c7310ca154f63d4869f2a79365639881cf05ca5f7c3408307009a19446ca868d0a961e1417c982b25e2080cc16982f301e2194464980b093a16cac17d81f1a4560b6c0f8d149b2b3654436582b904a36564328d948cf738946c681dda722218c071886b305619ec34f86971bfa397402c868d0a9607743c2582b8f521e043c1854b063a1a346fe46518e5e0c1c02687a927ca0b8ca1086510c6619cc1b88781063a152cc0f982b1c4a34ac72d8dfd00561a34436886504ca10942608d54b05734dc70382030445602ec0586ac83bb0be438481dcb0532f445e687571751609e01d82e3304b031408d58238e6239626a8ce51276a3542c10c6771b4d5ffebff94668eef1ddc45f57ff8e5e1cc4bff581f893a022ac05cd370406381abffc76927260b94bfa4d959ce638bcc078d94a7cb01149f257fd8f1a369c72a53939cc61e34739527fa726218a345c1ff0d1535462608d50a427374c2808d64860f1134bfe980b24fe484c183981f0e565ffac0fd81f08b61154710581f9a4e113c6914307affa113493f9213060e602c6928e1d08ce38c4c0dc72b1c7949fec05804d24fe4edc132981aa4ff602cc0e804d0bb2171c394927f09dd607602685d90b8e13a413784e6b03701342ec85c730364edc274872109dd606e2ec85c70dea1cbc276580bb0163732437c86f1a4a114c691580b860e5ff46e084611a3549c69388d2708c238c2bfec44d009a022aa33c72f1b9918c671a8e25089e3902183c44d009a0c1c8658630860f0c1c8c8844d28ce389490997fd300701342ec85c72aca4f0427657fda8ce4644bfe5467860e11cc23a88279c465faca3387950f1a209c1728e470e6239caa33c5cf082a069c2e387ab0bb20e8433c92651c9239d63988e749c471ea47118d9f301638b26cfc7950f1a38241728e2a8c630c1c6cf8d22860f519c236844d08ca0c1c69387311a6d0c1e02690ca809719dc33986330cae102c17b93c3009601ac03680611a2e347c6948d2d1a62344c341871d1a5e1aec13b8307302634ca183c1a10e6a0c1c318882903b9519e0269191300634ac22690caa323069c33694668f0f1ea434e87869c3f4c4c70f9190b0331c6471e58179bae1e6c6da578d805642ba108c7ab0f521054bc6404d84220132c0ac57130231ea4981404d843e0132702d8111bf60b9470198130f1a3812c09c7a93015604620a87ab0bb20e842e785c7034e1e4c70292650cee1e6470154058f525012c07c453272160361728d30b0171a742b68780b01338ac3cc8e22a5f7195c23692fab00f11b471056a58f1a39b2172c7a90f4e0b94b5242238f521e043c1854b05f24b8a026c04d04463732971d2e30d19519e3d587a9082a519abf7c4b72b9f01041329292809b36d402687a90f4e1e7c3ca879b2fde573ac02c7ab0bb20e842e785c71c5a387420a9264ab9f1ea472a8e711ce615c49a187811cd61a7471d84f90e62391a70cc4f91cd5369e3d48d9d8f4e1d72413c7a70f1a5bb470b404d844207dc3d4839707360cbc111804d1a4237d47088d9d0d06209c70c8da72b9e38249ae98051c161a740a7878b0ada383ac02c683009e6012ae7c2211a42088c7088da70d06))))) (q (q (q (ReplayFast.packedGroup 6 0x22624580888847108c38d8e5888471e6438d8e728603016420a87ab0f52069c6958d2f0d32193c33b81dd9a621e343cc8d33302634a202cc04b009a1aec02c8d2b1a46194c33e84b903ba34449b7933310c6219c46886d709fa344c1808d1f05124f52180cd230816068410087db1a421d24c0641dd8096142cc0e95cf09fa344a02cc05903ba18cc33b844709166024025850b03ba19dc02c86ff0d9a173c2e387a709161ccc180867b080e18943ec4301809612e4205867d0ca61aec285981d060e1e9c72a83010846297493f8cfc860314fc6c5980f0ca1077602c803b009a07241328051034e265c01d804d0392091c2e78415034e171c3d585d9074249943298061009612e498688d310d24ccc8578d5d00661e4cbfe8d3d09164c8202cc03b00961aec183804d1c4a197425c81dd03924ed412380591aa9077603086330cee4d7c72f804b1c4a12e432e840b0d76142cc0e83071c9e14e4bf48a5d10c607743ed86870d0a1e746fe8e6126a238420eec5390f4e1d2467e404b80961a3c02881dd1c6a0144c0d41dd809646446e6404b8d1e012c0ee8e290e3238ba0eec04b0d1e07746ba8d691a5e1c6469b41dd80961a3c0ee8051303238e20eec04b0d1e3514183804d03ba0b9438e8e6b0f4e0c0470082032aaa1e644648e5310ca12146c697c686034c4c18e96a4842b080c027927483bb012c34782150e3a12143528307009a0e5c1cd8e15041607749068e1f065e368c5db83011b350856025868f0e3a394c3cf8e1483bb1a74bf3404b8d1e012c6ba82150cfa35143298307009a1e9c3a58d1510ca350c0ee8589090a36d41058bd10e62209c01582fd2ad21b545c882651ac107766a2865300a20c1c0d3886104161ab446380e303ba38ac33b8211300a1a2c6fb41dd860e00acab481591caa19dc0ee4861809a38247078e1710c2500c6c24d438d1e012c6ca4d158cfa194c18381a711921ab4aaa820b1bea084433b8e170f324b642428e0e8e9734843cd98211a61012e6ba82151a8a194c183804d00962324463886501c60b946ad874b1a4634c417e93911a22359c68a474b85ca21946a28653060e01343a593bd1bee380c17e93911a86360c6b3c2652fa91d2e6a286ff10ca362433e86bb0ca60c1c6b381a10406013c0ed82f90e95359e6fb8d6705fa019c94b8d429b13194c183839f072e09cc14a84f11bee0bf40158d432fde55a23a5c8651a8a194c1838d8905ca50147168e7108165f1c3a588be80970b9420a8d45060e1eac2ec83a10b9e171c0d38d891b1e1e6473a9265302654f46fd95550096388a6c7cd311ce25554a9e8e029b130b943528731272535d60288dc0842b01446b48215093a38cc6ba879f1c1535d6028808d0f3238ea10ac03b0dfe0c1c026839f0b9e0e5c10a9677010e37e46b6829500ba09dc0ce80cf168935a60268d389ab701342e785d50d424c4c03693f5063a48148fd84850b05012e69484850095353e733878d3026422a6a2c7290e6239a269cc4872195265e6cf98048d1f014471891911c820bfc0288e312322390420a87ab0bb20e842e785c7034e19dc93282e52ff510963d587a72ebd0bfe723878d0f323924c098e3e80b3591417e405180b201446e24059884a1c5c212871b05fe109402c8051303a1eac6a78e6309f6265cae78d4304060804688868f1a89265e026839f072e359c69c820104ca35a495b96ff01790bfe212871b1cc61eac2128d4f05fe13ec999886310ca21ac46489969a9f0a2c34d870e932f0c1c3d48e070d1a152c4cb93432fe9265e17f86570d020c1c6be868f30151c46c0e8694884b0144c0e84f9084a1a54732442589f20bfc02c83070cba12e43888d2f00561094431886b132e1cb473749979a5e3974340820b040654fc70a8e010ede54f4736471189f217642e785c70baa1c4427d8d748e23013402d96b48d2b1eac3d386731ab51a3e01d88c089e71c3c714405980b20bfe0288e211c5e1c6c27c8e2880b30144c0e8307009a1eac3d481a709e61a54336868f0d2a19b402c8051060e01340d38da70f561ea47238d910a7e265c17f469589e601640198051303a0c1c02686950cee1c443408d0f2c6a391a687d0af23aa353a388ce411cbe12e429f8bd28d2b13cc32e80590066014418387a90f4e1a5434086ad26d6232429f8865215e1c4234ac4f30cba01640198051303a10dc183804d1c82398c25c8bcb084a129c433803b11a20724123930d0e363972279c05900a20c1c3d487a70d2a390c33984f31c821a049b5853f0e231d74723469580b20144c0e8307009a60846c487111a1e14fc5e689971b1e1a5472d4d8f809a1eac3d481a704de19cc17f8d548e23013425d8bd30a7e399c70c87111cbd3626340936f00b2608434083072c6a343a6adc2670df9353e340935c9a1f0134733826f1ab51a3e25c8bcb13220bfe357864e80b3013402c940300a2607421b83070f4e0bfc723868f1b12353c68784a71b1d343e02694031c8e1e9c2798d0f1c853626026805104de36247214d918f4e363e5e68d8d8ea22f426c4c051303a10dc183804d0f4e4ed4132866d094e2f445e586d517211a3e17f8051303a01343478d4f04ca4b02347c2ff00a2607402c868f1c860134a018e470f4e343e2608bd90ea22f4a17ec02f05f91a3e02694031c8e19cc9f28e0d09e6) (ReplayFast.packedGroup 6 0x153c82b84fd20b21cb4af3905b12461e4c9b6945312c1153e1808417083213e427790671a62248c2fc936d0a0217744b0860328a6153c5294d31882a104c694c72d0945348641384151bc637046e2871b14bb13e46e948278f5a0e8418088610a4a248c2918a4711e226bc8b58211088f0c042fc8827002e105c20c8d210bba111c3028f91019e2582430c1690c72192cbc9875d1ba90c0620a841314ba21841808dc91b7e113c2774861882a3704229844f1a623732180c86114ba105c20c8d210602185c30e85dc860310546948d310601348620b84190c32187c2ee486194ba1054832886108a213bc83f4a5d94ba10542098dbb20aa41146dc8457176e41221d0c3a1089a10542098d211a6234dc822904b08c234f47584d37874234dc2298d211a62113422a8eb91a7b005c00780849a6f0e846908d31089a105400b800f20b611b40428eb29a631cb439790729a53118c22790589a430e84690872d10c1348620a84131a42411422c904a9a43113c232905a90c310542099055089e419234ac695082a104c430499788da5bf2430c8611de2115c779486188c6114477e469588d61a52372c6e52e0514fe15b83c1292114eebc8952e8a7322c430943a18a7e0e844cb45378a6e22821d0c861074213be3888dc31b8a2edc83943a189de003c0b8801d074214ec05c886114c2028c2928f4089df192c3d686390eba13bc29c8d158ea241ea34cc3ed033114fe43085f30c221a6429f83a1082622c440388eb2b065534664c09d0d9a1c9629084ea8d3313bc34c88b1100e23acac184c12a991a6643085f30c2114fe43085f30c2213bc458853f14c11806051942c89df2184209904709de218452e89970be65424ac144ef813a1a6439280a3074214844308a5d132e13bc0b887ad0c0113be20b841309de332447988930c26166c5304cc9877251245304a5d94ba1a6420986190c3e36ec6dc91a094bb104c8234a558c82192c3c0453b8a3e14ea430c3a110c2145c52a841314ba29dc6dd90551b722ede30e8617234129763d686390c961d7452e4b919012223c2a14a5d88261d44828486190c2526452e851714ed2976285853b14c1295628584150826128c52e8a54954f0f541fb4a5d94ba192c3d686390eba104c3a88aa70a721cb48aa4aa78e5a44a252ec00f02e20074285853b0172104c53080a310c23cf252ac517132f29dcb0088d28a7717d429d48d3804e27fa431c4bd2099218625d84b92cf51b968e4954c8a7f201c47597030a7e46321d0ca4d0ea21b9452687ad0c72192c209918d11e6459cb81875d074241ea3a5c747020e5992372c3b902e2003c209801d0b121b9452380b9014655fc403880f116223d4ac8954d14aa1d2c310861d0c2e351c3edcd4123411d2e2098f5d1abe12e44138f628e2318846f088268dcb1c4428586e50fb6209c3a58a54904f188430a861b1bc646823edc50b0e9629543108de08e9717cc30797b11162201cb81853f14991b9637287118be6104c29d85f514aa332430746e58dca295431086988dcb142cbd88751149914ee20b84132a4213a4366809d2cf514e629c853b2cc91a6620990548d2b1054209847108be4432347d28101bd0c5601b9606861f0c541874687821a0424557467b975a042c553465180be4c82279c6590d59111e2fc92870c0a189a17ec65d05f90c06180907520ce116482c4425884a3f8c2a99062884b15442a78fec88470e847db85391f890e8629e853b20a10c1e856900e86030c04834845d20ad0c06237845720b50b964b880d513c108a62fb97b28097012c108c7311bc50146241937280970144025405989f613e46bb4051b0064ff2026ce6f09f238f2025c04d034e012c285805100e235d48c8805927aa1a8403682110cee46fc14492d923f612b42b682e5045239ac27e8d78845308a427e96a484531e346bd405980b208a2172cd7109fa3972114cd7523220144025850b303a03ac0768d712b9e355202cc05900a2012c285981d060e01343d58653045237dc1019555042a231c13980e305ca12f46a493b52b9e18cc6b593bd09e50b966ba919100a201c4025850b303a0c1c0268bcb095a16247114229809601646ba8051060e5e3443288c92aaa08a41058e051be908a6183805100b2012cbc68865119255549ae867d1c0e1c6c70040598742012c02c8e270976355c028850b303a03acae78d7280b3012c285981d00b21a5471340599aea4644025850b303a0c04028802b00e235d48c8804b0a160164256925110c6038c1d082291aea01441728dff0d06013c0ed82f90ee21e1c84542e59aea069c10886771a9d08a66ba80510096142cc0e820b0d2a384c1728d4e80b335d48c880510096142cc0e8307009a2f2c34a8e5b04064b646ff405180b201448c88d250452091c70e866d0096142cc0e8307009a1a549da8e371a96197425c82fd10ce234498687171c71016602880591b81022627e8d6c80b3012c285981d00b2108c04486951a590e86025850b0e21022604484150096142cc0e87a9034e60841d087990f26399c73884250d3a1b921d0c4150f5617641d085cf0b8e069c7288e550ce61e349328e56811300ec026808888470164025850b303a0c0634a8e5a80b3016418084231b99022603080888847374c0d387a90f56105434c864f0cee018401d804d0846)) (q (ReplayFast.packedGroup 6 0x141c0bd85230e2629522aace030aaa1c6449485ed14c11c662aa85f10bd224ba2aac50702f6111c320800f0c96007438c8a29123e02e405185550a32288c2d68a2f2d3e28d43c0810b0ede3cc24c8c929074229aa3edc00f0c72072480684130fb625fc12889b3098243440fe911692ff3d540fe8f5e8fb726444d086d512fd1c663ed8e051c160e8438c4e0d8146382e1ea835f2f2d381628889289a970d1ca2e47db8a0e05ec27784468e33141c0bd8719125229ac050947913651c66283817b014602946a54555888e3d0430d86151a7e1f6a283ce030e32141c2f18e0b1451141e38c8e030dfe145cbbb92310c2238345148e05115e15549b288d90186141a706d77724620f844ad4e0b8a2e1bfc1ea87cd1202224cbdb4e098a3614745234e07a23644cc22a8f129c0b0f541ed8a088aab1bfc45788b122ea23643e687c707060f545148a35095e15542814e038c8e19046b9c2a10e1d1c6620b84130e321c74389973c8e3335cc2a687191b1d35ce28b86ff1c06179c918861106ee22c44038d7302ed380e28b86ff12861794918861106ee37fe45888eb2f261ec26fdc3ad076e26aa6fcc4bb09723d1a6fbc97f1322517c4d04d79a08e5df48354a118ee22842053c0a71af13726085838490df21bcbf04dbfaa1254ba6dcd1b10321369e0a98fb09b4b56348bd8d4c9b4710542098da329f6114c2308ef29b471054209910d132e44b26d0c7c90216598a6cfd58d150d366e2d8907e8d2b113434a4d9589960fda6c9d517139536460528f4e9b1f1becadf4d8da89622c26c5c29b2ba92a3637894b2950305a42fe91a094ef0d8c2044a658bce178c4944a3d87ba5a9a4ffcd8d22e125d631c864b0eb924f62ff83cb2966089450b47bd87921bcc3de48d38792518242fc177100e215c553417b90be05ec1e588d3044a24f2469c85f11a61f4c51e48d391a6217c0bd8d7b074e0f54af2977510aa2a048bc86072b6e25d249ed4b30de627fa0bdc021002e003c00e893d02f628f41d588d314ee56ec5324a7791a624f40bd8a3d0756217c6c58417082651bc04e8a67a35e05ca2a6c5fb0a99285e37995a093ff0f2c2ff801d2b412676467947b0a89217e469899d147a2a346c5885f0bd629da34ac5b50d29217e1a98753075a4744a3988f506fe217a4e2c7571f8926766c789ff0c72005c00782a7055227140e6899d0362020c03c8eaa93cb1f4c466c6f329a505ee4668a8d054227946c789ff0762362c15482a72f5626744e28a67142e02842f8817a919b363c4ff85f3054227948e888cd11d1363e16288d291c7238c3d24d8d801e0074bd587d328da02ea6c5c8d3021a29da6c4c7711e4536161e5818885e30eec1784d83876651da6bdc7a702d217fc8d042f1856e0d8c1784d799252250c3238639001e104c00e80bf0dfa2444a5886d511e6449c7b488930976184a6bbc3ad2cad14e615b836307c60cba053c3a114d6191c31c800f0826007405f86fd1396029ca978f5d1ed2201c25c85389aeb248c52380a7135d35ce1d0810b14f935c653e83a1125d35ae76181fb205d35a683d90370592403a6b3d6df2f79357e28d86109aaf48b43054d4b928651e4488454d882e104ca7744478a9a14942238a538e5a18aa4b0c54f12f62a1c3b79071211e13f4a29454d8d2a153431587d11a9515366ab84470d2a105400b8413003a1c8439585230c4e291c3018605095e294c06e896102ce033c1f095b71f0a3e047bf8f891026153425f884e9aaf17dc6af44198bee1e9c20b84191aad35868e995749aaf05ac6ab4447888e1f446af8415082614942514d5f8d2a352a223c6950c56148c2928a47088e3d3c05180a5124645ac4d74d5d81a23ca2223c62b0a4a148c007801d251202e42fc86270b9e111a6a5c54f14b535262128fe4902b180c2c043d987b2205269ec3e7280d1a5634a8d3d1a9235743968d4a9abb1cc434a4d499a7a118c23484510d2a1054396873122591a566a48d3d0d2a104c1178d5d08a211748924d5d882a104c88984692275355630285f90c4d352e20a84131a964444237910c9a97117422b91169a7b1a542098d491a9635541178d3c9ab717dc30186229aab352434a822f0e62454c6a58453082635547d1871d0a02447a6abc6050bb9355600b8d49003a353e14f80de9a971054209910f1a921a54117913508ca44ac39891369a93003c00b844d010e1a5269ecd3d222a114c89f4d3d88b2113c88e46958826105469e86951a8a1cacbe24d45aeca117c23a846b222134f634a8d3d0e56352420a84131a8a34de228845d1ded1a5634a8d369a93105420997669a8f244405189b29a8b3bc46a1c4691e0134f620a84132f8934de20a84131a6e3bd477f844f1e1134de20a84131a6e116c233910e9a6f1054209911508aa44aa698c10b082e104c3e48175076a02748f389ca9a530fb48bf4d2189f2423a430c4f92121153e1d087ad0c72192c2a788610bf25e4cae648618a9e10548328d210f5a0e8443086410c72008400b84170c9610642ee86030c0a1e043ae813f212e42547f785570ea229c2413d07109f2418a2a7c3a10f5a21844138d210a9d29562fa95208a9f2edc3eb84150826153c6948bb70602105420b84191246288c2fc936d07aa17744b08603299a294c52a89010ede206483e94e520c5153e5db8301082a) (q (ReplayFast.packedGroup 6 0x17ac47b400f804205ec22384ef004205ec00b801d0a16029c007841901ba1bf2007c50b001e105c209801d0a2226448fb8a550dea02da053c02102f6145449183a10a22296c52394792b7d00862d4898d014e008448f854d0f5e256c51785e107860cec1a68a09056e0bbc0d7836112164fb430788b1105e23ac12a8a431bf6512212ac0a7135617fc3e191710d9a027412a495b814e2634010891f0e8e25d45218d7b145e178430788af116245e444694e7020e46744ad8a3492eb1eb44ba454d8a9a25d4053898d0a9a290c30487d92c5228ba2a6c0a7131a26bc30786130bc6142c2a68a28935f0084053898d123e35ec1e585ff115e22c4459917922ea21ec3f0895b146a1dbcb6987a113ae1d1c14d91950f8626ac51486cd014a543a4d0c3d32a0d2636bd789892f9e183c3098a7d2e8a142c2a64989ab6222ea4bfc5170c25256e05386071d4a256a4a1c5a906be179c30784cb082900862f385a900420eac1ea9240804316a430481710042003c08b80a7145e042c6bf8fbd0b62029c1d08a430f4e179c8b9860f2b46543450488af13de26aca8d919b22f2256c92489d692534e8c4584911874e498a20ac3ab154d0c062238301082a13bc52e8dc08d73111c35c84ee9217029c1af89888f5f029c1af835913dd1a56831908f0c9713e483846418b8e173c31446398ea223da2a7cf8320da140482b452d87c6153a289d02d211e09dc7c740a7854e029a072cd572869029e072817b014e142c28986392f56299429689111252029430888b50fe21b4c154890a8a5b144c296463981ca05ec28980a70a161ebc48889430bca0edc6ff86108a9f0d8c9ee451393fe153c072869502f6029c31c85130c8118e631c864b0eba296c52685a91a29144e1f383bd014e007429095fd0b82144a2a7c0e5077a029c00e85b50a4257f42e0854f014e1906398864092f701e4ac7496bad6207ec10490de926b35ac80d410182020e8a320c2a10c8123ce10582071d9d221e79f900b04a24172430c73121291ece2f286110c8f513c457452d81ca05ec053850b0f5e14b43e98d8f0c8e351c7a7464781423d3a320c6410c8e192c31c96750602105484890650a023e423d7c5e7074254246c9454f87ce144e15095d487cb23cc44997ce814f029c1f2851301ca05ec20b84132f56272c2f283a1122217f4b9e84e90d9a21842c4860f116223ac3d7875113710f9628980a701ca05ec20b841307ca13a427585df0bfa17ec3668d710b36183c458880711d6153c698894287cb144c43080e502f6029cbd584170826003c00e80b72e7a1b341f28a810b62162430387b290c3105400b84130946129435b939c8f67145c30988af116245e44758ea512f617941db87b28fb70f84a8346fd860226cc53046b98602105443090648a9f1eccaa683b71221144e289854f014e003c209801d016e13ac072817b002e003c28e8a6b0d71144e053854f082e104cb9e83bd0bfa03940bd8017030a4c5c28986b9882a104c6d1871f1c0d153e072817b014e5eac20b8413135e296c2f283b70742248cb9e86cd0f6623cc449821b8bca02fe2d4860e814f03940bd80a71c12029c32086390a9e1ae42a7822f082602fc37e9119082a44bc0538f0d08aa086a37ec7230a9f029c32386390042005c007801d0a9e1bf415482a113fe532405d808726d240346d1898d1aea25fa2a7c0bf014e1054209912f22324514229821b948e26bc007801d01763d8205fc3010d9a02fc10d87d30e65086e05f80a7002e003c2a782a9010e368a05fc0a70c8218e415486b8814f0a8405387d3110e007400b80df06021054899914d0a023eaa053c0a7017e1adc00b800f010502fe18086470c721bf4007801d043602fc4438021002e192c39982a90542101c9b487db0eba45148a5879b21ed029e10d80e502f6105420984a5094e162439680a6843703940bd88870c72105400b800f082627fc49a84a5094e162435b81c9201a37dc150872d04363c4c0fd90d6926b003c00b82a90105221e072851702f51e2e9098dc08e2312bc283c3df0e12034444343e58a0e0f922a7ca47135e1b5452d43e5882a0f942a787311c79153e1f2854f0e6235f22a7c5010602374a1f2c301082a0f947228e3112c2141e32386390c82192c00e850687cb191c31c86410c9600741f2850785421a3a1f2c30100b2153a072c7d70602111c072861b0bf217d42fb86470c8218e400b801d05520a9c37e82a10e66037c35c957b0b5a24d44b589a11439039638886030a0e08a407283e506c65b521f2c6410c961e04508909681cb1c443018507077e1064320864b08120f941f1878b1422005c00e80e506021054831908f14e314047c747118c521c442234a6b8552021a49ac6390c961d743208781126a5e4c3b7915c94c30c0420a90571f02288e27e905e92d725acb348a70943b1054085969f1f71268618089a1136713ec46f49a19f060c04280906c92c314046b7454f8602105471c80891c61141e22387110602190432586290c0618143c089608603191c3208d730602141c2a7817a8aab17ac294810d29490c06283817b088e0c042aa8a4314b60f542d68a7d150e1dbca3a88fd1202477440c94ad1b3e047c094897b143a1814497c3eb03311556283817b0aaa1f4438994b28603141c180817a8e331dbca3545558aaa) (ReplayFast.packedGroup 6 0x28be093923c9453023c01f800e943b45fc1c48186942357d4a7e46bf8bee18141e58185283254a49138199011e003a08ec69723da1afc08e4a098212299a4ffc0310d5a4dac464810d275d27be033844493af41c47c780eb1d81272e21580b109d11d361d69449232635da136c04104da0ba4a7846618cc2102cab681bb0e9a1b424dcc69b05160c3c0f749b38cae19f426093ce935f010cae884350cea1f0a360c6c1012612d2007c00f230126ae00796309323003cb9b498d801e5db24bac00f2cf9258600795dc92b7003cba14923801e588a485c00f2df12316007964289bb003c26e4387801e0e1a45fc00f2c2d20be007962a8f8b003c85f439d801e0e723d7c00f2ad51e2e00792788e17003c3854137801e04da370c00f0dc11e26007952c8f0f003ca8e46bd801e4a1208ec00f0239193e007864e8047003c01146b98d06013c10286b9069a076a35cc659040a00a4412881f06b206ea337c26b252518c6902863d09690fd634184f2866f019c8534305a5d640d217fc2211a71022624795430b66135c266856a8007000c75984511d61000e235845f208900066f1800105fe0fd433780030e620c14bf98305072e0e6c1978787066e02243188e4908ca38b2318c63108ca5fe2318c0892fed0cde182839707360cbc3c397e2860b0e6c93886a50c624b4c01e839724a60cbcbf187a90f0618cc93442238bca562430783772e91000e33783f505fe1a940008de30096000c119822305521e22111c3050c4237146d78db50f2a377419b8dc109f2088c34b8dd280071af400082ff0cde0c142e78397073636bc6da917f0d722c8448083e11032063c08f80028d73000417f866f060a1af42e783971b5e36d48bf86b92b3e2c8235ec00105fe19bc18286a500961af411980c307ea173c1cb8daf1b6a1ae4a298ddd164206642b885b28d7b016c03880c300020bfc337830500960e442e387a707364c5c17686bd1b5636d40c28d81058e325456f8c850be61e6cba546bd80960e6c1c882ed0b8e1e9c6d58db5030a36041638c9517522b7c15196e317f119be3c58001072e0e6c35e80010f8a1ebc6f182ff07ea19bc41798152fc520be6cc8d1b028e3602337c04b07360e4417692d90d4a1ea43d387310ebe022433747c58f5e378c00082ff25b21a9402587a907221e9c1cd882f0f8a0bbc9f587310eba19be33792bd009637046d58d1b1b7637146e880291a1d20be02f821926411f1600082ff0f4e1d84c0b47af8f16378c00082ff25b21ebc39892708f5f0e5c1cd86bd80be086491d86bc8f174b6414582890f151dde2f594a48e6f00f421746bda18a0ccc0f6405980b236aa346c04b1b55176632980528bab19640294305809617541828de68bab012c10382011bc90fd617f80011b961e7c6da4305840e07f46fa41dd8e5a373202ccdb50592375a001c32f27b500066f187311bc6012c17f80010cb2194c1fa40018002378c02c81dd05fe075c0018daf05f2012c18285d51192231c40f886b080e1a342ec8df28d1b012ca0287850a961a346f585d9805248440dd45d58d061ab2182c05905fe00040eb87710005075e025820304123792001c00105fe07746f180590e36012c0eb8df11c021a0c027800283af000417f81dd1bc6012c33e8305009e076c0eb80e3118e55541fac7271bdd0c1602c8dae83af19f4001c1db01c6231c2794001801e175417f81dd1bc6016438d833b0096349c68f8d2f1a3a343420381a10d0619640fe84f309f223244638d2510ca207c07180531a26019c2ec809d011e1ebc001800100aa06ec0cf8d17075e4c8c699830503ae09d41fa8273252a04e439384491a5a190cb9493a50086348a1facca90f8a1c0c1fa88bf10aa1cdc4254305875e000c0d08305055e1ddc35e86bb28151ebe0258d1d03fa1a0c27988c9103e17640338659265649d22ecc04b1a3a34440dc87271a59175617f81dd1bc6016438d804b073e173c1cb85d5052a08ac6d78dab22fe07f43d7405384ee014c93a45d580960e442e7839700b64d8c203822b1b3206646d78dab00aa4d2432c81fd04e649d217fc82f1b9907764178dcd25d6077404482ff08e6119469142ffb00e349a0eed27103ba11cc17f40898f521e9cb9140599bc61c6c41792d900b2390472e84f91c69016641792d9042e242c0258059201a38c472280890412349c462896081131c242808b9b051235ba02cc82f25b2085c48580890baa176499880588bb313e469780ed1ab1175602585d90b9e171c2ea8d251bd238e4104870909fa2e6c1448d6c8113231402c80891c71231602f93671189247eb7488569217242c96c8631afe218c2485d2d9121600f4bee490ba4e23904695845b1c6920be3968de28d231ea434887808f5f2e6c1d08b208dfb00e492946b9872e0e6c3b4833124ad1a1ea6e9463192919ee0b585f926da4b6c0cc460b87a60eac2f3963f02f1169608581748a9b48648bd924887330e641c682ec8a3b3f8475781471f6913be7708ee708b23b8a223c35906be2e9a20cc6870cf5105eae8965b0f85104e00592c8857f1cec15f43a1861645dc92443018b4a147430942558aae41620d7c60f115e05ee8ba949e814f223c43e40218b161dbc00ec5290bc2182c4579175112e1f2c3e385590706386a007c02102f6003c0b4844706022edc35c40178ea2)))) (q (q (ReplayFast.packedGroup 6 0xa5484187f1018603bc2398214937b260c4cf863b0c9a069c3af8753202d264e00a81a7132626f44618eaa937b069c0d49007040642cc8084993801a006c05b83f512620f0c1e581b113da280419d83fb10ae23acac289f69263003400d80b707ea05a4321863b0352005432681ad034e24c415583e90f8a36ac6d781fb1186346a498c3f502d2027c01686430c7606a40d5864d035a069c4c3898107d21f143d38dab1b5e267cbb08de30002216c393871b0e5a11343f88dd1052a373432f80c3042a03ba1fac1690c7606a400681ab002a19340d681a707e9027e016863b035200340d580150c9a06b40d3801b04e6027c05b816926360fd61f183bd06c60e8c04187a71b5636bc68d875f03f6375c4c18753133d027e6a08d3f1b020aaa016cd75005a02941fa809f1ae637941de82aa849b005400d80de813f0fd401680a1014a027c04e8931031659541268389132603344de8f7c9327276cac08912849b0fd4498818b2caa00b404f809d001a00544c98f7d2b8e039c0668eaf049a02124c9c3f5126226f4016424d849a028405289db1226147c4c949bd8316595404e81a70456429c394873113ea1752126c1a7074a09346d58da92379264e0b4809d22e2373c6d985c71b1d24c61fa802d0142029404f8d75013a005400d899301be26f40b5951b2baa489c2e085cf237a0e946e789131262374e0688f7c9b9f02748b891d91b6736cca8989d29b67005400d80df035206b41ea83f310aa45d43e5876906621f647c8822b13eb039c76149bdaa26252a4c9c38907d62414ac0896287eb35d401680a5137a0fd414f802d014a027c6ba8d731bca261c4cf83c307aa260c6c18992926335cc498836706ca246cbba8914937b02748b8829f1ae51ee60938f708bab3de41288f8887eb0a746b983bd1bc900b604f8d7512fa00b41b28367134a26a41d383f52c5a251a1fad51b2eea26f2016c09f0baa268c01683eb128e59540dbc0cd1ef900b60d4809f203a069c8048db31b6a35d44be863b035a0be4198832f237a00b440e881f01c6232497890332646113435b83f5207100b601681b9036e495481d82c50cc61ee481f45d59aea0a7c4be409f9aea027c4be829f013e0cec0d481ad0baa251ca8d898b87d64d1419845d5813e268c0c580cd2caa17546b18d65001a007c1f191bd077a0eec4868115134a04247b6488789f23e022ecc1511d6d17561af89a8813f0cec6ba809d035200340d5801f035a069c05280a10bb20cc4197809f1b9e221c4c582511b560e8c2ea8521201a13ac0768eab13ea045c24b93951f65262e04e800d0356007c0d68dd107461754290906b09d603b475d89f5022e125c7e0815720ed221e0d3809d001a00540429323110e262c1288ebb01da41ac3978dd29317069c75580ed201a1cbcb9d898b2021374eb9d9081131711844c54dcf9b5209446e749f5801a007c2fe88ec8bab24941e183bd13ea0d44512409f9aea17546e9800d002a020c04280a1014a027432486430c7619340d3801b0d6e0a7c38987271bd2379c04f868f1ef1379e00a801b01be3e1a04fc44d013e19646f588c9103e06ec9f0924f058a379a6f5c6ad0cfa42426f4c6f122e224926f3c63b001a007c326811b0eca3f126e9cdd301da1c9c7614dd38e521c9c83945d5813a003400a81a7018603a40738dd30d9a379c04280830baa1ca48064de78e52429a6e9c00d002a069c6e980832f763aaa6e9c00d002a069c6e982511d564034042822f093a4ab26e9c00d002a3aec8358085045e1274840879f20ed36ee06789048bb302946ba83891ba603a40738de50352003400a81a71b76401c755900d045e0214394871d2022113480985d9202936ee1288dba9bcb02746b99581131d36ee0d4800d002a069c2ea80851b7608ca2eac1a9089a1adc2ea9027210241ac32c80530e3a42222eac7290e26408483485d520d9374e1f583e92caa0f8c0d4800d002a069c7bc8f7b04a23e241558dd30e521c4cb9d8f871f063e2c042955709f23dfc2418f809ba70fa4b2a87231f11372e1e9974d031d36ee3918eba9b471d5453c4d9f87120cba6ccc75113ed364e1f18d8f877a46f26bbc1f70352003400a81a71aed36061f18d7d880646f26bdc1f706e935de04197bc9aeb01e40fb800d002a020c76181a9034e1cb41704d7392fa02844844d718036005400681ab121602dc0d481a71e763cdc79c8d3f06ca46f404183c51cee07ec4cf897d2bee24226b7cd371de135b60088007017104061f386052de65f2cabd816b0f4e0efca6387d508120ca40804d6baa96063a6acc2b72945355e2f880a32f2d351e2f5884e9a73410481b8793207134ce1e995b88dcf0fb4913424384861b9a698d5b70a2e5aaa697c1270b2a0962696c3ed001d349e1d3962c9a4b5614ad888f49a47150c08395729a2f0ea4a544d158cd247ca689c5e110233a9440880be9a23541407a4d0f838a5e9a540c3bd0bf2506454081849a1b14c40988582976f1654ac84a8787aa0d7ca3a916f08292a06be58a292af529f62c585290c1a29ae99c854490bf0eac42f4a67820e201cb81480182c620041fb4a6587c2593a530c0cf2bd5297630288aa94b71c249184a55ac2203da526d17922c5003e3029227001e0662523c3d329b6063a521c35f075a369251ac3c50f7d26762f6810f1339) (q (ReplayFast.packedGroup 6 0x2434052892480ef003400d80b70df601da126d2912b6d05be83e85571fc9027e1d895f280b30cfc1a289ec805b147c3154003801a005400d802d013e09341638747000601644ba80b71e7608bc3cd8f4480b3093402c82cb035a06a4198802d000601c40b7951b268905be4a780cf02de06ca165c059000601c41638747049a00b40d383eb07d25e144a78931139a05bc9244059858e1d1c126802d001a007c0d3801b058a123405b80bb0596198c6b480590712046c1834059834e1d1c02c8169035206b4198832f0d1e46f42bb857b02d21d1c1c8817d09c2108c3a98a788cc706a4006801f035a046c1838389066215c419742cb849a007c00a82cb0cc604fa347c1690f4e0f2c8de468b8a3e4db2331c1ad0352262a165c24d058e069c0d481ad065e4a7c1f582ca891b3cdc1648f3a87eb0344067894a8597595416580cf034e093416381a9035a4a7cb2a82cb01a2252a165cf7d05923de2001c2c70e8e093404f81a9035a069c001832f253e0cd41f597850ed259544d282cb07c60fd43a983af091a28fa165c94f1262514a001c1a7013e06a41268233058e07dc016801505f2000c79b8f391e7639dc33182c9005206ec40e80e325e21a2c79f8f4d244605647a14003813e093416381a7035208cc3a3800d002a006c05b80bb12ea17f435b81a7035208cc3a381ad0e5e0a7c391872d0f76000c19883eb2caa275c3c8904280070b2c32486430c76193400d93230d1e4194991863b00062184af789cc90c31d1c0d38d690ea615c421c8a82859727c43a98a568007000c22f845711aa3ad2163c24d013e00b417c82cb10c20fac1f482c6860f003400d80b7275202ea163d65507120b1c4c9863b001a0054326875d0ec60c1c04289a5835200340d3801b04661cbc391872d214e52cc05b43078352069c18386b704650c1e117801b001a007c08b9171017659541c481f703520894290871b0fa2009c1839225134a4074811879f2049269622689a50a2e41a24d2c65900a640f43cf9078860f069c1834993871207dc31d81a9001a005432681a700361d744c980b7017605fc4d29269262e1134250848b093a089438d87d10b62152c4de900725c6402a4decd7125c626f47c04d71a03e408427c9028937b4b8c822905f20b6199402949a58036003405d81a9034e08cc378872d23d9264e006801f22e2045a163d6550c76003432681ad034e006c176875f29ce02dc79b8f3b1e523cbc163893090c30b2c016863b001a06ac326801b10c202dc6a08d3f282121860d4824d035a0cc431d864d1b3a05a431d800d035600540d6801b12160e8c1e592a28597006c006824d002a00b47a580b712ea375c4de903f059621841f496551f1a24c41a9970512ad24c64a780cd13992186165801b001a00544ba8dd7137a069c80b903f1baa06a40d581ad065e0e8c08f817d1f8a0b1c4d289ed1b96253a165c01b001a00544ba8dd7137a069c80b903f1baa06ac0d683eb074605f47e282c706be27b2126c09f005a18ec00681ab0c9a06b400d82f906ca0b2c05b81691262264c3af8dd710c2546c1f583a302fa3f141158ebf02aa41ec12692270b61093614f824c90c3027c31d864d06ca264c3af8931053e59547c6822b1d7e03ac430906e9327003400d82f9005a027c1b282cb016e007c4df4931801a006c17c802d013e0d9416580b701761d1c49883cb232924c604f83651047208c6cc8a0090471d4c6d1448d87d60fa44bb8d3313cd0b2e246917105950fd64d28753138d0b2e31d864d0ebe3d2c16583f500ea08ac73b42cb834e3cdc006801f0596046c797448d834e3cdc31d800d003e193408a8f2f00620fd416587631e950fd60d48f39034e3cdc0fb822d04563d1473b86590d06013c41141dd934a0424486409f805a06a40068015034e006c04f897d03ba02dc79b8f3903f6020c73b41dd805a027c0ee897d001a06ac00a801b07ea0aac1f4808300f235ec68d890a83bb25f40da8d7712fa06a400a81a70919027e01681ab035a264c0ee8d411a7e027c4c383e307460efc1dd893093eb148c275409f805a027c0ee8f3b1a7e35044c986430c7619340d683f105560fa43e28d71121227d41e2899f2b5a201c42b97609ae3069c79b8d410c7600340d580150c9a006c8b8890b13060b243b28f4a83bb264c04f86430c7606a400681ab002a19340d681a7003602dc0b481dd1b6a40244de82ab07d21f14198890b02fa0f2c4c18fb505964a8c81f49bd82d2364a0eec993013e003400d80b703ba261c15581ad03520fa41988169137a0f0c4fac353130526f63b483e9237a1e9ca70899e83bb05a40d4800d035a069c1f183bd08120cbc8de93b31b5636bc68d86b903b9264e04f802d036a06a400a81a71aee12369ce96de836b06a40d38f371e7207e479d409f805a06a400681a7036a3cdc79c809f03fa07ec7a28e77091a1cbc38b8f3f1e8213e47a4409f805a06d469f8d41013e0cec321863b0c9a06b44c083e90f8a264c1df898722e224247a78a110fa2179c4cc4993813e26041f4802d036a350419d899306c635c44c34993805a06d4498c983133e18ec326875f0ea63d2a0dac09f067600b431d81a9001a06ac32681a7003602dc1fa8931071205f41e583c31326261c4c0899f130626f40da875f0ea640ac95d83fb0e621c6c396885b20de) (ReplayFast.packedGroup 6 0x3f340a38ee4939717f44e545a58bda16924e9c16b2d91269e22f8d36934b194c986498f867e46ca35fc03927651a3e3038d0c8ca31a3c35f421d843a19421cec39507391b0626a86c0931b1ba4ade4983809634724b8c04b1bd91f7e1a087de92c700dc73f4939ade6469a495c69f2c1d24962cb9514922b064c8af4913ae4e569a484c3c313192336133976e8e07012cae946d987be4612353d7eb2601084e02582128c73012c76b439d873e0e72317d6e5289e2152305c3e10bab16a4a8342c79b2a183a05cc5f9251606142d68a2b020e18e4518407789f6417a02cc07722e2027434780b900b20b1c51c85d507d60fa44ab89d3000645b44958a248bab02e41638a0500b228e42d489a4858f01dca7381070d1e0f3405c8059058e009c4fd83a707f2215c42194f30e8e0d0c50983eb07d225c44f04343867a0abcb4442c780ee1a3c1e69171013a34c4163851706850d2e8da902c868701dc1e585ff0f5a06a400681a700360d0cafe824728da1bcc3e1928f0e5a1c6c39882a5208e582c836900d20d61974ab689810e061b621a1c07722da000cb5989cf2a26269a163c0770d1e0f3414d83ed07d2251c4a996932dc909c645880be8493145c1e79242837b179c1d5978280ef02e402c87a7001a06ac0d6801b00ee0a6c05b81bd04e20b1c69f829f04920f141d183cd07da0d0c28d8963124a182c5124343834e3cdc0d48f391e82263c39786a685cb145cbc1427184e201dc14d829f1ae601dc14d800304e2245c02c80b9037a0d2ca198daa84e3003400d8077053602dc37885fb00b202e40de87a7035606b469f829f04920f148f683a30e620f3414683ed1b563d045008f288493069c006801b016e3cdc001824906da06d2124c987121225f44c289832f860eac2f383cf055e092491041bd801a006c05b81a71272009c4fd89c101423cdc14f81b1133101de05c80590f4e06a400681ab035a006c172816b04e2027405b8077119a0f241d1872d0e620fac0de89e1004e284c4cc834306da59720dec1a9034e06f44c085172c1509c605c805904e2000c2ea862f01a2274c48989cf079e36d2317c0d113c1175613880150036175416380df1e51175613886490c8600540d3801b0de2037c7c48f791e520944387967913450b963d681a72caa0b940fb88cd04e2245416384b70de20fd47bc8f890baa06e4aef862e922b0b94466965507ea3ca2466c00d00364c7a172c0b900b2233404e80770e5a1cc41728987128a0f4c6dd42e5acaa06a40d396092c16145c17248cd81720aac138c1ab034e0f243798270817301643d3800d035606b400d83bf122a5eac1509655119a0a9c05c82c7055234fc79483a313b60ffc0da8999130224ac4a248cd8fa65eac1df85ff119a57f20dec30b11fe1fc40de492b8a3624aa4b8c9fb147225c41d38d32837b145c0de4dbb933234c44a24db58bce0eac6d9c517248536ae48d950b1351245e48b80a1134d299e391872d296526c61d8957e931f26644c3897d131e0ea42f1924280b3006c2fb8059079651e43e882252b410b1e4d882c694130fa419c41dda2de354a06dc3ab1411016606d947914ce003400f81a7000636cc6d5811500b20dbc79d8fb503ba0284b9580a51bd136cea3c80030fa217dc006801500360e248f687290c52181406e83ef214e0a7c0414dab8fa217dc3d3800d0356005400d83c5124647b42e887290c51036e533800d002a006ca6382a1122a1ca406d82a90106429a53cc3ff1ef924560b587a71229299e006801b28f202da4cbc515208e265c8344a019b760eac1fc885522ea13f43e6492ba49203348d848239da607f478044238bee4a2a1bfc92b06fe108c41181a707aa299a426c6f504e1108e1af83d5109a24aa1bfc33b1256108c1bf484d9b0a29e2211c92b06760f5420a8d8510ae201c53c833b109a56b41e089b486ff36ac2118a790bda217a0f5c1eb100e0dfc9fd482392560f541d5882314020d4c1f98857100e233c53c482387aa17cc41195b494cf17cc1d583f914ce56d24d8c0a1014626c24edc9db019a258a6d5c9c508465992533c74710ae299c179474b85de1d2c176484d87aa21326d2c3f710aa45d4a1c8da512a521361d581ad034e17cc426961910bd09260b2885510ae212c40382492f3936a63b794e09b4717d4945492b87aa0d7c4954d1f83fa347a6ced1e30b2536662d6862a891b12341bf96329b270abcb19484d909a0fda6c7c5a922e536161d593352e2d3606402952e9af7047c2ad4d7787a60f3c4a9494f801a06ac00a801b235a0f341bf890b2c66253a49fc753105524ae49591ad127d35d62cc830682e702840b94a4f8b56293a6b8c107067627de092815f2dee1fe24d2d7551455108e21189a513ed35a62ff8d8480b301644f58351140928663b88a1893e30edcb5d49c58ea636624dec465279d24561f383bf23791d9651f89ed0c76003400f864d0eca046c48a8a2a934b042449549938352005400f81ad027e589c0a1498b87220612498c00d003e046c31d864d0eca295c4f88a49122b04344e2490d8c0a005400d937503320fb406f48d5878e02ea430c5f528c90b86be882e1204a07ec80846638352069c80d902f03fa1cbc843457b8c86005429292048aef0f54246d45923262442211c10b021a2452183c127148d0b2e03d96ca858f))) (q (ReplayFast.packedGroup 6 0xc412790848063023483180871d82013c24990711bca00c480c808d20c6021c760804f092641c4125902d26ee3482018c0310372424ca7b952305d645b408c41b9809e021c76084970e0502360438ec111ce120c0279084810f021c2489084810f00c4027808729ee424c046848f0e05023610f9070810f06e4816808720c608740469070843f06e4816808720c6023627d8f8f00ca023210ec4d709b606e48168031008e023400988ed022d06e60278071006206e480c8655091e41f40a78fed043a03ec02384db09ae23b492641b9837200c433c821f27c906e6027803120821ae480c81b91e9a0994a918cfa837303b40ac9071091e41f2046c08720c6013c0dc908f05160234820879f20fa123c83884fb1f1e03b494b8f4c8373021c83181b920fa1e7c8208217099a053c7f644cd835200c402380fb24060c6c0f6882f14e10876a7b8dd88373013c247864a810f013c23f847d20fa41c40758f8f05124f5410b81592081018e0fb91be809f00c49f590930f36144c8208063009e085c816404fa08200c49f590930e06018c1158ec1009e1a0c10e80870062011c6ed8ddd2472522c0dc908a843b018c0188ddb1bba08ac760847508c211cc83e906320e2087491c80ff099a135c686406381163b04031902d1052118441c482980c640b40d4808700624fac8498047105248e4219948b179a18cc31a85b50bea1d443aa8bd112b62ea2414c03127d61c0c849406380624fac84980630e071e6483e406380c6022c7608031008e376c6ee9239086618cc381846108e6418c83893f108911c0e01880472916422c91c808b1d82013c34180871bb637740dcc655043a136c26684d701fe3d3468681b920c620749c780fb1fd91956838824b13ad018e0458ec10062004c031906300ce275c10ec047243648e408b82df09b6135c0c340638026013c3418029010e00c49f590930caa11843819071043a3e3c0318fed271e2074a06921a843b140438e908e810f00c40fb8087208220a480c820903fa3b0410e902c905319e49f24087840e144a018c0312082093c8428cfb006241040438fc725a6054c76048218e36423a289d3f320310766bf98fec8063093c842803101131a044149062809326e46e640319f8e00c481685131d82051c84b8fed080e4cb2018c24f210a3f1c024901903fa144c760804f0062002400380431e9a0224849951f103a038c0ec80e704e6037c7c740898062010c7a685131d82021c7e38ddb1bba03b40a3907101123fb2018c049203200c42898ec1010e20847a68871212619d4219848f1b9521c6127908503fa19644388fc69043012480c824f210a07f401886591f8e20848498871aa3e207c46486ac9043093c84280870cea10d421984db08fe41c4831870384963792289cd73010d00c60249019006213669a38ec080631134127908503fa073c043804f08c211cc83190710062002400380432a6a3d3426c881d01c6076413980df0a25136604381b909b2422a018d53b211600c41288f4d09b64ffa018d53b2116093c84281fd1f8e00c40e7819f103a208407188d103b21c748478513134a374425b8633086101260248679043e07246ed81cb0e060ffc0438fc710e23b046b9c49725d521c60a38373062e3fb2414c6830cfa40b4847806d011b085c8df40879f8e41f404381551d81021e83e824f210a3f1c04690191ae6021c831879f2082425c1158de7080e21c4414814b1fda4cb41b9902d05f207f49784de7849e4214340803d26524ecc7f64de589f63e3a043c08720f9365696c902c810f093c842803d0906021a6b9c03d049e4214226845d20c6021e0308d95010d0236127908520fa35cc0468dd98f32424a6ead3ef13dd374623e82f690734b64831424f849e3e3c2488ec111ce20e26e6c501211d12461278f8f00e2039c7a6849113ad20e6397906309f641c2174c72d212d093e1749019049e20e47604dcb81da41c241cd7bf1e9a03b441c42e985d24c2481642e985d220e6397907085d3092c84282e90902418c125908509f21c5c84742e9849642141278ec10cd603b4bb58f4c849f016c11793ac84970ba47a6804304963b0402d824f089a11bc043907d04564b4c67d9040849f016c02181fd0d06196435688c7260a418c241808484970ba47a6808f25be422c0fe86590186376401484732aaa085446488c704e6207c071819f0376093c125883909f2418c033929685d30ba40768ec085d30ba483184f9211e1c6c84b4cfb8f36424a174c03d03fa503c241908f097a522c84542d983ee372c7e38dcd212654c4a1482e905b2410467d8dcf84163b026e6c67d0cae102c3a487990f3622a483e9041034240b48f58fed028e47fc7604dcba806508484982e30f3641026ddd377211e410410c8207203200ecabe908b1b76125c24e905320e212e43cd909328064f2417482d91f8e33ec0198247215e47a44d24dbb8f3e41f26dad07d0d4a1e7c3cc90972082424c046901903fa40b49bb908f1b6a3e3c6dd848709fa41c26ddc6a51b6a3e3c9bb908f0a02418a6dad3610d421cc42514dab8e62425a6cac22b1ae71e7c8204d3794523f1a699c007088934761e5977a9a1b17749f786150b5d197e0058007028512f625e865f0372577cbeb4bb78a6647945db4a018756215442b9179100e458c0a5817693b7) (q (ReplayFast.packedGroup 6 0x25142a68980817317e40e3401f8172162402c808d06fe17e400f85ad06be243408f80c9022b1ff442c83fa8193057cbb981072ae624c200fc0b90c0a005400f801b121a050c00183eb1b1502e602c808d06fe18ec00680150c9a006c05c808304561d741af8975138a40fa05cc58900b202341bf80b91a3603241e985f9075a0d7c4008eaf020e55cc0dc961d00060dba064c35f129e259a05cc37f0bf20eb403c807b017225144ae829f054a0d7c292804f1296000c4b683d11b4902e61e983ad06be58f48d68a6d0b5a2922046c0590c76003400a801f0c9a03242fc81150b1202344ab8a2b11da1d941e195730eba55443a888c31d7e01e46b8898706ca2812046c115019217e402c8605011a18a439685f90b12190c31d800d03560054326801b03b2013c3ae8a2b14621e042f587510aaa1dbc4f68e710786242c1e680b883b3190c31d800d002a19340428a1f00f60764a8d875d145628143c187511b11076650f8643002a193451884490f021dbc7888f1f08b23c12046c6050bf205a432486430c76003400a801f0c9a148c397857b0a4a02344868991010a287c43785dd0ad614d208ac1150191071e94587311aa904562fc81150a4a013c9b681d88193071c06441d9946259a44ab4115801a00540428a1f00f616ac75b40c980b203240ec891b0c76003400f864d0ebe27b408a81091f89032648d809d0191076648d81ab034e076405080a3135228941e0884c83b318ec326875d1e95071e3a88a2a82f756140bd88e8838b0d04a2e41b98bf2003400d818511aa472a046c00d002a007c00d852329d902266a08d7d0369021e6b18d652379018eabf95171859014e2fd87c2809f16b496240498ede51d42cc87a280670c9c19083a280630bac3b140258062414c1749085004a1134229846508da418c8388ec100664b6417f834a80670ba4842803120a600942368ec108ca41c4229906300660bfc80c403380664104012844d0062414c174908508a6418c031846d1d820184234907d25b240b498b8fc7249e207407193cd03b100ce17490850062414c012846d09b1009617480530062009401984a7095a3b040249041029a3fb42b7907101d63e3c07681531e9a264c69b404985d200c4012803320e2414c760802b00924214044804f11922194ab4978d266612dc8458f4d011a275a027c2e900620224829804926ba4212019c2e9210a0094760803120a600cc83180490d02014c25486570d5a231c435953f0a9608742d8403380a6121483e803120a6009476082e9210a00cc41288650b464bea019c053090a41f41749085004a3b043cc909300663e3c0338159029e05548208fed1f8e0b9c99b80fb205a13c413980df0012046a019c053090a41f417490850f32424c0128ec102aa3f1c0738f4d02b2053c01f904125ca3fb2012c0490062414c17490850cae06e48458dab20e212e402786ad137a4dbc4638025006600d47a680e31f8e4064132822127621afc1718fed20824c449aa902c809f0ba484286830cfa021c81640498092422c0e2804f1d8107160e2902d03ee0ba48428ddb1bba082c1049041038e4062027c0492116014c027908f05d242140188db50916127441341c585d20714842404f85d24214027902d038b080c0fe8ec12afa4062027c1f705d242146ed8ddd038a071c9bb901904123b02024c05300620ba48428049205a080c0fe82011d8240648208db50076122c24e88c1009d0126029803105d24214024901904123b046da93770916127434a404980a607140fb803120a60ba484286571bb601248df908f0d76084c0208f4d05fa1304433886911a24c3436b824705b2092c83141c585d242148208dbb1b9d01260fb82e9210a376c6ee8011000e019402f806d1f1e3b04831820b20824f5c0e2825b009107169eb81c503920b4c3198635050e07bc122830e838f19cc13394c9038e002400382dd05a607cc143863d048a0c3c0f6408d8062414c17490850cae573c3379019007e27fc7e340539b56014a031c2e900c64212029c053212d018e3418d9480a7014c760803120a60ba4842802b00c62194ab4907109763d34857908b043e12dc97d80eb1f1e0234ae79018811b207c018905305d2421432b81bb0eaa424c3db808c843f0ba484281f7043d08d697480ba843f0824137901880c7014c76082e9210a376c6ee8825043e07dc105820304124104816901925b2418c125908f00c608d4008800729024f5c363830e8497376c2808f8f0512019499e8212843f087c84b423585d24214139828b09e240b2044c2e90112421210fc8c90062414c17490850cae1ab433e8820843b188484b408d90ca207c9f1956d096e091c93340538062414c174908500a640b49bb908f011a08d47a6802f1366422c0dcc727212d02360fb808a80a70ba4842805304024bac820405380a64064046957d211502360299019011a418c0cfc22121950236018905305d2421434186570d5a232443282fd1e9a231c0719413260a5bd2029c2e9210a1a0c018905303fa0234174908503fa00c48298035103e067c32b81bb10ca55e4ab48683034201c42058053211642bc36884c10cc214ac15887f50e71014e174908503fa1a0c01890530cae1c4c394908f20e2555c0298f4d274e3e3a046c8c926b9021e9bb908e809f41c46f290628063) (ReplayFast.packedGroup 6 0x19523c4c40d0b3219e43c446b982ce104420788a110aa1eda32ac18b0caa1e7435c83d3075a1e8c0a8968b0f3d1e763ce891d02ce1f7424885ef144e1fd4b348a328feb147c3f9c5f9009d1f764098ea48f6f0d7c3cf47a387a60d7c6b5479f875a35323cec65502ce104420785f31142213c40288132e0613dc205840d0296051c824905909063ada3c4c1670f0f10442078599109e1dce44c864a8ecb17e4312447d8caa18ac205840d20ca11f482a475f8822103c2f588a12e291d062fa92008e73206c0c7470b8822103c45187e30e07103420780cf0a091b860b38411081a103c52f85ef019e507445146d182ce1a0c53746c7881610443a885eb24da561235cc40b081a4164824847d0906419c75b80ed01d63d0c9928f848d2b0eb441587911a9919e633c84488d1b059c324c411081a103c42786488d0717ac3274659881608a43a38547020e50ecbd589268cab16b432c888d0caa16243258679a3ba23f4a4946558b12102c2088a6f0caa2a14337c7510bd6150232ac6550bd217b453189330cc70f2c330c7d1044919662d6858910ae226432c85df0c9629bc2f585ed150a24cc3308d531465198620587d5298e4764ae890548cb316b444c858902ce1044207864b14de193c54293cb0cab162420584110a86041c08594e71265193e2058411081e1d44326d43f1149192e208840d024e156a324c8990191190e03c835502c518ee1dd927c8a8f151c2db85488b730d7c0af941f0f41098613086388af708740ce452b8b525e02289c6132a0a1b4a279c2b706ca5a8ca43802289e30adca4782f506ca502226ed1091e4207fc86f44db961e2b84584857715e913661a585b90a0d133619391e5136113062f78d5e8923103c208884e889316dc064c76f0ab1022604480c8880700fcb1b811687eb18141c3c24b03310dfe3d682c50ea61d8481f434f87aa0eb4bd785e507ee1e5c3ce91c529390d2e1ef851714b50c9e2f18d5e86430f2cbab430f804e324a04dc24101350c061e3818685ff0e4c8e042fd9f3e13ec87c42fb85f604240868b0085f72b7c0858c908007000c514411d80060472177c0031a59003e001800e85d7000c54042e9800626aa16cc00312110b26001895a8563000cbbc425180061d02127c0031189092e00184dc8493000c495423380060e1a10fc003117d0876001882e8427000c3854137800604da0f9c0030dc107be001878883b3000c3c341c7800622e20dcc0030c9d008e001802280ab015497a41b58b8206620d6c3df230d06ae3b98024835308dc3b886d8834f0f143b1414389fa3e42064cdf91e7902266bc8df910c5021e84381fd205d00a60fc90de803f442486781fd2151006e4b596b12142080c86140158e5a0b82006c3d10ea656d2001c015054e0a8432486430c7606a4006864d003600a4b3a80c90006021c05b801f0112245caf6955e811334fc04483ff0369007e00181a9128e252c482801f12a5021e00a80290c9a18ec32482a10c8659d406483bd07ea06a40d38f7b1ef2021c0fc8a7881930a9c15482a11302544c4be4029802a0a9c15486430c9a000c01489850f0601663b8802480530054153800307ce05ac15482a10352003400d8029016e022448b955f03a236bc8de84032da100a61f3816b035200341de91bd0b9e1a346d7819903f64ecc68d401f8142074479c4015802a007c0a180290356261a014c0150192007c2f282a500062814515859d22e50056064801f0286016400a802906fd06ae33181b88053378c6f083ad0bca0f1c8de83cd1b65005600f80c9075a17940a18003005209240d381a9001a00544c28083126900a602c837f053e000c0a181a7003e032480d81a9205e378c6ef8de1075a17940e381d900520cec0d589cd13d60f4411b921905f6497a0d5c00d035600540d681a700360f0c49182ef079a5baa014c1f707f6410c42e822b045a224c761908700521a0c32c81bb103e232418084f283b3268c1e895b50ea226d20e3c29f0006050c0d3801f0192406c2f281c7067a0b24b8c89ce838f529c1fd401f8286007c51c81c71382009c00189fb14260f3c19e82af2b2a215c0ec8999053e27846ef87dc83b3069cb4841c7803e28e406482a5053627841e8802713f626641a78d8314e5050e00f80590fb1032602c801f151203240a181b98a2e41ca0a1c0590cc6267c1528003038d03265448a3f0e621c9c38d872d0352069c1ea8517204241ac806906d2c16267c14f82a513ce271c13b82510fe65b9200fc0590c76003400a801f147e050c0dc872d0e6203242d680850866295c03d8eb52fa63ae20e3c6430c9a1e0c50c80248193190c32680c88373007c02c8a3f06fe17e400a801b037218a4302897701ba5a120dcc059003e28fc1bf85f9035200540d3801b0a461cbc29281b9262e0b844cf82a50466000cafe82df06dd050e1bf85f90c92190c31d864d017225dc1e981430c56142c291872f0af6149452b8991019e3514ac741438c86193439886250c0603265418781011b1dbc012401f80b2190c326808d075a0dfc2fc801f017203240018d7706be050c39886250f06180c0128da50ee228320a1c35f1aee0dfc2fc83ad0c56189c292860320fe369452740c980b20dfc05c86490c8618ec00680150c9a0a9414d80832cea03241fa8f90819306a40d3872d05c2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2002461c5230bf221bc3148603151a230c54248bf8bf205a443784770846102c2068a6907aa1a543e887a722e2539ca598a630d824b5430185dd2226158c3c446c78b3e1b1a452c58908ee22fa23dc47b12dd045608a977290df108c23b8a4510de248446a88c90b1245b44d683a902d200042fa840b081a0f544288a51149622941af917129ce0fdc0838857111a151c3a38d1d09aa138c9f7904491ab108c46a486f90de108c23b8a45119223563018a5110a2163c52548c98bea231629186249187165c42848bf94be20e449346b98be61ae223dc51508f5226643b84788c9b16ac32646958b2e1e72300c19112f111ee1e9819088ef1a5421184770c0a11ec3008789114921ce1e3916b0152061405782ee8f1317dc45f4739885e10b400393c28dc3102c20894590eae49b2300c47b0c011936205840d00f63adc824887120b1180634a84b70846102c03d90490e6e3ada23dc5a3084616ac525447788ee168c4b4842314961a5425b859714de180c3008519125a17e431387d10dc229ea23bc3d508ee25a42118899149511de2f484230822103c363847714b21e244af81670c9a22846c0892088ef11dc36386950846102c23d89790fa20f2ca0b9503224111ee2f483d508161044206840f02ce22844278873111623ec2a085432b3e11ec39c48bf8fa2189a23bc4770c02241a23bc5e908161044206840f02ce22844278873111623ec2a0959f0f1a146423b464d82ce102c208840f0fa2505c3a3864c91731244a00455f8abe241a300c5190c0111e6205840d00f611e2451c75306a6228a452ca590d8e292a451c5ef290906ae17c81aa90371e1401246958d2a102c40d87d120a9206e2fb84b7084610b4b9386750fa21eea34ac6950b1212dc1f88423081610342d9881b12f21a2c1af951b14361dc40129577208a40ccba0836e9037108c2d9869507aa162425b85ef075a1b1c4b4835f07ee215c47594b1105647444db874713f2244c205840d2a364114abb805914151fd69e585428f13108c52c947913591a560b38411081e1a543c485f10fe91e260b383d5084610442078921125a17a43c4835f1142206c42a947907ee0ea448746958846059c1ea858908161044206840f0d2a228c45084910e722154439888b11f62444acf89f913e615042a1847b8f1a051c23d48a3896e108c20585e90bde29ec3e894b32e4e415234ac5f90846059c2c484b70816104420783c30d2a215442c917911421f8492585e90bde282c5258a7b06be1f44a5987bf2e4e1d1c87487a506ca1aac4ca469587aa1a542f485ef14f60d7ca3c83f7075226da34ac16707aa104420788a1092223a447d959f11460d7c34a83f714f60ea4a3c89b69147103c20881671142222c2fc85890816348a44cc50d0323033c0c84871807a018404240a78986029c2a0486f8b12108c41c8a4a90d7043440048699a6610ba40dca7b0b421a2a3dbc59910a11a2e4a0883914f5157e41c896888471494211447d8bf20f1c8b580030309108e23e868b1036108c3db897926da2502211c81b0d1611f421187b712f1108e40d84230abe206c34588631b4629a2433c22d045612b2431c0a30be2382a428c3d50f39206e2af85890b5a206c1ea879d107229ba426c755133920e620584110bda042c5c8971690371a2c40d482f820e0434ab98a0283571e140d5481b8abe0f542d6858908fa1e74542896f126619441f5878500b2283a3cec411081a206a345c55f0822103434585890b5a0f543ce8a6f10371dbcb9094748f3b157c2c486c68d17157c1ea868b0f3a0594208840f0feb53ac3ee479d8abe11f41af91ad125a4db44b4468b88fa17cc2f785eb14be24b434589688ebf4d94a1a89188d07124444c855a8c9f1dbc40d85468abf149423e87f50c9e1a0c4bc82eb2f96250408f816514f617b43af847d12f21814208840d081e17d43a0804f0b122a1444d855e8ebf1fd4292864f0d0611f44bc82eb128220a453446838d0605941dc875f0f391ec62f9840b0822511c3a8926c8f3b1e7430297cb023e17cc0b881650f62297c414c0a3104f1f5c15382788f6310342fa8741009e1624537855f092222623cec5f302ca11f4208840f12d25224a23468388fa1a0c2f5896905d624b2341c411081e1e74450885111d224043418377076e1ec4175881d854e243a3cec38306fa1a0c474917511b21ec4175957b0186562c3ce85f5124d1ec623e89070bf2013ca3a896e8d0711f4341944912d11a0e17594491259193e3fa852508fa10442068a4112b2193c48e936d0b1216b45198a2d0ede1a0c2f587510ab20df48f087b08c9f14942058411081e05942f988a110f2193c51385111039193e2f9816508fa256430285f50c4a16243278a2c904318142fc8628903b028c26247f58fea11f44ac860525611fd623e87f528f25eac4a48965257e0a844a6481b8ab2225c44547f58faa17dc30286270b5a0402300c40b081e5a642f8860083231034207918903211fce8b081b88cab1f744994561882210343b7856088fb19543e8847c8fbb0d7c20a47b78fa218aa3cec40d081e1444282477382ce104420785911a8e1dca3c4c5a30c9d1ce60b38411081e1ce232ac47d0caa1e743c48a848f3b19543ce87d714811e8e292804e8f3b19541af85250f3a0f846c28a7a8f3b1fcc4a046558fae) (ReplayFast.packedGroup 6 0x10346e38dbd08f236da0dac3e7036a4e1223cc47f0b5d11de441850488475f34458888d0a0d0f3608688e6814f0f3426b840b0822029c23b81650bda064444584790846163434185610a86150408f877b020e043c3a397cb12aa0bc44a84423879a135c211895f2f96047c2c8868288f3029c26b84770bda05943c34477814e135c211847708f224842c6868d084624841e6840f120e192cabd889d01861f8cb354479892217d423b80a708f20f3426b8423081610441759385020e130c4af858d0a86226444844c388ee157a248c477014e11e41e684d709221424261892705d61dcc4b244c388ee029c1e684d70846102c208859f02ce130c43c887d112e223c32585f905d64e144af81070b1a150a325c3cd09ae108c208840d1242241c2c68d7b2f95130e23c83cd0816103c261459f88ee11e41e6840b081e064443c84c38986131436a809d28362072284c3cd0816103c534894128360bac04e8979098a059c0c888788923029c23c83cd09ae108c2058411081e531c3669727092216345228db727d112461e682290e8e531c36684d708161044206840f0a82222c4488897032221fc2ad81670986047cbe5896488ef029c23b84d70bd617a41e6840d081e12444938a6905d60a8432c896513ba222c06a870911b21422248c3cd09ae17ac2ef8479081e5eac29189412b1645b41508979139227a41f080cf0e1208dc41f447789ae17ac2f48477084616242c6862b14b2248426f8a44814f11dc23c83cd09ae029c2058491126617e4175938512de041c2cf85e90bd6298c54284df045218ac38187470b12221444685468b3f029c1e682eb12de157e0b384790e15124623c83cd09ae029c206840f02ca17b424888850a061c2415089de88ef0f3426b80a708461f542af859f08ee29422cfc55f079a1f5426b84230b3e24844a0858d0bd6192a2cfc4d70bda1a522afc3cd05d619542af84d7014e108c528896f0b3e1b4232ac4d70abe17ac34a455f879a1f5405384230d162a1223cc3cd09ae029c211855f0bda17ac23c87d512822a14175868a8abf11e41e687d509ae029c21186b914a22a142cf855f0da2195235cc4d70d2b163c325c6490a7b0e0c3ce44798a1618ac05384230b6511de499855f15090f3626b80a708ee28cc2118a210b1a14f444e8877079a11e229ec0a708ee28cc26b842314421634208840d0c96156c4ac811f0252181429e45618822103445c44d7814e29bc26b8423149615844b4468b94b225e42b0c3e10d29135e26b868b014e55ecbe582eb0186047c4998561113a1f8c053893308462484207966a8d1711dc516467986b21e8232ac93305d625ba29ec92f140d135e23b8a2d09ae1a2c29e8165081a1b1c2cb86490caa19e44b2465588461a2c26b86552f561ae2363c4230d16135c32a853d148a5eac52c465582ca104420785f30c92213c2cb88fb0ca91ae634581650846103452c89790b2e19e432444d78d16059405384232f96047c26b85610bbe17cc44e88770d7216240808a5908f2142cac546b98bbe55ec061860508461044207928b08f6142c4928a588d17029c537453d814e05942f88a6f0a7a108c208840f0c92135c4278597023e23ecbe58655a926257a29ec0a708ee108c5108a330b2e192226bc411081e226c2b044c782ca0646208840f1141029e0c884d70b12102c34586b90caa029c52f847910ea22342838a690a7a47d41148927270a1d1c0838546814f195435c819109ae1624205840f014e11e443a887b0d8e24b4a0d809d098a131c2f786cd298e29ea363c40b081e028c2f884c4814f1ae40c884d70b12102c20880a70bd21b1c4488543020e50ec29e850712811b1e32a86b909ae162444c46558d721a2c0c884d70b12108c205840f148a292c2f480a714b21ec4283892111221954a0d40a78bd2064426b85890816104420794c704521b343a380a68d73108c34585150a222912345c5f5032219be30187d70c9b148c314453d8bda135c2c4840b0822042c2a1450788161044337419188ee108c510851503210f3623b84230a2a28820c8c4d708ee180c0c889592a36281c1e68771033215c401243cd881a103c1e683ed13aa1dc4384944489af135c23b84230c9a288226bc4d7096e102c21185070fae41fc82a9229085e421c01e84751d85141e29e8423081e0a8428389d88a7b144426bc7d70c06108c205907f20aa189c31584d7085a48e452f86751f9214f484a419187c2064232ac87f013a13122afc59f0f6111ee2fb87d50c4d11de23b85f50f6e21bc208840f0abe0f5434a89330a46059423d86050c5219543e88855150a17cc450447b8abe21bc1ea869508f51a0e208840d0d05157e30184770bea20e4462860308ee17d43db886f0b12157c29186290fa21a2c35c86c7125920e6a8d860308ee17d43db886f114a162441c892d0a461b1c31487d1128120e641c87dd2d26282a452c8c908ef1edc437847707aa1a545318603114a1e2453486c714bd220644085468f6f0d7c45f886f0d8e17e423b83d50f6e297c53785230c0618a42d586c7075a1eb403d88d5020e55cc4fc87610ea60dfc9a78ebe917f230c45f48e78eaa151a461c5f910de230c3e883d514f6168c1af88e722da27241d495731406043446a48e791861f4443783d506be29ec2d1916d13920ea408388d580f6)) (q (ReplayFast.packedGroup 6 0x20bcb179582905f02841538c288ecf55ec06182a718525b8c03c82a917a918ee9e9880522f2236431d853b10720a9c417463ba7a6201446c80a302d618141f3957b2f960a9c05e8d412baa002404a81930c761d9c79781092882310a41cd441169520be9248bf0811302246bc47b58bd61d5c3da481d843620741508569153a0e8456b481d961605f41508ad68fb71d2c57c949919c11d2e10d874b0fb60a843eb80e1103a45b4b428b4b2a262cea40ec7d72d0a2e040be8b4a8feb46c40d947db8e961f6c5b883e12b6e204c475829b182e0edca248ce0816b1bd405a948c8fb71d2c62d83a116e11f1e251869d26b51ede9ff923923951ec631090488e97086c2fc860505d61d2c1f68a5d0dce066406b847d05b2305c64582eb0c0a23c466d8523119220842c487b10ea6517465783f50162472c02387b38e4e13aa3a5c21b05d6316c175874b2a26305a3d8c2eb069a0d646578c8b0f3b0f0c325474b85d645b40be8cda84371d2c10d8ce71a16009c6518351091a3412346d5e100f21a2614f8bde869f17cca26421b8f3a1a241a7821a8d131e743a5879f0f621a32281c7050f8e1a2428147b1876e0f94670479f8da2316a3cec74b0ebe33a23c3c3ad05c91d7e28b852a8e970a843858d0b18ea1d2c3af916d02fa33fa3b9c76120f505f60be94408ebf544c61a474b962e009c0638ca285770aec3c0470b8a2e16a4381c5b10dc341fc39890668da3145c26c46c78822332a35cc3d30d2b5a2c488468d8536305a345c5170f651a0e1d08c768cd319a4924868315ae14f61b1853c8d07492456b80c7188519e606683dd12f519a6924924b189d19663b88b6483db16a42f2847880d3533c0f68069270519569b880228c9f18143c492b10b65192e2fc9419030a00fc2d74649878650642fc9573022616bcafc891526e916be1f583f5011e489a2d3d4e7000645c22c6c5ff13c915e61af8d84837f0f040df82b70e9515a62fa85232b1514ae1af852a89970dd419a43e587ca51221a7c4cb069d150e45d87e72c3515060708f908a7b0eec15b9469081d14b615b83651d1d131e1d688bc88231e1402c440f902623ecacf84f704e31da408f852c814f1e5c0124053814e014c2f38411081e549c13840a7814e29d405380530bda131c40288cf0c95131e263805286fb04241ac919e80a70df405380530b4629d2283c3e70c0e163469e424d86a20f4c12644238c0e04dc0ce440da3460d0a205c3a72cad0df62d4805282ff02ac058802282cf19a43338d1c819308dc0d6405380a614f40b380c906fa1794208840f0ad2108c9c385e50c1e22c445a8877111a05fc324850682ff041c0bf840b081a36dc6e38dbd08fe169c525442388465ebc51644799b1a183a1bec42314dd032602980c9150a059c29e8a6f2ace05fa064c1670a7a03241be859f0fb625a42f0840b08225f3c8b9817f11622554083810d111a25442a0874705e10df629e80c902ce0df44bc83e108f10df6205840d0c0e0f9c3248d3d0332041c53d800306fa476c6db8dc70b5e36f2064c1670a7a150c520857914d2178c064457994f617f4417817e8a87059c2a185171312184a064c35f0191150e2a1810702ce05fc5164543a9ce14f2284c3a707aa0fe442e829d912625fa0bfc40b0822178428441678a7a014c0b3417d8fc623fc1854167814e29fc0b383590c95059e053817d12e605fc51d8a7502ce2a2c1f0802729ce27f4083857882cf059c208840f0f3e351c42b417f814e05f44b98a7502fe0434325417f814e102c0bf8027079a27f20bfc0a7111622548bc880302c6492403c89e3053a266a0bec0a70c0e193c083817d1476167c1f38a8b033229d408f817f2dae057a0bec17d22e2150a2bcc40b0c01150e1ea864f020e029c2a1417d87aa193c08380a702fa150e54583ad07ee215c4468a7502ff102c20885eb0a8505f6053864f2a362854303840b081a05f481b905920921e9c053951b142a05fc30381690ee200942bc92830afa134c68e81970de60c820bec7a702fa05fc0b480a70caa26bcae884e11a3a14bc33a80270ec51956205840d208a15b402c464f814e29d4a738a8b0bd61b84325c02713f91926303840b081a34f41f397d9011e06641748043209215bc8224601874e1d5444083f68b5f11fc91c459f8c0e34f41f3917129ce163600181988a0f141c4b445698822103c0b393868ac314c40988111270114f6053893b0a7a1784496453d814e24ec0298411081e4e1c30788af22ea23644998167120e029c49d85170a7a030c3af455f8ad215bc0cc453d881a103c28245098a86223492d449188fe10ba23cc5170c0111de1f6821d03290df62058411081e17843fa40c98822103c3078491115e0df4450405388f20324029847710a228b2261c5e51b3a4742248c411081e0b1c1c1938688ef047c0938477270625a223bc40d081e030c28b84770c2511e6064840d0822156c8ee88b312fd06463b7867881931044206819111fa477406441918ede029c3e583d507be28ec15089e280a7029c248893b0986029c0298a8b0bd6152c053840b082211e4013819113fa222c086854280a7102c208840d0bfe0f2c26b818522e2041cae880530e8e193a26bc3cb0bfe26bc6b4804729ee10d43388d1c8987152c053840b0b624122248c53d0bc2192223cc0a70816) (q (ReplayFast.packedGroup 6 0x1d442a2489b8f9a1c2443bd435189121be1ef97a2815f02a4057457b87da15ea14ec29d1201039e7898fab01ce3d8a057c0af026d1d1601c8d688bbf00642989424893b02a443b41e583ca20442ef8301013a0f84698448580c21d120f2c48522da07942d4889509372624307448f8b5214220f2d16d02d22db42f18d5f0b5245cc4598b5d0ffa123cb78849b0f4e539c8b8919b020e04440548b431386008c9738b1f027607943b483650669126e2d4916d16da178c8b98b5d02d218243ec8de323361b445a1448fa2da2db42f18d5f11661f843fe88b111d622342d491730a962d441ac91d116ea539c08389c302be058cb61807316a20d642d48b6f137e1d541e680f90f4a1e84096867f0fee4d72242c75f2a3645b42d48485113654a409885170c2622bc8ba9435195621bc62444858b5218242a587ad0fb241fc2da844d0a2e41cc242848f093612748329055210e3b0c340953f00f242ea44dd64722e632ca44cc08524a6016c0cb46bd872a5bcc35e41318c0e0fb48bf81990262087244ac5e10bc62dfa448c34d28b9220e19f8d9284f71c2413d830a8e1f0a9c13646c1822a1f4c13642bf857e045413682a10fa61b02344c013000e046a32cc0393049104600c80fd27f10efe9158642862316a4a8042bf822a17fc13691d9270a0f9c0b483bf0f4e5eac3e989e5127a0c843ba840901224e0c1d18311242d09b608a86890822220c2fb86f10fa22a343dd8225078a0e24291862b0c5216242e6948d09ce09b402192d30cea10cca8c8763092a191439d87330e1e009414f828b06ea0afc762865917762ebc20c97c89107045434485f70fa2104429186050c511046344811528f2104424680bd0c9f1f447a74411822a1a243e8947929661b34208864f07aa220cb5095b691170adc442c1e91411220e5c08b3b170e0294aa48d5291030dd4b404411822a1a24a3c8cdb182e0294208863b16e107ae1a981eb2b2521f61af8879abea5c5a3cfc7550f49104632883eb08211a361f686508d131e7c673811510f2009c651887d18ea0a6c61a8689162e0d4c50885ed1a091a2643e8c75053630d4378802719460e9c6a9835310ae216c8dd88430fe21a3468e874718ea02746b4810729961a2243ec02719460e9cb5f48798f3e339c67f817d18ea14440138ca3053630d4b0d885b0fe2485434446a98d524922300c3510b46043430047db8b5225fa3cfc75f0f3e305c3ed950b15f11f6e3cf8c17022a0f2c43c8a8d232a16a43a385170da2184c62d88af116222cc8bc917510861f84752943516e232bc43e8c8b1102041c6b480b10fb52206a65829f178921f61f68747079605a43d389370eb21d6c15b95b30f8a09040f4824b2df60ce419d967e90f31e7c60b8cdb0a360c9c45a87f1242a2f14368829f18b51e7e14d879e90ef02bc01148758eaa0434a5b48738bce178c58547058ee22eea029c7050e02014a260d3d323ca1302437c51b09b1213e05e848d1e9d20be291948c90530e24b2444c5883a1312208c411195d1fd6b8695d680a7014c98647db9916305c14f87311a1e2f123b3c17f23b5001600287da8e97179430891e329611b060708f91019e03445a5465d84163b72131c25b04c60e8a317c7713001123624680a501462b12246cc2901422c2a08ac1150cba1b04674848d171a0f54317448d822a1b04674821b0cba0f54246876707f20d7c29183ed10b21ff4b598ccb0e962c646c28d068e971d2c05885ae8ecf0eac1d48b1922da30da3a5c60526da4dec0cc8589020e587a360c2a10cb91a0e24a87328cbb197408a969b18ed197608a8ce9022a086c32e8c77171a03342a0c7d70a81197610d8569091918ee28880cf0fe9123608a848d19d218ec5c683d30cba18be341862f186d1a0e08a829717c20d6c530465d971a31dc324c0cd06be57aa31dc115091a33a4680863b10c62c6231dc115043634042468ce902fa31dc41c86e7186e192406180a5194a14441a895d8891b045424682a10d062e32246c1151a02086c1758829163108560458ec4822b213c31d811507aa0854b72885522f23a941d696e510ae23aca248b86842b5d8442a91790ecd045610d874b109e20bc31d83ad091a04546a98857100e23acad69449162104561f6860502d617d413983f1043e22ac37381992ec2047c42d88590fe21ff443788c906be162408a816102be041c9bd8185016205fc1c885af020624e4270836f0d8240c481d872d0512197481c821520391cd62f59686891b12dc4dd83d5091a2b143ee885510ae45d4475954d231a196c3e6949d0e021c14986873500a51236302816b043e2ffc1a8848d185d1d2e427863b04361d2cbb0885522f21d9c4708ea517011d9e7528b3a8e970f543b3874b0be645a441f8c288ecf1924bb0885710f623ac43985ef127e1d9a439c3ad289233e2437c6e7018609cc410850b0e5e1ca414480f5210e4234817807b00f201cc329927490a31ea490f484f853620ba41fc5f31c1920e62fc8872905f18ecb6083d506be46b463746db8db6014e4688052903b01ecb56405380a6229a3edc0531151001602980048e972c2c4708ac48cd30f1c325463b8e961f6c150863b043620742b4882f054e20e4ad6880522f219a241cd499185d20bea4c8b868c77086c40e82a10c751d9eae08bfe8c7718ec63487671702) (ReplayFast.packedGroup 6 0xebc157810d294103962f1893310de0c9c37580051136167c33885e30c2222d43f8921501ca0a7c5da489b9266178c30888b111d60a8407289548dd724cc43780050bc60a8437541cd87964d9406c80d70272181c1f6816b0ac20adc16481cd049e1be42bd870700821dfc0ec82f490df546c19346eb928216a44a8467181ca3012323c6710cea5ee227bc1191e5d10161ea96e4864f0c9c20281691266001445a88bb0fe21f9c323896509ee17fc1e591712bfa024428d86090dba178c375852b12891bae28d84c10dd6485414f852b163d1bae3758b3281830f5406044f78b52146c295895c89830fa493e4405864e24cc05e84050a36226c3e187311e8110164c4860912ca1b744579179249622c4475880722ea24cc002894f299a567c27b81b307d21bfc3b4811f01860a7c8e184c1050221bc28b840490df3784997895a880b0a7c398872d1b8641a43ca878d206a41bc2028e9e898324cc28d886f0982254a4b2c2a100091baeb0d8b2e85931e9c0b483cb07d20adc1d182410e0e17fc0f481e7059207640e6824f0dd613c2380c3ab12ca1c046a6880502a229324b3c3ad07562a824b2d16507561c040ab8d4c92bf0ea4547495d96ea517c599495b86ea410c4acc361088d255ea1391d08da7243401140bf87be5b1a002c0050da61b444ac80bf12ae182c5a349598da61b442d49173189a546c4088b4692af167cb234947af9e4794ac9493bab462a62369c50f0b521b4c49986d1000a178c30888af116223ac49d80a528be144c1548ba2927745d4a1a8bf517ce53641f18be506c60adcb40951b165924a655b84c117e9226e7a787c3814a5ce23b5c76b096909de7c2827720f11b4e28787c30da652cc39487c320e51b4e49980050bc6184445888b5100e1fc44a38871113653f436982a91549226e55b85a517dd21c605180a5156d1f0e3e980048ed71b241d1474b87520eb4616470f829224a2380c5e714011a1649d96b686fb0ec41be467b8b165f321e6c5a307990fd61f583f48357152c0d545558b221552306c9330e1d126e24188708843016c9ce441f8bc229f21e4c3d31ad500762c5801c843f180c33d418f82d2087a091c3c90de61f0a090c9431531034e2d4849a81830ea46d940058a2e14ac00240bf8bce178c5694005883e315c0028c5f0e9602fa002c41f0c1a315c2108acf16860f842f195870ed616a430888b110f622344579179031e048409192310d0a5b644e88c590bc6034c380800529060304366809d1a3a35a43a381070a9110862f186111162201ca9780bf817e2fa220fc52b0c1a226c2f183a116d90016210841f0009255665994b11809254eb808cdf15fa36fc60d49518bce184c45788b122ea201c4a8917319552546a1a894faf322ba24a6c5a906be5eb2306c52b0c19252e05291b890df2bf49228abc8c1b183462b80bf2a26304a306c5e30b52183445791752a3621ba4a4c10b1911251e2f1889b87be296a437c86f113525160728b5c92832ba4072c5a901c907361278d68808b073402280411ad11d1601b8744927f0f8c53b493d82323f2249dd3d526760c6c2c249359e2640140a38fde92670a9c05f49318856129a496c8f31e4124ae3c6914e8cbb07a432e49278eaa2e2a492c5c125c1248e31b91ce8cbb1dfc19a4029894600a4255427d84fa19741008eea8cbb40440fc9024805300f4947401f803e00a410082072141137626e865d1dde080c86740298052430a490c14d1d29246611f83e70c0e05ac0cc82e9012e15aa0a2c1451d2a3abc0ab8eb6922f05b490548779ada097a2fdd6af2e66046a1dfc10d0b3a0efc306453788ea11a477941e59232421a05fc29b0a2e182405f85a903ca184c45791750a6e16d429088770fe914de30988af22ea02fc43b80e10b363e120f2c0bf0b52079428b8613115e22c48bc9175100e21ec29b924910ee17ea29bcc59159e14dc62b482baf9e4794ace47f581c2166c7c145fb96de2a546e48b6c8b37033c0688b428697128c01e84aa837b170cad740bf9286079405f829b0fea1784b73834a817f06f40f2829b0b361e9c3fa85e1017e22bc45d91750fce17ea3fac6d115a9166eb9780bf115e22c445d917511d61f9c2cd434b86962a422fdc3fb07820cec3fa86d1293a1dc4566459b905617ec2cd8b1490574864415875115a91fd6ad983eb0fea4d922fdd49d0ed217ec56a958515b517ee90c83fb067645ccb288af08a8717ec16444d986a60f5416341bd89b206f40f285431242179c05f88b1100e233c48b492195ee344c54a454389b2568c2a1490f9162201c299454383ca06f428b8af7297a22bc8ba890e89b306f428b84d9053630ea29bc5e702ca028c25783850a6e03020dec517037a24840f289230bc2150a491c4d905362b52490c1e509b20a6c565491d8e122d0a2a1c543017d246e2f385e115ed24662299064922f20445b74877aa36136443b49138fb241ca487d4352a362ba2017c02f08d226ca486c16d2e1d242e319843492130dbc461903684ef09dc8114907878e0612482d23927fe0602461c35f069a230a473c13b0266008a468c36f208523160678b4e91870d6463d48bfa556323c3a88c8891730d345da48ab89fa3b42454c5c32789229e27e9072914b16d483f46f9856e0ce2374c6f90dd206e232ec65d09b922866888612913b)))) (q (q (ReplayFast.packedGroup 6 0x5eac2b0821b0c5e0a9c2f28593116223ac403859509e65c0c8c681070e8e0bc4a8689408c5f08cc36d862e8ac35eac1dd89330a0e158456d950b17e91586499856109e525066c78be68ac3542c4158bee89e72adc1db83e515a90076368875f187613cc136876f18b2145c00e44f38b5224cc5f4950d159e0f0c2b0894118be1e9c62c85e10a2e363c62493652b66030c04a829d09e62e624a0c3b707ca316249dc75115c5032ebd580ca92534a64344969c923308fcbe048ab980a564c65644238186108a450c751155d22761a694949137141c4b246db87ce0d8cb869510883f1d4420f45078bfa4e1428381868cb7196c36d462f8f0a18bc01248958bc22b52172c5e105c921d62f08c728d9f1f6436748738a2e51522aec7530f42236c46e889711d61572437c2031f25206e29b881a84170e2c9c641ff90de07fc100820b1db507fe86d81ff1e3114de439853704e121ce231846f08e23bda437d1071dd2080c866484f9f7a3eb40a78e94909b3c2cb96845d1df9206ebd08f088863011c21847e980d604fa1a9cb3d06a62d623f1c0fb24f5156615785588f830f148ca87590eb61bc4109865d0486150a36cc2370db11e7e1af94a88f0f0f843b78a2e817f1dc41ed80bf11f650f23a5c38b1b3d1c3e2d1879e8e071f7c3e546f78b3214aa338c78517b60092087c755021e233c8eb94ca86f30de43f443118b320c421a9c1b1165106961a981a48c230d7c6ba45b78dee150a2acc351234a2442022c3cb0bfe52ec022412bae4a1f04095452b8ede510cb69451b8a52163c42641a586ba2ec20d1c1a3034a212a27fd57b0c061e9c15085f709fd143e3b794ad23c25122286c529113913162f484af0a1a131227fc91908f5130e3eb8f4e891b027431d4241871a0904afe4479ad725f02224c75903e50e0e92488170fc6510215dc025236e41ec3c9908284e3445c89f846b1e15088e1ba84c106e506bebc48d451add0636094812716c105debbf8775027d03960728ae1021a2c22072c1090216325a031c59507b61dec09085b72b110126002851b00c603940bb818d057e16542f086090196135c2d8976306be527c1ea88fd120201248ee88930d4a1124a2a843708b2142c2518cec831b018c0728005057e59a444a4177ac8e0392090d43902521c0a072c063024203940d78063000a0afa072c51b000a0afc2ca8593115e45d444b80e501961dbca3a924719b20e0c294938709fe1562072c593115e45d40728b6d2da60a845a340cb8fa6163406541218242146c00281af0f0e3402090c0630242146c00282bf0b2a164c45788b122ea23ac0bb8cdf0e1e5b4c609829b18ad05de00281cd000a18242d8907f06c60a8481b872d20ea1dbcb69879b044631b2090c0050a3604842c988af22ea05dc64396d3054230fa0bbc51b000a04842c988af22ea130cb698cdf054231b2090cd01193216a423c4063ae8e018c28d8005024206bc58541219286018eba3851b02420634138800500c61e9c2c988af22ea05dc30896d3056e315c4e9867082ef0014427406384e2164c45788b122ea201c0318af519be5b4c62b829b2b5a304a031c59500c62c3c3b782230ea22c22031c593116222bc8ba88eb100e1dbca3a96d306ee05dc08382bb18da0a6403142bba31a1d1c178881a84e3164c45791752da622c444688070b2a09c457082bb161109c6a26950d187e0a6c5fd418d800a146c58585a90c1e22c44038cf90c1a12342d2412184e2146c09085e72cd22a62090c18d04e21654002851b0c121d2c090418d84e2146cb9a8121031a0394295418d8a365cd40c683bb0a1e21bc49f412181ca0482437c2b70b2622c430487d907760d8ca3480e51709143e0728a98831b164c4579179031a143a138c0050a3621cc5858cdb000a146c5c083e10b5245ccad1958904b233041388c9886e30ea492e42c386620af409f40cb879617fc0b487a707ce54ac16180cb064257f48b8837127060244983470186ca5bea375c3c12b65178e03c8f508733096c1cc42bb8eaa2122124c24104920aea0d7c595035d146e2f180050a3609b42ca80050dd5178e38085e2909f1654304874b8fa6366a381c77b292d1c0600282bf0a361654375c6090e05178e3a586eb054e1c0405e87d31b22178c2ca860f115e45d4b6982a1156d1d2e28d86eb0e021bac15382a10b2a178c30788af22ea5b4c494945f15b51c062f185950c1e22bc8ba88b1100e1c02375c0050dd51c06abf837728e91bae360860d109d1b7618f808c8a0754a494c94e6839b1e1404640e587c234ba002c5a901ca073400289330dba0ea4604850322e51b761ea851712990016002860912ca073436e89330dd605a407287010bfe0f2c8b895fd2efe090426089be8e0324cc3a5964705c9140e2f08c26877f0ea48dd8aa7129a22ac42a429d80f222820e6c93312ca03942d486eb000a1c040e68cab053a50d20e6cc130b52145c30988af116222cc8ba88d91086223447587fd0fc21c3c66f81cd190e0d641d7976319b20efc08688750eaa0f3416582d10b7a1e9401a85032eb91c3e1db944919b11c064b280e50c162db2375c75f12ca24cc0728670858f0eac2f383d30e02183c163870f04b119c657a8c13128e3362308cd8f195504860908b6c8a57363c5b0450f92762d52072c50f0a56143c0724327869a) (q (ReplayFast.packedGroup 6 0x16f42938505086e16042da852101e613aa289c01d29ce041c2d488af116645e43fe86431d4a1b2a266c0052a321d1c00e86090a96133497985b1182a1d5c0d886da891f0f8400e83e9000a1784be780d3115e077c4404325853600720e2c2a1003905be192808c803b071424786d102de0074ad181ed15b507162b081c4891f01240b7801d058a162c0e2c6d102de00740e2848f2c36215c42e8807112614ccbe78ad4891f07143688592838b1d7c33d8513009205bc00e87a707964654306826d091e05bc3a386d1003a05ac28b83590b5207143098c4911620fac9b2884317d20ebc3a382c518b24fdc08695c929aa0b3a289c16f003a1654b0d851310b916562ca867b82de007436881ed18bd165602483cb232a1d1c0b7801d0b2a145ca5c86128b1b0d6437b458b87ce17f41de91db270a22dc4944513912621ca266c10d0b1505be3688513099a2d3c0f6816e899b144c36884cd165a15845a183d52dca217444997cf1691133628986d102de1834bba8b430b1a5eac54884cd1155164e0b795a3159d144e2c986d10a2620422c9c67b0da2164c408467b80921bc4bd58d1d0e8e19ec368816f1022178462c824d17dd19ee306961d020e162c3f9816f2eea31622c5c5e10cf614a42c58a6a884703fc08d40f3813a02c4055842301e5231606888c4929b07bc29084ec92935c1c6094937846e5c720c4d2b728420622499c8090ffa190a496cfa91eea155c7d248f381a22d2245dc05d027d22ae28d8c66914f4adca10818287170e2cbcd48a59292222e084810d15ed2126be785e10eaa4ce442447058ede1c123e2c3a7293515262f585488e33163c38c470f86b21c3a286c5eb0a191f0e2f697088a6f162429b42638096098a3e0c5a919e5141e1de85068bbf05bc622416d82da177a208c16d08211d5e3b790bc8c8f5eac3e9864708591b8614f8bc88db70a7c5e1440d881a0f3cbd446cb853e2c7a35dd77504d918bea248b5a8a931d5ca2c926b0a910efe00283be89b30e9c26c45e5952a233c5b745b9af5604522dbc69d264d150ea8d82be880b51d415f41eb875607aa1dfd50b17ed0e76a8d826c86d30e743654195833224cc0ca42c98e521cc4a5942c78f86427c59b4205840a24b47774205840a0da48544205840a23cc8614259a1d6155c87e4243aa721cca0ecc1cd04d9001600282c505361b6a002c0050091034e917958929fe557412c40058b52001406983e10bca48bca7f81d90c121eb43ec8609114a148445340d3800a5514b3482c50db6090c1af82c707864eac0838a47023e034c2f082c9077e30cc8ca82e70f8230ba1dfc35f07c20efa164c35f2a8a0f841df8c0a858f001406985e106be0b1c1f083bf1585090e00281d9058a1b6c121816907864eac40885e12ea232b467087a7232a16dc16483e9056e1d6417389530f890b6e1f481e70df1090e00283e103b20b1436d862f12361bc43078259245e5624458811f0dfe1da440382431156222c2a140c183d21be2002c0c103b2179430788b111d60014bd78b33076e51245b740c1800a076437093ab020e0f0c16286db0182178435d8b6f167246541af83a90e8e0b9c16d8aa71a9621645b187fd0fc20fa42dc40c18dc2076400282c50db6183c8b988b311761ff43f087e7080a2dd40608b3e880b0f0c8ca93ab05b60b9c3a384f30222041c49b92b3046610141f494a30b720a7c39688e7129a2c7a202cb5d080a2cc2370c1d9000a1b5c30788b1100e1b841ea8db31286257a4aac08d022922ae4558ae892a71dfc90e4257876a095cbce4951892e24924a7d1dd11fa491a2dbc6330c6a16da4a6c13f03ce0174b854947a4e65af24a2c70b0229195614481e70ca906bebc481af1a8a269c6a14941a28640142a8913291374ff444d493f88b644d20cac19503324a94a464933a91a010c4924921807658e2489c0832d6a5b32465c1491241226e02382f48eb73f240a98ec28e17152c0e642f180be020a002c0050a96182438541d9858a0a8436d4005858a1b6c150826d0b52182416286db000a181c1f6917f0262066417885a9000a0f148ca82c50db61d6c3ac82130486076430486f109e61cc428b90670ae215bc2da842b0d5e13ac99886a2912b093c0c048759b4e3a9a415c3bb127d1fce3b7966e8dc32ccc5b7959315291b6e368816e8daf179c2f08a9a8d7717942f08b8a8c5f306c672894715f9182e98196fa8b27179c44a4561af5601220b7c16f003a2d042b080492f561a2c623456182de30ec2d4816f003a26845a0441f82ae054497c416f803a05bc30580490b52107c548950d054e2cb220fd7ab169e1584596860d2c3a2d2428b8107083d15861db83e51691144e2f2887485cb0ea4172416f803a05bc2d48609126616c46cd85130e3641e427e80e11f09144e304816f0c1a16a449985b10c2622bc8ba80e11f0a527c2cd44f3878a08920b7c0490b5205bc30482f18a2e1b842da85211225086e0f787f282df01242d482ab03ee0f14112871b0e621cb430486f10f5a12dc28b86e120d241ac83685b50ca61aec33e844d11961b5a031c16f20b10076368801d00c60124bd58c4704362b2c4158c4084371b441de85fd11360afc8ec8595013a145c28982a9172d018e02486092f56158410d82f10b2a018c62984f315b654341538bf489e71b6c11942f18c12) (ReplayFast.packedGroup 6 0xa8c03240cb81a2179a00ec95305420a9c00e40658a8e05f42f3401d85d60afc0b780cb27060f9c0cc85c123b2023c06f80650a7206d4083801d0dae22d4125862e803b544c2ef88b1075e16643b783590ea60072125c7530b1905be1de83e7057e05a41b1971b0b9e17048ec9385007e092c048816f07450d8e09781350ece0bac2d386c32fb2127496685b1028a0d8c3b946c3826a169c17583bd0006061c2e387730d86093a4a9c2eb0ce11dce2d88311121e1dca166c2af02120b321abc7d906ad250e1af83591253009c33f46c3812a56ca29ac499007a10ca0f8c7a7078a56cc1f5860502d617dc15b86450c7a1b0c36487812f0e17748c7853506661be4009836503e103061f4877f0181249e083840c92370f1c41c916b030a02bc054868901be4dd2002c005162519c60028670861f0014187490f800a3422484c0052cc12376002960491b30014af448b5800a2fca459c005169922c60028c78915f001458d48ab800a3142449c00515dd22360028c80910300146614873800a32ea42ec005196121260028ccc905300145c4481b800a3312408c00519c51fce0028c708fb7001467b47c5800a2c5a3d5c00516f51ea60028a9e8eef00145c1475f800a2d9a3adc00516b11d5e0028b728e17001467546e1800a337236dc00519a91b5e0028c008da3001464d46cb800a327a345c005194519fe0028c8c8cf700146534643800a3032317c0051871184e0028b3c8c1f0014615460d800a3062304c005186117a60028bb08bcf00145d045e5800a2e522f0c005165117560028bbc8b7b00145e345a9800a2f8a2cec005158d16560028afa8b270014582458b800a2c322b0c00515c9156e0028ab28a8f00145eb4545800a2f3a29bc00518d514ce0028ad88a4f001462e4517800a2e3a289c00519dd14260028c928a0b001463144cd800a308a0b9c3b502e5131657e80a319bd12be25784c5099a07f4800855121d9111e1ba844708323ed226cc06b00ba129a266d0c70aa23fda262d10103fa4322257d0a51fe6428a23ec4a70c4212a210fc75b2085064676181471f9104de1858c5e824316b43018740812f001467585f90c0a4db404b8009000e0b6409b91cb030a010c0588037071206640c887610241064666f851119d2337c2578c8f19ca04342f48d87117e0cb209bc00519d617e404b8009000e0b649b68605008e00e401f876128320e240cc811f024233946748529191e16242d988bf032204dc253419199d210dc2ad889711b6064209bc6a50e1e236c44b94e882430014675951b009e15bc1b788c3117e335c87394f921f5025e0028ceb26da16242fc8137024233a4a8d8131009e32cc62f8cd719ca0d341eb80970712061c04e830b0ee223eca61887b117e13140888cdf263a544c60d40978bf2013c0009227001e025c10f4121800a04dc675936d0b1218142fc8ce50a5204849138199001e11f494c92b32bf504861f58121196504de0028ceb0c0a17e48e5840d030a16bc6478389033632cc0cc808f026e263c67444b7885e4ffc01e8e7a891f1ea43d581b8884b109455180a51559109605080a31725071600281c518a110362fc957287cb00145de830b22de1f1212ac42504aa00921e6c71915890efe1df8b570ea22d6a1dfc753124d029e0538d3886e3001460c8ceb19ba535c62e4357800a34246814271903614dc1ab827108ce44721abc4732ee10d4e0028c1923063232193c00506a50c96a7a8370834b00140d28c8d06ae2f1a172c2e517ba1d4c5d642e58ea21d545d942cb874e1032013c005004d0a769ba8199071257e20f6c5f90c0a472c4148184838b00140be8cc281fb00145ed40f38a52163c3bb40d38b1e1432024c5e90991008695f8b32803b064446d88dd22ea210ca5787ca800b00140e2802112860084192801d077d008600e80210ebe2b7200ec5a900420074b97860f1162201c2998021003a01240f68b1480930074010972f0c1e22cc3f087fd1162223402484b701a500762848049004203f4024801d0e160a7430697ab0c1e22c4421802115ee2af41938ecc803b0084079829d003a0fc41ea84d904da546ca8386d6853b179c487860e803b0124010801d01fb5eac48d401d81e60124bd5801c81a7043432183590e1e1d541e682cb02c61e8433f80752eb9007630788b30ffa22c44038021003a09b4a8d888b0bca190c1f080d303be2aa2079d775176e0124bd5802110922bda010c75f0b5200741508021003a0a6c07980051912323c60183e4804303f4024801d01e60014bd58c890bc2145c6c78c7b00420afc9b2829f01860a745d340fd803a0a6c079800501fa123c5ab82e5165d123e07e83d30ba903f600e829b01e6001407e8b5116ae2cbc2b097cf16b622c41db88eb0c5d03f634580f3000a03f42b08d13194103f60798005191e3224a7389bf0bc2167407e97b5091e31ea079c5a90a120714079441b80f23b1a0e6c1cd057d03ce0f680f3009216a400288c306de182448485b50a42145c81a40f3803a03cc672859d021a5f3c45987fd0c861b82079c517003a012414d83cb232a001402284cd057e1f6c2899365018616a4079829d0db503ce00e804905361bc41e59195000a011426682bf0fb6144c9b280c30c0e04e445a87f11162223445788d90b521d1c1f486090bc204342a385450836))) (q (ReplayFast.packedGroup 6 0x2fe0c582cf0fa602fa167c18b059e02fe05f851686fb05940508237101902fe42480270cf600744578165054e18bc15080bf11610b3e01382a703160df41ec82cf0ebe007444943d98c26007406042cf83160df426497ab07b20b3a264c75b003a15821ecc89f014a00743bb42cf86fa062cbd583d9003a02f4167823701910b3e00e83af067e0abc26486cd2f721d1c08c80051a760b3c27b884089930ebc26494b501911326bd5801d0b160ebc157882d106a214c26485bb09ef0f6c42543d9af560a841ec437daf560df4440888d0c8626c440587f1129603221bec1712f5613dc36b860f136220742f8880b101221fc422837d0e8e5ee436684c889ef5eac27b86d12a5e202c3f8869527b217a234ad7ab0da254bc40587f12f561b444a5829f0bbd13debd58171113e02f408484f687b3184c3d4875b0ebe1ddc4598237014a0ebca59941729ce0abc19f86cd0e8e041c418418b83161af415080272f561a541ec87712cde177a34ac881070622aa0c5d54503162174013888d06a223420c5c18b0eb2551442e88dd004e1a5444647598fa61af6aa28848838b01e40e242d184120b42139c273019104be1f595b3033204bc35e470386165acc45546c38d861d6438187891dfd06367f181471f710496092818d198123563aa8b14917318dcbf643fdab3e0ff447d48a586b20d842f4489f814a02842c54665848e20740508afe837719940dd489d903a25240508af4911722944458adc91072c1c5798577160121d69a68626842b07dc10a48718cfe1c2c408888310b921be28483510db5213e04880228ddf1f6448786ee909b042c365481d8146029406047f38752247c1fb440b99b2028c57b433d8fe6224a13ac33d074e102c6d8901d207a215413a94308fe75a64440453f8ab6028c2a3450786ca14fa1e8c3d10a0d1efe3df8e8d1f3207ec7cb47bf8f7e3a140fe8e828f7f082443742038406434c0fd90b084070824101909a8d8b1b1427647898eb2116478a4773a01a4354b548ed48eb31b0c381846f08ae3c02381c47308e224fa36ad0ff221211cc77746c3909a5cb423a845f225901de03b8f8a8c9b170c9df464786be179e58f83a1173117161af88b88b4f40d481984fb1ef9132e37c84ca8b430bd415b83728b3f013c219459d88b659b2223c119088d16367f381471f7d15765e08aad10fa2f4a29cc7850e0a0092092c18d024a2e02299c53306b60d24655453397820d145dc450787a62c7223dc1591fc90556427847b028e05547f2447b9d6e052c74e43cd863e0aea1bcc5c527110d8e2e29378806700cca6040f38b4603ca03ac3d50b460d7c08683a72c361d54a35860111aa200442c876d00f201d43f0975d0f490b361669474868f0f54a3a88fd23ba53a42c7876f11ee0524a61434187aa538a16bc35905ad0ca62fb8a3485d303f488541f380864e2a079c34d06f1035608489332e050306060859d01e60354547860503e62af423d8ac907665f2c08f83590ea60b5c562951b15760f6c3b8870285af1dbc2cc855c83e70f5407980c10b3a035454786050f1223245648ac10bde4744474917528ea2b14a8d91c7157503ce0608ac3021a07cc2c480d5151e1674079951b0b5a2aec55f83db0682141c55e83a711a903ce0608ac3021a2b1406080d5151e16741e680f3157a040456441f381820b141748ac2818303040f98ac8818303043e8859c83e72b0c2f582d683571d442f59258818306ac55e83d501822b241af91ad158503062ce8ab90bee0f143df84f323da1d6456081f302fa2adc0d58abd1572035454796b315765664562813901810b5e0d58abd07aa0354547817b0ea22b14a4283472a362aea0d5c59d157206ac55d87d7105506ae55c82d703562b1216bcac306c62afc06a8a8f0b3a546c55d97cb023e0eec1f3957b02d61684283840906760de456487a70452531c16b832907450de63b883db0ea22274a17837911b5141e2ce87d528b62b221b1c59d0fae16742928d9885d7116c23390f325fe43a2166c89f29d1035616680d515790b361af83d30b3a0b343e88ac3235a2b22174c1192c290b362ce9669158a2b0c06a8abd031657fc06788170fe20b342d6881d157d0b362ce862b0a4a2afc03d85a11d6e11e47c240d5854203545618ac90ea216743eb9545212a2aec415876081ab2b0c3c38ac50b3a5eac56085f7156e062c56187a301aa038455f8647083a3dfa15cc6030fae17d432642a38ea61d445fe40c985420322087c16b05060ae410e40c9821e007445982a7116a0ef415485e700f2009c2ef96c503623aac064963b019e3de2087c027054e22d429982a90bce177c08787f284970424aac82cc83ff359ca9992bc83a314cc2f38079004e177c0848355038b3ed475780c50f9d06d643880a115a505be24785dc82a7147474e81531f5904ae095887502b2055c749412b9d423ffc0aa8fae80d335fc68c81471b2d01965dc8bd302562c8a00ec3e7003a181cb798d3d0b3e141c17583bd00ca01a4b7780c905d20a8c0da406980ca007428383e70b3e546c17583bd054e05bc0348408836b035c29b88b111e222d2034c2a10e5a1c9c1548537116222d403485e70daa07fa0b7c33b054222ac45887f313e222d2064c039006e5f62032c273003a34f406185072a360bac38481c504f603240be81d10c1e) (q (ReplayFast.packedGroup 6 0xbd426381ea85eb17cc1d680bf06420f0415b8ed910ae201c47595832e0655348c6809d020e1b343a382f506ce4fcc4fa4321875a0f541fc885711d6518c8c641bf86ca06fa04fc09f01b60f54488885522f20c847528b7c8643027c35c829b2d822d1204fc3d5017e027c4888855064203cc334943703d50c861ea835101b6361467a409f87e21aec16283d5017e027c07985f91235027e2f9809e81b7036c1d580f3074e0ea405f94790fa22fe41af947c81b702fca3c832101b60f541af83f710b61fc442a91791d4a2ddc59a825727b20a7c590432181b602fc2fb94790fa213cc29194ab07e209b41c1977522fa2d4a06dc0bf076245c4a9485af03d6036c3b880250cc651e4a9491710c0a05ac2fb87a7064202ec9ba809324650ec605f83b1077602f4087864e877751e405f43b1817e148c05f86050bee4aba17bc76f04d902fe1ea83f1004e21bc18783a7122221548ba83bb2eea0ec43ed80bf061604e49b285050f96197417b87692a490eee18783d5122221548bc8ea50f550ec61f880270a120dd4b0d885522ea0c2c14f850487470f541d6835f07ee21548d6944f16f10e3e1d19159071e45721d1c3a30f1a1e648ab43a3a2b61e3c8a9438f8f2645521c1cc1117f25dd46104381987a2ea414b8bf886cf0f541d581712d32144c1c0836707f10e06b4c838110ae33c4475958519d90e06bb08cf086fb51d4136436790ae201c0799769069351e408742fb820e50ec17d4343853631921a0c38f2a9e47b219ec81d1612028461342d78a3a232c0a942d1869231ea167c1e905550016002884d0ac10b2e79a8f4302963cba12bcb4516ee4afc59a410f8cca54da079c59301e62c1c3e8810f05f624f2087c10f152e164c0798b070bee0f148f68b010f0e2c0c39494aa821f164c0798b070fa2164c0798b0728f2164c30280f3160e17dc31480c1021e02f43328f4e821f148c2c940f381e62c0c1658a9704ae2bcc2c982cf15be16641dd957b07ce5f2c00082d1021e2b4458087510a55043e08782832b66197a168c3bb0b260cec3eb8408859f095c579859305962a5cbe5811f01e60b5c58142cb81e659a458142ad8aa24182079c25715e603cc54b8b01055a0c2455f829907422b42156c0f305962a5caa281eb16021d442c4825715e623bc47582ad0ffa21143f0840f06760d9c56f82fb0f4a2aac1d982d102c50ab612b8af301e62a5caa281eb07c62c0447488eb2d02103c1568adf06b258ca165c5930c06095c57987d72b2e2bfc079825715e62a5c1d088f115a20a6455f40f3aa3607ac580825715e6164cbe5811f01e5095e165825703d61eb48cc834506810b2e12b877103d5095eb468a9704ae1eb4b608ad105962aacad5885711d6561458042cb82720fac1f881df0e02220c56f42579b522c0a0f5c87304ae32f4a3c81eb1952095c65e8c0705425eac62592bf1969095e0f58ca904ae2bac00e8b5f059645b465a82a10706312a165c25715d6301c0f58ca9003a2d7c15094d11895095ea4c8cb683d70f540f58cbd07e249848d68cb6820313fc08041eb90e607aca3c8c0683d70b3c1658aeb04ae31f40f58cb684af028443985f7078a47b465b86cd0bda45a41c08256859f1f4443942cb87e2498443994b314c22d7c3948820856b32a4aa28b6a855f0f543f9427582e20becb818c9484bf1d8415d40db8f0a32e401240c7804e036c44980c71119036e06d824b808a073e3d6802706ad036e06d81cf004e0114a1a88fb100e56b415386d6839f073c06d40c7818e011206dc0270ac2036c1ed824b0f961f7c3a980448497009c2b083b30089073ea6f8044838b1f446ad41a98bf2472c0c2825f00b6066a0c5c14b0791048e091867f07561582091c3a70762165206dc771112502fe36d969510e501d605e8074805f3cec81c9037207a40ec017903080eb16ec79d4045859e02fc0c583a301b617fc02281230e8e15640138694808b01d449482c5008a217419f87570c1a0f2c1b781a90a4e0a7c1a985bd1f2a01e406c96ef1d8d06a60d4885c80eb07141a8802706de01d40e783211ef9073e1ea891110b61fc442a8847079646543a382cb020e35a404e80ef028e1dc4456407587aa244442d87f10c860ad403a881a838b009c3ad86d7111a0d14910885522ea54a42f840db87460b3c05f8027038a073c13a81cf0496224c32180a101b5092eb5981cf804e217430685950cfe0abc1d780a10212092c1a9829f0a4e0f5c1be41c5804e073c42e85950cfe0cfc08482a506d607142de41cf804e073c13ad6b31119073e0138351054a0a6c1b5965f11b207440e7891110ae201c421833d0e3609d41f2433d8f7a1bec3a3833d000a0d0a34ac6950536594c4df45598eae1d7c46e94e7004e041c3ad8343234624421d1c2cf017e062c1d185590d961af4013875a8d971bcc2ac8d1d01860b143a394e70d2a041c3ab82cb0ebd1566013836f054a0a6c06881d087470b3c05f818b0746009c484836f02323ed4002867f0ac221e436543a3a9e61d1c35e8558813302641d146bd8186009c34ac94306de1a5413680fd0f0a16c42cc91048d2b181c28181968be319c409887028ab3184c3ab875f11ba0ea4a738027020e15643ad45bb903a227c30744f78c1a1b8495f852687b3181c69442cf817e21243858345004e19ec1d396950e15) (ReplayFast.packedGroup 6 0x5a0a0f5c1930cbe02da0f1c70d0d62078a06cc02706dd025622682a1053e022c0f08373044a025422681eb03e20364907829f05420dcc0f0808b0daa09143ec87ad0089091630383ed0bea157c3124095853e0a841b981e1089a022c04a82258e6201ec77741f1853e0a841b981e10f0a07c4291873105d107c6150829f089a022c0f580d9088a07841b98095812a1cb477782eb21fd0256277859d012a43aa0f5c3ed07b2489c02287ad05420a7c4a180fd004e0db207ec0fd0d9d07861b085c4838f03ac0748e7880fb01f402441af89561b0c024419d80d64e6a0b3c5612eea165209ac4d700c71eb402283eb079617fc0b58027232a0894a8c93f700c61a2409a8d692c3a059c0ce8417038e1cfc42883330672078485a419d8de21cc4b9f4167826a001c00993f707d60f2c0b585cd09a6133c2bd819d2b92019c02d88510ec6059c0bfc4a7132e0122031c02707964654a8c87ad008a0fac3d380630b9a12cc0d792f303d635a40bf891701f60af40ce83390526037a0f5c3eb01620e1a0d7c7ad2a3601120bfcd6907964654a8c86f1044a008c90d874509d61cac29080490b6a48140d740638de20f2c8ca85ff02d6009c3d380630c0e243439e817f1d5a1d8a031c02707964654a8c82bf0b620c44979850323f6018a087c1af009103ce20e804881b71dbc2cc94c2813f0324a898612812b11cc22d90ec80b316ac024c04901e6016404f809519ae043c6698cd10ea24634477888f0f8502561298059013e043c66986db01b62dac3028cd1009203cc04a81eb0ef61e142c781f1182202847b288c9017907c602c809f28f21b6a04ac059013e1b6c04a94791821025602c809f01b62dac02480f319a21b6c0878cd30a3632143d383c52b660adc2c8810b07d618142f6824729fa201440488970ffa53a44e1811f177e06741b2959b012a07c412242538b66043e04f80590db6043c3e8809f00b2334402480f3021624f402c809f01b62dac08786db19a2168c19487472a3622440f5410f80b2027c66b8059013e3344024949901e5036e02c809f19a2012407980db2932335a06dc059013e036c66986db021e02fe2fb80be821f027c02c86db0bee0f8402480f3199e1f444698c11076a59c206dc059013e1e1c668405984a60164129827528f2012407980db021e094c13a94c70d9a0ad417a825717f25eac4d88c1c85eb0ed405086a929690ad612982750faa095c06d804901e60bec0b982b50df6307c4678bf8856b036c02480f3070a05cc6308299183909d606d804901e609d41a788cf19e909d612b804901e6036c13a425784ae036c02480f3056a1694bd5825300920d2215ac25301b6012407997ab19da54bca3c8c1e84af043c02480f304ae551429e81ea84af036c02480f319ea564c1538c24821f036c02480f3021e2df4ace8b78821f036c129804901e62de4ac994791669036e12980db04fe040440487fd009203cc5bc810b0b460ad206dc10f04ae201c02480f305ea52645bc80db19210bd60878257100e325406d8b7c821f094c02cc7d7021e094cbe585b32a3615c402c81ea84f35bb41c7410f84a6181446482a70092043c13c425784a60b1402482fb0232095c3b086871f89095e16280490232094c17d87d728f25eac08780bd1e65094e15384cd2a260322024c25304ae007402485fd05ea0c245be87d509be52ac2d9862a86130c241298257009217f433742f5809217f4129825705ea19bc184d669057d0bd6129801d16f2094c12b801d009245b459a943b020e168c18488ef0ffa0ad64e182a91641095e12982a90092151403c808b004e0c3c2fe916d114e3aac0d884cc84a7027c36d804904a6095c30285b31191095e04f8257103224045b583e1080a094e04f804904a6027c6688049013e1b6c3318cd70612516c47481eb22f2546c12bc09f1d4a2daa129d16d1821012604f8257199e012404f817d18a9012612b8253013e333c0b48049182251e441c8cd716d617bc752881311d6027c66b91d100020ad48cd8c848093027c12b8253199e17e405282f516d63a94409887b2b82335c3e883cb23da1b340248cd085eb027c66782530d1a23c466b425784a60074a0d809d05420a9c12b82f50c76318217ac01d05420a9c1d0825684a7027c36d80c9013e1b6c00e87ab0a260c3c06682a9054e151426681b1014a0ebc11b82531da220b206dd545081e07aa05fc7d10a4652aa04fc09f29c2036a04fc09f0746036a04fc0db013e0bd4b608beb07da02fc30283f103321dc43b781eb027209b217ac0db07aa5b941f8885522ea0bd46d4826c85eb546ca1a81ea81b7036c04f91ab07aa0fc41fc885522f245d4a3a826d2bfe5acc5be951b03d5027e04f80db0686036c04f82f507422df217ac0db013e02fc17a8cf1064203cc41c817d18c90c8606d809f05ea218c67842f581b6027c8b6829b23325afc632409f85ea03cc8b680bf07e20bd407983c7013e0c84045836717520d6c03c83812d1a2d4a1c0c64b06d63aba1b3c32107e20bd4079976110aa216c8ba87f106ce07aca1c826d074602fc41c916b013a02bc9ba80c301de01e45e591b917350d9e05f82f501e61e741d1432187aa07dc19084c703d60adc1b293ed0e8e56d42f585ef19d90c8617a80f3075a0c8445e81ea8643027c12380bf0cd20e042a68b5285eb))))) (q (q (q (ReplayFast.packedGroup 6 0x322069c2a701a605f440e882682fb05f401380c9077a007406982a705420aa4b62851101a2090407083dd1ef23e0c51e8db90e5e02947c382090bc908a600e80ef01ea027428597d90cb217ec853417d82fa0a9c150801d2836592c06982a90a22034411b8f830a4a01ea0bec2a9054e506c960977f05420074069848d163a2cb40be93d9169e5ba43f6419380f23b0a0bed43b0452299c4df920905ce4af2080c17d01a503c604e80f11aa21faa069c2a101a6007407083f901a20a9c154810100f208dc30781930eed08de213941a832753441fc41019726534459140d387f20a9c15480bd03262ab45c984250a8e1f5ca688b2302022f6419295ad0a4a36644048bd317aa223c08580d283270aa415383f901a201e422787d703260a840708237058e19e428582451d023664062843b11761ee211bc1930542038415380bd1aba0fe20c9c2a707f2113cbe5811f05520a84abd933f0fae01e405e80d11cee064c11b880b10121fc43fe80f50a1618ac2c485e2846f0a9c0808c2d087203043e4833c83270aa415082a707f2113cabd933f017a01e473b83e70c0a575408097cb01a208dc050819301ea20dc3f54193961e1f5c28582451b32064c19e875110561d8475f444f8c1e16ec2c58173876a028c08481b1126e05ca21dd4d118510fe615382a1055203245ce83f915a60074a0d8b4701c2033c03c8427a5823a021fcc171054e0a840da80bd09860322192c08b00f639da157c0bf08762dba05fc829055e2dfcacc8b87064a2a6c05f83f8864b0d7414f82af16fe20a4331844e855f0d7c1ae832517160abc1528b38864b0f541af8d5715360d7441494790fa22ce4a5980a50d9a0c9414f8b4886bb109c5bf835d171610ec5b788e116720a6c21d8b6f06ba113e5c596c11691109e592843b16de20a403c84272b322e1c30188c9089b16b404582f50e5a3ae2213c43b16de20a429185f506ba2e2c1ea976110aa45d4a3a94ab170d0d7621d8b6f164a20a4a3c8b3906ba109c5bf80bf1a2e2e1a213c82928f22ce40528b2508762dbc1ae80792b32109c5c3850b070a07162d681c488770a9c59c951305422d221fccb8b0be60eb41ea916907f22ce442a917506160a6c5a4443987720edc06044319ace222495e442794aa0fea20fc2f700490ab683d82ad1fd5103e207905b20ea0c84825441d883a0e041c39066883b412417d90468833095c8344417a0fe41541c39086881f103c1a783872089103e82c8329209110262e188a928562052202d4a90cfd0f9628d881087c716f41ecd51b0d750f5eaff87a887931de42f243bb889a1ab21d8c44d084d0e8e226843a809311ac024438f88da01221c3c46900910e1628c80488707119c024438188ca01221bbc47100910db62cb804886cf1184024435b88be01221a7c45d00910d2622d8048868b1164024434388ae0122199c45500910ca62298048864311440244315889e0122187c47500910c26239804885f711bc02442f58d56012200bc58f002d090600e809e814f1624053423b84760902175c3c311290b361ea82cc812f007404b42e98cd614d215ec329004d0ad6247896084a3123c128429386b60d441a28ba484eb17e48e5803911d909ce9b997a503e1062e2f9841f0316217a138c66b0861095e2318048834f47b40d387ba84ab09546a442538ed61772125c0cf01a22c72123c60310e901ee03d8048848b14540244017802e14343a885eb06ee223ca3841b5836a20745f641c78c5a167a036c6a100da180c8fd41959eb2071c7438f2a82a7238cb0d414b80ba5b6c954813e825704ac0ca8152825f0dd40978372825704ac4ed814b029e3a5a0f8c271095a01220f2d6fb03c1070e58f8787178506560a48151029a3a620c7c5f7004d05be02481e520a9040e21c80488147009c081816f0cf65eac36880a302e2144415080050bbe070c1c2416f804e05bc36b82a7020505be013816f0bbe56b411b8837100905be1398103804e05c4091867f02061d6c4a1962c8207009c33f8171018e2a1ca8d868a81ab03042f286d701aa18ba07ec3d3100103663b0841905ca3f3a04ac2a1012a040c30280d901f9040e04a810309aa139437a83ed22fe066449c81eb0006262a04ac10309aa139404a804902d6181c0b786af087a09120b7c6ed03e207ba081c2a102de0654302810307da066414d81ea82070654302816f020647e404a80490a424ac452e936d031e1d848fd848b09120dbc4618633053e4ed4762822585ca40fa0cac16f2d2e03f20b7c29f012a0124081843f0a424e740ca822502de0a84125416f887a181c0b585f50b5a1a3c18a84ad0af610a4269857502dd0896150872d06e60784821421d8232091a0cac1030c0e0fb4b884103844a0a7c04a80490a420fb41298257032a03f430285f5244e4ac43c2819901ae0874210800302060a6c05b410387da06640818095009214840b5818f030a1d841c882c112721384258817f0d5e1acc0dc419587da065207ec0450f5a03f212bc225053e0254024852107da0dcc0cac01d053607ac0ca4253844a0254024852107da02c4059865f032903f64a180fc844b0a7c04a80490a420894098842b016200fc25285ad008a1eb412982a101b1094e01382478ec2243c45280051f9d091604a8049044a14844988130844b00dc09841f1891e) (ReplayFast.packedGroup 6 0x25600e81a5002a025406f8eaf00f20f8c2f440df884254449ce4095803a0dd200ac0df239645ac14e80fb243618142fc8a1d0186047c08388a708b645c400e80951cee3aac75882ab01720a4414485891d7a05743fd87ff11d61fc407a850b0976208400a84bd17a62eac3da8bd8812b01ec04a837512b203b479d40df803a06948b880de801f17e41cb8391001e061222fc01d12b10a762fc8605053911761ba833088b7116c02e86bf273a472a22dc60526ea066402d83892ddd11662fa934a88ab115482341db83b6446a22bc457222a3bcc1ad910c88af115c02483332255115e77e83211e11115675a833320ad114e3a9895688a33ac41a49044881f062460941ff83fe1884207444f89fa221a224c5a106e910ee20c8eef21fe0d2418490f325fe4422213c3a11529107675883811d71106e20e841b07060e04773441da1c23b8c1c790f488373b7c18490e288333bbc874838321fd105e1c1904a87f30d7c1fc4415889647e41984411855e2c7c593817b165510267fa8ea903f63fea1ffc3ff062a0d2477d43ff9e0e0e0c88943f9818252a21f2c8d515cd0f7676190550666419204cc0990bb90f5e0f887e302890f361b282f287931e1401282e10e090d1e5548ab5155e2ac445085eb068d0ef61b38eb4875f027404440c187560ea40604237846e3ad2084cb1502120dc6650810b15cd0cae8a9830922850c9e1c280e4831f063c890914307063c5a0c7c18f22360ddc77d418f84ae0124789403b804e17d40c7861d0c360c9c01d8737064900ee04583650ada15bc0309317010a4f7401d838925ad0c9e1958326831f009c2fa818f245210b491c87372eb219d41e68154831f009c0c781b0854f3ae41538eb6831f009c1b8861f031e0ebc82a4371804e0dc4315418b99b22c240c58cfc875f41fc0248ec286e31cb40d8432ba0e60e0c7614327a0aa41cc9148737210e0c247614325a0aa41cc18a9064856b4154843838120e5063e0138327031e0adc2e485c10b86102498a81330afe0c940ea832b0efe1df468a92f7056a4a6a0c5c3d50756062a0d8c4170c3e10740d843258b82170c19241ff83fe0dc4825831520b50dc61c0834520890d4e8199031065240e2193c5f9004d0c96946857e82cf426420a40c7818e03242ca80270ac2059cb0d87c510aa45e4a8d83d6849b52cc192824d0fa6250c8b8809d004e52cc3e9829f06ea5a3c1a98a61064d0d56b3995fc849b0c94a5980270bbe22d445987d3049a149a192c5ff004e27944a1829b0bbe22cc69385268593168c44840a3814615820ffd057208e0ca483441db9e260ccc89941d1a31a5534ad6865a81c7040c83240cb89f213ec7cf40758a221b42006c0c90a4a003403a82c9004e0c9203ac525004e003429081a501c601d414d81d11e7659046b68265252e07fc0658f7c83a3074429f80791d5e4cfc6e940e3801a14940138374801b149429081f70d6e0a940648355017a16ec013800d0f5a01144a182f91e8a01d438e87290456085c7a48f471cee3ce433e865300e6038c0ed400d854a149429080c9053e0dc44a1800c86ab032415285250a42250c013835505920a7c006c00d277214dc47088b0801b183c36b862f116a17bc0064355853e13da19fc5df0e221b42098c29b08ee04c448a40d982320362192c94301bf0dd436f40958a4a0dd44ac9034811f023c04a80de85a303cc7584095812a037215ccbc30ea22f22154c2a9176a0cfc5d342a986aa0b42153c3871d610a860128d390f2e1e5483a427f84fe233a125c3e50b29077604981dc846f41a41c79046843b087411b424188920af211bceb11d720ca475942298e861e0210ec21d20960ccc82d421d86ce0e3c8224209808605fa0eec4cf0969038e07188c7077507160038432836f0c5c98741b1a096106483a4189984e0f54307835f0af2168c8d680c1185a06240be8bfb1aa621643fe892702c5062603d81dd0c1e527c0698c2882fb0e9c4354173811a1b1a0a7d03d1d7a05347f441019e3a451c1a4913881ab3abc81b814f1fc1034e29281c4819b04aca7b81f08193034c00285230bea1f5c31480c9000a034cbd586032cd20452064c0d3000a15a4bd582a101922314066943b020e0ae408a8017055d033606480d3000a15a415082a9049601e429187d7054e18ac1bc8ec301163ddc24b91f68193034c00285690542150204fd3b7272e09bc8f8400581a600142fe93850202034cbd5809f058a1f0448787610b6a41ea04fc005003a040416282a10bf61a241548659054e0ef406985fd031203240b980d5080e0ffc8ed88b70ece4a6404f8521019a3a046b28f710822245c0a786e3216e3e14341916082e7040416282a9114903560db85e1064e106a002c101058a034cbd582a9000a101c10e400582e6040415382a9000a0f242ad4005800a04040d88101054e034cbd582a9058a03542d18608800b05cc08083b3058a032406982a7055205f4a5f900d04123aac06287cf000a3eca104c0ed00f2156c2f296cf2cb256b20bec101058a034c15382a90a42022c03d8eab2842001474d4101804e032415082a90bd201e405181010ac2033492488170fe208a20b9c2a701a65eac154862f0b52032403c8173003a145c06680270cf606c41d790e501de1f94b674173915e02840b9410181461322069c0d30202)) (q (ReplayFast.packedGroup 6 0x376b5c928701ba522c22c451f851210d228cd23b2fe605fa20bc2370612105a28bc37512b23aba28ac72d0525144e75a850d9d720d14759443b86e6078421d44ff8a2613fc28683491e41144e8a4913306ce3c4a286c34509fd14267718ee1068a3b9a228c4a905250e0e228831507063aca282cbd917822f545218b228a070e5c348835a888b073c1494443847a0dac217842d001218dc31a9277096a13920e2c445088618cc0e2422f886e022c1178fdb0a0600f4be084fb1edd0ca61a78329068a3f4c7ec92d325d63f743cd8fca8a07140c1a283811fa1140e7eb83151fa913fe89d83091e0d13de83a834520cd0d6e1ba86f906e50d0e27b835b1e0e0d0c789435b86ee0d6c89944f7a2863c5c1a4913689df413c82285011efd0a9e126833280930a9c024838f061e4122199c3332276444c1c78f0686670ccc19483671df5139610885dc86673c84199912489bf414483783812105135e66c8c87021a15220b6c16d001223b226ac16b07e6066403389ef07da4d049f7404980920a9a266c41302a911a61538049061e0e3c2344049a0ea012482544bba45210b439b842f0c6655c40d74457839e13ac274871f0b9a094a039c45700e6115c2668ef5062a3bfa0e6c1cd0975133e396872f0551133622b83490706443a264cf7f1f0a0e1c7c343698372084c1b444c7a76e4ff40568458898700f40309560897f0b1c8be889c897b02dc05e80930919071e33581c68977412482c831520cd0266190891c800b0264002445988b2001214ec29d000912b68f780048957294c00241ff83fe00120d8c1b10009027e04f8004889b113400240d381a60012254c82f000901b6036800482430484002427584ea00120a5c14b0009129e3308004893b47c4002448da72e0012123c247000906a60d4800488fb52ac002447b8f3a001223bc7650009071e0e3800488eb3664002437986f20012239c64d00090d8e1b18004881b1034002447188fa0012237c663000907b60f6800488db1e8c002446b8f6e0012234c7b10009119e464800488cb16bc00244638c9600121fac3f5000911863a08004809f013c00240b98172001222fc8610009116e52e8004805b00b400244358dce0012218c6410009108ebed8004880b565c00243ffa83200121fbd22700090fce9ba800487c7472c00243d9a6da00120cdc19b00090f3e945800487774ac400243b3a3ee00121d0c60300090e7630b800486d7185400243578b5a001219fc7d100090c86302800486231f5c00242ef8a460012168c51f00090aa63158004852718a4002427f8c4e001212bc6250009094e3118004849b1884002424b8c3a001211ec61b0009089630c800483eb17e400241db8bee00120e7c5f5000907360e690570642411a0e6c34304ae41120dbd05705f6416a0d2c343069e41a20b0c3ab2375057e002869b0bea1e2c36281b881f703ec0db803f109d0576002803f000603ec0a5804f0bf2493209ac4230bb904c6a3f8004825f0efc30888be825b40dc7f08551206504a6030939a821f51e400240df8952043a038c07101bd048e257820703f23fea088c9831a3e34aa081c88903ea572c0d740f9820609b2077c129024e2da400b8b6281bf3a742ec80d4818f16647f240a980ce481a051c5990d8101c603880d5029a11ea04cc5f70fa2188a04ac23d2b0501d691a856a80e70ddc1a182571de1018e1ff81da808b52a408a402790664c5a002c00500e6009c02280a3001e073c33d806300ea0a7c19f4045812a0114039809904960e7204cc0951022168c4a1810d00e60114013951b06ae09b404c85b100c614a44018dc70b7e1b8204cc073001e009c18885b102c61bbc038807b026a00348ef4095808a0f640394045808a025404c8045012a0ecc45e40998aee206a04ac0450f5a009c4384073804e01cc09180c7128602641ea83f310aa215c8bc88072bfe0abc467875a80e701cc3ab835729ce59cc05483a1049901ce1ab80950f5a539c4df80451286041cb3980f905f202a412680730c921d6a039c3d5074e0fdc42a9179249201ca054c3cb0bfe1bc450b407387aa0e9c1fb88590fc21ff415787550c02168c4e1870f1002057c3d0865700f601cc3b683bb0fee04b204ac09501520d5ca7381072eea18443ad40a990221e1c3ab4095818e025404cc67f102209fc3ab40958246250cbba8404811f019c0bf401d913610d200ac09904a5003e00a8027001e007400a894306ea018c36f4015801e45b400e85fd002a061445b941901560bbc1554015801e18141c4819b2de6005405885af011d005600785230786003c9bd83890c0a066407d921b0f662082007c015004e0054206811302221e741e194190c0a007409882ab0152003c0978605002a0f0ca0c840d02220074089879d02620aac24e96f304ca09aca3c845b012a10c4bc2815d0e8e4a3c03d82d11d623aec5e18bdd097e5d2a04ac015003a02543ce853306e6116c757815d00f502560138015802a025406f807b01de05762fc87a3039903be00a809501be01e400e83eb0ca20dd44ac87610449037e22d8605003a027406f83eb244e066405c80c3023e162407787ef0ffa117c0b040df86d63abc14982a8812b007400a81a5012a0dac06f80791d5e10849ce805d032e181c33840df812a17a42a3801d0b7a17541e788a30089) (q (ReplayFast.packedGroup 6 0xafc1d0847681ab0cfc16287550b461d8483d80b983ea0c441ac82c5067e1d8400185890172336467e83a70f3e1d4c15f815308da1a9423584de817316241888359058a0cfc3b080030eaa41bc81f836f01720e9c3cf85430aee0d641ea817d170a03acaf540b98b1207d41888359067e0b1466f84d70aaa17ac15f845308da0e02057c35f191d02962b7814080e7129403940a3828e03ba03ac0cf09ed00d601a8ec280af3b2c20485531e3e43740fd90c0806b421c1b390648063073c12b402f87ca1d4c49d40218042035402c92b50072168c018854b025a121401740319fc201d424f8493090e40e481890330cae015c34083a310da21941d880351a72235c804873b0cee00c203ac2a908e61b041d0804f0b0207d4030840303aa239400c8d4f2b8d00be7f0812d0aa64c5402887c70049008602c8121014600b2006c2710301000e006807b004200bc0078003053e07b2001c075004200bc0078003053e08fa001c075004200bc1778003053a0084152800e800707d400188f880eb0034010802f03ea0c8421a83f3143a07b401f80a50b6608440fa816b015e01d2052c0b9004102760d480390dfa5f041f9402f801a1cbc38e87290192027404592eb04420a7c48c80a5001a022c0fb82ef10ee0084190819707ee066c37e839307d61cdc17688c3005d02960108321001a11640cb83f703365fcc37e839307d60bb44618352813b1cc47614093812620740508b0e812720746164021819204ac01080a5013a0034078800d0b6609341088de10845008606f80210126029404e82ef001a1cbc10e863100125e7a06fc021001a16cc06f824d014a0274397833281bf05a411e836b04220bbc0069205084618f431881dd02d9008604980210026001c3448117002208f417783c3053657f2049c0a5013a0084177800d025609341b5823d0126037c16b806909ca03d4008923707ba4b64961806701ed03d6095836b0126003411e809d01be01a427282d70042481c07a92d925864d5c07bd1c32d2d037e095800d01ed024e095800d0b6614bc93b80210ba604ac10885d7001a027405285b308461594297821d0e42051409e80df05ae0dcc1ba82db0126008a0a2c1e30d6a0da209ec5310b65024e04985d70ba604ac11e82110042003404d8dd501e9024e049802105de0a6c05e4093825608f41b5821101be027401082ef02d214cc0c1840d0022006404985dd027a157c16b413d8ace04fa06fc0df0257029404e800d0e5e012206fc00d01be03debf980f5814a027400680f18e5e087206fc0df2d72029404e8021001a0b5c078872f0e3a470c96c821c81e35a5c01040dfad72002404e8021001a037c2d9823d06d60bbc2b2857105ae01a427284b5246e191431e86c90f060fa418e829481bf029404e800d01e203d4095932301bd03d600380a5013a03d418f92ca81eb003429e857301bf1cbc06f40f1813a1332052c00d05de10bc04e80a5001a0bbc0038047008603c4126842d0c6648146b08443031a3b0a078c047000e002c177800d02aa0514209813d063e1cc439c8246814b0bbc0069228813b0084006829f0115008606482ef036a02745a18b6d0042003417781b5013a2d0c5b6859b00f606240fa850b01e20c0204ec1b5001a0bbc03d81890a1603d427b80d10ab201641fd81f510b621643f887fd01ee058c04e80a5020e4e7c59640f5801a01ec28580f50fe2216c6a941b587c2003403d850b2c9d0626064800d00f6038402c81b5049a3b0c17780e1001a01640da824d10ee3d3c16385590b36003404582ef0e524bac11082a52e5620740c441b5801a0bbc03d8eb7011621dc7a1871d04320a9413b81b4858f0384177800d058e01ec6b28d631d021ce4242937300c24c5400484c90c62108a163c4bb05de0034285807b069e022c1528a65058d12ee07082ef001a01ec79488771d010d3e006807b01c23a24070800d00f60d3c3978e8c869f003403d80e1069e3a2c1268e9087c712ec0f8429189f63dca086c291086903a624583570b1200344ac826d0cb2031445d8f3b206a40cc1f18fb51fc203a42ab888b021a049c05f455f853e0dd22add5392a821e022acc35f0b35153627e8f9a8a0313e42808f9c8a9358f41578579154114a67b98f9d024b1444092410d8a52042c086923f1525151e07380e901d639f20d5c8c50b36290c0d5835c8a8b2b6c5668acf0e9a2b5219cc06d23f601ac19c45418b6e58ec0d742438e1a090a291c1ef06d1105e7658523061e1022101c203082d13de0688b46836f073c27587270525040608081b706ce0d1478741b79e060c2489841a5836e069427b41b7836e416229fc92504ad12ae25581ae83e701cc0f981ae8a7b0e842c093590b05115655a9603155d107648591fa877b10741de43838706115229bc7850d2e1e041f492dc8a6b1e1434b87810e860cba120c241095914360fa846c883b14341a4830920b5105e4118ec8846f08dc20b841c877b415c1de90688a67241c05d83e2831b06341b3858c8a571a2498b4527864224ba292c1070261116601e889887eb0fd4232845887cf010c02383e286e30f9c0a0410986e20b1408681088a473a9c75183871d5114661d0835704a51426284851921d60c24876451986ce0d2487a451380f6146496785b30ade144a290c2452be1037606e96b9085d) (ReplayFast.packedGroup 6 0x12aa018c01f005a015c018803382fe0b44153403180620b4400f824d00ae00b401a40318192015c00f803105c200cc088814706ae09b42c4802d00960cfc39380df01c204b489140df86ae4c0c1368057003e00b40fb828127be0ac40f481e106e604aa025c0330062015c07a403380620444214805703ee007c0e782130f16057c8d480130e360aac0d38269263a1d7422492bc8063051c088842903ee4edc10686f50782131c018955300664ed40af403386ae00c4981810f0dea012c13681f70b1200b40e793b504b60a6cb1285db025a00cc082892c8063012c00f8057005a24c41ab81f70296037c12d80310d461e14950970a829707dc37a81cf0e364ed422840f5803e07dc39980f506e608120a3c1cf06420a4c0888429003e015c016893106ae07dc38d872707ea1e141b981471d8a1a8c06f41478a3e533ca6083f28223015c00f802d077903d606486f5059e07ba077c2030ee60d2427c83451e3502b60f083730a11017e06783be80af015c2d983a1000603c202bc003092a015a018c01f039e176cab186cd1a3213b41328dac803f073c0fb80f50062022c062801f267e013c0a583f2806307dc018808b003e03d401681cf018a22ec08880c905561bd402f93430e3609544a8829280bf07dc07a801f011602b499f80c905561bd4016814701de1c94091805f2739051e0fb80f5003e022c056933f01920aac37a802d007a125c178845f2782048a096c1f70ede0d840d541118b7209b2056c0f5015a015a082c8df1f01015e35786b3022100c601881f706ae022a018c3a103ee03d4018401f83ee03d40e7808b009e007c21a801f03ee022c07a81cf00ae12841e7405783ee016cb5a8289020a09f200fc1f7060603240fb808b003e128406288bb020a03d4016826d00ae00dc9ce9355025a1c6c17f94a303c21e1409e850105f904b6136812d0e660a3c29a833503c204f40a282911ff905162ab825909f63e8209ec76f21e104b60f787130d460bfca51878480af07dc045801f092e03d424e837903ee03d404584970f65007e0fb80f5003e02b40e787230a7d007e0fb80c51176041404580f5005a128c1a59355025a0a649db80570d82007a096c02d020a07dc06288bb01ea022c251834b26aa10a413680572afa4ed422f410583ee022c07a802d020a04b414d872d0e36128c1a593b726aa2304091412d83ee03d41548105819207dc1b98105053607a431981f70116125c25080f5005a5054386813d0e4e0de409683b2827b07dc0458497094203d401684eb025b1084091d60b2c1213ec511410586ea0dcc15b83e901160d5c24b80f503de1e044b184ea81f7012c1069667276d03d6168808a815b12640454057895e015c1038201213a3fc484d405780ae048c0fc90d90aa2434a02bd0b9216215447fa404187f6464c39a402d805a015c16880410902122422b4041805a015c056842901ea1a8402040f5839e06e4258894c808307dc05684c300820b82056c057005a0104392975b05c20ecc168848b06c500b60fb812d00ae00b408280ad00820b440fb82ab01ea07c421484d309c6084c291960d0e661a743508441067e3b14059875d06e60dd41f4835b01f61124b8983c305660a5207ac057020a010407a402d83ee00b4096c061273900b602b8105008200b41ab91f91d8a101c1ab91f9003500b6082804100ae00b4230806d080e3b12088c1cf0435041602b84810d260b440e7821b091212041688667022102b602b80ad020a1a4c374848905a20442082c0ad00ae0b44082848b04d604464928460820b02b4020805705a207c407ac357020902ce08881d712e207ec6fe40ad83ee130c02080570902073c16880b3015a11fc21484d301ea04168fc82e081eb0e84aed843f091e1b4a020c1f700824f04020805708fe0b4422f81f72ac901060fb8057027a03d409681f70c6610f4220804104de0ecc2e682d1036d01069f282d10e4a12340de80410f5e12cc0e581c900460b4c1308105062e0dc41b9412d80ae07dc0e782d1027a03d409681b90ce61c94492825706ae47ec9dd80ef297e0b8c098978e825b073c096413d85a2073c34984810cda06e4096c4b122c209bc24e40f583ee03d403096b481eb03d402b82d103ee07c4214842b276a532422f40f58192015c16881f7091611fc1ab91f904da03d439293b50c6622e48fd84d9066a0784095c07901ef1dbc77640f580ae0b440fb847f01de027c2e6826f036d03ae16880eb0e4903be13382650e4903ae02084bc80af032402b40df837226340e4405780ae03d406f92d903ee432c07580ef25865fcc19a81e10836093426e40ef81be03d402b81f721960122075c1f700ae432c07a80df01d65fcc02440eb80ae07dc86580f501be03dc0fb837325b24b0c095800303ee2334155405781ea4b640fb812d25865fcc02b808b042a0dcc1ad812b07d603843df82f500fa000c3b984fd01d63c6a02bc12d01be03d402b83a125b2073c0fb808b042a03bc96c824d003504b60fb808b01be03d402b81f10742073c234827e82570fa41ad40f7800607c202bd2d926e651447fc80c90b6609b420b8ecb00ae154c1c3830f1df103d639797a5074203c60e7851481bf07dc97f80de81df101c14940eb8e36006a06fd3f301ab4b640fb84c305c102e606a8311000602e466c83a70f3e)))) (q (q (ReplayFast.packedGroup 6 0x652033c1c314c25d3c3cf4037800611da015c00f03ea000c181802b006e0aa439681af0152019c94384ec806f03a401c8289001e556c0fa8003016614542d9800f060649ccb5c846f00720a6c0fa81690006144c00088ed250e00dc033918b276e1384056810101de159416d82e481671624074803905120a34007830324e6556cb5c846f03ea05a4001835701aa09b44a3810302fe10a447684d3025a47cc3c294c50bba0e6c1c88dd701664a7c09882b908220cec0838306825b000c1ad83350ede053c0f0813d09f243f2081c00303ea1454074c02b001e556c00183a1124a03a41ce86830b6503a6007802b000652349438067060612aa015c03905120a3400783032ab65ae423780030e4e1c8c01583a101d215040d78279264d03a61d0800f24e65ae40fa80030b6623b42718a368057003c1818003080a03a41ab8513005503a62028003001e0c0c93981f50b66251c06a817f2ba2134400181f502d201342ee94c506b60cd40f08f5a809b013472640d58152019c23f928709d10346136812b0a71023697e808c812b09b4b348410811f03a404540758a8e3cb2038c48b0115014e0a0807080730324047803900ea023c01c805280eb2e6443e8b9e80a70c2c068870911f6240c0d688070fce0dec3e487dd178500e604a808f2b5621548ba807510fa0c840018039000a014c1858c7280a7023c04a95ab10ae201cb4c88eb10aa0eac0b295ad231a55343a7874922ea0f543e681a300a502560478075001e02542d180d4812b01e404780750642000c01c8005012a23ec47f87f11076316406895c504f6083c0d081d3047233944758807231a1d240e8409586163162047c075012a0fac047835f07f621548ba80392b3209b409c949d0ed2161408193d506b5040e19a93d50b090256047807506be0fec42a9175001e0c840018039000a0c2c2a2408f80ea003c57b8075001e2b3c1ef8aa906c201e419080030072001457e85a30ea21bdc136808f07d604e404a83750d0a1be43b494c2812b003c7078ee522060aac06281d50ec20e64375408f80ea003c5678aa900060dcc08195a515d100e603a800f011e02545548acf15ee0d841ef8039067e2bf43a886f704da546c1648ae88073003c55483610642000c01c8475077609b457e875101b502560478095178652640a68bc8812b023c2c48075001e01e406a8c5907be04b40a68ce5026e052466c840b2afe0254402838522ea0d5c1be4149803e4b743848ebc826f17cc045849706ae09b4a3a88fb100e23acabf81792a9a332466c412d87720ed4672810f1829035603c8361021652646d089c3074a0ed43fc87fb22ea201c2d28137021e129c4a4408f811e0d7c43c83fb10aa45d40968a8704da0d5c06a412d86162e7a06ac003011616cc03e8245089a3c4a047c0752b3209b41ab800f007201ec22683d5067e115201cc08b0006023c01c85b3027210ea03ac0c901c2000c0a680751f2241cc46284fd019e4244479814925ba17ac3a8801f2e9605b203ac14d00ea0384001872d025a0d5c0458237077a4fcc06a8521029104b638d8075029a162407080030b6604540a5812d1f063e2c227848b00f23a020a6c10f055501d600182a90e5a000c154871b029a054c188815f02c605b41fd885522ea01d4288906920ce1e4ca4e407581c201d4b3c8b4682db2db428887f482c703840b18a610b36358c7be95e306e60c74189831904c658220b1ca610bcd057e18883610c8d054e00182a906220aaa0a6c00305521c9c00182a908ce0cfc1d081150ba2173c188892509520aac9e0826904ba25543c28323261609f40a5402d805a111a095c37303c21e14095414bacd2566458f414986ba2cac58f83d12c05051e0c093d106ea1d2a088c08100fe008a07ad6ed0575036622582a081973aec25c8eb0810b256406c406380c643ac28090f880c7032c2a690ee8073018c97581470222021403180f5007212140b740f581ea3fba0a3d31900c5044603180851fde0aa419282b500c208c498b80f5a08605247e4408580c6022c1158063007a126c0018fef010a0ba4968811101ea08bc0a4910881eb018c7f783450652052487f4085a472000c0e7847d00c600f4042849b000603d42d9824512810446879913b0f3644f2031c003005501560c88fee8057044401586a509fe01540a38f1307023bec35284ff0b6615b479392052316018a0a3c38f0612446c96191510f1a55bc8a7405580561a9427f811100021a740a3838f0612446c725915100aa24aa0a3c6a509fe1a740008f131a6a3c9c1c08efb00aa018e3c68f2480ab18cc31f95190eba16cc21681db095a13449f7402b80560914789402b822209148a4802b25da24d2015c11100c64b0c8a892d921ae483c88d802b1fde01f40a6893500aa1064344882527ce0b1440f81bb20190446001808f8686063c0478111028e45241bb8f20828f0c3c17d8f1282230d0c0c7808f06563c5a047d7a50742094c0e7922880b700fcbcf80b6806f016c047400b801600dc13a41058ade135207cc3eb0c164e62071c0e304d903d615f883281bf032407c40c180060a4a02bc437000607fc38a84ef062a153a025c35f00622a7401a83d501b61c642a48747057a2a4a01ac76f0a1e005c0a4942e806303040878966805b07dc03c8516803f007c018802d0006) (q (ReplayFast.packedGroup 6 0xf600380bd0086000c85387270e3603140ea801d00e2126c044840f097e0b2a011c00f06ea0dcc15b803907d20cec00380430036000c18d831f004a01541ab846d026604ec1b185c70b92465c05e804d00f2018404d90a700461c9cb5a803d2c16582404484fd019e2a640b08b6c80c3010c00d83031d721e4c75b405586e6014e18f841e808700e414d8043001e0c8401c869908b6006c026805504da0d5c09c803306e64c4c02940558642010c0268039086a1a6422d801b0512014c36e837280a709f4b5a970a809b001c05e8003084a15742888f4080871c9c19f800d001e0484136832108ce162401c843501ae1a6408f845b07da001c144804d03d6010c8fd844b0c7e007c1a3964d00a60cec41e83f91785014e90e8084809b00e421a8289001a003c090832108ce006c00181b7276e10ac24b83f50791010e00d800f000e000c05b8f77126100ce00d800f00064d4c0d7401b801e006c24484ce8037000c00d87170039006e007801b099e4b1c00383572d7249cc4a381170e5a015200ec54f089e01da00dc72d00060aa400183210526073c9638007000641cc28881930ab9006619d81e512b1003e007808b000600640d781f107c6119c1d081c48033133c007c08b000616cc1d0800f07060ef40789228801f16cc1d080390ade1a640458003001e48149078633046e10cc06e8043214d003e003800d0116000cbc78336801b0a6c01c400980060ef40e38382800f00e4003829b0011001e1e183cb000e0914045800306ea25643b08ee321f601f41724009803607d4bc580070116006c001800907c6483c0e681f300190026003808b0036003c01c80030b6624141ff928700124b649ab920f258615bc17f91c301aa0dcc20d4009800e006c482808b00060e0a003c00700120dd41e180390536006c0fa978a800f00241b98375056e0f0c01c829b000e006c00781f50a1a47ec8fe8885009a1fa2004c007001e07d4004846d002700e41f491f90026251c0ce82ff0829004e8fc803907d2132c94f869d04510026003801b001e000c0f0800906ae55dc052826d0ede43f409290028013001c98980130012003c0fa803900060c0c03096ef071a0a5438d85190251004e003838900120184b774009801e143402940078a1a019400980070066006c007803900060a6c00e800906ea2564031828b003214d4209813f01065dfc05640198586132a004c03905360194009801b001e07d400183c32dde002400c813f009b4a74a114019856e0f0c0b480390006132c145804d050d00261e181691172002412782eb09e202ec9bf82088013002400c8248803b14340328013000e006c00781690072000cb5c927306060a0c1448947250e132c0a388b900ce0dd416a930f05be0b9c00e850302fd019eb7d811a80cb09b400d800f00060dcc0f081410f0a04f403380c3060604ac3b780650a2243f2033c1450a5213ec7fe401382d200e40018389072a0e5c1f4822303c20a341478062800f00e414d801b0eea07d4009800711d900ce019833f0a1a006c00781f5007201ac033841311f20a6c0bb406b803600e40fa823b02d2000c1ba83c3081a044c1118187053637046e2929309f63592033c03900ce0fa400d81f5047605a4035895907864f1cb7d9811098101ae007826d1fc23abc09380790821019e136800f06e607840a0878501ee028c7f04033803600e4062827505364b02015c3e7038d006e00d8003055200cc059806d01620e84015846f00720a6c007871b05fe0304033806b0282112c11983e908b9019e03380d580720cec94f81e08183000c3938925093601b42e6809f05c102ce058801b00660e8401c829b0006173404f802b26e211bc00781af0116031445d89cb00460bc4154871b05fe02cc07740b18036133a047c3a10b66000c170849700e224943898122803700cc2e68003074216cc4e5808f073a00e414d809f005611bc00780b100360bc401bc0872155006e007846f005600cc1d0839d0162173400185b31396023c01c829b013e006c01b40b1ad0a104200dc039003608140f380e8811f000c39192ef124900de073826c806700ac0b48039000600dc04780c10e5a1c6c06a803300e202c41ab856f0ada158c00091c309c20dcc0f0841a816300dc019807108de00e414d800f04da02c4073c1e10256019a058c037006601c401580c10e3600e406a82ff0e5a11bc14d800f07d20a541c681310162105419740b186760dd417182e100cd00ce01580c10e3600e406a82ff0e5a00dc04780b108de0a6c007800301ce0fa414a838d026203b42d9803311ca057432c94a301660b8c077c12300cd00ce01b80c10056023c05880d50e3600e417f80e701da0fa414a838d02620e7c396846f0536003c0fa8169000600cc9db84d309c204d407f94c5243a0cec03387bf0ee613ec101406780ce09b2076c03926e20d5c473808b00de4a7c074c23306e90356060872d011e02c400182f101aa4b641de40d581821c6c393803905024f7c04780b105e21cb401b802b08de07d40b4800306ae47e423884d308520354073865503d20ac412882c081cf000c1b981e100c503060fa80c081ab07d40b4972309a61cf2047c0370056003c0fa91cd011d01d600180750a8e039c0768e90811f000c1ba8959011e0652059c0390676528c0f040ad8006) (ReplayFast.packedGroup 6 0x9148378eb5117e2484be040118b460d3417c800d00061004136802502b600443a8903f20f641bc1ab957700f6418475f83450462420a008c007001a000c2d1834d07b6004457e810b13ee2dd400a811f0d320fcc62f80c300321b6460d4019854a001200ac10b0619004604b954516e90036003800303b60cfc1494007819200340678006801b001c00a96e10366001e1d0826d06421dbc003802500220034018879e802300141d09343053e4b72006c321002603842cd80991f15001e1d0826d2b320c8400183a104da001c2888b6d016a11bc5998b75076e00d41574007874209b41908003000e003400980e10b3602647d3400d8ede000c2cc80110dfe253c0064011a2820e748a8400d800a0e841908785268614dc96e874303be0cbc08f94e9055d001e003800d073a0dac0088321055e0e8400c804b152900661d0826d0ede009419085c102ca2a1c2f694990216146c5ba8b51078a0af408e874705ce3f0c19684f51f7500461d0966904d90036006801b0552006419f800f00221a7407a4011801a003c003801b000a00641d0935b2c2647ec993805100224c7c85340198642001c00d82a9001a0cec1d0826d000a0cfc00c82550f0a22e48f98365055a0efc02f88bf02ce00ba00cc2a9067e001435b83a10642050418f8018803708941d096dd04d900361d085b3001a5e949b981c50091003600682250742038a006c3a10b660aa400681cd034a5e54914871f08bd00361d0801a800f0e8400385b300060014006801b838a09ca006c3a10b6608ac03981af07ce5d4a003c0070e4e001c0028003064241cc389829f212203840a14007801a001a00cc36504bd001e2e685c1000e0b4427384ed085202ac00c839d067e00141d0826d064217042e5801b0b0e01fc08882d906de1d849be8107025e0ab200dc005074209b400d8127018d006e0aa945706420abc2c88eb71fca41ec0518365077d006600382d10b82173427680ab09ce0e841368321055252cc23f8495092e001414f8733042e038496e806f2e460b647f78127077e4252003c003000a001c1b283a10b8208b410b829f054a00641ce873325ba4d0c105835503090066115822d0742055443381af0d12011c20e4007864217442e785c106de10341e182d502260ffc00382d901224c3c14f83ee800f0c840088775052e0fbc003401587420bda009c29f0009003e35b8004801b0c841d080530281001e2e885cf04690016064800d00060054222800d0036000c00e87330d9a00e4002829b00260cec003800f01260cf4020889c801f000c006801b003a00e4002837506e60fa415b8013002a003c0b5829b0032001c05e8f6b1ece3d8c7a984fd0a223cb42ae828903fa3d5a00ec039002a043400740198006008a007c013001e00141ba8373056e00e41f4800d0036000c23a82930b92073c14d801d003e0064011c2dd0c721c1c142975f0e65007e0078003001a11d40a5826c8033003c001800d08ea006c1708303006d0056002837506e60adc01c83e9001a006c00185cd0b9e174419083a1232e0aa400a809f0032007c1d0803900060074047401f874209b4190814a803b0a2c01e40198026006c01c8303012a0a24170401586420e84136800506ea00e41b983e90ba2004c00d801506060a0c04680550129005601c800f00360034002837307d20dd415b80130ba2173c8cb80070642000c1218015017a0aa41d08713050a0a2c31c80192156125c04480870a0900660068074802b0e840018733003a156c19c4013807200141ba800d000e000c3d381db021e090427983c50e1a02f41a0822305060aa400e8071214d0016006800f0072000c009816b06420fb400c801f03c20adc01187a703b6034c002824109e60f1431f801524ee03e2011c01f000e008c1af8bc3155252645e4402386c2007e0069042803300344ad4013801a256c003800f001a000c23a80130826493410f80c51175004e00680030552003c23a8013060601c401181e10b4d004e00f800f001a000c23a801b0072034428e83e900264f1c6ac801902fe1a7c9798064803f001c007800d000610c423a801b007220cc47280d1002605fcaa3927b233649cc02d90a6801b006c00780070006003400f802d06ae04841eb80cd11ad00b600f800d00860cfc00d8039000609b40168033002605fc02e81e703d2018c9e388b923e60194aa386a700c1019603486a705e5018e019803900ba079c001801f0036010c006801302fe0fa4136813f01f6018695e814a80bb010c0068033005a0adc01c83e9067e001c94f83310826493445c91f32e6100ce00f80d0805b007c003802c803f003402180030606007c0198013009b1c6c00e4033803e0762011c03907d24f1c6ac96fb26061cec489401f818a0034003801b001e0d5c0ea92b500ba0364019400d80720a6c007800700860034090826d003600e4001814b003e0e7401187270e3600f417093b701d500f614491f90039008e003800f00063ddc24b81b6803f0034021800f024209b40a5801f0c7e0dd41b982b700720fa400d800306c6119cb09809f00460ce412a93b3035d008e007800d0242007c31f801b00064d6cb0983730a820c74b05960905c213f427d84830e36417a006c00d004600e41b983e906ea010c00d804d00f200f41818d1905060a2402ac63905c1))) (q (ReplayFast.packedGroup 5 0x14ac00c8ebf1d6a008c3a88753070a325a004c01f00560074014800d00421d84a8d8009120e00b4151917d077d00b6001804f00590026001801f0056013c00680210ec20024017802d848a41ba015c00300120034010876107e207d40e7802f09b614448374029801a00843b08009005207d4017811902123f12014c00700060034010802b0ec2007400f951b00120a4c12b804f0b1201ec014802d00620e941e380330072006475a803700460e1464e4039800e000c1498021269d00de002800325724a9c1138236806716243b081070a5603f41df8ebe80630034001813107fe14ac01f80191d6a008c3938491019602e464e402d962a2b9c1ea817c8053007c0068021005200ae1f88351015d00a6001804f048a40d2010c005003a0d9400f800306be410c01581cf049600ec81b800f014e008446b857d005100ae001801d000a0d941af9035003e013c122401f801a0454004801d003e59a405f879f074a0eb42318b14803f0d7c0068115003a00141ea817b0e32345c3c380db059a1d1c08f852716b62cfc1b295a880370e942924009801a0eac004801f06ae006a00fc3ab001a006c0038467003a0d7c0b883f1001a546c00f85a3017e0f4c6ab818a803f001c2338003000a419c81b836502323ef428880e48013001c00e81710006007c004825708ce00ec08c80591f7a0c9c8334009803a007ca8d83ab0b120d7c03d8da1017e0024016819f0056000c00f802d02e2009c00e951b06be0eac2c4807b1b4202fc004856f0ada4bac81a8fb507164b5c193402d803a007ca8d8003075600ac1af858900f6368405f8171000a3ad4757838506ca039407e400980060024290402b800e007400f951b0006073c1498023009a002623c96b90011008e0e7951b0ac615b42b7800700060004006800525b2091419a8dc306ca17743b080a920de017c7c1401f801a04541b685b3000e000c06f825708ce4164bd2886903610076008800d003a007c5788d2515d9007e00f8011001a21f4663883f197d007e00f800d0242251200fc24500f6000c75a835f06090076003800303ea095c2c48011001a00141af801d198e0f5400f835700f605f4641840d020e20041d482a5181d007e3c28172803b0d7c00683ad008a001c00181f504ae1624008835700f60f541d6835f07e246b44008107081a0dbc1bf8c7e80370d7c02240118192004200cc3bd00560e0a00ac07b01e60e1425b904680235acc3b8800705f200340028003002200943c2892323e63394aa282af002a0d5c23083d919b22bdc29d82a518290056001805900f600541229066802b001c001800d0ae206641f983930712) (q (ReplayFast.packedGroup 4 0x440068005003a003c57e8af7003e004c21c85070536041c567801704da546c2134013806a512413688e92a3645e454a852d24922b3a007c00d00120324010800f02163392007c00f01920024006802100220074002801f0a0e306c064800d0012544c0098c5e801f0034008800901920074002801f06ca001400782a500b5003e006800901920084002800f01420a9460d400f80420324004800d19ca168c01485ed02ea3cec404888f001e01ec0138e76801f003400783571e8a04543cd919c8053001c0648009001a119c26284031e850086003800d00220024064801d000a00a4233801f037e0d9405e889d1e763d0c0a8815700b2056479a80211cee020492640298be6000c00680110012032400e8005003e0d9415b8029020e042c2838c152e3e53f429d96210e8e201466c86cd291e0f341c481c12d020fd41574029801a004400480c9003a0084b81880f11ea003400480c9003e00141b280032cca1b940df86cd00b6511c60a80a10a763cec66c879b09d64bb47a24021ae06203c47a800d00220024064801d003e00141b285f30772141c7da96650e8e0f340e094470f2230541fe80a1055e1194797401f8232222c3b088bf1f8900766598ae9293232b2004c007003a0034001801f00421d84014802b04ae013c03d80090232) (ReplayFast.packedGroup 3 0x600140fa800901920044006800b196632b400a826d009e00040078b5c8003001c001800503ea013c0008257020a027400c400b800a0024064800d0006002c04b8ce516ea1e1c009826c8017001400480c9001a002c08a96690ede009400a82af08f6149c644831f06b20dfa00ac0350036005a005c013000e000c00281f5009e546c12b8293019200241578751002a008c00c82450016415c83792d108f2015a00ac007055e07d4149872708d62db41d780148027000c00281f5009e546c007c07b0006033c1228eb508f23e0a002c0090192)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37734 : (runProg 6 (evenMask 217) (s37734,get4 s37734 0) p37734).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1.H2 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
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
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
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
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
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
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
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
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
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
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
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
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4287 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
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
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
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
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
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
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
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
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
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
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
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
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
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
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6033 := (m.poolC false [5, 9] [12] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6201 := (m.poolC false [9, 39] [12] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 27] [12] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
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
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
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
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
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
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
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
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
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
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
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
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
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
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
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
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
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
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h12 h16 h39 h60 h63 h64 h72 h76 h80 h88 h103 h106 h120 h124 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u39 Z2396 39) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s37734 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3437,Z7347,(R u1 Z3 1)⟩,⟨Z998,Z4462,Z998,Z998⟩,⟨(R u88 Z1641 88),Z5438,(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨(R Z2381 u106 106),Z6436,(R Z2381 u106 106),(R Z2381 u106 106)⟩⟩,⟨⟨Z183,Z3677,(R (R Z7474 u16 16) u80 80),Z183⟩,⟨(R u88 Z1175 88),Z4676,(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1847,Z5593,Z1847,Z1847⟩,⟨(R u49 Z2578 49),(R (R Z6733 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3885,Z7712,(R u65 Z446 65)⟩,⟨Z1370,(R Z5150 u106 106),Z1370,Z1370⟩,⟨(R u39 Z1996 39),Z5805,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u63 (R u39 Z2801 39) 63),Z6850,(R u63 (R u39 Z2801 39) 63),(R u63 (R u39 Z2801 39) 63)⟩⟩,⟨⟨(R Z718 u80 80),Z4258,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1474 29),Z5279,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2237,(R (R Z6176 u16 16) u80 80),Z2237,Z2237⟩,⟨(R (R Z3046 u124 124) u127 127),(R (R Z7073 u16 16) u80 80),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3491,(R (R Z7415 u16 16) u80 80),(R u65 Z32 65)⟩,⟨(R u88 Z1027 88),Z4515,(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨Z1730,Z5467,Z1730,Z1730⟩,⟨Z2478,Z6540,Z2478,Z2478⟩⟩,⟨⟨(R u8 Z261 8),Z3733,(R Z7500 u64 64),(R u8 Z261 8)⟩,⟨(R u120 (R u88 Z1236 88) 120),Z5071,(R u120 (R u88 Z1236 88) 120),(R u120 (R u88 Z1236 88) 120)⟩,⟨Z1864,(R Z5636 u106 106),Z1864,Z1864⟩,⟨(R u113 Z2617 113),Z6768,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u12 Z513 12),Z4151,(R Z7753 u64 64),(R u12 Z513 12)⟩,⟨Z1400,Z5198,Z1400,Z1400⟩,⟨(R u120 Z2068 120),Z5988,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u120 Z2878 120),(R Z6873 u64 64),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4308,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1498 93),Z5335,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u12 Z2257 12),Z6272,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨(R (R u60 Z3075 60) u64 64),Z7126,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3563,(R (R Z7442 u16 16) u80 80),(R u65 Z67 65)⟩,⟨(R u93 Z1082 93),Z4547,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1801,(R Z5514 u106 106),Z1801,Z1801⟩,⟨(R u113 Z2513 113),Z6608,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R Z299 u72 72),Z3769,Z7555,(R Z299 u72 72)⟩,⟨(R u93 Z1299 93),Z5093,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z1943,Z5674,Z1943,Z1943⟩,⟨(R u113 Z2713 113),(R (R Z6791 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z561 u76 76),Z4183,Z7801,(R Z561 u76 76)⟩,⟨(R u60 Z1417 60),Z5222,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2157,(R (R Z6044 u16 16) u80 80),Z2157,Z2157⟩,⟨(R u113 Z2933 113),(R (R Z6938 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z923,Z4350,Z923,Z923⟩,⟨(R u93 Z1531 93),Z5364,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2313 109),(R (R Z6316 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3208,(R (R Z7197 u16 16) u80 80),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3620,(R (R Z7458 u16 16) u80 80),(R u65 Z118 65)⟩,⟨Z1127,(R Z4596 u106 106),Z1127,Z1127⟩,⟨Z1828,Z5542,Z1828,Z1828⟩,⟨(R u49 Z2530 49),Z6668,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3861,Z7689,(R (R Z350 u72 72) u103 103)⟩,⟨Z1346,Z5118,Z1346,Z1346⟩,⟨Z1968,(R Z5732 u106 106),Z1968,Z1968⟩,⟨(R u120 Z2762 120),Z6830,(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),Z4216,(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨(R u60 (R u12 Z1433 12) 60),Z5249,(R u60 (R u12 Z1433 12) 60),(R u60 (R u12 Z1433 12) 60)⟩,⟨(R Z2215 u47 47),(R Z6100 u64 64),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R (R Z2995 u106 106) u124 124),Z7011,(R (R Z2995 u106 106) u124 124),(R (R Z2995 u106 106) u124 124)⟩⟩,⟨⟨Z968,Z4402,Z968,Z968⟩,⟨(R u63 (R u29 Z1569 29) 63),Z5406,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u45 Z2330 45),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3333,(R (R Z7296 u16 16) u80 80),Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3454,(R (R Z7400 u16 16) u80 80),(R u65 Z20 65)⟩,⟨Z1005,Z4472,Z1005,Z1005⟩,⟨(R Z1655 u80 80),Z5445,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2435,Z6496,Z2435,Z2435⟩⟩,⟨⟨(R Z191 u76 76),Z3688,(R (R Z7479 u16 16) u80 80),(R Z191 u76 76)⟩,⟨(R u88 Z1180 88),Z4702,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1852,(R Z5601 u106 106),Z1852,Z1852⟩,⟨(R u49 Z2589 49),Z6739,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u12 Z471 12),Z4126,(R Z7722 u64 64),(R u12 Z471 12)⟩,⟨Z1381,(R Z5158 u106 106),Z1381,Z1381⟩,⟨(R (R u39 Z2003 39) u47 47),(R Z5845 u106 106),(R (R u39 Z2003 39) u47 47),(R (R u39 Z2003 39) u47 47)⟩,⟨(R u63 (R u39 Z2807 39) 63),Z6856,(R u63 (R u39 Z2807 39) 63),(R u63 (R u39 Z2807 39) 63)⟩⟩,⟨⟨Z722,Z4272,Z722,Z722⟩,⟨(R u93 Z1484 93),(R Z5293 u106 106),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2242,Z6204,Z2242,Z2242⟩,⟨(R (R Z3050 u124 124) u127 127),(R (R Z7077 u16 16) u80 80),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3506,(R (R Z7419 u16 16) u80 80),(R u1 Z38 1)⟩,⟨Z1031,Z4520,Z1031,Z1031⟩,⟨Z1750,Z5475,Z1750,Z1750⟩,⟨(R Z2485 u80 80),Z6556,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨Z281,Z3739,(R Z7521 u64 64),Z281⟩,⟨(R u120 (R u88 Z1245 88) 120),Z5077,(R u120 (R u88 Z1245 88) 120),(R u120 (R u88 Z1245 88) 120)⟩,⟨Z1868,Z5653,Z1868,Z1868⟩,⟨(R u60 Z2643 60),Z6773,(R u60 Z2643 60),(R u60 Z2643 60)⟩⟩,⟨⟨(R u12 Z522 12),Z4156,(R Z7767 u64 64),(R u12 Z522 12)⟩,⟨Z1404,Z5203,Z1404,Z1404⟩,⟨(R u45 Z2084 45),Z6004,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u120 (R u88 Z2882 88) 120),(R (R Z6886 u16 16) u80 80),(R u120 (R u88 Z2882 88) 120),(R u120 (R u88 Z2882 88) 120)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4326,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1502 29),Z5342,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u60 (R u12 Z2261 12) 60),(R (R Z6294 u16 16) u80 80),(R u60 (R u12 Z2261 12) 60),(R u60 (R u12 Z2261 12) 60)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7150,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3575,(R (R Z7446 u16 16) u80 80),(R u65 Z71 65)⟩,⟨Z1101,(R Z4562 u106 106),Z1101,Z1101⟩,⟨Z1815,Z5521,Z1815,Z1815⟩,⟨(R u113 Z2517 113),Z6624,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u8 Z306 8),Z3794,Z7581,(R u8 Z306 8)⟩,⟨Z1322,Z5100,Z1322,Z1322⟩,⟨Z1948,Z5693,Z1948,Z1948⟩,⟨(R u113 Z2726 113),Z6797,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u12 Z568 12),Z4195,(R Z7807 u64 64),(R u12 Z568 12)⟩,⟨(R u12 Z1421 12),(R Z5228 u106 106),(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨Z2162,Z6064,Z2162,Z2162⟩,⟨(R u60 Z2947 60),(R (R Z6942 u16 16) u80 80),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨Z932,Z4363,Z932,Z932⟩,⟨(R u93 Z1535 93),Z5371,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2317 109),(R (R Z6322 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R (R Z7201 u16 16) u64 64) u80 80),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3639,(R (R Z7462 u16 16) u80 80),(R u65 Z128 65)⟩,⟨(R u88 Z1135 88),Z4615,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1832,Z5553,Z1832,Z1832⟩,⟨(R u113 Z2550 113),(R Z6688 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u8 Z357 8),Z3873,(R Z7696 u64 64),(R u8 Z357 8)⟩,⟨Z1351,Z5127,Z1351,Z1351⟩,⟨Z1972,Z5741,Z1972,Z1972⟩,⟨Z2770,Z6834,Z2770,Z2770⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4227 u106 106),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1450,Z5256,Z1450,Z1450⟩,⟨Z2220,Z6128,Z2220,Z2220⟩,⟨Z2999,(R Z7030 u64 64),Z2999,Z2999⟩⟩,⟨⟨Z980,Z4415,Z980,Z980⟩,⟨(R u93 Z1590 93),Z5420,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2334 45),Z6366,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3341,(R (R Z7303 u16 16) u80 80),Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3460,(R (R Z7405 u16 16) u80 80),(R u65 Z24 65)⟩,⟨(R u88 Z1016 88),Z4492,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5454,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R (R Z2459 u16 16) u47 47) u64 64),Z6512,(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R (R Z2459 u16 16) u47 47) u64 64)⟩⟩,⟨⟨(R u65 Z226 65),Z3712,(R (R (R Z7485 u16 16) u64 64) u80 80),(R u65 Z226 65)⟩,⟨(R u88 Z1184 88),Z5059,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z1856,(R Z5610 u106 106),Z1856,Z1856⟩,⟨(R u113 Z2603 113),(R Z6747 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z491,Z4132,Z7735,Z491⟩,⟨Z1389,(R Z5172 u106 106),Z1389,Z1389⟩,⟨(R u39 (R u8 Z2034 8) 39),Z5956,(R u39 (R u8 Z2034 8) 39),(R u39 (R u8 Z2034 8) 39)⟩,⟨(R u120 Z2867 120),Z6861,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R (R Z748 u16 16) u47 47),Z4280,(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,⟨(R u93 Z1488 93),Z5317,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u12 Z2246 12),Z6220,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R u60 Z3056 60),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3530,(R (R Z7434 u16 16) u80 80),(R u1 Z43 1)⟩,⟨Z1035,Z4530,Z1035,Z1035⟩,⟨Z1761,(R Z5489 u106 106),Z1761,Z1761⟩,⟨(R u49 Z2505 49),Z6572,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z291,Z3759,Z7533,Z291⟩,⟨(R u29 Z1261 29),Z5082,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u109 Z1905 109),Z5658,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u120 Z2661 120),(R (R Z6783 u16 16) u80 80),(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨Z551,Z4166,Z7773,Z551⟩,⟨Z1408,Z5210,Z1408,Z1408⟩,⟨(R u109 Z2122 109),Z6020,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u120 (R u88 Z2886 88) 120),Z6915,(R u120 (R u88 Z2886 88) 120),(R u120 (R u88 Z2886 88) 120)⟩⟩,⟨⟨Z894,Z4334,Z894,Z894⟩,⟨(R u29 Z1506 29),Z5347,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u124 124),(R (R Z6305 u16 16) u80 80),(R (R (R Z2291 u76 76) u106 106) u124 124),(R (R (R Z2291 u76 76) u106 106) u124 124)⟩,⟨(R (R Z3181 u61 61) u64 64),Z7181,(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3595,(R (R Z7450 u16 16) u80 80),(R u1 Z92 1)⟩,⟨Z1114,Z4567,Z1114,Z1114⟩,⟨Z1820,Z5527,Z1820,Z1820⟩,⟨Z2522,Z6636,Z2522,Z2522⟩⟩,⟨⟨(R u39 (R u8 Z310 8) 39),Z3813,Z7589,(R u39 (R u8 Z310 8) 39)⟩,⟨Z1333,Z5105,Z1333,Z1333⟩,⟨Z1956,(R Z5710 u106 106),Z1956,Z1956⟩,⟨Z2744,Z6807,Z2744,Z2744⟩⟩,⟨⟨(R u12 Z575 12),Z4203,(R Z7817 u64 64),(R u12 Z575 12)⟩,⟨(R u12 Z1425 12),Z5236,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨Z2198,Z6074,Z2198,Z2198⟩,⟨(R u60 Z2958 60),Z6948,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z941,Z4377,Z941,Z941⟩,⟨(R u29 Z1555 29),Z5380,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2321 109),(R (R Z6332 u16 16) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u120 Z3304 120),Z7248,(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩⟩,⟨⟨⟨Z141,Z3651,(R (R Z7466 u16 16) u80 80),Z141⟩,⟨Z1146,(R Z4652 u106 106),Z1146,Z1146⟩,⟨Z1836,(R Z5567 u106 106),Z1836,Z1836⟩,⟨(R u113 Z2554 113),Z6704,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R (R u8 Z376 8) u24 24),Z3877,Z7703,(R (R u8 Z376 8) u24 24)⟩,⟨Z1356,Z5136,Z1356,Z1356⟩,⟨Z1976,Z5759,Z1976,Z1976⟩,⟨(R u120 Z2774 120),Z6839,(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨Z671,Z4234,Z671,Z671⟩,⟨(R (R Z1463 u76 76) u124 124),Z5262,(R (R Z1463 u76 76) u124 124),(R (R Z1463 u76 76) u124 124)⟩,⟨Z2225,Z6148,Z2225,Z2225⟩,⟨(R u63 (R u60 Z3006 60) 63),(R (R Z7053 u16 16) u80 80),(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨Z985,Z4430,Z985,Z985⟩,⟨Z1606,Z5425,Z1606,Z1606⟩,⟨(R u45 Z2338 45),Z6388,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3395,Z7307,Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3465,(R (R Z7409 u16 16) u80 80),(R u65 Z28 65)⟩,⟨(R u88 Z1021 88),Z4506,(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5459,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2469,Z6528,Z2469,Z2469⟩⟩,⟨⟨(R u65 Z239 65),Z3718,Z7490,(R u65 Z239 65)⟩,⟨(R u88 Z1229 88),Z5064,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨Z1860,Z5619,Z1860,Z1860⟩,⟨(R u113 Z2613 113),Z6757,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z4143,Z7743,(R (R Z508 u76 76) u106 106)⟩,⟨Z1393,Z5181,Z1393,Z1393⟩,⟨(R u8 Z2043 8),(R (R Z5970 u16 16) u80 80),(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨(R u120 Z2874 120),Z6869,(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨(R Z773 u80 80),Z4294,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1493 93),Z5329,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u60 (R u12 Z2252 12) 60),(R (R Z6236 u16 16) u80 80),(R u60 (R u12 Z2252 12) 60),(R u60 (R u12 Z2252 12) 60)⟩,⟨(R u60 Z3066 60),Z7101,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3538,(R (R Z7438 u16 16) u80 80),(R u65 Z63 65)⟩,⟨(R u29 Z1057 29),Z4534,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u39 Z1770 39),Z5501,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2509 113),Z6588,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R Z295 u72 72),Z3763,Z7546,(R Z295 u72 72)⟩,⟨(R u93 Z1286 93),Z5089,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1936,Z5666,Z1936,Z1936⟩,⟨(R Z2678 u124 124),(R (R Z6787 u16 16) u80 80),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z557,Z4170,Z7784,Z557⟩,⟨Z1412,(R Z5215 u106 106),Z1412,Z1412⟩,⟨Z2150,Z6032,Z2150,Z2150⟩,⟨(R Z2916 u61 61),(R (R Z6933 u16 16) u80 80),(R Z2916 u61 61),(R Z2916 u61 61)⟩⟩,⟨⟨Z906,(R Z4344 u106 106),Z906,Z906⟩,⟨(R u29 Z1510 29),Z5354,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2299 45),(R (R Z6310 u16 16) u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3202,(R (R Z7193 u16 16) u80 80),Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3616,(R (R Z7454 u16 16) u80 80),(R u1 Z104 1)⟩,⟨(R Z1121 u24 24),Z4583,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1824,(R Z5535 u106 106),Z1824,Z1824⟩,⟨(R u49 Z2526 49),(R Z6652 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z343,Z3854,Z7612,Z343⟩,⟨Z1342,Z5110,Z1342,Z1342⟩,⟨Z1962,(R Z5718 u106 106),Z1962,Z1962⟩,⟨(R Z2756 u56 56),Z6812,(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨(R u12 Z585 12),Z4211,(R Z7841 u64 64),(R u12 Z585 12)⟩,⟨(R u60 (R u12 Z1429 12) 60),Z5242,(R u60 (R u12 Z1429 12) 60),(R u60 (R u12 Z1429 12) 60)⟩,⟨(R Z2210 u47 47),Z6088,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z2979,Z6984,Z2979,Z2979⟩⟩,⟨⟨Z959,Z4383,Z959,Z959⟩,⟨(R u29 Z1565 29),Z5388,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2325 109),(R (R Z6341 u16 16) u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R (R Z3313 u124 124) u127 127),Z7265,(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z158 8) 12),Z3671,(R (R Z7470 u16 16) u80 80),(R u12 (R u8 Z158 8) 12)⟩,⟨(R Z1169 u24 24),(R Z4666 u106 106),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1840,Z5579,Z1840,Z1840⟩,⟨(R u113 Z2558 113),Z6720,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z406,Z3881,Z7708,Z406⟩,⟨Z1360,Z5142,Z1360,Z1360⟩,⟨(R u39 Z1983 39),(R Z5796 u106 106),(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨Z2779,Z6846,Z2779,Z2779⟩⟩,⟨⟨(R Z695 u16 16),Z4247,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1469 29),(R Z5270 u106 106),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2232,Z6160,Z2232,Z2232⟩,⟨(R u63 Z3016 63),(R (R Z7068 u16 16) u80 80),(R u63 Z3016 63),(R u63 Z3016 63)⟩⟩,⟨⟨Z991,(R Z4443 u106 106),Z991,Z991⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5433,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u109 Z2359 109),Z6416,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3432,Z7323,Z3432,Z3432⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3439,Z7351,(R u1 Z11 1)⟩,⟨Z999,Z4463,Z999,Z999⟩,⟨(R u88 Z1643 88),Z5441,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u109 Z2409 109),Z6440,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R (R Z188 u72 72) u76 76),Z3680,(R (R Z7476 u16 16) u80 80),(R (R Z188 u72 72) u76 76)⟩,⟨(R u88 Z1177 88),Z4686,(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z1848,Z5596,Z1848,Z1848⟩,⟨(R u49 Z2579 49),Z6734,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3886,Z7715,(R u65 Z447 65)⟩,⟨Z1375,Z5151,Z1375,Z1375⟩,⟨(R (R u39 Z1998 39) u47 47),Z5809,(R (R u39 Z1998 39) u47 47),(R (R u39 Z1998 39) u47 47)⟩,⟨(R u63 Z2802 63),Z6853,(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨(R Z719 u80 80),Z4262,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1475 29),Z5280,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2238,Z6184,Z2238,Z2238⟩,⟨(R (R Z3047 u124 124) u127 127),(R (R Z7074 u16 16) u80 80),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3498,(R (R Z7416 u16 16) u80 80),(R u65 Z34 65)⟩,⟨(R u88 Z1028 88),Z4516,(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z1733,Z5468,Z1733,Z1733⟩,⟨Z2482,Z6544,Z2482,Z2482⟩⟩,⟨⟨(R u8 Z262 8),Z3735,Z7513,(R u8 Z262 8)⟩,⟨(R u88 Z1238 88),Z5073,(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨Z1865,Z5638,Z1865,Z1865⟩,⟨Z2626,Z6769,Z2626,Z2626⟩⟩,⟨⟨(R u12 Z517 12),Z4152,Z7754,(R u12 Z517 12)⟩,⟨Z1401,Z5199,Z1401,Z1401⟩,⟨(R u120 Z2070 120),Z5992,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u120 (R u88 Z2879 88) 120),Z6881,(R u120 (R u88 Z2879 88) 120),(R u120 (R u88 Z2879 88) 120)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4314,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1499 93),Z5338,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u60 (R u12 Z2258 12) 60),Z6280,(R u60 (R u12 Z2258 12) 60),(R u60 (R u12 Z2258 12) 60)⟩,⟨(R (R u60 Z3077 60) u64 64),Z7130,(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3564,(R (R (R Z7443 u16 16) u64 64) u80 80),(R u65 Z68 65)⟩,⟨(R u93 Z1083 93),Z4548,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1812 u103 103),Z5515,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2514 113),Z6612,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z300,Z3773,(R Z7556 u64 64),Z300⟩,⟨Z1304,(R Z5095 u106 106),Z1304,Z1304⟩,⟨Z1945,Z5675,Z1945,Z1945⟩,⟨(R u113 Z2714 113),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z562 u76 76),Z4184,(R Z7802 u64 64),(R Z562 u76 76)⟩,⟨Z1418,Z5224,Z1418,Z1418⟩,⟨Z2158,Z6052,Z2158,Z2158⟩,⟨(R u113 Z2934 113),(R (R Z6939 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z926,Z4351,Z926,Z926⟩,⟨(R u93 Z1532 93),(R Z5366 u106 106),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2314 109),(R (R Z6318 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3209,(R (R Z7198 u16 16) u80 80),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3632,(R (R Z7459 u16 16) u80 80),(R u65 Z125 65)⟩,⟨(R u88 Z1132 88),Z4599,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1829,Z5546,Z1829,Z1829⟩,⟨(R u49 Z2531 49),(R Z6672 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3864,Z7691,(R (R Z351 u72 72) u103 103)⟩,⟨Z1347,(R Z5120 u106 106),Z1347,Z1347⟩,⟨Z1969,(R Z5733 u106 106),Z1969,Z1969⟩,⟨(R u120 Z2763 120),Z6831,(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),Z4218,(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨Z1440,(R Z5251 u106 106),Z1440,Z1440⟩,⟨Z2217,(R (R Z6110 u16 16) u80 80),Z2217,Z2217⟩,⟨(R (R Z2996 u106 106) u124 124),(R Z7015 u64 64),(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨Z969,Z4403,Z969,Z969⟩,⟨(R u93 Z1580 93),Z5410,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2331 45),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3335,(R (R Z7298 u16 16) u80 80),Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3455,(R (R Z7402 u16 16) u80 80),(R u65 Z21 65)⟩,⟨Z1009,(R Z4487 u106 106),Z1009,Z1009⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5447 u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2456 u47 47) u64 64),Z6500,(R (R Z2456 u47 47) u64 64),(R (R Z2456 u47 47) u64 64)⟩⟩,⟨⟨(R (R Z192 u72 72) u76 76),Z3707,(R (R Z7481 u16 16) u80 80),(R (R Z192 u72 72) u76 76)⟩,⟨(R u88 Z1181 88),Z4703,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1853,Z5602,Z1853,Z1853⟩,⟨(R u49 Z2590 49),Z6741,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u12 Z472 12),Z4128,(R Z7732 u64 64),(R u12 Z472 12)⟩,⟨Z1382,Z5159,Z1382,Z1382⟩,⟨Z2030,Z5855,Z2030,Z2030⟩,⟨(R u120 Z2817 120),Z6857,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z724,Z4274,Z724,Z724⟩,⟨(R u93 Z1485 93),(R Z5296 u106 106),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2243,Z6208,Z2243,Z2243⟩,⟨(R Z3051 u127 127),(R (R Z7078 u16 16) u80 80),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3512,(R (R Z7420 u16 16) u80 80),(R u1 Z39 1)⟩,⟨(R u88 Z1032 88),(R Z4526 u106 106),(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨Z1751,Z5476,Z1751,Z1751⟩,⟨(R Z2486 u80 80),Z6560,(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨Z282,Z3741,Z7525,Z282⟩,⟨(R u88 (R Z1248 u72 72) 88),Z5078,(R u88 (R Z1248 u72 72) 88),(R u88 (R Z1248 u72 72) 88)⟩,⟨Z1869,Z5654,Z1869,Z1869⟩,⟨(R u60 Z2648 60),(R (R Z6779 u16 16) u80 80),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z531,(R Z4162 u106 106),Z7769,Z531⟩,⟨Z1405,Z5206,Z1405,Z1405⟩,⟨(R u45 Z2089 45),Z6008,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R u120 Z2883 120),Z6890,(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4328,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1503 29),Z5343,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u60 (R u12 Z2262 12) 60),(R (R Z6296 u16 16) u80 80),(R u60 (R u12 Z2262 12) 60),(R u60 (R u12 Z2262 12) 60)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7151 u64 64),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨Z88,Z3589,(R (R Z7447 u16 16) u80 80),Z88⟩,⟨Z1102,(R Z4563 u106 106),Z1102,Z1102⟩,⟨(R Z1817 u103 103),Z5522,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2518 113),(R Z6626 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u39 (R u8 Z307 8) 39),Z3795,Z7582,(R u39 (R u8 Z307 8) 39)⟩,⟨Z1327,Z5102,Z1327,Z1327⟩,⟨Z1950,Z5696,Z1950,Z1950⟩,⟨Z2731,Z6799,Z2731,Z2731⟩⟩,⟨⟨(R u12 Z569 12),Z4198,Z7809,(R u12 Z569 12)⟩,⟨(R u60 Z1422 60),Z5229,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨Z2189,Z6068,Z2189,Z2189⟩,⟨(R u60 Z2949 60),(R (R Z6943 u16 16) u80 80),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨Z933,Z4364,Z933,Z933⟩,⟨(R u93 Z1536 93),Z5373,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2318 109),(R (R Z6324 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),Z7240,(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3642,(R (R Z7463 u16 16) u80 80),(R u65 Z129 65)⟩,⟨(R u88 Z1137 88),Z4616,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1833,Z5554,Z1833,Z1833⟩,⟨(R u113 Z2551 113),Z6692,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u8 Z360 8),Z3874,Z7697,(R u8 Z360 8)⟩,⟨Z1353,Z5128,Z1353,Z1353⟩,⟨Z1973,Z5745,Z1973,Z1973⟩,⟨(R u120 Z2771 120),Z6835,(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4228 u106 106),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R Z1460 u76 76),Z5258,(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨Z2222,Z6132,Z2222,Z2222⟩,⟨(R u63 (R u60 Z3000 60) 63),(R Z7033 u64 64),(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨Z982,Z4422,Z982,Z982⟩,⟨(R u93 Z1591 93),Z5421,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u45 Z2335 45),Z6368,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3392,(R (R Z7304 u16 16) u80 80),Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3462,(R (R Z7406 u16 16) u80 80),(R u65 Z25 65)⟩,⟨Z1017,Z4494,Z1017,Z1017⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5455,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R (R Z2460 u16 16) u47 47) u64 64),Z6516,(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R (R Z2460 u16 16) u47 47) u64 64)⟩⟩,⟨⟨(R u65 Z227 65),Z3713,(R (R Z7486 u16 16) u80 80),(R u65 Z227 65)⟩,⟨Z1186,Z5060,Z1186,Z1186⟩,⟨Z1857,Z5612,Z1857,Z1857⟩,⟨(R u113 Z2604 113),Z6748,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z502,Z4134,(R Z7740 u64 64),Z502⟩,⟨Z1390,(R Z5173 u106 106),Z1390,Z1390⟩,⟨(R u39 Z2035 39),Z5960,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R u120 (R u88 Z2870 88) 120),(R Z6862 u64 64),(R u120 (R u88 Z2870 88) 120),(R u120 (R u88 Z2870 88) 120)⟩⟩,⟨⟨(R Z750 u47 47),(R Z4286 u106 106),(R Z750 u47 47),(R Z750 u47 47)⟩,⟨(R u93 Z1489 93),Z5318,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u60 Z2248 60),Z6224,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R u60 Z3060 60),Z7082,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3531,(R (R Z7435 u16 16) u80 80),(R u1 Z44 1)⟩,⟨Z1039,Z4531,Z1039,Z1039⟩,⟨(R Z1762 u106 106),(R Z5492 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2506 113),Z6576,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z292,Z3760,Z7535,Z292⟩,⟨(R u29 Z1266 29),Z5083,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u109 Z1906 109),Z5661,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u120 Z2666 120),(R (R Z6784 u16 16) u80 80),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨Z554,Z4167,(R Z7775 u64 64),Z554⟩,⟨Z1409,Z5211,Z1409,Z1409⟩,⟨(R u109 Z2128 109),Z6024,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u120 Z2887 120),(R Z6916 u64 64),(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨Z895,Z4336,Z895,Z895⟩,⟨(R u29 Z1507 29),Z5350,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R (R (R Z2292 u76 76) u106 106) u124 124),(R (R Z6306 u16 16) u80 80),(R (R (R Z2292 u76 76) u106 106) u124 124),(R (R (R Z2292 u76 76) u106 106) u124 124)⟩,⟨(R (R Z3182 u61 61) u64 64),(R (R Z7188 u16 16) u80 80),(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3613,(R (R Z7451 u16 16) u80 80),(R u1 Z100 1)⟩,⟨(R Z1116 u24 24),Z4568,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1821,Z5530,Z1821,Z1821⟩,⟨(R u49 Z2523 49),Z6640,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u39 Z315 39),Z3816,Z7599,(R u39 Z315 39)⟩,⟨Z1335,Z5106,Z1335,Z1335⟩,⟨Z1957,Z5711,Z1957,Z1957⟩,⟨Z2753,Z6809,Z2753,Z2753⟩⟩,⟨⟨(R u12 Z579 12),Z4206,(R Z7822 u64 64),(R u12 Z579 12)⟩,⟨(R u60 Z1426 60),Z5237,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2199,Z6076,Z2199,Z2199⟩,⟨(R u60 Z2959 60),(R Z6958 u64 64),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z943,Z4378,Z943,Z943⟩,⟨(R u29 Z1556 29),(R Z5383 u106 106),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2322 109),(R (R Z6336 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u120 Z3305 120),Z7249,(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z146 8) 12),Z3652,(R (R (R Z7467 u16 16) u64 64) u80 80),(R u12 (R u8 Z146 8) 12)⟩,⟨Z1148,(R Z4654 u106 106),Z1148,Z1148⟩,⟨Z1837,(R Z5570 u106 106),Z1837,Z1837⟩,⟨(R u113 Z2555 113),(R Z6708 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u24 24),Z3878,(R Z7704 u64 64),(R (R (R u8 Z377 8) u16 16) u24 24)⟩,⟨Z1357,Z5138,Z1357,Z1357⟩,⟨(R u39 Z1978 39),(R Z5769 u106 106),(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨(R u120 Z2775 120),Z6840,(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨(R Z692 u16 16),Z4235,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R (R Z1464 u76 76) u124 124),Z5263,(R (R Z1464 u76 76) u124 124),(R (R Z1464 u76 76) u124 124)⟩,⟨Z2229,Z6152,Z2229,Z2229⟩,⟨(R u60 Z3009 60),Z7057,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z986,Z4431,Z986,Z986⟩,⟨(R (R Z1627 u16 16) u24 24),Z5426,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u45 Z2339 45),Z6396,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3397,Z7309,Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3467,(R (R (R Z7410 u16 16) u64 64) u80 80),(R u65 Z29 65)⟩,⟨(R u88 Z1022 88),Z4507,(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z1712,Z5462,Z1712,Z1712⟩,⟨Z2472,(R Z6532 u64 64),Z2472,Z2472⟩⟩,⟨⟨Z244,Z3719,Z7492,Z244⟩,⟨(R u120 (R u88 Z1231 88) 120),(R Z5066 u106 106),(R u120 (R u88 Z1231 88) 120),(R u120 (R u88 Z1231 88) 120)⟩,⟨Z1861,Z5620,Z1861,Z1861⟩,⟨(R u113 Z2614 113),(R Z6763 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4146,(R Z7747 u64 64),(R (R Z509 u76 76) u106 106)⟩,⟨Z1394,Z5185,Z1394,Z1394⟩,⟨(R u8 Z2045 8),(R (R Z5972 u16 16) u80 80),(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨(R u120 (R u88 Z2875 88) 120),Z6870,(R u120 (R u88 Z2875 88) 120),(R u120 (R u88 Z2875 88) 120)⟩⟩,⟨⟨(R Z774 u80 80),Z4295,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1495 93),Z5330,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u60 Z2254 60),Z6244,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R u60 Z3067 60),Z7119,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3540,(R (R Z7439 u16 16) u80 80),(R u65 Z64 65)⟩,⟨(R u93 Z1070 93),Z4535,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1789,Z5510,Z1789,Z1789⟩,⟨(R u113 Z2510 113),Z6592,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R Z296 u72 72),Z3764,Z7548,(R Z296 u72 72)⟩,⟨(R u93 Z1287 93),Z5090,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1937,Z5667,Z1937,Z1937⟩,⟨(R u49 Z2682 49),(R (R Z6788 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z558,Z4171,(R Z7786 u64 64),Z558⟩,⟨Z1413,Z5216,Z1413,Z1413⟩,⟨Z2151,Z6033,Z2151,Z2151⟩,⟨(R u113 Z2921 113),(R (R Z6935 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z907,Z4345,Z907,Z907⟩,⟨(R u93 Z1527 93),Z5357,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2301 45),(R (R Z6312 u16 16) u80 80),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3205,(R (R Z7194 u16 16) u80 80),Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3617,(R (R Z7455 u16 16) u80 80),(R u65 Z115 65)⟩,⟨(R u88 Z1122 88),Z4584,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1825,Z5536,Z1825,Z1825⟩,⟨(R u49 Z2527 49),Z6656,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R Z347 u72 72),Z3858,Z7618,(R Z347 u72 72)⟩,⟨Z1343,Z5113,Z1343,Z1343⟩,⟨Z1963,Z5719,Z1963,Z1963⟩,⟨(R Z2757 u56 56),Z6813,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z4212,(R Z7842 u64 64),(R (R u12 Z586 12) u16 16)⟩,⟨(R u12 Z1430 12),Z5245,(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨(R Z2211 u47 47),Z6092,(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨Z2990,(R Z6991 u64 64),Z2990,Z2990⟩⟩,⟨⟨Z960,Z4386,Z960,Z960⟩,⟨(R u63 (R u29 Z1566 29) 63),(R Z5398 u106 106),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u109 Z2326 109),(R (R Z6342 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3318,Z7266,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z159 8) 12),Z3672,(R (R Z7471 u16 16) u80 80),(R u12 (R u8 Z159 8) 12)⟩,⟨(R Z1171 u24 24),(R Z4667 u106 106),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1842,Z5587,Z1842,Z1842⟩,⟨Z2575,Z6723,Z2575,Z2575⟩⟩,⟨⟨(R u65 Z434 65),Z3882,Z7709,(R u65 Z434 65)⟩,⟨Z1362,Z5143,Z1362,Z1362⟩,⟨(R u39 Z1984 39),(R Z5797 u106 106),(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨Z2780,(R Z6847 u64 64),Z2780,Z2780⟩⟩,⟨⟨Z696,Z4248,Z696,Z696⟩,⟨(R u29 Z1470 29),Z5272,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2234,Z6164,Z2234,Z2234⟩,⟨(R u63 Z3018 63),(R (R Z7069 u16 16) u80 80),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨Z992,Z4450,Z992,Z992⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z5434,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u109 Z2363 109),Z6424,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3433,Z7326,Z3433,Z3433⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3451,(R Z7376 u64 64),(R u1 Z18 1)⟩,⟨Z1003,Z4470,Z1003,Z1003⟩,⟨Z1645,Z5443,Z1645,Z1645⟩,⟨(R u109 Z2412 109),Z6444,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3682,(R (R Z7477 u16 16) u80 80),(R (R Z189 u72 72) u76 76)⟩,⟨(R u88 Z1178 88),Z4687,(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨Z1849,Z5598,Z1849,Z1849⟩,⟨(R u49 Z2586 49),Z6735,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z455,Z4122,Z7716,Z455⟩,⟨Z1378,Z5152,Z1378,Z1378⟩,⟨(R (R u39 Z1999 39) u47 47),(R Z5838 u106 106),(R (R u39 Z1999 39) u47 47),(R (R u39 Z1999 39) u47 47)⟩,⟨(R u63 (R u39 Z2804 39) 63),Z6854,(R u63 (R u39 Z2804 39) 63),(R u63 (R u39 Z2804 39) 63)⟩⟩,⟨⟨(R Z720 u80 80),Z4266,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1477 29),Z5283,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2239,Z6192,Z2239,Z2239⟩,⟨(R (R Z3048 u124 124) u127 127),(R (R Z7075 u16 16) u80 80),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨Z35,Z3500,(R (R Z7417 u16 16) u80 80),Z35⟩,⟨Z1029,Z4518,Z1029,Z1029⟩,⟨Z1735,Z5471,Z1735,Z1735⟩,⟨(R Z2483 u80 80),Z6548,(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨(R u8 Z263 8),Z3737,Z7515,(R u8 Z263 8)⟩,⟨(R u120 (R u88 Z1240 88) 120),Z5074,(R u120 (R u88 Z1240 88) 120),(R u120 (R u88 Z1240 88) 120)⟩,⟨Z1866,Z5641,Z1866,Z1866⟩,⟨Z2628,Z6770,Z2628,Z2628⟩⟩,⟨⟨(R u12 Z518 12),Z4154,(R Z7758 u64 64),(R u12 Z518 12)⟩,⟨Z1402,(R Z5201 u106 106),Z1402,Z1402⟩,⟨(R u120 Z2073 120),Z5996,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u120 Z2880 120),(R Z6882 u64 64),(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4318,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1500,Z5340,Z1500,Z1500⟩,⟨(R u60 Z2259 60),Z6284,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R (R u60 Z3078 60) u64 64),Z7137,(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3566,(R (R Z7444 u16 16) u80 80),(R u65 Z69 65)⟩,⟨Z1091,Z4555,Z1091,Z1091⟩,⟨(R Z1813 u103 103),Z5516,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2515 113),Z6616,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u8 Z303 8),Z3774,Z7562,(R u8 Z303 8)⟩,⟨Z1307,Z5096,Z1307,Z1307⟩,⟨Z1946,(R Z5688 u106 106),Z1946,Z1946⟩,⟨(R u113 Z2719 113),Z6793,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z563 u76 76),Z4190,Z7803,(R Z563 u76 76)⟩,⟨(R u12 Z1419 12),Z5225,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨Z2159,Z6060,Z2159,Z2159⟩,⟨Z2942,(R (R Z6940 u16 16) u80 80),Z2942,Z2942⟩⟩,⟨⟨Z930,Z4352,Z930,Z930⟩,⟨(R u93 Z1533 93),Z5367,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2315 109),(R (R Z6320 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u63 Z3229 63),(R (R Z7199 u16 16) u80 80),(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3633,(R (R (R Z7460 u16 16) u64 64) u80 80),(R u65 Z126 65)⟩,⟨(R u88 Z1133 88),Z4602,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1830,Z5549,Z1830,Z1830⟩,⟨(R u49 Z2532 49),Z6676,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z352 u103 103),Z3866,Z7692,(R Z352 u103 103)⟩,⟨Z1348,Z5122,Z1348,Z1348⟩,⟨Z1970,(R Z5736 u106 106),Z1970,Z1970⟩,⟨(R u120 Z2764 120),Z6832,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4219,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1441,Z5252,Z1441,Z1441⟩,⟨Z2218,(R (R Z6112 u16 16) u80 80),Z2218,Z2218⟩,⟨(R Z2997 u106 106),Z7020,(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨Z970,Z4404,Z970,Z970⟩,⟨(R u93 Z1581 93),Z5418,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2332 45),Z6352,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3337,(R (R Z7300 u16 16) u80 80),Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3456,(R (R Z7403 u16 16) u80 80),(R u65 Z22 65)⟩,⟨(R Z1010 u24 24),Z4490,(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5449,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2457 u16 16) u47 47),Z6504,(R (R Z2457 u16 16) u47 47),(R (R Z2457 u16 16) u47 47)⟩⟩,⟨⟨(R (R Z193 u72 72) u76 76),Z3708,(R (R (R Z7482 u16 16) u64 64) u80 80),(R (R Z193 u72 72) u76 76)⟩,⟨(R u88 Z1182 88),Z4704,(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨Z1854,Z5603,Z1854,Z1854⟩,⟨(R u49 Z2591 49),Z6742,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u12 Z475 12),Z4130,Z7733,(R u12 Z475 12)⟩,⟨Z1383,Z5160,Z1383,Z1383⟩,⟨(R u39 Z2031 39),Z5874,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R u120 Z2820 120),Z6858,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R (R Z746 u16 16) u47 47),Z4276,(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,⟨(R u93 Z1486 93),Z5301,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2244,Z6212,Z2244,Z2244⟩,⟨(R u60 Z3054 60),(R (R Z7079 u16 16) u80 80),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3527,(R (R Z7421 u16 16) u80 80),(R u1 Z41 1)⟩,⟨(R u88 Z1033 88),(R Z4527 u106 106),(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨(R Z1759 u106 106),Z5479,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R Z2487 u80 80),Z6564,(R Z2487 u80 80),(R Z2487 u80 80)⟩⟩,⟨⟨Z283,Z3756,Z7529,Z283⟩,⟨Z1254,Z5079,Z1254,Z1254⟩,⟨Z1870,(R Z5656 u106 106),Z1870,Z1870⟩,⟨(R Z2651 u56 56),(R (R Z6780 u16 16) u80 80),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z538,(R Z4163 u106 106),Z7770,Z538⟩,⟨Z1406,Z5208,Z1406,Z1406⟩,⟨(R u45 Z2096 45),Z6012,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R u120 (R u88 Z2884 88) 120),(R Z6900 u64 64),(R u120 (R u88 Z2884 88) 120),(R u120 (R u88 Z2884 88) 120)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4331,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1504 29),(R Z5345 u106 106),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2273,(R (R Z6298 u16 16) u80 80),Z2273,Z2273⟩,⟨Z3158,(R (R Z7173 u16 16) u80 80),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3591,(R (R Z7448 u16 16) u80 80),(R u1 Z90 1)⟩,⟨Z1112,(R Z4564 u106 106),Z1112,Z1112⟩,⟨Z1818,Z5523,Z1818,Z1818⟩,⟨(R u113 Z2519 113),(R Z6628 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u8 Z308 8),Z3810,Z7583,(R u8 Z308 8)⟩,⟨Z1328,Z5103,Z1328,Z1328⟩,⟨Z1951,Z5700,Z1951,Z1951⟩,⟨Z2734,Z6800,Z2734,Z2734⟩⟩,⟨⟨(R u12 Z573 12),Z4199,(R Z7814 u64 64),(R u12 Z573 12)⟩,⟨(R u60 (R u12 Z1423 12) 60),Z5230,(R u60 (R u12 Z1423 12) 60),(R u60 (R u12 Z1423 12) 60)⟩,⟨Z2191,Z6070,Z2191,Z2191⟩,⟨Z2956,(R (R Z6944 u16 16) u80 80),Z2956,Z2956⟩⟩,⟨⟨Z934,Z4370,Z934,Z934⟩,⟨Z1553,(R Z5375 u106 106),Z1553,Z1553⟩,⟨(R u109 Z2319 109),(R (R Z6328 u16 16) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),Z7241,(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3644,(R (R Z7464 u16 16) u80 80),(R u65 Z130 65)⟩,⟨Z1138,(R Z4650 u106 106),Z1138,Z1138⟩,⟨Z1834,Z5557,Z1834,Z1834⟩,⟨(R u113 Z2552 113),Z6696,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u8 Z366 8),Z3875,Z7699,(R u8 Z366 8)⟩,⟨Z1354,(R Z5131 u106 106),Z1354,Z1354⟩,⟨Z1974,(R Z5754 u106 106),Z1974,Z1974⟩,⟨(R u120 Z2772 120),Z6837,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4230,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R Z1461 u124 124),Z5259,(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨Z2223,Z6136,Z2223,Z2223⟩,⟨(R u63 (R u60 Z3004 60) 63),(R (R Z7038 u16 16) u80 80),(R u63 (R u60 Z3004 60) 63),(R u63 (R u60 Z3004 60) 63)⟩⟩,⟨⟨Z983,Z4426,Z983,Z983⟩,⟨(R u93 Z1593 93),Z5422,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u45 Z2336 45),Z6380,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3393,(R (R Z7305 u16 16) u80 80),Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3463,(R (R Z7407 u16 16) u80 80),(R u65 Z26 65)⟩,⟨Z1018,Z4495,Z1018,Z1018⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5457 u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2466,Z6520,Z2466,Z2466⟩⟩,⟨⟨(R u65 Z232 65),Z3715,(R (R (R Z7487 u16 16) u64 64) u80 80),(R u65 Z232 65)⟩,⟨Z1200,Z5062,Z1200,Z1200⟩,⟨Z1858,Z5615,Z1858,Z1858⟩,⟨(R u113 Z2605 113),(R (R Z6749 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z506 u76 76),Z4138,Z7741,(R Z506 u76 76)⟩,⟨Z1391,(R Z5176 u106 106),Z1391,Z1391⟩,⟨(R u39 (R u8 Z2037 8) 39),Z5964,(R u39 (R u8 Z2037 8) 39),(R u39 (R u8 Z2037 8) 39)⟩,⟨(R u120 Z2871 120),Z6863,(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨(R Z771 u80 80),(R Z4287 u106 106),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1490 93),Z5322,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u12 Z2249 12),(R Z6232 u64 64),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R u60 Z3061 60),Z7084,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3533,(R (R Z7436 u16 16) u80 80),(R u1 Z45 1)⟩,⟨Z1042,Z4532,Z1042,Z1042⟩,⟨(R Z1763 u106 106),Z5494,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2507 113),Z6580,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z293,Z3761,Z7536,Z293⟩,⟨(R u29 Z1267 29),Z5086,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R Z1920 u103 103),Z5663,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u120 Z2667 120),(R (R Z6785 u16 16) u80 80),(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨Z555,Z4168,Z7776,Z555⟩,⟨Z1410,Z5212,Z1410,Z1410⟩,⟨(R Z2133 u106 106),(R Z6026 u64 64),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u49 Z2895 49),(R (R Z6917 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z901,(R Z4342 u106 106),Z901,Z901⟩,⟨(R u29 Z1508 29),Z5352,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R (R (R Z2294 u76 76) u106 106) u124 124),(R (R Z6308 u16 16) u80 80),(R (R (R Z2294 u76 76) u106 106) u124 124),(R (R (R Z2294 u76 76) u106 106) u124 124)⟩,⟨(R Z3183 u61 61),(R (R Z7191 u16 16) u80 80),(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3614,(R (R (R Z7452 u16 16) u64 64) u80 80),(R u1 Z102 1)⟩,⟨(R Z1118 u24 24),Z4572,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1822,Z5532,Z1822,Z1822⟩,⟨(R u49 Z2524 49),Z6644,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u39 Z320 39),Z3830,Z7606,(R u39 Z320 39)⟩,⟨Z1336,(R Z5108 u106 106),Z1336,Z1336⟩,⟨Z1960,Z5712,Z1960,Z1960⟩,⟨Z2754,Z6810,Z2754,Z2754⟩⟩,⟨⟨(R u12 Z580 12),Z4207,(R Z7831 u64 64),(R u12 Z580 12)⟩,⟨(R u12 Z1427 12),Z5238,(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨Z2203,Z6080,Z2203,Z2203⟩,⟨(R u60 Z2962 60),Z6963,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z954,Z4379,Z954,Z954⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5384,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u109 Z2323 109),(R (R Z6338 u16 16) u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3306,Z7251,Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z152 8) 12),Z3653,(R (R Z7468 u16 16) u80 80),(R u12 (R u8 Z152 8) 12)⟩,⟨Z1161,(R Z4655 u106 106),Z1161,Z1161⟩,⟨Z1838,Z5572,Z1838,Z1838⟩,⟨(R u113 Z2556 113),(R Z6712 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u24 24),Z3879,Z7706,(R (R (R u8 Z378 8) u16 16) u24 24)⟩,⟨Z1358,Z5139,Z1358,Z1358⟩,⟨(R u39 Z1980 39),(R Z5772 u106 106),(R u39 Z1980 39),(R u39 Z1980 39)⟩,⟨(R u120 Z2776 120),Z6841,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R Z693 u16 16),Z4236,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R (R Z1465 u76 76) u124 124),Z5266,(R (R Z1465 u76 76) u124 124),(R (R Z1465 u76 76) u124 124)⟩,⟨Z2230,Z6154,Z2230,Z2230⟩,⟨(R u63 Z3011 63),Z7060,(R u63 Z3011 63),(R u63 Z3011 63)⟩⟩,⟨⟨Z988,Z4434,Z988,Z988⟩,⟨(R (R Z1628 u24 24) u64 64),Z5429,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u109 Z2357 109),Z6408,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3399,Z7314,Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3488,(R (R Z7412 u16 16) u80 80),(R u65 Z30 65)⟩,⟨Z1023,Z4508,Z1023,Z1023⟩,⟨Z1723,Z5464,Z1723,Z1723⟩,⟨Z2473,Z6536,Z2473,Z2473⟩⟩,⟨⟨Z247,Z3721,Z7494,Z247⟩,⟨(R u88 Z1232 88),Z5067,(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨Z1862,Z5623,Z1862,Z1862⟩,⟨(R u113 Z2615 113),(R (R Z6764 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z4147,Z7748,(R (R Z511 u76 76) u106 106)⟩,⟨Z1395,Z5194,Z1395,Z1395⟩,⟨(R u8 Z2048 8),Z5976,(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨(R u120 (R u88 Z2876 88) 120),Z6871,(R u120 (R u88 Z2876 88) 120),(R u120 (R u88 Z2876 88) 120)⟩⟩,⟨⟨Z776,Z4296,Z776,Z776⟩,⟨(R u93 Z1496 93),Z5331,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u12 Z2255 12),Z6252,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R u60 Z3068 60),Z7120,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3542,(R (R Z7440 u16 16) u80 80),(R u65 Z65 65)⟩,⟨(R u93 Z1076 93),Z4536,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1799,Z5511,Z1799,Z1799⟩,⟨(R u113 Z2511 113),(R Z6600 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R Z297 u72 72),Z3765,Z7550,(R Z297 u72 72)⟩,⟨(R u93 Z1292 93),Z5091,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1940,Z5670,Z1940,Z1940⟩,⟨(R u49 Z2694 49),(R (R Z6789 u16 16) u80 80),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R Z559 u76 76),Z4172,(R Z7795 u64 64),(R Z559 u76 76)⟩,⟨Z1414,Z5217,Z1414,Z1414⟩,⟨Z2152,Z6036,Z2152,Z2152⟩,⟨(R u113 Z2927 113),(R (R Z6936 u16 16) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z908,Z4346,Z908,Z908⟩,⟨(R u93 Z1529 93),Z5358,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2306 45),(R (R Z6313 u16 16) u80 80),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3206,(R (R Z7195 u16 16) u80 80),Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3618,(R (R Z7456 u16 16) u80 80),(R u65 Z116 65)⟩,⟨(R u88 Z1124 88),(R Z4593 u106 106),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1826,Z5537,Z1826,Z1826⟩,⟨(R u49 Z2528 49),Z6660,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3859,Z7621,(R (R Z348 u72 72) u103 103)⟩,⟨Z1344,Z5116,Z1344,Z1344⟩,⟨Z1965,Z5720,Z1965,Z1965⟩,⟨(R Z2758 u56 56),(R Z6817 u64 64),(R Z2758 u56 56),(R Z2758 u56 56)⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z4214,(R Z7852 u64 64),(R (R u12 Z587 12) u16 16)⟩,⟨(R u60 Z1431 60),Z5247,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R Z2212 u47 47),Z6096,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R (R Z2993 u106 106) u124 124),(R Z7000 u64 64),(R (R Z2993 u106 106) u124 124),(R (R Z2993 u106 106) u124 124)⟩⟩,⟨⟨Z962,Z4387,Z962,Z962⟩,⟨(R u29 Z1567 29),(R Z5401 u106 106),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2328 109),(R (R Z6344 u16 16) u80 80),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3325,Z7269,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3674,(R (R Z7472 u16 16) u80 80),(R u12 Z161 12)⟩,⟨(R Z1172 u24 24),(R Z4668 u106 106),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1845,Z5588,Z1845,Z1845⟩,⟨(R u49 Z2576 49),(R Z6730 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3883,Z7710,(R u65 Z440 65)⟩,⟨Z1368,Z5146,Z1368,Z1368⟩,⟨(R u39 Z1987 39),(R Z5800 u106 106),(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨Z2785,Z6848,Z2785,Z2785⟩⟩,⟨⟨Z714,Z4254,Z714,Z714⟩,⟨(R u29 Z1471 29),Z5275,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2235,(R Z6168 u64 64),Z2235,Z2235⟩,⟨Z3041,(R (R Z7071 u16 16) u80 80),Z3041,Z3041⟩⟩,⟨⟨Z993,Z4451,Z993,Z993⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R Z5436 u106 106),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u109 Z2364 109),Z6428,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3434,Z7345,Z3434,Z3434⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3452,(R (R Z7398 u16 16) u80 80),(R u65 Z19 65)⟩,⟨Z1004,Z4471,Z1004,Z1004⟩,⟨(R u88 Z1650 88),Z5444,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u109 Z2421 109),(R Z6448 u64 64),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R Z190 u72 72),Z3684,(R (R (R Z7478 u16 16) u64 64) u80 80),(R Z190 u72 72)⟩,⟨(R u88 Z1179 88),Z4688,(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z1851,Z5599,Z1851,Z1851⟩,⟨(R u49 Z2588 49),Z6737,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z459,Z4123,Z7718,Z459⟩,⟨Z1380,Z5155,Z1380,Z1380⟩,⟨(R (R u39 Z2001 39) u47 47),(R Z5841 u106 106),(R (R u39 Z2001 39) u47 47),(R (R u39 Z2001 39) u47 47)⟩,⟨(R u63 Z2805 63),(R Z6855 u64 64),(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨(R Z721 u80 80),Z4270,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R (R u29 Z1483 29) u61 61),(R Z5292 u106 106),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨Z2240,Z6201,Z2240,Z2240⟩,⟨(R Z3049 u124 124),(R (R Z7076 u16 16) u80 80),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3505,(R (R Z7418 u16 16) u80 80),(R u1 Z36 1)⟩,⟨Z1030,Z4519,Z1030,Z1030⟩,⟨Z1736,(R Z5474 u106 106),Z1736,Z1736⟩,⟨(R Z2484 u80 80),Z6552,(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨Z267,Z3738,Z7516,Z267⟩,⟨(R u120 (R u88 Z1242 88) 120),Z5075,(R u120 (R u88 Z1242 88) 120),(R u120 (R u88 Z1242 88) 120)⟩,⟨Z1867,Z5645,Z1867,Z1867⟩,⟨(R u60 Z2637 60),Z6772,(R u60 Z2637 60),(R u60 Z2637 60)⟩⟩,⟨⟨(R u12 Z519 12),Z4155,(R Z7762 u64 64),(R u12 Z519 12)⟩,⟨Z1403,Z5202,Z1403,Z1403⟩,⟨Z2083,Z6000,Z2083,Z2083⟩,⟨(R u120 (R u88 Z2881 88) 120),(R Z6883 u64 64),(R u120 (R u88 Z2881 88) 120),(R u120 (R u88 Z2881 88) 120)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4322,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1501 29),Z5341,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u12 Z2260 12),Z6288,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7148,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3572,(R (R Z7445 u16 16) u80 80),(R u65 Z70 65)⟩,⟨Z1095,Z4556,Z1095,Z1095⟩,⟨(R Z1814 u103 103),Z5519,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2516 113),Z6620,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u39 (R u8 Z304 8) 39),Z3793,Z7579,(R u39 (R u8 Z304 8) 39)⟩,⟨Z1321,Z5097,Z1321,Z1321⟩,⟨Z1947,(R Z5691 u106 106),Z1947,Z1947⟩,⟨(R u113 Z2720 113),Z6795,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u12 Z567 12),Z4194,Z7805,(R u12 Z567 12)⟩,⟨(R u60 Z1420 60),Z5226,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2160,Z6062,Z2160,Z2160⟩,⟨Z2946,(R (R Z6941 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨Z931,Z4362,Z931,Z931⟩,⟨(R u93 Z1534 93),Z5368,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2316 109),(R (R Z6321 u16 16) u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),(R (R Z7200 u16 16) u80 80),(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3635,(R (R Z7461 u16 16) u80 80),(R u65 Z127 65)⟩,⟨(R u88 Z1134 88),Z4604,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1831,(R Z5552 u106 106),Z1831,Z1831⟩,⟨(R u113 Z2549 113),Z6680,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u8 Z354 8),Z3868,Z7694,(R u8 Z354 8)⟩,⟨Z1349,Z5125,Z1349,Z1349⟩,⟨Z1971,Z5738,Z1971,Z1971⟩,⟨Z2768,Z6833,Z2768,Z2768⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4226 u106 106),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1444,Z5253,Z1444,Z1444⟩,⟨Z2219,Z6120,Z2219,Z2219⟩,⟨(R (R Z2998 u106 106) u124 124),(R Z7026 u64 64),(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨Z979,Z4414,Z979,Z979⟩,⟨(R u93 Z1582 93),Z5419,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u45 Z2333 45),Z6360,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3339,(R (R Z7301 u16 16) u80 80),Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3458,(R (R Z7404 u16 16) u80 80),(R u65 Z23 65)⟩,⟨(R Z1011 u24 24),Z4491,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5452,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R (R Z2458 u16 16) u47 47) u64 64),Z6508,(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R (R Z2458 u16 16) u47 47) u64 64)⟩⟩,⟨⟨(R u65 Z221 65),Z3710,(R (R Z7484 u16 16) u80 80),(R u65 Z221 65)⟩,⟨(R u88 Z1183 88),Z5058,(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨Z1855,Z5606,Z1855,Z1855⟩,⟨(R u113 Z2602 113),Z6744,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z478,Z4131,Z7734,Z478⟩,⟨Z1388,Z5163,Z1388,Z1388⟩,⟨(R u39 Z2032 39),Z5942,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R (R Z2839 u103 103) u127 127),Z6860,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R (R Z747 u16 16) u47 47),Z4278,(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,⟨(R u93 Z1487 93),Z5305,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u60 Z2245 60),Z6216,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R u60 Z3055 60),(R (R Z7080 u16 16) u80 80),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3528,(R (R (R Z7422 u16 16) u64 64) u80 80),(R u1 Z42 1)⟩,⟨(R u88 Z1034 88),(R Z4528 u106 106),(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨(R Z1760 u106 106),(R Z5488 u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u49 Z2491 49),(R Z6568 u64 64),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z290,Z3758,Z7532,Z290⟩,⟨(R u29 Z1255 29),(R Z5081 u106 106),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u45 (R u39 Z1873 39) 45),Z5657,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u120 Z2660 120),(R (R Z6782 u16 16) u80 80),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨Z550,(R Z4164 u106 106),Z7771,Z550⟩,⟨Z1407,Z5209,Z1407,Z1407⟩,⟨(R u109 Z2121 109),Z6016,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u120 (R u88 Z2885 88) 120),(R (R Z6902 u16 16) u80 80),(R u120 (R u88 Z2885 88) 120),(R u120 (R u88 Z2885 88) 120)⟩⟩,⟨⟨Z883,Z4332,Z883,Z883⟩,⟨(R u29 Z1505 29),Z5346,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R (R Z2290 u76 76) u106 106),(R (R Z6300 u16 16) u80 80),(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨(R (R Z3179 u61 61) u64 64),Z7177,(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3594,(R (R Z7449 u16 16) u80 80),(R u1 Z91 1)⟩,⟨Z1113,Z4566,Z1113,Z1113⟩,⟨Z1819,Z5526,Z1819,Z1819⟩,⟨(R u113 Z2521 113),Z6632,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u39 (R u8 Z309 8) 39),Z3811,(R Z7587 u64 64),(R u39 (R u8 Z309 8) 39)⟩,⟨Z1330,Z5104,Z1330,Z1330⟩,⟨Z1954,Z5708,Z1954,Z1954⟩,⟨Z2743,(R Z6805 u64 64),Z2743,Z2743⟩⟩,⟨⟨(R u12 Z574 12),Z4202,(R Z7816 u64 64),(R u12 Z574 12)⟩,⟨Z1424,Z5233,Z1424,Z1424⟩,⟨Z2197,Z6072,Z2197,Z2197⟩,⟨(R u60 Z2957 60),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨Z936,Z4374,Z936,Z936⟩,⟨(R u29 Z1554 29),Z5377,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2320 109),(R (R Z6330 u16 16) u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u63 (R (R Z3237 u47 47) u61 61) 63),Z7245,(R u63 (R (R Z3237 u47 47) u61 61) 63),(R u63 (R (R Z3237 u47 47) u61 61) 63)⟩⟩⟩,⟨⟨⟨Z139,Z3649,(R (R Z7465 u16 16) u80 80),Z139⟩,⟨Z1140,(R Z4651 u106 106),Z1140,Z1140⟩,⟨Z1835,(R Z5566 u106 106),Z1835,Z1835⟩,⟨(R u113 Z2553 113),(R Z6700 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R (R (R u8 Z374 8) u16 16) u24 24),Z3876,Z7701,(R (R (R u8 Z374 8) u16 16) u24 24)⟩,⟨Z1355,Z5133,Z1355,Z1355⟩,⟨Z1975,Z5756,Z1975,Z1975⟩,⟨(R u120 Z2773 120),(R Z6838 u64 64),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4231,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R Z1462 u76 76) u124 124),(R Z5261 u106 106),(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨Z2224,Z6140,Z2224,Z2224⟩,⟨(R u63 (R u60 Z3005 60) 63),Z7047,(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨Z984,Z4428,Z984,Z984⟩,⟨(R Z1604 u127 127),(R Z5424 u106 106),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u45 Z2337 45),Z6384,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3394,(R (R (R Z7306 u16 16) u64 64) u80 80),Z3394,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3464,(R (R Z7408 u16 16) u80 80),(R u65 Z27 65)⟩,⟨(R u88 Z1020 88),Z4496,(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5458,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2467,Z6524,Z2467,Z2467⟩⟩,⟨⟨(R u65 Z233 65),Z3716,(R (R (R Z7488 u16 16) u64 64) u80 80),(R u65 Z233 65)⟩,⟨(R u88 Z1228 88),Z5063,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z1859,(R Z5618 u106 106),Z1859,Z1859⟩,⟨(R u113 Z2612 113),Z6753,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4142,Z7742,(R (R Z507 u76 76) u106 106)⟩,⟨Z1392,Z5178,Z1392,Z1392⟩,⟨(R u39 (R u8 Z2039 8) 39),Z5968,(R u39 (R u8 Z2039 8) 39),(R u39 (R u8 Z2039 8) 39)⟩,⟨(R u120 (R u88 Z2873 88) 120),(R Z6868 u64 64),(R u120 (R u88 Z2873 88) 120),(R u120 (R u88 Z2873 88) 120)⟩⟩,⟨⟨(R Z772 u80 80),(R Z4288 u106 106),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1492 93),Z5327,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u60 Z2250 60),(R (R Z6234 u16 16) u80 80),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R u60 Z3062 60),Z7089,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3536,(R (R Z7437 u16 16) u80 80),(R u65 Z62 65)⟩,⟨(R u29 Z1044 29),Z4533,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1765,Z5497,Z1765,Z1765⟩,⟨(R u113 Z2508 113),Z6584,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R Z294 u72 72),Z3762,Z7537,(R Z294 u72 72)⟩,⟨(R u93 Z1281 93),Z5088,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1924,(R Z5665 u106 106),Z1924,Z1924⟩,⟨(R u120 Z2673 120),(R (R Z6786 u16 16) u80 80),(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨Z556,Z4169,(R Z7781 u64 64),Z556⟩,⟨Z1411,Z5213,Z1411,Z1411⟩,⟨Z2145,(R Z6028 u64 64),Z2145,Z2145⟩,⟨(R u49 Z2908 49),(R (R Z6932 u16 16) u80 80),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z904,(R Z4343 u106 106),Z904,Z904⟩,⟨(R u29 Z1509 29),Z5353,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2298 45),(R (R Z6309 u16 16) u80 80),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3195,(R (R Z7192 u16 16) u80 80),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3615,(R (R Z7453 u16 16) u80 80),(R u1 Z103 1)⟩,⟨(R Z1119 u24 24),Z4582,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1823,Z5533,Z1823,Z1823⟩,⟨(R u49 Z2525 49),Z6648,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z340,Z3841,(R Z7611 u64 64),Z340⟩,⟨Z1337,Z5109,Z1337,Z1337⟩,⟨Z1961,Z5715,Z1961,Z1961⟩,⟨(R Z2755 u56 56),Z6811,(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨(R u12 Z581 12),Z4210,(R Z7832 u64 64),(R u12 Z581 12)⟩,⟨(R u60 Z1428 60),(R Z5240 u106 106),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨Z2209,Z6084,Z2209,Z2209⟩,⟨Z2965,(R Z6970 u64 64),Z2965,Z2965⟩⟩,⟨⟨Z958,Z4380,Z958,Z958⟩,⟨(R u29 Z1564 29),Z5385,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2324 109),(R (R Z6340 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u120 Z3310 120),Z7259,(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩⟩,⟨⟨⟨(R u8 Z153 8),Z3656,(R (R Z7469 u16 16) u80 80),(R u8 Z153 8)⟩,⟨Z1167,(R Z4656 u106 106),Z1167,Z1167⟩,⟨Z1839,Z5575,Z1839,Z1839⟩,⟨(R u113 Z2557 113),(R (R Z6716 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u24 24),Z3880,Z7707,(R (R (R u8 Z379 8) u16 16) u24 24)⟩,⟨Z1359,(R Z5141 u106 106),Z1359,Z1359⟩,⟨(R u39 Z1981 39),Z5774,(R u39 Z1981 39),(R u39 Z1981 39)⟩,⟨Z2777,Z6842,Z2777,Z2777⟩⟩,⟨⟨(R Z694 u16 16),Z4246,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1468 29),Z5268,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2231,Z6156,Z2231,Z2231⟩,⟨(R u63 Z3012 63),Z7062,(R u63 Z3012 63),(R u63 Z3012 63)⟩⟩,⟨⟨Z989,(R Z4442 u106 106),Z989,Z989⟩,⟨(R (R Z1629 u16 16) u64 64),Z5432,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u109 Z2358 109),Z6412,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3422,Z7321,Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3489,(R (R Z7414 u16 16) u80 80),(R u65 Z31 65)⟩,⟨(R u88 Z1026 88),Z4514,(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨Z1729,(R Z5466 u106 106),Z1729,Z1729⟩,⟨Z2475,Z6538,Z2475,Z2475⟩⟩,⟨⟨(R u8 Z259 8),Z3722,Z7495,(R u8 Z259 8)⟩,⟨(R u120 (R u88 Z1234 88) 120),Z5068,(R u120 (R u88 Z1234 88) 120),(R u120 (R u88 Z1234 88) 120)⟩,⟨Z1863,(R Z5633 u106 106),Z1863,Z1863⟩,⟨(R u113 Z2616 113),Z6766,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z512,Z4148,Z7750,Z512⟩,⟨Z1396,Z5197,Z1396,Z1396⟩,⟨Z2067,Z5980,Z2067,Z2067⟩,⟨(R u120 Z2877 120),Z6872,(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4306,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1497 93),(R Z5333 u106 106),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u60 Z2256 60),Z6260,(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨(R u60 Z3072 60),Z7124,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3543,(R (R Z7441 u16 16) u80 80),(R u65 Z66 65)⟩,⟨(R u93 Z1077 93),Z4546,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1800,Z5512,Z1800,Z1800⟩,⟨(R u113 Z2512 113),Z6604,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z298,Z3767,Z7553,Z298⟩,⟨(R u93 Z1293 93),Z5092,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1941,(R Z5673 u106 106),Z1941,Z1941⟩,⟨(R u113 Z2708 113),(R (R Z6790 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z560 u76 76),Z4182,Z7797,(R Z560 u76 76)⟩,⟨(R u12 Z1416 12),Z5220,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨Z2156,(R (R Z6042 u16 16) u80 80),Z2156,Z2156⟩,⟨(R u113 Z2928 113),(R (R Z6937 u16 16) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z920,Z4349,Z920,Z920⟩,⟨(R u93 Z1530 93),Z5363,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R (R (R u45 Z2312 45) u47 47) u61 61),(R (R Z6314 u16 16) u80 80),(R (R (R u45 Z2312 45) u47 47) u61 61),(R (R (R u45 Z2312 45) u47 47) u61 61)⟩,⟨Z3207,(R (R Z7196 u16 16) u80 80),Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3619,(R (R Z7457 u16 16) u80 80),(R u65 Z117 65)⟩,⟨(R u88 Z1125 88),(R Z4595 u106 106),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1827,Z5540,Z1827,Z1827⟩,⟨(R u49 Z2529 49),Z6664,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3860,(R Z7622 u64 64),(R (R Z349 u72 72) u103 103)⟩,⟨Z1345,Z5117,Z1345,Z1345⟩,⟨Z1966,Z5723,Z1966,Z1966⟩,⟨(R Z2760 u56 56),Z6829,(R Z2760 u56 56),(R Z2760 u56 56)⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),Z4215,(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨(R u60 (R u12 Z1432 12) 60),Z5248,(R u60 (R u12 Z1432 12) 60),(R u60 (R u12 Z1432 12) 60)⟩,⟨(R Z2214 u47 47),(R Z6098 u64 64),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R Z2994 u124 124),Z7010,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z967,Z4399,Z967,Z967⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5403,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨Z2329,(R (R (R Z6345 u16 16) u64 64) u80 80),Z2329,Z2329⟩,⟨Z3327,(R Z7271 u64 64),Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z177,Z3675,(R (R (R Z7473 u16 16) u64 64) u80 80),Z177⟩,⟨(R Z1173 u24 24),Z4675,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1846,(R Z5591 u106 106),Z1846,Z1846⟩,⟨(R u49 Z2577 49),Z6732,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u65 Z441 65),Z3884,(R Z7711 u64 64),(R u65 Z441 65)⟩,⟨Z1369,Z5148,Z1369,Z1369⟩,⟨(R u39 Z1989 39),Z5802,(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨Z2787,Z6849,Z2787,Z2787⟩⟩,⟨⟨Z715,Z4256,Z715,Z715⟩,⟨(R u29 Z1473 29),(R Z5278 u106 106),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2236,(R (R Z6174 u16 16) u80 80),Z2236,Z2236⟩,⟨Z3045,(R (R Z7072 u16 16) u80 80),Z3045,Z3045⟩⟩,⟨⟨Z997,Z4452,Z997,Z997⟩,⟨(R u88 Z1637 88),Z5437,(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨(R u109 Z2365 109),Z6432,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3436,Z7346,Z3436,Z3436⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37734 ok37734)
