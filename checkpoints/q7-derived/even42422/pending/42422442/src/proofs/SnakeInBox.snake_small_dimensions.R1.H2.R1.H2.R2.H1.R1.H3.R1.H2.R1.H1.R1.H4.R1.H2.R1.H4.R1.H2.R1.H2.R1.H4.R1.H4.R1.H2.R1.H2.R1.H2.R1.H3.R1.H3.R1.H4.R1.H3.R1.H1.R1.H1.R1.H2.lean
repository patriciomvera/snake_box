import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1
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
private def s29121 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3391829) (lf 90117) (lf 90117)) (node (lf 7046733833) (lf 98967723868206) (lf 7046733833) (lf 7046733833)) (node (lf 15772246155) (lf 129752774836280) (lf 15772246155) (lf 15772246155)) (node (lf 7584194637) (lf 8707908128071660404772) (lf 7584194637) (lf 7584194637))) (node (node (lf 1122313) (lf 3506559) (lf 1122313) (lf 1122313)) (node (lf 16308953267) (lf 7527136367765052981292) (lf 16308953267) (lf 16308953267)) (node (lf 102762974726248130400518164) (lf 6124985639985762959368) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 17248952557) (lf 8560181070686570725444) (lf 17248952557) (lf 17248952557))) (node (node (lf 46732801155093) (lf 864786796906020910) (lf 46732801155093) (lf 46732801155093)) (node (lf 1548467) (lf 7527172407557188288576) (lf 1548467) (lf 1548467)) (node (lf 1728715) (lf 7231862344203410636812) (lf 1728715) (lf 1728715)) (lf 70927023792239)) (node (node (lf 84122707067016) (lf 8855247886883911794712) (lf 84122707067016) (lf 84122707067016)) (node (lf 97926681079912863791333380) (lf 1130512367516958732) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925315) (lf 738672808166719510) (lf 1925315) (lf 1925315)) (lf 3391773))) (node (node (node (lf 1335435) (lf 3318163) (lf 1335435) (lf 1335435)) (node (lf 11068532857727317475340) (lf 123157382692916) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 100344827939109294114897932) (lf 1130533261996294212) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1067481769849749676) (lf 8707745999584586399782) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 7453250302387237781643) (lf 810737553593761820) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 93091568025198314593222676) (lf 7084369475098456277038) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 65426915254343) (lf 7231871349203642138632) (lf 65426915254343) (lf 65426915254343)) (node (lf 16443662517) (lf 9445804930211334963268) (lf 16443662517) (lf 16443662517))) (node (node (lf 117108525670533) (lf 918839882200670272) (lf 117108525670533) (lf 117108525670533)) (node (lf 4362575917) (lf 8855446067257749012544) (lf 4362575917) (lf 4362575917)) (node (lf 761885) (lf 1071933684510818316) (lf 761885) (lf 761885)) (lf 8658083905)) (node (node (lf 990895282651873420) (lf 8265096191712208519192) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12027664485213765386246) (lf 882786895388696596) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 15638241445) (lf 1153003976569585686) (lf 15638241445) (lf 15638241445)) (lf 3457325))) (node (node (node (lf 9463472261) (lf 3244397) (lf 9463472261) (lf 9463472261)) (node (lf 11142112669538808283150) (lf 131954281152576) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 16040648847) (lf 127553751547984) (lf 16040648847) (lf 16040648847)) (node (lf 140203907735783) (lf 9445795906519405789222) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 13758603405) (lf 13087801408) (lf 13758603405) (lf 13758603405)) (node (lf 65424633159703) (lf 7527136372163099492404) (lf 65424633159703) (lf 65424633159703)) (node (lf 1108007568553853078) (lf 882780299661443080) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16577880279) (lf 130849266401360) (lf 16577880279) (lf 16577880279))) (node (node (lf 118207768879251) (lf 1080980469741125716) (lf 118207768879251) (lf 118207768879251)) (node (lf 1564735) (lf 8855446073854818779212) (lf 1564735) (lf 1564735)) (node (lf 17114587351) (lf 8781388847497343172622) (lf 17114587351) (lf 17114587351)) (lf 17248821441)) (node (node (lf 1351717) (lf 131951865233436) (lf 1351717) (lf 1351717)) (node (lf 57729796874311) (lf 1044925283906158628) (lf 57729796874311) (lf 57729796874311)) (node (lf 7986798663) (lf 90165859516452) (lf 7986798663) (lf 7986798663)) (lf 3350935))) (node (node (node (lf 1543626759) (lf 3342711) (lf 1543626759) (lf 1543626759)) (node (lf 1433773) (lf 139652204838996) (lf 1433773) (lf 1433773)) (node (lf 5839167571) (lf 1062977065811017832) (lf 5839167571) (lf 5839167571)) (node (lf 70926084202605) (lf 134148203872312) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 1171591) (lf 16107044931) (lf 1171591) (lf 1171591)) (node (lf 4362543159) (lf 8855401024664405458996) (lf 4362543159) (lf 4362543159)) (node (lf 761931) (lf 1071931485487562760) (lf 761931) (lf 761931)) (node (lf 140753999134952) (lf 9076861061328427384936) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 3825410071) (lf 98966247473176) (lf 3825410071) (lf 3825410071)) (node (lf 17248559295) (lf 1130512367248523272) (lf 17248559295) (lf 17248559295)) (node (lf 843877) (lf 9002749779680795328532) (lf 843877) (lf 843877)) (lf 3326217)) (node (node (lf 100617059360903) (lf 8265096193911231774748) (lf 100617059360903) (lf 100617059360903)) (node (lf 110514274869385) (lf 1044926383417786406) (lf 110514274869385) (lf 110514274869385)) (node (lf 132506789404873) (lf 891802892078989348) (lf 132506789404873) (lf 132506789404873)) (lf 3293511)))) (node (node (node (node (lf 155659) (lf 3424599) (lf 155659) (lf 155659)) (node (lf 11745468587) (lf 112161863598126) (lf 11745468587) (lf 11745468587)) (node (lf 42336231399437) (lf 138005219033144) (lf 42336231399437) (lf 42336231399437)) (node (lf 7315497005) (lf 9003074047650059616292) (lf 7315497005) (lf 7315497005))) (node (node (lf 13490004103) (lf 10201096216) (lf 13490004103) (lf 13490004103)) (node (lf 31339638579221) (lf 7527172396562072010796) (lf 31339638579221) (lf 31339638579221)) (node (lf 134705007206597) (lf 675614714654539784) (lf 134705007206597) (lf 134705007206597)) (node (lf 7986913395) (lf 1044942872669454404) (lf 7986913395) (lf 7986913395))) (node (node (lf 86321931657363) (lf 963869282075697204) (lf 86321931657363) (lf 86321931657363)) (node (lf 1564851) (lf 7822338327135587500096) (lf 1564851) (lf 1564851)) (node (lf 1663131) (lf 8560027917512914272268) (lf 1663131) (lf 1663131)) (lf 141304358953151)) (node (node (lf 10268868744) (lf 7379562404179991855128) (lf 10268868744) (lf 10268868744)) (node (lf 125907840344261) (lf 1130531059214909452) (lf 125907840344261) (lf 125907840344261)) (node (lf 1876069) (lf 9445480645749396258838) (lf 1876069) (lf 1876069)) (lf 3522845))) (node (node (node (lf 7158066364012550996100) (lf 3490145) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11611234469) (lf 109963377180726) (lf 11611234469) (lf 11611234469)) (node (lf 121509793800333) (lf 138001997496390) (lf 121509793800333) (lf 121509793800333)) (node (lf 62129856897071) (lf 91265371340838) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 9887652997285959254020) (lf 1080953531236483100) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 846776247694688404) (lf 8265006131814288850990) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 103367511432038939215151174) (lf 9002758780282980319240) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 134705544077493) (lf 1062958370958999622) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 7822122132367603810436) (lf 1008911880586788928) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 4094074909) (lf 8855355999663247949896) (lf 4094074909) (lf 4094074909)) (node (lf 14832804045) (lf 9445795892225754628108) (lf 14832804045) (lf 14832804045)) (lf 8657969249)) (node (node (lf 6510092317) (lf 9371954879332323426328) (lf 6510092317) (lf 6510092317)) (node (lf 14430052551) (lf 747687708499165220) (lf 14430052551) (lf 14430052551)) (node (lf 16443547845) (lf 7231871364596804927524) (lf 16443547845) (lf 16443547845)) (lf 3326259))) (node (node (node (lf 10000375941) (lf 3309935) (lf 10000375941) (lf 10000375941)) (node (lf 11142328850567594819598) (lf 117661166649416) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 130856783528078) (lf 138004682096720) (lf 130856783528078) (lf 130856783528078)) (node (lf 140203907735727) (lf 107758045659192) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 112711552835717) (lf 13691543628) (lf 112711552835717) (lf 112711552835717)) (node (lf 100617327796375) (lf 8855301945472603127860) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332287348809) (lf 9445615746041636225032) (lf 53332287348809) (lf 53332287348809)) (node (lf 17114783927) (lf 1062977062656868432) (lf 17114783927) (lf 17114783927))) (node (node (lf 118209782145171) (lf 1080987068958376032) (lf 118209782145171) (lf 118209782145171)) (node (lf 4228309039) (lf 8855446078252865290324) (lf 4228309039) (lf 4228309039)) (node (lf 6510338129) (lf 9445615749340171108366) (lf 6510338129) (lf 6510338129)) (lf 3227907)) (node (node (lf 88255274414894044026257412) (lf 8855220867485170778140) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 57729259986953) (lf 1130537657895387172) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577798375) (lf 1098968476816965668) (lf 16577798375) (lf 16577798375)) (lf 3522881))) (node (node (node (lf 4765048839) (lf 3375485) (lf 4765048839) (lf 4765048839)) (node (lf 16174817453) (lf 131956428636256) (lf 16174817453) (lf 16174817453)) (node (lf 16309215443) (lf 1153059508886437992) (lf 16309215443) (lf 16309215443)) (node (lf 70926084186193) (lf 130849266401336) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 1171593) (lf 810742495423397932) (lf 1171593) (lf 1171593)) (node (lf 3825639449) (lf 7896071254737473241142) (lf 3825639449) (lf 3825639449)) (node (lf 778267) (lf 9445777875628221857800) (lf 778267) (lf 778267)) (lf 17181884648)) (node (node (lf 48932092846103) (lf 112160387203096) (lf 48932092846103) (lf 48932092846103)) (node (lf 581699) (lf 1044920334828765192) (lf 581699) (lf 581699)) (node (lf 942187) (lf 747678907909849108) (lf 942187) (lf 942187)) (lf 3260685)) (node (node (lf 1035927981531652258) (lf 9371954881531346681884) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 110514207752328) (lf 1130533259983028262) (lf 110514207752328) (lf 110514207752328)) (node (lf 16175145161) (lf 90165859713060) (lf 16175145161) (lf 16175145161)) (lf 3391821)))) (node (node (node (node (lf 1204357) (lf 3277145) (lf 1204357) (lf 1204357)) (node (lf 15772016811) (lf 131953073193006) (lf 15772016811) (lf 15772016811)) (node (lf 59928820162573) (lf 1130512371275055172) (lf 59928820162573) (lf 59928820162573)) (node (lf 130307900154029) (lf 882796790993584166) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 110511187370117) (lf 819744752580083736) (lf 110511187370117) (lf 110511187370117)) (node (lf 31339638464533) (lf 9371864818334892130348) (lf 31339638464533) (lf 31339638464533)) (node (lf 1098999269653364932) (lf 7231862342004387381256) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16577880243) (lf 1071964470836396100) (lf 16577880243) (lf 16577880243))) (node (node (lf 117108525670547) (lf 1144013269854871604) (lf 117108525670547) (lf 117108525670547)) (node (lf 1466539) (lf 9371864829330008408128) (lf 1466539) (lf 1466539)) (node (lf 6510321741) (lf 9445480640251838119948) (lf 6510321741) (lf 6510321741)) (lf 9445881521099734106334)) (node (node (lf 1269899) (lf 8855301930079440338968) (lf 1269899) (lf 1269899)) (node (lf 125907840311429) (lf 1153059502712422412) (lf 125907840311429) (lf 125907840311429)) (node (lf 7852630117) (lf 1062931982679736342) (lf 7852630117) (lf 7852630117)) (lf 3178789))) (node (node (node (lf 2483101701) (lf 3195235) (lf 2483101701) (lf 2483101701)) (node (lf 11611185293) (lf 123157516910646) (lf 11611185293) (lf 11611185293)) (node (lf 990904631520952460) (lf 1130531063107223622) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 13503584177088541573222) (lf 1062940778773020710) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 11610988683) (lf 11677491246) (lf 11610988683) (lf 11610988683)) (node (lf 9002857884217955877012) (lf 8265042160611307880494) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 118211661586583) (lf 74772159856648) (lf 118211661586583) (lf 118211661586583)) (node (lf 69826975162455) (lf 1153030364848652358) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 7822230220957885309060) (lf 918844288233209928) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 499741) (lf 8265105225299742343240) (lf 499741) (lf 499741)) (node (lf 1826911) (lf 6125057700878335901710) (lf 1826911) (lf 1826911)) (lf 17249067249)) (node (node (lf 1297089473536032792) (lf 98966515908636) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 14430036103) (lf 137999715598372) (lf 14430036103) (lf 14430036103)) (node (lf 1892455) (lf 8560036937906308562980) (lf 1892455) (lf 1892455)) (lf 3359031))) (node (node (node (lf 13221666949) (lf 3457393) (lf 13221666949) (lf 13221666949)) (node (lf 11745419407) (lf 116561923440716) (lf 11745419407) (lf 11745419407)) (node (lf 62127843418185) (lf 129749620555803) (lf 62127843418185) (lf 62127843418185)) (node (lf 16040943791) (lf 1153029265336860728) (lf 16040943791) (lf 16040943791))) (node (node (lf 1215997189164187654) (lf 14362632278) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 855784546461073558) (lf 8855337974269622157364) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 53332287332377) (lf 8707754990291166740488) (lf 53332287332377) (lf 53332287332377)) (node (lf 140204310421687) (lf 1153051255569743952) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 963870386017198226) (lf 6346382606463792283672) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 17114341567) (lf 1130481580922486792) (lf 17114341567) (lf 17114341567)) (node (lf 8657838161) (lf 675621311724306452) (lf 8657838161) (lf 8657838161)) (lf 3350935)) (node (node (lf 810742502000967812) (lf 8264952078723155656732) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 57730333745221) (lf 137999849816102) (lf 57730333745221) (lf 57730333745221)) (node (lf 16040911015) (lf 882795692287361060) (lf 16040911015) (lf 16040911015)) (lf 3227973))) (node (node (node (lf 13355786375) (lf 3473789) (lf 13355786375) (lf 13355786375)) (node (lf 1466419) (lf 8264925065921484406828) (lf 1466419) (lf 1466419)) (node (lf 64327403610181) (lf 1108015261108060268) (lf 64327403610181) (lf 64327403610181)) (node (lf 13577380161132188991568) (lf 1153049056546455608) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 1543675923) (lf 918828892922937388) (lf 1543675923) (lf 1543675923)) (node (lf 499755) (lf 7896107283534492270646) (lf 499755) (lf 499755)) (node (lf 1810643) (lf 9003083039456151584776) (lf 1810643) (lf 1810643)) (lf 2056427)) (node (node (lf 48929945329673) (lf 131951596797976) (lf 48929945329673) (lf 48929945329673)) (node (lf 1630403) (lf 1130534357481406472) (lf 1630403) (lf 1630403)) (node (lf 1990885) (lf 1153002877057695764) (lf 1990885) (lf 1990885)) (lf 3244303)) (node (node (lf 3825524773) (lf 105564659515436) (lf 3825524773) (lf 3825524773)) (node (lf 127556839309448) (lf 107762541953080) (lf 127556839309448) (lf 127556839309448)) (node (lf 15906726091) (lf 1098968476817162276) (lf 15906726091) (lf 15906726091)) (lf 3539277)))) (node (node (node (node (lf 1204359) (lf 3391835) (lf 1204359) (lf 1204359)) (node (lf 59926403915789) (lf 109963242962996) (lf 59926403915789) (lf 59926403915789)) (node (lf 100344237589254090412032012) (lf 138001863344196) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1080994218402152652) (lf 1098969576328593446) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 5033287691) (lf 954846689523949592) (lf 5033287691) (lf 5033287691)) (node (lf 93089501971846011145191444) (lf 9371954890327439704108) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 9003002017000365523092) (lf 8707601867903835865096) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7852564565) (lf 9445777908613570691140) (lf 7852564565) (lf 7852564565))) (node (node (lf 99516071190661) (lf 918834390481076278) (lf 99516071190661) (lf 99516071190661)) (node (lf 2056347) (lf 9371900858127027437632) (lf 2056347) (lf 2056347)) (node (lf 761941) (lf 9445615748240659480588) (lf 761941) (lf 761941)) (lf 9408965512754617893054)) (node (node (lf 121506572181645) (lf 8265042148516679974936) (lf 121506572181645) (lf 121506572181645)) (node (lf 8412670170696942895236) (lf 1062934733740933134) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 6778560549) (lf 9445615753738217619478) (lf 6778560549) (lf 6778560549)) (lf 3309863))) (node (node (node (lf 4630618117) (lf 3211625) (lf 4630618117) (lf 4630618117)) (node (lf 130303739076749) (lf 112163071557696) (lf 130303739076749) (lf 130303739076749)) (node (lf 1062970472097415308) (lf 1130538759688732742) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 13503584176538450182190) (lf 8707908129171172032550) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 10537246853) (lf 12214362166) (lf 10537246853) (lf 10537246853)) (node (lf 31339772698647) (lf 9371954891426951331886) (lf 31339772698647) (lf 31339772698647)) (node (lf 1108007568553951430) (lf 1098953083654176776) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 13798732086116386258998) (lf 9003083073541012045894) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 10256777027746147745798) (lf 1008918479804039244) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 12685058221) (lf 9372026963314640552008) (lf 12685058221) (lf 12685058221)) (node (lf 15101321431) (lf 738668409583337486) (lf 15101321431) (lf 15101321431)) (lf 141304358904001)) (node (node (lf 1351843) (lf 112160655638556) (lf 1351843) (lf 1351843)) (node (lf 48933166964805) (lf 90170356006948) (lf 48933166964805) (lf 48933166964805)) (node (lf 7047274535) (lf 9445480653445977653284) (lf 7047274535) (lf 7047274535)) (lf 3391803))) (node (node (node (lf 1006706695) (lf 3211639) (lf 1006706695) (lf 1006706695)) (node (lf 131403384971407) (lf 139651667968076) (lf 131403384971407) (lf 131403384971407)) (node (lf 1513262256791060552) (lf 138004682096728) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 17114718383) (lf 1153030364848504888) (lf 17114718383) (lf 17114718383))) (node (node (lf 148437156880390) (lf 15033172035) (lf 148437156880390) (lf 148437156880390)) (node (lf 1107989974220062870) (lf 7896161325630509187124) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 12691760790363645214744) (lf 1044909887320621064) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 17249001717) (lf 1108015258624950360) (lf 17249001717) (lf 17249001717))) (node (node (lf 1677910037) (lf 8264843990133075312664) (lf 1677910037) (lf 1677910037)) (node (lf 1144019871287656622) (lf 1130494775062216712) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 140752589668572) (lf 7305649324896429572116) (lf 140752589668572) (lf 140752589668572)) (lf 3514795)) (node (node (lf 8412526040113556504708) (lf 8855301932278463594524) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 48933703852041) (lf 91269867634726) (lf 48933703852041) (lf 48933703852041)) (node (lf 1908841) (lf 8781532974780047196196) (lf 1908841) (lf 1908841)) (lf 3162439))) (node (node (node (lf 11208417415) (lf 3383707) (lf 11208417415) (lf 11208417415)) (node (lf 12282405043) (lf 8264952087519248678956) (lf 12282405043) (lf 12282405043)) (node (lf 102762974726248130400632900) (lf 639585917635510280) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16175194345) (lf 1153052355081388088) (lf 16175194345) (lf 16175194345))) (node (node (lf 12013723795) (lf 1080958479508570156) (lf 12013723795) (lf 12013723795)) (node (lf 516123) (lf 8855392018564662329398) (lf 516123) (lf 516123)) (node (lf 1827027) (lf 6051207673089068548108) (lf 1827027) (lf 1827027)) (lf 1711438234930348092)) (node (node (lf 5973155865) (lf 7084360455804573614104) (lf 5973155865) (lf 5973155865)) (node (lf 46734412161093) (lf 1130481581190922252) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990887) (lf 738672806019235862) (lf 1990887) (lf 1990887)) (lf 3326229)) (node (node (lf 7046897703) (lf 117659287601196) (lf 7046897703) (lf 7046897703)) (node (lf 15772262603) (lf 16844980280) (lf 15772262603) (lf 15772262603)) (node (lf 9224444023324234301610) (lf 1062939679261392932) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3260753))))) (node (node (node (node (node (lf 155653) (lf 3424597) (lf 155653) (lf 155653)) (node (lf 7046897673) (lf 100067235512366) (lf 7046897673) (lf 7046897673)) (node (lf 1679437) (lf 138004547862584) (lf 1679437) (lf 1679437)) (node (lf 7584194605) (lf 8781695104366632828964) (lf 7584194605) (lf 7584194605))) (node (node (lf 4899151881) (lf 3539327) (lf 4899151881) (lf 4899151881)) (node (lf 8929043885775664726162) (lf 7822284272944942678060) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 134704470319301) (lf 666607515399782408) (lf 134704470319301) (lf 134704470319301)) (node (lf 17248952553) (lf 8707755023276515573828) (lf 17248952553) (lf 17248952553))) (node (node (lf 46732801187861) (lf 1080959579020197934) (lf 46732801187861) (lf 46732801187861)) (node (lf 1548459) (lf 7822320312737077985344) (lf 1548459) (lf 1548459)) (node (lf 2056403) (lf 7305649320498383061004) (lf 2056403) (lf 2056403)) (lf 14093889002893308969022)) (node (node (lf 10268885140) (lf 7896026202248525037592) (lf 10268885140) (lf 10268885140)) (node (lf 97926681115941660810297348) (lf 137998105182220) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925283) (lf 8560027923010472411158) (lf 1925283) (lf 1925283)) (lf 3440925))) (node (node (node (lf 1597579) (lf 3375457) (lf 1597579) (lf 1597579)) (node (lf 11068532865973856059404) (lf 131953475846196) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 130305886871749) (lf 1130534361507938372) (lf 130305886871749) (lf 130305886871749)) (node (lf 1080994217999302828) (lf 9002893904764476096550) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 1155085) (lf 864780749122306076) (lf 1155085) (lf 1155085)) (node (lf 99517816152213) (lf 8264961095818015064110) (lf 99517816152213) (lf 99517816152213)) (node (lf 48934106488855) (lf 747672310840082440) (lf 48934106488855) (lf 48934106488855)) (node (lf 16443547861) (lf 9445831951809099235396) (lf 16443547861) (lf 16443547861))) (node (node (lf 117110136348821) (lf 954868685058244672) (lf 117110136348821) (lf 117110136348821)) (node (lf 4362575901) (lf 9371954901322555981888) (lf 4362575901) (lf 4362575901)) (node (lf 15101305045) (lf 1152998479011446796) (lf 15101305045) (lf 15101305045)) (lf 70927023743073)) (node (node (lf 8117414155484147122316) (lf 8855392002071987912728) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12027736542807803314182) (lf 1130531059751780372) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16443613413) (lf 9076861016248450646038) (lf 16443613413) (lf 16443613413)) (lf 3522861))) (node (node (node (lf 10000343173) (lf 3162479) (lf 10000343173) (lf 10000343173)) (node (lf 11142328850567594852390) (lf 139650862661696) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 130856783528134) (lf 138004279394384) (lf 130856783528134) (lf 130856783528134)) (node (lf 16175194343) (lf 9445831935316424818726) (lf 16175194343) (lf 16175194343))) (node (node (lf 13758734477) (lf 13422362659) (lf 13758734477) (lf 13758734477)) (node (lf 93694038668630720082395158) (lf 7822284277342989189172) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 53332287348821) (lf 8560172030501967134728) (lf 53332287348821) (lf 53332287348821)) (node (lf 16577880247) (lf 134148203937872) (lf 16577880247) (lf 16577880247))) (node (node (lf 100615582834823) (lf 1080980466318344259) (lf 100615582834823) (lf 100615582834823)) (node (lf 4362592311) (lf 9371954907919625748556) (lf 4362592311) (lf 4362592311)) (node (lf 2089183) (lf 9076536752677232869390) (lf 2089183) (lf 2089183)) (lf 1157564758318907584)) (node (node (lf 3557138469) (lf 139648446742556) (lf 3557138469) (lf 3557138469)) (node (lf 44535120453641) (lf 1130531060825522212) (lf 44535120453641) (lf 44535120453641)) (node (lf 7986798631) (lf 1044925280483213348) (lf 7986798631) (lf 7986798631)) (lf 3375425))) (node (node (node (lf 2617368583) (lf 3449251) (lf 2617368583) (lf 2617368583)) (node (lf 1581231) (lf 123159664394326) (lf 1581231) (lf 1581231)) (node (lf 14430150867) (lf 1130533264412213352) (lf 14430150867) (lf 14430150867)) (node (lf 62129856946257) (lf 140746078945336) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1433743) (lf 17046683683) (lf 1433743) (lf 1433743)) (node (lf 35737953558553) (lf 8855446060660679245876) (lf 35737953558553) (lf 35737953558553)) (node (lf 761883) (lf 1098953083654438920) (lf 761883) (lf 761883)) (node (lf 140753999134952) (lf 9445795942803289505896) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 5972893719) (lf 100065759117336) (lf 5972893719) (lf 5972893719)) (node (lf 17248559293) (lf 137997836746760) (lf 17248559293) (lf 17248559293)) (node (lf 876645) (lf 747678905762365460) (lf 876645) (lf 876645)) (lf 3178765)) (node (node (lf 127005875364007) (lf 8855392004271011168284) (lf 127005875364007) (lf 127005875364007)) (node (lf 128106595147913) (lf 1130531060959739942) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638257865) (lf 8560181053094384680996) (lf 15638257865) (lf 15638257865)) (lf 3342663)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178841) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11611234443) (lf 116559910174766) (lf 11611234443) (lf 11611234443)) (node (lf 59928551710733) (lf 140747891277880) (lf 59928551710733) (lf 59928551710733)) (node (lf 110016382146554406048989228) (lf 9076861023945032040484) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 110511187370119) (lf 13087473688) (lf 110511187370119) (lf 110511187370119)) (node (lf 64325255864371) (lf 8855337969871575646252) (lf 64325255864371) (lf 64325255864371)) (node (lf 121510330671253) (lf 8707538817509052563464) (lf 121510330671253) (lf 121510330671253)) (node (lf 7986896947) (lf 1153029265336959044) (lf 7986896947) (lf 7986896947))) (node (node (lf 99516071190675) (lf 1008905279020490804) (lf 99516071190675) (lf 99516071190675)) (node (lf 1564843) (lf 7896125303430559924288) (lf 1564843) (lf 1564843)) (node (lf 9224371956932425629850) (lf 8707601870102859120652) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 141304358887615)) (node (node (lf 237595) (lf 7822284261949826400280) (lf 237595) (lf 237595)) (node (lf 112713432342661) (lf 1062934733606715404) (lf 112713432342661) (lf 112713432342661)) (node (lf 7315726437) (lf 891795194289520662) (lf 7315726437) (lf 7315726437)) (lf 3211553))) (node (node (node (lf 1089541) (lf 3514795) (lf 1089541) (lf 1089541)) (node (lf 11611234445) (lf 112162400469046) (lf 11611234445) (lf 11611234445)) (node (lf 130305886822541) (lf 108857557303323) (lf 130305886822541) (lf 130305886822541)) (node (lf 69826572574767) (lf 1062940778772955174) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 9887797112474035109892) (lf 11544059948) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 1098981675319574692) (lf 8855301942174068244526) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 103366625961301253300994070) (lf 9445480638052814864392) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1103514964915290292) (lf 1153030364848586822) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 7822230220957885309074) (lf 1080969474624847936) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 499765) (lf 9371864833728054919240) (lf 499765) (lf 499765)) (node (lf 14832803997) (lf 6051198666989325418510) (lf 14832803997) (lf 14832803997)) (lf 8657969217)) (node (node (lf 6510092313) (lf 9372026936926361485336) (lf 6510092313) (lf 6510092313)) (node (lf 15503794375) (lf 1130494776941264932) (lf 15503794375) (lf 15503794375)) (node (lf 16443547813) (lf 7305658340891777351716) (lf 16443547813) (lf 16443547813)) (lf 3375413))) (node (node (node (lf 11074117765) (lf 3342703) (lf 11074117765) (lf 11074117765)) (node (lf 11745452199) (lf 123158724870216) (lf 11745452199) (lf 11745452199)) (node (lf 130856783495310) (lf 138005084799056) (lf 130856783495310) (lf 130856783495310)) (node (lf 16175194287) (lf 1044942872669356088) (lf 16175194287) (lf 16175194287))) (node (node (lf 112711552966797) (lf 13690830915) (lf 112711552966797) (lf 112711552966797)) (node (lf 135801968418983) (lf 9371810779537410097204) (lf 135801968418983) (lf 135801968418983)) (node (lf 53332287348761) (lf 891787498379329544) (lf 53332287348761) (lf 53332287348761)) (node (lf 16577781975) (lf 1153049056546455632) (lf 16577781975) (lf 16577781975))) (node (node (lf 118209782145159) (lf 1144037461594194016) (lf 118209782145159) (lf 118209782145159)) (node (lf 8523341879) (lf 9372026969911710318676) (lf 8523341879) (lf 8523341879)) (node (lf 70925010280529) (lf 1071934784022446094) (lf 70925010280529) (lf 70925010280529)) (lf 3285391)) (node (node (lf 99517413499013) (lf 7084360458003596869660) (lf 99517413499013) (lf 99517413499013)) (node (lf 48933703852101) (lf 1153011674963247140) (lf 48933703852101) (lf 48933703852101)) (node (lf 15638257863) (lf 1107975676205924388) (lf 15638257863) (lf 15638257863)) (lf 3547567))) (node (node (node (lf 9597689991) (lf 3391869) (lf 9597689991) (lf 9597689991)) (node (lf 1974445) (lf 139653010145376) (lf 1974445) (lf 1974445)) (node (lf 14430134419) (lf 1130534364192292972) (lf 14430134419) (lf 14430134419)) (node (lf 13577380161132323242088) (lf 134148203937848) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 1155209) (lf 819749701120606252) (lf 1155209) (lf 1155209)) (node (lf 4362543129) (lf 8265006136212335362102) (lf 4362543129) (lf 4362543129)) (node (lf 680011) (lf 9003074032256896827400) (lf 680011) (lf 680011)) (lf 17181868264)) (node (node (lf 1677893641) (lf 116558433779736) (lf 1677893641) (lf 1677893641)) (node (lf 614467) (lf 1130531058946473992) (lf 614467) (lf 614467)) (node (lf 106994141370981130044981282) (lf 8560036929110215540756) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3326221)) (node (node (lf 1035923583015338118) (lf 95669054717996) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1044945627757707400) (lf 1130534359494672422) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1080992019110461640) (lf 1044925280483409956) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3440973)))) (node (node (node (node (lf 1335429) (lf 3293529) (lf 1335429) (lf 1335429)) (node (lf 8633859947400709554314) (lf 139649654702126) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 59929625468997) (lf 107757508788251) (lf 59929625468997) (lf 59929625468997)) (node (lf 132507057823949) (lf 91265371144230) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 13490135177) (lf 900809545872900120) (lf 13490135177) (lf 13490135177)) (node (lf 64325255864357) (lf 8855392013067104190508) (lf 64325255864357) (lf 64325255864357)) (node (lf 990909030104334484) (lf 738665111048454152) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 9224480056519836713138) (lf 1098986069003272260) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 86321931657349) (lf 864791194952532022) (lf 86321931657349) (lf 86321931657349)) (node (lf 1466523) (lf 7896161332227578953792) (lf 1466523) (lf 1466523)) (node (lf 794717) (lf 1062926485121597452) (lf 794717) (lf 794717)) (lf 9445881521099734106302)) (node (node (lf 1286173) (lf 7527172385566955733016) (lf 1286173) (lf 1286173)) (node (lf 8412670172896167502018) (lf 1130494775464869902) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7315693637) (lf 1071939182068695062) (lf 7315693637) (lf 7315693637)) (lf 3309861))) (node (node (node (lf 4630585349) (lf 3309923) (lf 4630585349) (lf 4630585349)) (node (lf 15906218149) (lf 131953610063926) (lf 15906218149) (lf 15906218149)) (node (lf 1062962225558880396) (lf 1130533262130511942) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 110621361578709332567834670) (lf 1071947978161979430) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 13758472331) (lf 12080930868) (lf 13758472331) (lf 13758472331)) (node (lf 1098981675319459988) (lf 8265060175009817395246) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 135804653068487) (lf 74772696727560) (lf 135804653068487) (lf 135804653068487)) (node (lf 69826975031351) (lf 9003074066341757288518) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1237015) (lf 1080973874818842696) (lf 1237015) (lf 1237015)) (node (lf 12953559221) (lf 8855401035659521736776) (lf 12953559221) (lf 12953559221)) (node (lf 6510338135) (lf 738668407972724750) (lf 6510338135) (lf 6510338135)) (lf 17249067233)) (node (node (lf 303139) (lf 100066027552796) (lf 303139) (lf 303139)) (node (lf 8486466154191170060422) (lf 1130511269615927332) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7449944167) (lf 8707610890496253411364) (lf 7449944167) (lf 7449944167)) (lf 3424567))) (node (node (node (lf 13221798021) (lf 3482023) (lf 13221798021) (lf 13221798021)) (node (lf 16040452263) (lf 117661435084876) (lf 16040452263) (lf 16040452263)) (node (lf 62128917192781) (lf 129752774836312) (lf 62128917192781) (lf 62128917192781)) (node (lf 17114718439) (lf 1044943972181000248) (lf 17114718439) (lf 17114718439))) (node (node (lf 148435076464646) (lf 14362001475) (lf 148435076464646) (lf 148435076464646)) (node (lf 1107989974220161190) (lf 7822338320538517733428) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 48933972287513) (lf 9002902895471056437256) (lf 48933972287513) (lf 48933972287513)) (node (lf 140204310323383) (lf 1153055653616320592) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 963870386017198214) (lf 6420169582758764707864) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 12819292335) (lf 738675560167014408) (lf 12819292335) (lf 12819292335)) (node (lf 106390194929471084095537232) (lf 6125057704176870785044) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (lf 3416479)) (node (node (lf 1026919682631049378) (lf 8855247889082935050268) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 48933166948361) (lf 1130511269750145062) (lf 48933166948361) (lf 48933166948361)) (node (lf 16577781959) (lf 882795692824231972) (lf 16577781959) (lf 16577781959)) (lf 3260741))) (node (node (node (lf 10134610055) (lf 3506557) (lf 10134610055) (lf 10134610055)) (node (lf 3691421747) (lf 7084360466799689891884) (lf 3691421747) (lf 3691421747)) (node (lf 48933972254741) (lf 1130538762238869612) (lf 48933972254741) (lf 48933972254741)) (node (lf 132507192107241) (lf 1099008059235991608) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10134659219) (lf 918841537910636588) (lf 10134659219) (lf 10134659219)) (node (lf 499739) (lf 8855337975369133785142) (lf 499739) (lf 499739)) (node (lf 1810635) (lf 9445804897225986129928) (lf 1810635) (lf 1810635)) (lf 8658002029)) (node (node (lf 48932092846101) (lf 139648178307096) (lf 48932092846101) (lf 48932092846101)) (node (lf 1663171) (lf 1130537656016338952) (lf 1663171) (lf 1663171)) (node (lf 1876163) (lf 81369766690836) (lf 1876163) (lf 1876163)) (lf 3260687)) (node (node (lf 2617548809) (lf 109962706092076) (lf 2617548809) (lf 2617548809)) (node (lf 1663051) (lf 138001863180344) (lf 1663051) (lf 1663051)) (node (lf 15906726059) (lf 1107975676206120996) (lf 15906726059) (lf 15906726059)) (lf 3178833)))) (node (node (node (node (lf 1335431) (lf 3440987) (lf 1335431) (lf 1335431)) (node (lf 59927477723149) (lf 112162266251316) (lf 59927477723149) (lf 59927477723149)) (node (lf 100344827885064449117683724) (lf 1044942876092203076) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1080994218402152620) (lf 1153012772662345766) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 9597722763) (lf 10940022812) (lf 9597722763) (lf 9597722763)) (node (lf 93091568025198314593337380) (lf 9372026947921477763116) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1098999269653250196) (lf 9002749773083725561864) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 7852433461) (lf 9076861041537218084932) (lf 7852433461) (lf 7852433461))) (node (node (lf 117108257235077) (lf 1080963977066709046) (lf 117108257235077) (lf 117108257235077)) (node (lf 9224227824150015983770) (lf 8265105220901695832128) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6241820701) (lf 891789697939456012) (lf 6241820701) (lf 6241820701)) (lf 2105473)) (node (node (lf 846763051944411276) (lf 8855337958876459368472) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 8412670172895966150788) (lf 1130533258372415502) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15906709733) (lf 82469278318614) (lf 15906709733) (lf 15906709733)) (lf 3326247))) (node (node (node (lf 2483200005) (lf 3228009) (lf 2483200005) (lf 2483200005)) (node (lf 8707709974640019669132) (lf 116561118134336) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 13624729743) (lf 1153059506604736582) (lf 13624729743) (lf 13624729743)) (node (lf 140203907735787) (lf 9445777892120896274470) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 11610988677) (lf 12885426211) (lf 11610988677) (lf 11610988677)) (node (lf 65424767508519) (lf 7822239241346715402292) (lf 65424767508519) (lf 65424767508519)) (node (lf 999917328870719638) (lf 1152996279987929096) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 13798700558169410289718) (lf 9445831952908610863174) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 84023517546404981246148614) (lf 1080976071694614604) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12685058205) (lf 8265096220299510841420) (lf 12685058205) (lf 12685058205)) (node (lf 1843423) (lf 738668410120208398) (lf 1843423) (lf 1843423)) (lf 141304358772929)) (node (node (lf 1368227) (lf 116558702215196) (lf 1368227) (lf 1368227)) (node (lf 57729259987013) (lf 137999715794980) (lf 57729259987013) (lf 57729259987013)) (node (lf 7986864231) (lf 882795691481956388) (lf 7986864231) (lf 7986864231)) (lf 3440955))) (node (node (node (lf 1543577607) (lf 3252619) (lf 1543577607) (lf 1543577607)) (node (lf 131403384938639) (lf 117661971955796) (lf 131403384938639) (lf 131403384938639)) (node (lf 1513271052884082760) (lf 138005084799064) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 9372026984762366017710) (lf 5906235448) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 11745222795) (lf 15033983072) (lf 11745222795) (lf 11745222795)) (node (lf 35737953558581) (lf 8265096207105371308084) (lf 35737953558581) (lf 35737953558581)) (node (lf 12691792317210438467608) (lf 1152996279988125704) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 16577896681) (lf 1153051255569743960) (lf 16577896681) (lf 16577896681))) (node (node (lf 31337759301653) (lf 8855139800492854706200) (lf 31337759301653) (lf 31337759301653)) (node (lf 1581121) (lf 85221278416904) (lf 1581121) (lf 1581121)) (node (lf 140752589668572) (lf 738671708118220820) (lf 140752589668572) (lf 140752589668572)) (lf 3547567)) (node (node (lf 1368103) (lf 8265042150715703230492) (lf 1368103) (lf 1368103)) (node (lf 57729796874249) (lf 137999850012710) (lf 57729796874249) (lf 57729796874249)) (node (lf 7584161865) (lf 9002893903664964468772) (lf 7584161865) (lf 7584161865)) (lf 3211591))) (node (node (node (lf 13355901063) (lf 3408255) (lf 13355901063) (lf 13355901063)) (node (lf 12148170899) (lf 8855247897879028072492) (lf 12148170899) (lf 12148170899)) (node (lf 102762089264516544363790356) (lf 8559928836122088685576) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 17248952559) (lf 1153055653616320568) (lf 17248952559) (lf 17248952559))) (node (node (lf 7748434236364146507923) (lf 1080958476085649452) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 417835) (lf 8855446061760190873654) (lf 417835) (lf 417835)) (node (lf 1827019) (lf 675616913677795340) (lf 1827019) (lf 1827019)) (lf 1711438234393477180)) (node (node (lf 48932092846089) (lf 7379508360984463310872) (lf 48932092846089) (lf 48932092846089)) (node (lf 55531042086981) (lf 1130494775330652172) (lf 55531042086981) (lf 55531042086981)) (node (lf 1892547) (lf 7231862349700968775702) (lf 1892547) (lf 1892547)) (lf 3277079)) (node (node (lf 7046750217) (lf 123156845821996) (lf 7046750217) (lf 7046750217)) (node (lf 13758980235) (lf 16845045816) (lf 13758980235) (lf 13758980235)) (node (lf 1941613) (lf 1071946878650351652) (lf 1941613) (lf 1941613)) (lf 3293521))))) (node (node (node (node (node (lf 286725) (lf 3359063) (lf 286725) (lf 286725)) (node (lf 1400875) (lf 105564793733166) (lf 1400875) (lf 1400875)) (node (lf 44535388921925) (lf 138004682096696) (lf 44535388921925) (lf 44535388921925)) (node (lf 62129722466349) (lf 9076843009546522525732) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 9740205143286557491204) (lf 734172511369134104) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1482805) (lf 8265006130714777223212) (lf 1482805) (lf 1482805)) (node (lf 117112149942421) (lf 666607517547266056) (lf 117112149942421) (lf 117112149942421)) (node (lf 1153054011731837160) (lf 9445624786226239815748) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 83418980732527781374738436) (lf 819754099167117364) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1548443) (lf 8265042170506912530496) (lf 1548443) (lf 1548443)) (node (lf 1728667) (lf 738667310071709708) (lf 1728667) (lf 1728667)) (lf 14093889002893308837950)) (node (node (lf 84122707067016) (lf 8264961083723387158552) (lf 84122707067016) (lf 84122707067016)) (node (lf 97926681115943859833552900) (lf 85221547114508) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990819) (lf 8781388851895389683734) (lf 1990819) (lf 1990819)) (lf 3473693))) (node (node (node (lf 1335443) (lf 3408225) (lf 1335443) (lf 1335443)) (node (lf 90673421238057828838834188) (lf 139650057355316) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 112713566560397) (lf 1130537660042870852) (lf 112713566560397) (lf 112713566560397)) (node (lf 1957999) (lf 9445615762534310641702) (lf 1957999) (lf 1957999))) (node (node (lf 24740957888523) (lf 954852741669879836) (lf 24740957888523) (lf 24740957888523)) (node (lf 103915996881045) (lf 7822284274044454305838) (lf 103915996881045) (lf 103915996881045)) (node (lf 65426915254295) (lf 8560036922513145774088) (lf 65426915254295) (lf 65426915254295)) (node (lf 16443547829) (lf 108857557385286) (lf 16443547829) (lf 16443547829))) (node (node (lf 117110136283269) (lf 954868679756505152) (lf 117110136283269) (lf 117110136283269)) (node (lf 532541) (lf 9372026958916594040896) (lf 532541) (lf 532541)) (node (lf 15101305037) (lf 9445777877827245113356) (lf 15101305037) (lf 15101305037)) (lf 70927023743041)) (node (node (lf 4362313753) (lf 8855401009271242670104) (lf 4362313753) (lf 4362313753)) (node (lf 98531217821732469624815622) (lf 1062934734143586324) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15906676933) (lf 9445795897723312766998) (lf 15906676933) (lf 15906676933)) (lf 3359023))) (node (node (node (lf 11074084997) (lf 3260783) (lf 11074084997) (lf 11074084997)) (node (lf 11142328842320922066958) (lf 112163608428616) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 122059348295822) (lf 129752774836304) (lf 122059348295822) (lf 122059348295822)) (node (lf 132507192058031) (lf 891820483057057848) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 95118293049477) (lf 13423108168) (lf 95118293049477) (lf 95118293049477)) (node (lf 93696104730989123407855654) (lf 7896071253637961613364) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 48934106603593) (lf 8707745983091911983112) (lf 48934106603593) (lf 48934106603593)) (node (lf 17114783975) (lf 135247849783376) (lf 17114783975) (lf 17114783975))) (node (node (lf 118207768879239) (lf 1144030862041055299) (lf 118207768879239) (lf 118207768879239)) (node (lf 4362592303) (lf 9372026965513663807564) (lf 4362592303) (lf 4362592303)) (node (lf 1843297) (lf 1044913185855307790) (lf 1843297) (lf 1843297)) (lf 3162371)) (node (node (lf 6778363941) (lf 8264916049926136627228) (lf 6778363941) (lf 6778363941)) (node (lf 57730333745223) (lf 1062939682415673380) (lf 57730333745223) (lf 57730333745223)) (node (lf 6912794663) (lf 1062939679261130788) (lf 6912794663) (lf 6912794663)) (lf 3408193))) (node (node (node (lf 4764852231) (lf 3187075) (lf 4764852231) (lf 4764852231)) (node (lf 1974447) (lf 131955757547606) (lf 1974447) (lf 1974447)) (node (lf 16309199059) (lf 1130534363923857512) (lf 16309199059) (lf 16309199059)) (node (lf 62129856913489) (lf 127550328864824) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 9597722761) (lf 17046986878) (lf 9597722761) (lf 9597722761)) (node (lf 3825655833) (lf 9371954894725486215220) (lf 3825655833) (lf 3825655833)) (node (lf 778323) (lf 1152996279988191240) (lf 778323) (lf 778323)) (node (lf 17181884660) (lf 9076870070726705397868) (lf 17181884660) (lf 17181884660))) (node (node (lf 31337759301641) (lf 105563317338136) (lf 31337759301641) (lf 31337759301641)) (node (lf 140750441922748) (lf 74772696489992) (lf 140750441922748) (lf 140750441922748)) (node (lf 942181) (lf 7231871355800711905300) (lf 942181) (lf 942181)) (lf 3195149)) (node (node (lf 127005875298439) (lf 8265105201110486532124) (lf 127005875298439) (lf 127005875298439)) (node (lf 128106595131529) (lf 1062940778772611099) (lf 128106595131529) (lf 128106595131529)) (node (lf 16175145189) (lf 9002902910864219226148) (lf 16175145189) (lf 16175145189)) (lf 3293515)))) (node (node (node (node (lf 1106053) (lf 3211609) (lf 1106053) (lf 1106053)) (node (lf 15772000427) (lf 117659421818926) (lf 15772000427) (lf 15772000427)) (node (lf 59928820162629) (lf 140754333728824) (lf 59928820162629) (lf 59928820162629)) (node (lf 132507057873101) (lf 9445795905419894161444) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 10268778629) (lf 774702703288090648) (lf 10268778629) (lf 10268778629)) (node (lf 29140480991253) (lf 7896125292435443646508) (lf 29140480991253) (lf 29140480991253)) (node (lf 134705007206549) (lf 6125057697579801018376) (lf 134705007206549) (lf 134705007206549)) (node (lf 16577896691) (lf 1044942872669519940) (lf 16577896691) (lf 16577896691))) (node (node (lf 117108257235091) (lf 1080962877555081268) (lf 117108257235091) (lf 117108257235091)) (node (lf 1564827) (lf 8265060184905422045248) (lf 1564827) (lf 1564827)) (node (lf 1810525) (lf 8781388846397831544844) (lf 1810525) (lf 1810525)) (lf 140204310388927)) (node (node (lf 1286299) (lf 7896071238244798824472) (lf 1286299) (lf 1286299)) (node (lf 125908377247941) (lf 1130533258238197772) (lf 125908377247941) (lf 125908377247941)) (node (lf 7852597349) (lf 82468741251094) (lf 7852597349) (lf 7852597349)) (lf 3244321))) (node (node (node (lf 872488965) (lf 3539297) (lf 872488965) (lf 872488965)) (node (lf 15906218155) (lf 116560447045686) (lf 15906218155) (lf 15906218155)) (node (lf 130306960629901) (lf 138001997561926) (lf 130306960629901) (lf 130306960629901)) (node (lf 69826438324271) (lf 1153012772662542374) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 9887797121270128132100) (lf 11543273516) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1098981675319574676) (lf 9371810776238875213870) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 103367511432038939215151126) (lf 882780298319167496) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2023543) (lf 1044943972181147718) (lf 2023543) (lf 2023543))) (node (node (lf 7822230218758660702340) (lf 1144019869408149568) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 4094009373) (lf 8265096218100487585864) (lf 4094009373) (lf 4094009373)) (node (lf 14832738461) (lf 6051207674188580175886) (lf 14832738461) (lf 14832738461)) (lf 8657838145)) (node (node (lf 158333969596440) (lf 94568469331996) (lf 158333969596440) (lf 158333969596440)) (node (lf 13490512007) (lf 90163711868955) (lf 13490512007) (lf 13490512007)) (node (lf 15369543845) (lf 747687703466000420) (lf 15369543845) (lf 15369543845)) (lf 3391797))) (node (node (node (lf 13221601413) (lf 3375473) (lf 13221601413) (lf 13221601413)) (node (lf 16040452267) (lf 131954818023496) (lf 16040452267) (lf 16040452267)) (node (lf 1071978770662473870) (lf 140754333728848) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 17114718443) (lf 1062957271447273528) (lf 17114718443) (lf 17114718443))) (node (node (lf 7527046286980775231620) (lf 14228414548) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 105015642742935) (lf 7822320306140008218676) (lf 105015642742935) (lf 105015642742935)) (node (lf 48934106505241) (lf 891787498916200456) (lf 48934106505241) (lf 48934106505241)) (node (lf 16577781943) (lf 1099008059235991632) (lf 16577781943) (lf 16577781943))) (node (node (lf 819738705199775878) (lf 1144046257687216240) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 8523341871) (lf 9372026976508780085344) (lf 8523341871) (lf 8523341871)) (node (lf 6510288977) (lf 9076861011850404134926) (lf 6510288977) (lf 6510288977)) (lf 3318163)) (node (node (lf 125906229502117) (lf 7379508363183486566428) (lf 125906229502117) (lf 125906229502117)) (node (lf 57729796874309) (lf 1153059504323035172) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638257831) (lf 1153011673150717988) (lf 15638257831) (lf 15638257831)) (lf 3178821))) (node (node (node (lf 10134560903) (lf 3416479) (lf 10134560903) (lf 10134560903)) (node (lf 1974465) (lf 139654083887216) (lf 1974465) (lf 1974465)) (node (lf 8929188018558074372242) (lf 1099008061853302892) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 13577380161132323242064) (lf 140746079010872) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 9530605704) (lf 864785697394393132) (lf 9530605704) (lf 9530605704)) (node (lf 516157) (lf 8855301946572114755638) (lf 516157) (lf 516157)) (node (lf 12765570287955020955674) (lf 9076861008551869251592) (lf 12765570287955020955674) (lf 12765570287955020955674)) (lf 2089211)) (node (node (lf 3825410069) (lf 117657945423896) (lf 3825410069) (lf 3825410069)) (node (lf 680003) (lf 1062934733338279944) (lf 680003) (lf 680003)) (node (lf 1892581) (lf 9002758786880050085908) (lf 1892581) (lf 1892581)) (lf 3162383)) (node (node (lf 1035927981061849222) (lf 98967589650476) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1044945627757707400) (lf 1130537658029604902) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7449976939) (lf 1062939679261327396) (lf 7449976939) (lf 7449976939)) (lf 3457357)))) (node (node (node (node (lf 1597573) (lf 3342681) (lf 1597573) (lf 1597573)) (node (lf 1417261) (lf 100067638165556) (lf 1417261) (lf 1417261)) (node (lf 59928551661581) (lf 138001863278660) (lf 59928551661581) (lf 59928551661581)) (node (lf 132507057823917) (lf 1044926379994841126) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 900803497552822404) (lf 918817891968114712) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 64325255864341) (lf 8855401020266358947884) (lf 64325255864341) (lf 64325255864341)) (node (lf 1098999269653364884) (lf 738665111585325064) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2007157) (lf 1153029265337024580) (lf 2007157) (lf 2007157))) (node (node (lf 99516339658901) (lf 900819991971561526) (lf 99516339658901) (lf 99516339658901)) (node (lf 2056371) (lf 8265096213702441074752) (lf 2056371) (lf 2056371)) (node (lf 6510321693) (lf 1152998479011184652) (lf 6510321693) (lf 6510321693)) (lf 9445881521099733975230)) (node (node (lf 1946329101) (lf 7822320290746845429784) (lf 1946329101) (lf 1946329101)) (node (lf 7822338331541218279556) (lf 85221681070094) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7852564549) (lf 1153003976569323542) (lf 7852564549) (lf 7852564549)) (lf 3326245))) (node (node (node (lf 1409392645) (lf 3342691) (lf 1409392645) (lf 1409392645)) (node (lf 15906349229) (lf 139650191573046) (lf 15906349229) (lf 15906349229)) (node (lf 1062970472097464460) (lf 1130534361642156102) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 13503521126143666995246) (lf 1098969576328855590) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 95118293049483) (lf 12080144436) (lf 95118293049483) (lf 95118293049483)) (node (lf 1499191) (lf 8265096203806836424750) (lf 1499191) (lf 1499191)) (node (lf 122609976533143) (lf 1044909887320424456) (lf 122609976533143) (lf 122609976533143)) (node (lf 13798732086116386390102) (lf 9076861042636729712710) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 47830433718291) (lf 954875276826345539) (lf 47830433718291) (lf 47830433718291)) (node (lf 12953559213) (lf 8855446071655795523656) (lf 12953559213) (lf 12953559213)) (node (lf 8523620447) (lf 7231862345302922264590) (lf 8523620447) (lf 8523620447)) (lf 17249067201)) (node (node (lf 319523) (lf 105563585773596) (lf 319523) (lf 319523)) (node (lf 1646665) (lf 891802896575283236) (lf 1646665) (lf 1646665)) (node (lf 7986815079) (lf 8781397866791225835556) (lf 7986815079) (lf 7986815079)) (lf 3473719))) (node (node (node (lf 7231862348606289805445) (lf 3277173) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 16040583343) (lf 123158993305676) (lf 16040583343) (lf 16040583343)) (node (lf 62128917192777) (lf 138004547862616) (lf 62128917192777) (lf 62128917192777)) (node (lf 140203773452463) (lf 1062958370958917688) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1215997189164187654) (lf 15033172003) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 1107989974220161174) (lf 8265060178308352278580) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 53332287234073) (lf 9445624753240890982408) (lf 53332287234073) (lf 53332287234073)) (node (lf 140204310192311) (lf 1071984262045827160) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 963870385950048390) (lf 6715317487938654404632) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 17114325175) (lf 1130493675550572552) (lf 17114325175) (lf 17114325175)) (node (lf 140752589668572) (lf 738671706507608084) (lf 140752589668572) (lf 140752589668572)) (lf 3449251)) (node (node (lf 1026915284114751620) (lf 8264961085922410414108) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 57729259970569) (lf 891803996086911014) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577781927) (lf 8560172045895129923620) (lf 16577781927) (lf 16577781927)) (lf 3293509))) (node (node (node (lf 11208351879) (lf 3539325) (lf 11208351879) (lf 11208351879)) (node (lf 7717969971) (lf 7527082324569524437036) (lf 7717969971) (lf 7717969971)) (node (lf 64327403610133) (lf 1153059509154873452) (lf 64327403610133) (lf 64327403610133)) (node (lf 16175194349) (lf 1108015258624950328) (lf 16175194349) (lf 16175194349))) (node (node (lf 12013707411) (lf 954857684640227372) (lf 12013707411) (lf 12013707411)) (node (lf 516147) (lf 8265060179407863906358) (lf 516147) (lf 516147)) (node (lf 2056413) (lf 6051171644292049518604) (lf 2056413) (lf 2056413)) (lf 1711438234930479196)) (node (node (lf 3825410057) (lf 8264916047727113371672) (lf 3825410057) (lf 3825410057)) (node (lf 1728707) (lf 1130538755527983112) (lf 1728707) (lf 1728707)) (node (lf 1876131) (lf 9076861015148939018260) (lf 1876131) (lf 1876131)) (lf 3195157)) (node (node (lf 7046750245) (lf 112161729380396) (lf 7046750245) (lf 7046750245)) (node (lf 12175328511995280900106) (lf 108862053597240) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 16040943819) (lf 1153011673150914596) (lf 16040943819) (lf 16040943819)) (lf 3211601)))) (node (node (node (node (lf 1597575) (lf 3473755) (lf 1597575) (lf 1597575)) (node (lf 11068316684945203691532) (lf 116560312827956) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 100344827939109294114947084) (lf 1130531062973005892) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 8855504637150434525356) (lf 882796791798988838) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 11476770955) (lf 10469531676) (lf 11476770955) (lf 11476770955)) (node (lf 93091568025198314593337364) (lf 7822230230848925761582) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1761367) (lf 9445471630853560107016) (lf 1761367) (lf 1761367)) (node (lf 13724904574675183108148) (lf 9445795923012080205892) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 117110136316053) (lf 900825489529700416) (lf 117110136316053) (lf 117110136316053)) (node (lf 1548349) (lf 8855401031261475225664) (lf 1548349) (lf 1548349)) (node (lf 761933) (lf 76971720179724) (lf 761933) (lf 761933)) (lf 8658083953)) (node (node (lf 990878240020267148) (lf 8265060162915189489688) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1630279) (lf 1130493676355878932) (lf 1630279) (lf 1630279)) (node (lf 16443580645) (lf 1153003976569520150) (lf 16443580645) (lf 16443580645)) (lf 3375405))) (node (node (node (lf 4630683653) (lf 3309929) (lf 4630683653) (lf 4630683653)) (node (lf 1433647) (lf 117660629778496) (lf 1433647) (lf 1433647)) (node (lf 16040845511) (lf 5906235419) (lf 16040845511) (lf 16040845511)) (node (lf 16175194347) (lf 9003074048749571244070) (lf 16175194347) (lf 16175194347))) (node (node (lf 13758472325) (lf 12886237248) (lf 13758472325) (lf 13758472325)) (node (lf 65424767508503) (lf 8264961099116549947444) (lf 65424767508503) (lf 65424767508503)) (node (lf 1108007568553951382) (lf 7305793433487435923464) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 13798732086115580952630) (lf 127550328864848) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 10256777044238889312262) (lf 1080976073842098252) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 12684992669) (lf 8855392030659290234956) (lf 12684992669) (lf 12684992669)) (node (lf 17114603743) (lf 8560027918612425900046) (lf 17114603743) (lf 17114603743)) (lf 17248952545)) (node (node (lf 1400995) (lf 117658213859356) (lf 1400995) (lf 1400995)) (node (lf 40136939708425) (lf 90170356072484) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449927751) (lf 891802890870915108) (lf 7449927751) (lf 7449927751)) (lf 3473723))) (node (node (node (lf 2617319431) (lf 3277175) (lf 2617319431) (lf 2617319431)) (node (lf 8781505959233624260750) (lf 123159530176596) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1513271053890756680) (lf 138005219033176) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 1974385) (lf 127550328799288) (lf 1974385) (lf 1974385))) (node (node (lf 1171595) (lf 16107044899) (lf 1171595) (lf 1171595)) (node (lf 3825655861) (lf 8855392017465150701620) (lf 3825655861) (lf 3825655861)) (node (lf 12691792317210304249880) (lf 1044909887320686600) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 17249001705) (lf 1153052355081388120) (lf 17249001705) (lf 17249001705))) (node (node (lf 48929945346069) (lf 94568200896536) (lf 48929945346069) (lf 48929945346069)) (node (lf 8657575993) (lf 137997836550152) (lf 8657575993) (lf 8657575993)) (node (lf 17181712606) (lf 738671708655091732) (lf 17181712606) (lf 17181712606)) (lf 3178761)) (node (node (lf 3691372583) (lf 8855337961075482624028) (lf 3691372583) (lf 3691372583)) (node (lf 57730333745161) (lf 91269867700262) (lf 57730333745161) (lf 57730333745161)) (node (lf 13282160193960349040712) (lf 9445615761434799013924) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3227975))) (node (node (node (lf 13356032135) (lf 3441023) (lf 13356032135) (lf 13356032135)) (node (lf 16308936883) (lf 7527091331768779194412) (lf 16308936883) (lf 16308936883)) (node (lf 102762974726248130400632852) (lf 9445372551661757775880) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 141303419347177) (lf 891820483728162884) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1220629) (lf 1080971124496269356) (lf 1220629) (lf 1220629)) (node (lf 11584834534455200006170) (lf 9371954895824997842998) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 2056415) (lf 6125057699778824273932) (lf 2056415) (lf 2056415)) (lf 1711431637323710524)) (node (node (lf 84122774184073) (lf 7822230218754297856024) (lf 84122774184073) (lf 84122774184073)) (node (lf 97926681115943860034904130) (lf 1130511268005314572) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1892515) (lf 7305649325995941199894) (lf 1892515) (lf 1892515)) (lf 3326231)) (node (node (lf 3825508361) (lf 131952938975276) (lf 3825508361) (lf 3825508361)) (node (lf 1925323) (lf 127553751547960) (lf 1925323) (lf 1925323)) (node (lf 7584194667) (lf 1098968476817227812) (lf 7584194667) (lf 7584194667)) (lf 3342673))))) (node (node (node (node (node (lf 155655) (lf 3408215) (lf 155655) (lf 155655)) (node (lf 3154485291) (lf 109962840309806) (lf 3154485291) (lf 3154485291)) (node (lf 59928551710789) (lf 138005084799032) (lf 59928551710789) (lf 59928551710789)) (node (lf 7315693613) (lf 9445777891021384646692) (lf 7315693613) (lf 7315693613))) (node (node (lf 10268778631) (lf 10939990040) (lf 10268778631) (lf 10268778631)) (node (lf 31339638579237) (lf 8855301941074556616748) (lf 31339638579237) (lf 31339638579237)) (node (lf 134704470319253) (lf 9002677715489687502856) (lf 134704470319253) (lf 134704470319253)) (node (lf 1990771) (lf 107758045757508) (lf 1990771) (lf 1990771))) (node (node (lf 83418980840614172431630340) (lf 864790095440904244) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 2056381) (lf 8855337980866691924032) (lf 2056381) (lf 2056381)) (node (lf 2056395) (lf 738667310608580620) (lf 2056395) (lf 2056395)) (lf 14093889002892771967038)) (node (node (lf 10268885128) (lf 8855256894083166552088) (lf 10268885128) (lf 10268885128)) (node (lf 117111747322053) (lf 137998105247756) (lf 117111747322053) (lf 117111747322053)) (node (lf 8929278100447367282850) (lf 747680005273993238) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3490077))) (node (node (node (lf 1597587) (lf 3473761) (lf 1597587) (lf 1597587)) (node (lf 11068532865973856010252) (lf 105565330604086) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 130306960629957) (lf 1153029265336860699) (lf 130306960629957) (lf 130306960629957)) (node (lf 62129856929839) (lf 9002902911963730853926) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 42334217805837) (lf 1008895937198424092) (lf 42334217805837) (lf 42334217805837)) (node (lf 134702322458773) (lf 7896071250339426730030) (lf 134702322458773) (lf 134702322458773)) (node (lf 65426780905495) (lf 8707610875103090622472) (lf 65426780905495) (lf 65426780905495)) (node (lf 16443416757) (lf 1044943972181082182) (lf 16443416757) (lf 16443416757))) (node (node (lf 6641530511650192507012) (lf 963875879145463872) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 4094074925) (lf 8265060189303468556360) (lf 4094074925) (lf 4094074925)) (node (lf 15101304989) (lf 9076861010750892507148) (lf 15101304989) (lf 15101304989)) (lf 70927023611969)) (node (node (lf 6509797401) (lf 8855446045267516456984) (lf 6509797401) (lf 6509797401)) (node (lf 12027736550504384708614) (lf 1130537656821645332) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15906676901) (lf 747687701855387684) (lf 15906676901) (lf 15906676901)) (lf 3457327))) (node (node (node (lf 13221568645) (lf 3285391) (lf 13221568645) (lf 13221568645)) (node (lf 11142328850567594852366) (lf 116561655005256) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 130855441318030) (lf 138004547862608) (lf 130855441318030) (lf 130855441318030)) (node (lf 17114734831) (lf 107757508788280) (lf 17114734831) (lf 17114734831))) (node (node (lf 112710479093893) (lf 13422362691) (lf 112710479093893) (lf 112710479093893)) (node (lf 93696104730989123407855638) (lf 8265006135112823734324) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 48934106603545) (lf 9002893888271801679880) (lf 48934106603545) (lf 48934106603545)) (node (lf 17114783959) (lf 140746079010896) (lf 17114783959) (lf 17114783959))) (node (node (lf 118209782161559) (lf 1080987066810892384) (lf 118209782161559) (lf 118209782161559)) (node (lf 8523358271) (lf 8855401042256591503444) (lf 8523358271) (lf 8523358271)) (node (lf 6510338137) (lf 1152999578522812430) (lf 6510338137) (lf 6510338137)) (lf 3187075)) (node (node (lf 3557072901) (lf 8264925057125391384604) (lf 3557072901) (lf 3557072901)) (node (lf 48933166964745) (lf 1130533259848810532) (lf 48933166964745) (lf 48933166964745)) (node (lf 16040927463) (lf 1071946878650089508) (lf 16040927463) (lf 16040927463)) (lf 3473729))) (node (node (node (lf 4764917767) (lf 3219847) (lf 4764917767) (lf 4764917767)) (node (lf 1581229) (lf 139652339056726) (lf 1581229) (lf 1581229)) (node (lf 14295916691) (lf 1130537662458789992) (lf 14295916691) (lf 14295916691)) (node (lf 62129722695761) (lf 129749620555832) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1171597) (lf 17046683715) (lf 1171597) (lf 1171597)) (node (lf 4362543157) (lf 9372026952319524274228) (lf 4362543157) (lf 4362543157)) (node (lf 778315) (lf 8707908112678497615880) (lf 778315) (lf 778315)) (lf 16510779624)) (node (node (lf 48929945346057) (lf 109961363914776) (lf 48929945346057) (lf 48929945346057)) (node (lf 565315) (lf 137997836812296) (lf 565315) (lf 565315)) (node (lf 942183) (lf 747678907372978196) (lf 942183) (lf 942183)) (lf 3244301)) (node (node (lf 819750800901554310) (lf 8855446047466539712540) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 127556839325892) (lf 1062940781927301158) (lf 127556839325892) (lf 127556839325892)) (node (lf 15638241481) (lf 9445624768634053771300) (lf 15638241481) (lf 15638241481)) (lf 3375437)))) (node (node (node (node (lf 1138821) (lf 3227993) (lf 1138821) (lf 1138821)) (node (lf 11745452171) (lf 123156980039726) (lf 11745452171) (lf 11745452171)) (node (lf 44535388872717) (lf 891820488761327684) (lf 44535388872717) (lf 44535388872717)) (node (lf 132507057873069) (lf 9445831934216913190948) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 13490004101) (lf 810737553325326360) (lf 13490004101) (lf 13490004101)) (node (lf 64324987412517) (lf 8265060173910305767468) (lf 64324987412517) (lf 64324987412517)) (node (lf 134704470204565) (lf 738665109437841416) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577880275) (lf 1062957271447437380) (lf 16577880275) (lf 16577880275))) (node (node (lf 99516339626131) (lf 1080962874132160564) (lf 99516339626131) (lf 99516339626131)) (node (lf 2056383) (lf 8855355995265201438784) (lf 2056383) (lf 2056383)) (node (lf 6510321749) (lf 9445471633052583362572) (lf 6510321749) (lf 6510321749)) (lf 140204310257855)) (node (node (lf 1269907) (lf 8265006119719660945432) (lf 1269907) (lf 1269907)) (node (lf 117111747289221) (lf 1130537656284774412) (lf 117111747289221) (lf 117111747289221)) (node (lf 7047258181) (lf 1044917583901818902) (lf 7047258181) (lf 7047258181)) (lf 3277089))) (node (node (node (lf 1409359877) (lf 3162467) (lf 1409359877) (lf 1409359877)) (node (lf 12684992677) (lf 117659958689846) (lf 12684992677) (lf 12684992677)) (node (lf 1062970472097464516) (lf 1044943975603830854) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 69826438291503) (lf 1044926379995103270) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 10537246859) (lf 11678277678) (lf 10537246859) (lf 10537246859)) (node (lf 1098977826827436180) (lf 7527172397661583638574) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 135804116164807) (lf 891787497708126216) (lf 135804116164807) (lf 135804116164807)) (node (lf 69826975260759) (lf 1071965570348023878) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 7822230220957683957892) (lf 918844286085726280) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 499757) (lf 8855392028460266979400) (lf 499757) (lf 499757)) (node (lf 1008927826794610844) (lf 675618013189423118) (lf 1008927826794610844) (lf 1008927826794610844)) (lf 70926084087873)) (node (node (lf 158336117080088) (lf 95667980976156) (lf 158336117080088) (lf 158336117080088)) (node (lf 15503909063) (lf 90170355810340) (lf 15503909063) (lf 15503909063)) (node (lf 9003074085041038983332) (lf 747687704002871332) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3424565))) (node (node (node (lf 11074183301) (lf 3408241) (lf 11074183301) (lf 11074183301)) (node (lf 12819226791) (lf 139651399532616) (lf 12819226791) (lf 12819226791)) (node (lf 53331750395977) (lf 138004279394392) (lf 53331750395977) (lf 53331750395977)) (node (lf 140203773485231) (lf 1098986069003108408) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1171471) (lf 14227767363) (lf 1171471) (lf 1171471)) (node (lf 135801968320663) (lf 8265042163909842763828) (lf 135801968320663) (lf 135801968320663)) (node (lf 53332287332425) (lf 8560181037701221892104) (lf 53332287332425) (lf 53332287332425)) (node (lf 16577650871) (lf 1108015258624950352) (lf 16577650871) (lf 16577650871))) (node (node (lf 963853893275631750) (lf 85772107743256) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 12953575607) (lf 1130480481410842632) (lf 12953575607) (lf 12953575607)) (node (lf 8657838169) (lf 6051207677487115059220) (lf 8657838169) (lf 8657838169)) (lf 3326211)) (node (node (lf 125906229436549) (lf 7822230220953321111580) (lf 125906229436549) (lf 125906229436549)) (node (lf 44535120437257) (lf 91269867438118) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040911047) (lf 7305793448880598712356) (lf 16040911047) (lf 16040911047)) (lf 3195205))) (node (node (node (lf 11208302727) (lf 3441021) (lf 11208302727) (lf 11208302727)) (node (lf 131954281660588) (lf 7527055302971760164908) (lf 131954281660588) (lf 131954281660588)) (node (lf 1744981) (lf 1130537662727225452) (lf 1744981) (lf 1744981)) (node (lf 13577380161132323209296) (lf 1062977062656868408) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 1204243) (lf 864785690951942188) (lf 1204243) (lf 1204243)) (node (lf 499763) (lf 9371810780636921724982) (lf 499763) (lf 499763)) (node (lf 1827037) (lf 9445795890026731372552) (lf 1827037) (lf 1827037)) (lf 2056435)) (node (node (lf 5972893717) (lf 123155503644696) (lf 5972893717) (lf 5972893717)) (node (lf 1614019) (lf 1130533257969762312) (lf 1614019) (lf 1614019)) (node (lf 1925349) (lf 81369766494228) (lf 1925349) (lf 1925349)) (lf 3211535)) (node (node (lf 8486322024707295297670) (lf 100067101294636) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 127556839325832) (lf 1153059504457252902) (lf 127556839325832) (lf 127556839325832)) (node (lf 16040960235) (lf 1071946878650286116) (lf 16040960235) (lf 16040960235)) (lf 3490125)))) (node (node (node (node (lf 1138823) (lf 3359067) (lf 1138823) (lf 1138823)) (node (lf 24741897609229) (lf 105565196386356) (lf 24741897609229) (lf 24741897609229)) (node (lf 100344827939109294114947140) (lf 107758045659163) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 130307497500845) (lf 1062940778772758566) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1006739467) (lf 954852741401444376) (lf 1006739467) (lf 1006739467)) (node (lf 64324987297813) (lf 8855446056262632734764) (lf 64324987297813) (lf 64324987297813)) (node (lf 1098995421161226388) (lf 8560027915313891016712) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 7852679253) (lf 9076843027138708570180) (lf 7852679253) (lf 7852679253))) (node (node (lf 117108525703317) (lf 900819985864613942) (lf 117108525703317) (lf 117108525703317)) (node (lf 2056363) (lf 8855392024062220468288) (lf 2056363) (lf 2056363)) (node (lf 6241820749) (lf 882782498684698636) (lf 6241820749) (lf 6241820749)) (lf 9445881521099197104318)) (node (node (lf 85837127663780156267462668) (lf 7896107267041817853976) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 8412634141899923931268) (lf 1130511268139532302) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7852564517) (lf 8707745990788493377558) (lf 7852564517) (lf 7852564517)) (lf 3227943))) (node (node (node (lf 2483134469) (lf 3178857) (lf 2483134469) (lf 2483134469)) (node (lf 15906218125) (lf 109964048269376) (lf 15906218125) (lf 15906218125)) (node (lf 8707854107422429315212) (lf 1130537660177088582) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 13503584177088541540398) (lf 1153012772662607910) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 112711552835723) (lf 12215148598) (lf 112711552835723) (lf 112711552835723)) (node (lf 65424767508531) (lf 8855446057362144362542) (lf 65424767508531) (lf 65424767508531)) (node (lf 135804116066455) (lf 1062924286098341896) (lf 135804116066455) (lf 135804116066455)) (node (lf 13798732086116386390070) (lf 9445795924111591833670) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 47832447000599) (lf 1008918473160097859) (lf 47832447000599) (lf 47832447000599)) (node (lf 12953559197) (lf 9371954905720602493000) (lf 12953559197) (lf 12953559197)) (node (lf 8523604055) (lf 7305649321597894688782) (lf 8523604055) (lf 8523604055)) (lf 141304358904033)) (node (node (lf 417827) (lf 109961632350236) (lf 417827) (lf 417827)) (node (lf 44535120453701) (lf 1130512369127571492) (lf 44535120453701) (lf 44535120453701)) (node (lf 7047274567) (lf 9002758795676143108132) (lf 7047274567) (lf 7047274567)) (lf 3359035))) (node (node (node (lf 1105927) (lf 3342709) (lf 1105927) (lf 1105927)) (node (lf 16040452239) (lf 131955086458956) (lf 16040452239) (lf 16040452239)) (node (lf 12396716473473078755400) (lf 130852286480472) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 16040911023) (lf 1098987168514752568) (lf 16040911023) (lf 16040911023))) (node (node (lf 148437156880394) (lf 15033720928) (lf 148437156880394) (lf 148437156880394)) (node (lf 1107986125593821334) (lf 8855355988668131672116) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 12691792317210438565960) (lf 74772696924168) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 9372058511608756486326) (lf 1071986461069115480) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1253401) (lf 7379400274593406222360) (lf 1253401) (lf 1253401)) (node (lf 17114325167) (lf 747682759421771784) (lf 17114325167) (lf 17114325167)) (node (lf 15101313244) (lf 7231862348601457147924) (lf 15101313244) (lf 15101313244)) (lf 3482023)) (node (node (lf 1026919682161262724) (lf 8265006121918684200988) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 57730333810761) (lf 1130512369261789222) (lf 57730333810761) (lf 57730333810761)) (node (lf 15503777959) (lf 8707745998485074772004) (lf 15503777959) (lf 15503777959)) (lf 3342661))) (node (node (node (lf 13355835527) (lf 3359103) (lf 13355835527) (lf 13355835527)) (node (lf 92487031301390908245950482) (lf 7822230229749414133804) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 64327135043605) (lf 6051171642093026263048) (lf 64327135043605) (lf 64327135043605)) (node (lf 141303419363561) (lf 1153051255569743928) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 14161191059) (lf 1008900885470511148) (lf 14161191059) (lf 14161191059)) (node (lf 516139) (lf 8855355989767643299894) (lf 516139) (lf 516139)) (node (lf 1810587) (lf 6051198665889813790732) (lf 1810587) (lf 1810587)) (lf 1711438234930479164)) (node (node (lf 5972893705) (lf 8855211858086892765208) (lf 5972893705) (lf 5972893705)) (node (lf 1613893) (lf 1153059502443986952) (lf 1613893) (lf 1613893)) (node (lf 1925351) (lf 6125057705276382412822) (lf 1925351) (lf 1925351)) (lf 3277077)) (node (node (lf 3825524745) (lf 116559775957036) (lf 3825524745) (lf 3825524745)) (node (lf 1679563) (lf 138001997414456) (lf 1679563) (lf 1679563)) (node (lf 16040943787) (lf 1044925280483475492) (lf 16040943787) (lf 16040943787)) (lf 3244369)))) (node (node (node (node (lf 1204363) (lf 3490139) (lf 1204363) (lf 1204363)) (node (lf 11068532865973856059428) (lf 117659824472116) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 100344827939107644646129676) (lf 1062957274601717828) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1080994218401956012) (lf 882796792335859750) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 11476787339) (lf 13087506460) (lf 11476787339) (lf 11476787339)) (node (lf 93091568025196665124454420) (lf 8264952088618760306734) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 52232775720983) (lf 747672308692598792) (lf 52232775720983) (lf 52232775720983)) (node (lf 16443662549) (lf 9003083072441500418116) (lf 16443662549) (lf 16443662549))) (node (node (lf 99516339626117) (lf 918839888039215168) (lf 99516339626117) (lf 99516339626117)) (node (lf 4362575925) (lf 9371909865326282195008) (lf 4362575925) (lf 4362575925)) (node (lf 6241755165) (lf 1062926485121859596) (lf 6241755165) (lf 6241755165)) (lf 8658083937)) (node (node (lf 990895282651873428) (lf 8855355973274968883224) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12027736550504451858498) (lf 137998641856532) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 15638241477) (lf 1062931982679998486) (lf 15638241477) (lf 15638241477)) (lf 3391789))) (node (node (node (lf 4630814725) (lf 3195245) (lf 4630814725) (lf 4630814725)) (node (lf 61026049777679) (lf 123158187999296) (lf 61026049777679) (lf 61026049777679)) (node (lf 14966907023) (lf 16845045840) (lf 14966907023) (lf 14966907023)) (node (lf 132507192090799) (lf 9076861025044543668262) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 11611119757) (lf 12885450816) (lf 11611119757) (lf 11611119757)) (node (lf 65424633258023) (lf 8855256909476329340980) (lf 65424633258023) (lf 65424633258023)) (node (lf 1108003719927611542) (lf 882780299124572168) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 17114783987) (lf 129749620555856) (lf 17114783987) (lf 17114783987))) (node (node (lf 100615582834835) (lf 1008922871206674499) (lf 100615582834835) (lf 100615582834835)) (node (lf 864795044384964764) (lf 8855401037858544992332) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 1827031) (lf 8707601871202370748430) (lf 1827031) (lf 1827031)) (lf 17248952513)) (node (node (lf 1466531) (lf 123155772080156) (lf 1466531) (lf 1466531)) (node (lf 48933703852103) (lf 137999715860516) (lf 48933703852103) (lf 48933703852103)) (node (lf 7449927719) (lf 90165322645540) (lf 7449927719) (lf 7449927719)) (lf 3506491))) (node (node (node (lf 4764803079) (lf 3309943) (lf 4764803079) (lf 4764803079)) (node (lf 12953444525) (lf 131955623329876) (lf 12953444525) (lf 12953444525)) (node (lf 12396716473473078755400) (lf 140754333728856) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 62129856946281) (lf 129749620490296) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 11745222791) (lf 16107462768) (lf 11745222791) (lf 11745222791)) (node (lf 31339772813337) (lf 9371900851529957670964) (lf 31339772813337) (lf 31339772813337)) (node (lf 778333) (lf 1062924286098604040) (lf 778333) (lf 778333)) (node (lf 17248985321) (lf 1153055653616320600) (lf 17248985321) (lf 17248985321))) (node (node (lf 1677910025) (lf 95667712540696) (lf 1677910025) (lf 1677910025)) (node (lf 11806492703664705601592) (lf 1130511267736879112) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 17181712604) (lf 8560027921910960783380) (lf 17181712604) (lf 17181712604)) (lf 3211529)) (node (node (lf 88859811120685952352403462) (lf 8265060165114212745244) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 128106595147973) (lf 137999850078246) (lf 128106595147973) (lf 128106595147973)) (node (lf 16175145191) (lf 891802891542118436) (lf 16175145191) (lf 16175145191)) (lf 3260743))) (node (node (node (lf 7305658333200028598407) (lf 3473791) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 12282388627) (lf 8264961094718503436332) (lf 12282388627) (lf 12282388627)) (node (lf 102762974726246480931749908) (lf 6051198663690790535176) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16175177961) (lf 891820484265033796) (lf 16175177961) (lf 16175177961))) (node (node (lf 46731190542357) (lf 1144008871808360492) (lf 46731190542357) (lf 46731190542357)) (node (lf 1564861) (lf 9372026953419035902006) (lf 1564861) (lf 1564861)) (node (lf 1826971) (lf 738667308461096972) (lf 1826971) (lf 1826971)) (lf 2089087)) (node (node (lf 84122707067016) (lf 8264952076524132401176) (lf 84122707067016) (lf 84122707067016)) (node (lf 97926090784102505085681668) (lf 891789696731144204) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1990891) (lf 738672807629848598) (lf 1990891) (lf 1990891)) (lf 3375389)) (node (node (lf 7046897701) (lf 139649520484396) (lf 7046897701) (lf 7046897701)) (node (lf 1663115) (lf 138004279394360) (lf 1663115) (lf 1663115)) (node (lf 7315742797) (lf 1153011673150980132) (lf 7315742797) (lf 7315742797)) (lf 3375445))))))
set_option maxRecDepth 524288 in
private def p29121 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f043e7884b10c23e346f886df1bea1c0435b85690c713fde2cd85c91bd236fc0fb817b074636b46ef81bb03da0b3c33f8ff71afe17ac3e7805b07be219c6e8875f006602127ffc867106215aa35cc1bb03d918ce8018fff0d7237b46f48dbf0b9606ec0f5823d1be605ec7f882511bde34e402c86331ba20f7c2cf90068c6716ec2f68033010a1d7c3b088670f821f3c4258f8d1be21b7c6fa86610e0218ca803c5cb200b09942f546b98b960dc45dd8dbf03ee36b40dd81ed03d63fc436786c304960ecc2f386b90b0d3ffe6ef8fff0b9a400e6d6900183ee36fa7ffcde91b7e0e8e02f836903ee05ec6d681bb03d63fc411e82511bde34e42de83a30fb21f74432885b0eba1dc4042800101a93fee02f836909460e943ec87df10ca211c3ae877b1ff53ff63ed8fa09ff70214001813a9ff312dc6bf46bd84220c6a35cc3fd0bf1159e35e85670d713fde2e583710d9e1b6c1d98df107be37447fac0331f193fce1b485c109420e927f8c2531ebd3fbe12981ea9fdb3cb43ed4fe98fc23fa42ee4feb89f610ba7f4c82110793e361b3859508e20e0a260c37107c23e3225fc4bf09f213027f2c07d0bae0dc41f08047076614fc7f2817d097a118c1cc859f0dcd3f9603e85d707c20dc41d98df10376356c7f281471e553f9629f849d008e055c6f98d7f1b7e3f946f5859f07323f9e23184bc9fcb16d40788689057a1aec43087c10efa04ec03080e31a713f8e2398382905f0dbc417413986d20e9409c8fd90fbd129e2e084a707493f86036809485b3174c03883b285af0b5c18482d89fbf018409c47978f2e3f7642d8770829b0044006814c9fb700340a74fd9908e1dea159c6c70d920542157c2b306020aba7ebc53f075212e27eac5231fa714e42ab4f2b80fa3caa7e8c1170a5612527e7c53b0ab51ad62b586b51062219c42c4f338a86191c3884a7386ae3cca0a9c325065e29ca0a8c153003205427e6c6c91ec13f2e0dc804b03a13f261fb84449f8f1cf42ae46238a46155a30fc6230ade187a7e2c2231f8721c43d0c8530f411e8e3e587a2848f081c1234fc18b5a07627dfc4850a153ef61a982d09f7703cc0a74fb98ada15bc32d4fb78e8215727d8c4fd08893be677c82468f3f3ec43cf4f1b8b4a3c6a7dac0f302593ece29f850a9f170bf47c588689f6321b443d4fa982223ea20f7c5d503dd3ebe2928f7e9f5b13bc27984428abf0dbc2918525073515762af84ef0ab93eae16387b390fa218c3d94fa98a563b9a7d3c18d03413e9623286929f4706f410580289f4317147cfc36907451c2e12a870b0cb53e7602884949f370da403483a490ab211c42a4f9984f20c6a3ccc1bb0ba2161a3a6c7990e9a1f841d34f978ba201bc0f547fb90421fea7cacf850fe53e4e1ed83c116c12e9e6038291174d3e4623c8f8f90de200e43188029f1b011c1cc468f8b0e1bbc347850a9f1721e43db4f2183663c840e44f89868a0d7a7c3c3250ded0e061b383809f0b21943ec4f8389ee14242184d5182d6057c0ba8d509f030d9c2c783cd070126860b7847313413dfe29d85569efb03cc0944f7b8a520e1c21844e186a21bb435f87350e29108619786090df5106e20d84e108413de628784cf0aa53dde28e86011de13dd61a887169353269c38e89a8969b2d34591871d16412d363958721169904c61fe86f10a86193438b830b0bf104ae095801102613dce02883949ee31bb435f871509f21a4a7b7ceeb10453db61ab87189ed7167c1c94f698b4217aa7b3c1bb03d53d961288f638376175c0f54f6186aa1c4a7afc1bb0b9a07aa7aec52908693d6e35386e69eb309e4169481180a204b23a5c74b102213627a4c18d1e911c6637687189eaf06ec0f34f5586de06e402980289ea7118c2854f518a52142a3bac8670ee9210e43288429e9f16b402983968fab20843ea479581ea0c6a3a8c7510f2902860c880a09e9b093c125831a9e97211c4084f498a160c1c0d14f4383763d0a7a3c5251e8b0fdc2184f4383da17342eb83ec9e83007c0aa4f3f8baa07b279ec0f302993cee19e819e9e73048408880289e6f043408d8028833f14ac0cf4f358a52124a792c18d1e493cce37685430cb21c5a798c1bb0bae07ba3b3c7d110b61d9a797c52b022e126a791c18d1e45210642d88409e5b219c3e74f2b8bae07b2794c84110b61f42402c87910093c9e436879e90133bb441247558eaa2022792c52d1e470cdc0d04f218faa20843c94f1f8f9e219c4064ee98a5a3ba2389c6ed0e253c763e7886710713c6e2f7861a90ef21dc3364f198f5e218c437486b8eb221ca3a9c86b0c061d4c427867090ef21dc43c884c9e2f04941c7849a90a33c2c30188710cda1d5e3ab88509e170cb47854f159dd621a2789c1bd037e0c6a77fc3431dfd1e0643687809e233c1c1af47ad90da1eb2787c46109593bbe77786709e1b180c1114f0b8a42180c37d4f0984f20826104833906353c1e77687c49e0b26dc4b38a191e070cec08a8ee69e0306840ce833b02593bfe13982c69dfb148437c4efb823a0622417c5a907311f26441835f0eb71d6c3e447478e8e20bc2b54ef98e0e3bde43f87a790a61e9a3d2c8790f493bd607980289de7118c24a4ef18cda1bec777c84f1ddb21b44354eeb90f221da774c18d01960cf40d047598eb21e1a0cfc18d022e067a773c18d033d) (ReplayFast.packedGroup 6 0x15a642f875c8acf128c1d244b18cb23db20aec0f102ba04ea21fc4b32005068621f850a82e70dc403d84b70765015e6f5874d0b960dc402b83b51b7e05cc6d681b5034201c41d9849d1ff237a425885890b3e16742cd8dd11be237b41b384710ace37cc34485690b861aec42c886710621f3c2b585ff070915a601c80eb1a09159e0b98dad1b7e37ac6f4874d00ae0ed42e58371034201c41d98ff90dba1b3c6fa855d0a9e28c2258cdbf02e636b43a68deb0b96015c1da8371034201c41d98ff9093a15a46f985c30bd6197433f86790d0637b46f78df50bda1c042b384b10c6115a63a68057076a37ac2e58371034201c41d98dbf02e636b47fc86cf0bd619e46f780e904ca34e411f8a02873314a424a41a182e6204c6d641739b7e37ac3a685cb06e2015c1da8bb9037601f41d9849d1bd20e640f581ed056a1b3c6f985bb1be21a240d08d5b055e05cc14a8569008e3f9404a45699ab637c46f48dd108e2125c48a897d10ae051c3e08d7f0ef215a20d0c37100fa0ecc29f8043012a05f40d045bb847a37ac3a685cb00ae0ed436f859d1bea17ac32e864b1bde16ec38085670c6e12c642e884710890e663a68deb00fa3fc43a68dbf19263e748008fdf1be637bc2dd8df10d1237ac6f4805707a637442cf874d00fa403c2e583b506e20ecc24e86bb10c21f043be899508c612c41cc8d7f00a2016c80549958e9a37ac2e58057076a0dc403e83b31bd20f4c6e8859f0a7e26546f5874d00fa4022800cdeb00ae1d3403e83b50b960dc41d98ff78d9e40927cecdeb0e9a01f47f88deb0db637cc36f8df51bd2015c1e98dd10b3e1d346f78f9d1fbf0ad48124f9d8e0216ec6f5874d00fa172c02b83b506e20ecc24e856710ba211c4228f5f0bd608f432e8636932b112427983f7072e3e747b549178cf217aa41fc867107d1d366ef836900ae0ed46f58dbf1bd20f1c1dc8c931ba2167c0748d3900ca245c2f585b10b9a171c2e48dad1bde37cc0da823f09420aec3a681de922f19e4223444b87ee142a223c44709f6112a48ac59508ee1a7242fc0d5102b21943b6455b8e6e14f42ad47b781c607aa0adc8790f6e0bf202bc15b00ae01f46d6807110274004649405782b6015c6f5456981e205741cfc473007a041a02bcddf06d2015c6df839f00da01bc6bf8dad057217146f4816920550e7e6df8c930ad236fc02b807900ea35fc69c8ddf1bd2128c649817b073e37cc36e8df51026000c7ef854f0efa40b426d4813894605ec04287610f8220547fb456983ee36b22b2c59b0bde19cc30e45618ac23e7a1d1c7610f821f8c1d0c36907410e7e15e856882b70e8c6498deb073e172c1b883e3076612746df815b096e12c46f48df30aca025402380431ba2356c2398173132a136481384930d4e204c36f852312f620846fa899905ba217c38f85668acb172c1b883e30766056c25b8df31bd236fc29f849d02ae05f40a381411ab640946d68ff90b86245448b8565011a3744014859f01ba0ffc2f58679089140960dd8f2a82b736fc2e5837107c60ecc29f8d7f204a025402380431ba2356c0ad90270db637a425e847308c62652812cdbf06e20ecc29f8bb90306010c0d08dad0b823fe451441a186e206ec0f58f2b06a61b3c16a84bd060209e413f84f108c604bc01480af03411e5e3cb80d48b831b3c16b449b82fa02521cfc3a3192637ac6ef8dbf204a40bc2f183e51bd20e7c6d681791ba237a46df90291bd21b7436d8df51be211c42a784dd101a219c07587cf1a0a00e47c64497892e13c424d439f9b7e05e40dd81ed059e37cc25085c1056a0da41cf456588e600f426c880d1026219c41087cf10be0e0c2b286baa05f377c812902f1b7e37a48188dad012a010c6ad8173204e1b6c814d0291be540c66f48ddf037617340f68095059e011c0218df31ba2356c250847302e626544cb8463092613bc25c502f9b7e055c0be8de9205e36b48148df3012640c2814c5c500d2128415d90291fe540c66ad8de91b7e1b7436d8df50aba37c4157854f052a2b3a817cde902ae0da40dd85cd03da0ad41678df30b8212841cfc39f20531f843ec882110ca217c40586bb1fee1a2481850259b7e377c1b48d7f00ce37a40b484a3204a36b42e282b9205140968178ddf1afe40946f484a31b7e05a42f181bb03da408c4b650319be21b7c6fa502f81264092816c7c1102940966bf8dbf204a055c0ad8d5b00860252812cd7f1bbe40946d68dbf0572171403383691bd240ae2519029874a1f7c423877b0279409e6ad8dbf1be20abc14a897aa04b17340dd81ed1bbe408c6bf8de909462922811c6cf097d40860b78d5a827301941b484a3074a04e43ee800910b61dc4068501f86de0e6280ec04302da356a80dc1791bd1406611f8f9f01aa405e7ee87dca02b14ac0ce50138a0213ec25c4ffd8f9e219c0348ffc95f72bac3958afaa0230fdc2244ff985760ae47fc8df2a01f05ec6f4500d8bda182a805cd5b01e204ea804c2511ebd401e2be8028885310a4212850aa00712bc2854ffb8b7a3e7a7fbc54f09b5212e35f85868d6f0ad40f646338a861c621d1cdeb0c660e8c6df463987be17aa2b4c1670b823fea1d1cff71be6166c0fb8dad037617340f681eb1fe219fc15a823d04a237bc2f58d390b7601646f4817b0746377c1ef8dd1006602143af876110ce)) (q (ReplayFast.packedGroup 6 0x16c603685b1106b2084419c4471057094c3cbc5d11ecd16c603680eb012a05f400385b1088e1e6c3df819d0f2e205c2cf859b0b3a10e41578497103a20ac2a68d5d1a0e37f40ca8295139920ae4ed8b27159e2cb40818cf7081e355a40ec81d1bc20edc6e9481d87960efc6e747978f2e1fe66d781f91bed1e5e2a6882913b6170c0fc8d5f032a34222e1cd53032a33f22d8c39d06e20ecc0b9881f0b6215f42b685cf0f2e20cc2e181f91b5d170e0ab80070a9a0f5c40e865d08ba1fd43fc81f91e5a3d2c6a985c309ba36a4237901e903b001c1eb854d10562072419c02907fe028409c8154903b04fc40e482b800e07e46da86651f6e2cd240ec00707ae07e46da8665160e0b8457947979a7a36c4684881d1c06018c04b823f0f2e077a414c3d7077e378a410c5d70765207e2e583b2903b36c46f182bb02e638123cdcf7f0a761e6a40dc18d1e0120661978f0c902f171c48b44a786d2129a385c67b0e1520062948f16839306cc0e441978316065a1bec36706f90dfe1b3837e870b0d9c1c247cb85b63bfa0efc1b503bd0e961b483a4874f0da41d345c387a2170a3c4c7cb0f111eee41587ba8fdf20ac41447c190561fba13bc7c104ed1d3e3e0874e8ed71f043b547618f821d821fac82107e91f8641087e08fdb214c3f647af90c61eba3dcc86d0f711d2643687488fd321b43f447bd90f21ef23d8c8790f611e3e423878e8fef216c3fb478d90b61e323b2c8670ec91d1643287448ad720d42b547e5906615aa276c81b09d91f6640e84ec8f7b205c27647bb903e13b23dcc81909d90fd63f283f485fb1eec17e47a98f7a0bf23a4c7b905f909de3d4827680171d2400547458e8a002a3a7c74f00151f3e0c690148efb01947fd42d986e20b623bdc1b91f811de60dd8f968eef1bbc7d247738dda3cca034c0691f411db61b78f728e9b1bb47ba471786de3daa38ac5cd1ed103ee0c780fa8d271bbc3494213837a084a388c6ed0e211ade37687148bf31bb438b41e9837607a20cdc18d033506760c6819c834706340d141d9837207620ebc1b903ad074e0dc81d283ab06e40ea439586de0e521cdc36f073511b637885f887670dc41d94283837e0a0a1bac37508d907460dc81d0896b0cc477e439786de0e5a1c9c36f072512c603c877c8913150c25841738ba605ca241c07520110e7e03e8f3083d70dbc7a7413d80ca01a4698413986220c2c16940d1805215ec0f54007800e377c09c80651a7203a43bc4057902a1f32003c0571bd2001c0ab83a920421de4068810580da3eea02bcdbf000e055c3bc80d100da407404a40078ef21f642eb87b701a2001c3bc806d06e21f642eb83b31bd212d40dd8bb900ae04147958449028e13cc09e809501d637440218d05033a0f446ad819512ad04f600380d10bae05cc3bc806d06e20ecc25a80570bb22ee45dd84830dcd001e3bc80d100da001c0be83a91f7504160dd877901a201b47f740078ef237a435b8dad0bae06ec02b83e11ba20ed4068806d17722eec6ad803d08e6170c3e988470eee04f469c8489000e3cac0f5839f020a0b2414281931e9a0984131833e8913015c2e187cd10ca1db42eb81bb0ef2034403681eb047a03ac3a6413d8bae1edc3bc40d19afe36fc0b087790fb235fc068806700c2377c4008d3881b313cc22440d182721f642eb877900de03441da8371076612746bf87cf10be34e409e877b108e1dcc03781bb03d608f406c4483808e0dc42d484c1072e1224241844a90bf1de409c87d91003175c3dbc06f03761eda3e7c1391fbe1f623b7cf8d1e3e1372127c65f0bb9034602b8dbf10021de409c807106e206ec2eb8f2b03d6094c12880d1076614fc22485010d9e12f2068c85f0ef204e403880d11ba2011c1f0809481a306ec09c85d70ef201c40f582511a72093c11e8f2b1bd235fc6df816901d6098c6828097007203444b2876f05ce0d7443389611bea1f3c13c8f8d05aa1b646f8485f81261de22e1c03d0b851efe277879b89e611123c3c3531e1107b63c382fd10561efa09cc139203636fa0aec7c10f3504e602b8dbf10021de403781bb00ae377c2db83691bd20f140ae813902fa35fc25183a50fbe211c3bd885f0baa07b415a813c90bf1de46f480571bbe0f140ae813902fa35fc25185b706d20e943ef88470ef636fc6f982bd027904e635b81391b59079e04b80d282731de403781bb00ae377c6f483c502ba16dc1b4885f1afe128c1d287df108e1dec0748d39027208f409e82b503cd217e3bc806f0086015c2ec8bb901e602543be83e70dce03ac1b785a9091e3df41cd852d1e01217604b87718fba216c3b880d290b30654055484587ee10d2418c5411ed91f666d686b780ae07e46df415d9bbe015c6f48dbf1002015c1e28d5b0b6e0da43bc81bb00de1f646f985d5106235fc25183a50fbe211c3bd86b702b920c66ad87d91be61de4037877c8fb3015c1e2877909423fcc3ed87d910ce21943b2880b09b211bc23a84731be237442d4836f008e0e6c201877901d603a46828d39006a065404b80aa902701bc04a480183f236b23bec1bb059e3cfa3bcc0571926080c6df474d81aa025c68246bb847a035231bc7d910ca1d740424631904a17fe43688008b870d9c2c78fe28acf0da42b3448b89163efa1c1c367070507be03c81bb059e07ba2ddc5b71f3d) (ReplayFast.packedGroup 6 0x36bc1f28da9000e153404983b500da03ac67e89cd012e00e47dd85c303bd00f601e847309ba20344058f2d1f0a15841c141e781de16c400583b500d21f747ee806303ce03ac5dd41e7800e002c03183b500d21f747ee87f70fbe3d2c0f38093011203ac3b187670946136e2a6816309b51d8e03487df1e961f743fb854d08b2103c3b1816f1f7633da3b1cfbb0ec51dae01e8097081e21623b3ccf90a9a103c22c47638a9a116426e840f08e633da0f3c3e501d6079c68045b1801603bc1f283e3076a001c6f08dcf012602240758dad1a06025c20785b11f7615ba3a7c5250aa916c668180391ab2374423980ab0ece0dfa0aec355063503be6c0815d00160f9c0778d311a7a34dc414813d0b611d167a587de8b63001c023800b076a15347cf87dd0fbe3e143fb8f4b106e116408284031a7e16941cd846f09ba05e469940ef801605741f383b5000e03bc6d88dab00ca16dc7cf87dd0fbe3e143fb8f4b106e04146d985a5008e153422c8403073611bc26e81791b4d15be6be81630f3625ba252c54d000d06d6237839a81df057400583e7076a001c0778dc31bc601a43ee87df0fee3d2c023854d02f2116426e840308de0e6c2d280eb1c02104468440ef801605741f3813501dd04162c586670bb903be003800b076a153402380ef03f236f403487dd0fbe1fdc7a5845d08b2199c2018dc50b4a0e6c23784dd02c604146bc40ef80160ed403181b5011203ac0fc8dbd1aaa33fc1b48069012e00d43f1874f01de03c40a78d7882bb002c1da800707c205746d88daf01d615346d48cfd139a2cc20aec00b07c20ed4003815d1a7a34ec69a80eb1a8633d2160c7d10fee153422c41df88b202ac3b587fc82bb018c0da800b07c201c41da80071b02129409a82c11b8603ac684840f02ba360c0b4854d12de3d1c4b4415d881e00e404b836703be057423784730ec6357c055804303263df20efc367012e103c0ae81de858307e4075854d19fe265459841df8f9a0dfa0aec74501de053a09ac0930015034e7c2806880af035402b837e8017002c0378834808300e4433400b8b6201040058d5b103a0b0469b8d2d1a6605844cb84a31a75010640e82c10b6201046bb896702c2369a020c5b1058220740058d5b0082019400380eb0b8a01a43ed87dd0fc63cb47ee815d01a6259c22385c7102e19e42b78135056a077c11e865b0d920b5a09aca49026e28a2069ccf9012e035411f8d85102e16242cf8d7b00722c9a020cd7d12ce05846de400b918603ac005881d0082018409a80d31b62341467e40d385822074005804101d604d44b380690fba3f7403080d3012e058467f41359bc636ac0fc8dbc808303ac005881d0b6235f46bb8cf900ca2174034400b903a0b042d8800700e2025401580470082010c48a806112ce292446381350016025c0ac8cf6922b360c6bd8cf91a9e025c20789149aaf06ac5254b2d808e167c1cb48298b7217146f1481d8582001c414881d008e204a43cc071012920a6003881d0b620b04414807105b2207c16b8b2d10f2355c15c816112c5377e19b8ee6858303ac1604d579b860f5c6e04829800e355c4144dcb889e295a6e3c27f01f5245648a88669a0b025c5dcc5b70ee23e7a461cd331a0a34f2005c0d31186002a3fcc81501a5002e7ee800a894b37540fc8dba85832ee42d88007103a1fe467a8d351a5a34ec1608d3700ce128c6e38d3d000e20742524dc7807216dc4338fed074936fe29484930a0210c2578c4fb0aad1fe600387f91ab62ee440e85b1088e1e6c0438ff11b96018c5788de11776405c03447f9800e1fe45dc881d0b62111c3cd8dbf010e20ac6e38dca8ef3094c3bc4d438a9a34e62078b318072219c22c886d8fee1f423fcc00717722074038882112ae001c423886d0ff22bc62a68a4a922b1d9c055481d903a01c440f89151ba60f346fb44a59a7616c46968d5b1a6e128c003854d0f362cc2160cd2d00e20b644108d431a620b0425282d715e12ee65dc859f1ab634e26e8cd03032a35626a7ccf9032a353a5ddc1e71a0d2ee65dc8bbb106701bc4194bbb97721e6c5dc8bbb0b62001c6e58dc71b7f35e46de8dbf1b81372e6bb8dab1b7e36ba6e3cd8103f2360c6f18dbf8a9a128c5984db58b4a21126d6c54d1bc136063fc8dc09aff123c4174bb9808e01c45dc4d5b80e2207a5ddcd5b00e2355c5dd4d5b9776207c6abc59f1a73205c2234bbb800e2eec03888289a0b07e46984bbb800e2eec4144c9387f602825dacbb5176e142a5ddc047177316c41d982d90ada407c0c1848f0dcd2cb66c083d71b052c9e2078380959f15841c04ab18ce617aa2d8c5b1002201b40a7808d0b61273667e840f1b5126566dd840f19fd24561eb83cb1ba916c62d8806d000e245440f809502ae05f43cd8dc11b7a35542a683bf166212846e584b11b4e01a43ef8f4b0db6137423a8dc892fb245c03449578b9e0eca48bcf9508b9245648a879b000e20a43df85b100da0254075817d19fe37046aa819d032a15344ed49158b6201b400383b31042173c423886c90f336bc1eb8db090db371c6998dc11b86369c332823f0a9a0f5c55882651669219e2078f808d1b1bac34686e890cb13e4280844490c70d4c169486187fe00a242fc0af0051216e293833b1f4d214e399855c905320a46f083c11bed211e7bf853b01b1))) (q (q (ReplayFast.packedGroup 6 0x40c0cb4b318a461562593cf150e092b3e3e0887293b702fc7d349cd809e07424d0c9fd014e27024cbc5a103a526562938f22922b074c0e8856d001a3d9a461c34f06c9219e2d08859808a075241ac3e31ab50666024812f031a0664285428380e63bd2056c0f50505016629e86b6806b0164056803501af01d406b483382b61e74111405980b200d671f8035106a33b2414c04b03a91fe60ad88690ded18e62cf86388f0f16b441445f7809e16ac15381d6835f16b4029839a80b302b46a6803519da016433c886682cb17dc1094059815a094c2e88f6700f201f4006803519da219c75a8da3006a33b402c81af1cea07f40b28e0b0f0e349c0168097010a1fe43ae41af806a33b41da83bd035e17aa414c053203d1e3e0288d7e8f1b10743f687d88877167c42e41a1887606822ccc59907011d961fc846c8d77172c2f5463784f20b520d7c59f1d3502b601a8ced015a18dc0d78d27009620a231bc00d0022003c01a8ced0c6e3a6c1e78ece8c6f00d46768f55105106be31b8ee10056003401a8ced035e21622b4c097047e03520d7c03519da120c7af8d4d047a016404b81af0ad202120d7c03519da39d40bd8ed8815b3b9401a8ced0f1a349c05688670d76382c01a8ced18e631c473a81f71c7e06bc03e8eb507863b3a35dc0350f1e33b2056c03519da02b431b8ee1105200d46768c7318e21aec6d1885900f206ba35dc03519da059473a4637806a1aec67640ad806a33b401686371d6a20cc6a68059010a1d7c3ae8765102a02b4433cee10d77080c73a40ad806a33b404b8059015a382c0f98e3f00fa1aec7af40ad806a33b401685a103aa0854056840310ba3a6c2078ece90bb0f7c1cb4833806a33b44198ee10906216671f883583ee39d2419c077006a33b40fd8f651c7d18de01a8ced0b7a017c01686371f3d1e3601a8ced0f1a20a6705878f83fa39d23c6ce750f0f00d467682031dc208c422e477d8fee116a3b8c80309d91dae13c835305a91da627784bc8b63030c2194567828203ea22ec5a103a9077e2318fb2836b14a442241b18d4e125a0d7c5cd0b421ae47b381d70f0e0752054c5ad03ad00d67678ed9006a0ed40548e3f00de0f5c1e58ee11d363d7c2e6859f200900d60548e3f0ef23b9403780e91a9a00d475a80650efa1f747ee87f701d6349c04b8ecf01aa08f47af8ee10cca16c476c40ab8b5a075201ac5671d9e00d42a68ed8806b06d46ba819501d2353476780a91c7e00d404b80a300de077c201840f1d36011c1f0839510421f3c7ea89da815306d46ba80e91a9a117476c80eb1d9e349c0b781950a9a00d40548eb50ee202ac3b4878f035d02ae0da8d7501d6349c01a80e91a9a025c0ca8ecf0ed602ac74d840303d62cb470581f51dc102a604b806300d21f6c3ee897d0eca3f743c6865d015203540d88215047a0d6c137474b8462075201ec03d09461d2c3ef481d808a074222ececf076a03a476c83d7077e0f2c7708eb51d3601c440f859f165a205c21cc53f202106d676c80e91a9a010c21c8da302fa207475a806500da03ac7678d270a9a0efc04b8fe1036a38fc3bc8ee50efa1f747ee87f701aa117411e86651ebe3b820dac3bf02fa01b402180690ac21f7c2078f4b1d360f947708fbb093a07d470585ad0369207603680eb1d9e349c2a680950ee33b3c1da83e107c63a6c69c8ee088733b3c21c8ee10a9a03a46a6813301d6349c04b87711d6a01c41f1881f0a7e12f427885011efe10d45258b2d07963a6a3b8c061077e128c3b883a0887315340748d4d02c601841eb80eb1a4e025c21c8bb91d6910e60748071087238fc3bc85d71dca3d9c3328265103a0ea4526481d80e220840498847134d1ff608a833b0f2f14b4773456781d6349a21cc1f91ce910ce21984f30871158e7a283f704b713bc22140d784b61e5a01ec0670acd002e00588330079002e01e806f0bae035c00583e31a7a0ed47b3823d0ef2001c69d854d0ac6350202bc097081e015a3f9c039081e1fca3fac7a10f511fce22d87f50fe63cb47c28ace8ecf09e415447638baa3d9a2b7c4f90a021122247c3330555116627f85090889035e06b803d073a20ca1d2c48f073504d60be8fba81df15dc30c409d8bee027410940d78016035c0778de107c637da077c00b01ae03bc01e800700de0ed441580eb1bf61d8c68340d7800e002c01e806f026a03ac3b3854d01ae378c1f283a50add035e03783b507c60f842eb8d091baa3d9c04b840f047a11643f9881501ad1d9e01e806f01d620ac2238007001600f4037882b0a9a0ed41f085d71ece08f43b385638b66199422e87f30fee210c41d86350ac617723b3cdd91a7234323b1c6650082103c09e47459e3a17722e1c83b0fee16c20dac56109ae100c0da45b18a9a11721d2cfbb1b9e37840038dad1ab21e6c1d289a089b7148c7bf43a58f7e219424941e7881a3e0209ec86d08b503be6f083e11ba500f600580ef07c6079c6988d37027a171400583e31a6e34ec1da8007007a34b425184db0e8a0e9201ec007001634ec2a683e51a6a0f8c69b83b500da00f40758cf50072103c2e1816f0b61170e036837f08e616c67dd8d2a86ff137478f837e8ac301a47ca8458807b055c0be803d1a55079e00580ef07c6079c6d58065000e36bc1da85611aee128c1d0874509b5158600581e701de) (ReplayFast.packedGroup 6 0x228e0c69027114622140d588a6a04f22f4810c1a5110d407603e8f62a0371e843e350178a1213fc2244ab18b36171c55847998bde0c34189859b0f321b0c16a50158b3617aa607c3c1079a303a807c37108853f860808fe0a017063c0c8836f008e00a260dc3b7183540262c18620a00b06e401450038ce61862800c59b01de17aa153c04f054d15fe2bf86209ff7142427f8442965705c404247018e022caa7fcc5770c4129ee3008a7a9fe71a8415640d1837603427f8c57303a93e7e30686130b0d17d62d285a3092106c637885f50a15049609281b085e314d40c585150f710a9e1538f9e844f140427d84bc8443089c17882209fdf14d45214fe5879e0f346744e999d1633241ed8e989fc703841d884469afb1cac6be4fe18a321a6c37e8f8f1fbf1184263847c9f831b241aa8fbf8a861ada7d9c115055d3c661908e0a85433c641504fa59afe3d127d0c5fb08653e7e2d581d89f3b1a5423e4f9786ae3dd636385410d6d3dce08b87ce9dfb0cec77e4f6d8e621b1c3b94f6b8d8e1222210c5111a1210827b4c0a301d93d9635682d29afb35f437d4f058daa3c127aac11709253d3e0a281869e7f14f439983570bf13cce2938f029e6303040ce4f2b8f621eaa2eac5d503d13c961d88fc89e3f1e943ce4f1780ea3d5a786c2070c0a029c1114f09840e07741214df39be621ba782c14705a93c063d7829a9dff0ffc0504ef58c0a3bd277ec11503353bd62298ed09de3114c43b4e058b4e075239dc5210c061c7439d4789865a2eec34d878910ea3812419c51d0df51a461038832815b1a440564ee586660d92770c15b0f3a087a76cc5430e993a6e03c8f569bd3169c0e94cf98d921ada120c1dd0481293e19b88c2851b0a340cb47379e320a6a14fc29f149a1cdc1368a3690d73814435819694931cd45394a47883a139c2a94a2981fa066a39dceb50df50a7e52489f30c060cbc39b8a3719f2293c1a8873b1bd21c6c394836514960cdc199853d136e286435b8b3103861b245238a290d36040c139829f0df937a639b8a3719f2293c1a88a4913e6180c1978e9b10e21e846f48365066628640e1821f040e098c5034de98e6e28dc67c8de88e770d4428985210e753b3e19b83649d370d44301832f0df63c2c289873b936e292c19b873b06c933e652489f30c060cbc39b8a370e3a098c5038cf90c563ad437d8f0b136e0cdc74d4eb5840e21a443887a50f421d5c121821f03ea19aa74dc50d0a3a3e9c0608a449ceb03047924e3f88a6154a705c20704453816304851d0df9341628e84209a070fdc21747378e6e292c0d489b71a0a055c52489f306423814526872f1c16291c29581171e0a06740e180a301822914681851308423f0c1134e0b93e6292c526872f136e0c8428786030df621bc43a87af0eb6382c50c81150676066c07581889c170c8417381c30d360d7c17a829a99ef09cc34d8cf69c0b29244f98e0504ca281c1a282071a0a055c39b8a4b03523c144db8a4913e61cb40e182e706420d7c3e28f271dda0874051819d022e144c6f58a469c0b1cdc52581a9136e341452489f3064213bc279850d0a5a2914304872d0df621c443a87a10eb6382c7028a069c170c841038f891c06028c71f81151c1538fe0cd833b1c170b9c50c4e058c96038c2244e038642088a6fac0fd08f51cde6fa87210e56293c39b8a4c9beb29244f98f7f0a4a291429389b7014e18242868321084221c443a87a10eae1d6c7e38a4d1032089c17b820706be281c0ff866b1b5b18946d64d0586b634144b381ab1aae292a6f6c6250e0d355e2938f7e949337b41ad8a491a0a259c69c8d569be7200c23e4d8587fe361230ac1e11f79183e30a860f0b0d37c61a38704949337b45248a4b035226dc19e8f3b13b602fc523850d03360454192872d143237ac43a875b04c2281c6f7c2e71f1129265248853149d29266f687211bda0d1c6f88a4b1be60c8c7e38261149a281c3158f7f09e213bc6f7886910ea3bac3ad87070e060d7c29b86ad05c2292425e8147145137ce6f88a4b02ae37b44db8ee91e76149c5238f05063e291428b83471bd621d43ad8dd09be337b40d489b7067a3ba44ed826104d629142868a07149a114c31583251a063bc26f7c50d0a4a291430086fa9bdb099c51b4deb86561a6c37c4de98e6a293a6f1c62b1eed378619e80bf0336042408989db09e6021c0148fa301d202826ecc6470bf1375629285569b4702ec6d14dd185ce0d7a6d6c0e3108d36ae31587069b4702c40144d8581ba02826c1c2790559360627d8434880b101423c4d7f8b4a407a6bec7bb10e535ee78886f89aef18046bac35f1e0e1bea6afcacf082d1ece16387b30e09356e38d855c9ab3047424a47378e6e15726a7c27319ef0cac67b86f89a9b16a41cb4d4383d20e7c32984469a8317440f44d39867a34e269fc53d0aad03ee23380fa9a73149c4ed46f59dde1bd269bc5fb0df534d623184ba9a630ebc2c3429f90de1ebc14f4d2d83ba0b12695c4f11efd349e07e82ae9a1b18ac43b47b58f4e1ed2684c8730fde154a683c07b1e7921de43b87069a0b26dc51b81a512cd340e52686011489340638e86031e1633f67e1821e8f5309cc0ee87a90f4e090a67cc34d140d33de78c829c99eb3c5425a4ced82463b9a639c80308f131c6359870497770c9c28b80a71773)) (q (ReplayFast.packedGroup 6 0x4074811506b8de2083418d50698672073435282aa857f0afc1214fbf8e361b247df46d38c06081c10f40cb81961b4a833c1cd0d4a0aba832c7311f99418e2a185f8a0c3118c7e8505f8bce1a94373505d839604641574d9d9c5a367415c8e62a0b707041544d439e2e350a794cf290c154166087811f0051415e36486e8834713bc0d15055855e414e0558496a0a30d145074f1981463c62827c5d1209b01e47b3504b86220c0c1555049821600a2823c27d0d25411615582ad1293013c0ea4947928e25242c350438c062a3a7b8c27d0d423dc24efc51d0a42277a418c6c7106111b61fe846ca08309ec014503f8d4a1b8a104c33904123c4c13e85869feb3fd4248503d8bd21a12369c52d03451b4636986d0a0770d0c51850398096117281bc34506862a8a424c36f06e20f9a3fdc7fb10910ac67b182b0a06b0c6c789820d0b0d403e1b9900ea0334064715503380de3d5a32ac6550b0d1b463688586a063191c342502f8d921dca816c73114e540a61068764a04f1b2424450178d2a125a805c7a11e311d2e025874a894f0cec2534ffb9dde20ca7fac501085d20ce30088328d87047424b463f8d8618fa7f0c6ad0dcd1b3605581d5008a0fc20f1c5870d9a078c1694f63862208ea7aac2a304753c3e34b8ffe8d9b1b0c36685868c7b18f432185869e0b1e841114e0586763b9a6d5c53f089119161d484be8c7f18fc32285869a030d346864b5b866234023f9c3b70fe500ee01d8b5a988b1a9c6224c0f869a36aa5f0c3f7181d21762998be0849f16cc1274499893221726f5c3551e0936d61958fe084ef118c7aa41b7836e09da1fac36b07e931061a58c409ab314ec8084ced8a761d3a5ecc54317b131c629288448b3300fc2cc4c6d8a3237aa31cc5cb0c7131861e98ff4826b01b409a49db867a276a253c52b19d9019e03384a698a70cdc0cf43a58b520e9224cc371093102ae02980aa965b0f94596482180fa20823bdc0530ef5311613c81230559310629b8c70983f14f41aa86b69837174c25783b2981f36d42184bfd817e3bf25fac0c11ee52e1e36482d4970b2e1c5c2850a857f3bac383870309d20afc0ad4bf18676067a5f0c4c31e1d2f763538d5897b3194c362871097ab1b1c3724bcf8d8e1c425e0c051091635fa5d7c52d1f4d2ea6326858696db0d5c324871290971b1442544238846109c2854b6985e61f625adc475052e041a1d2c0510749093e2c5824e96af20d429f83e30b3e1304596852908c6112a42ec59f07be217403e901f103e24be29483f703bd1e660d4894e80ff0eb403f4509875a0fa211cc04b0471141616085050a121e642268b528f3308cc5b68565009619fc7c1861e8a13142427f892f089217344158253003a01e43cc81e88f6f013c5b6456580a62db2282c2c1089a1edc2b2850517a915965ad856516d11ede2268b6d0f6e00345d747b78f6e2da45ab81f916b52d4e5d48b5316ae07c45ad4bbd81c603b25d7c82b09fe1424497844897172f045c58b688f6f1edc5de4ba9975e07f40fb8ba8975f2f3c0f98bae97ab2ff41008bae8a0b080c2824bc197aa2f840f98bc097ab07ec1008ba8977b2ff40fd8bce9717409c5ab47b7840607dc5f0456583fe080c5a9450596d207f45e0444d980215945c5829f0a0a06ec037900b176a11342eb8bd4889b14143bc850909fe1edc5de844c97ab2f540ff8c0f000d2f5660d8c40977b01bc60f4bb58cfe173480a450597160a7c2b28c01188a314c5e2850517aa2f741df8bd88a0b13fc6008565188a314c5c58bc5053e142427b850503e22ed45de8b95877e001a5c5c56518022e546228c5307c62e2a5cacbf50ef23fea2b2c50909fe15943bc8b9517e20a7c2218bf586e2023c24c4bf180de06ec8058c1f17e12e563bc850909fe228e24184488acb15940748b948acb30046228bfd0b3613fc27b8bf5102e15941da808904ce228a5fac0cf202d1596075859b102e15941f28f8297e32ff45fa83bb17e108e62d3823903a9228e2ab88a3031a230444f81a911b52ef66008bbc98a72f040f88be0988b31140ff81f9175131165d781f5179d30be07484449837306c6174c1f8ef2142427f8f6304a21122600c04516d92f9e33f859b0c392f1633f859b0d752e960c781910b02160c0144b8b81d211625b6c2331c090b061608c448933063c0c881bb00fa00a2160cba508b20b045c580eb16da2e9424c8bc50a1213fc0f98be700fa20ac2244ba58582039c5c54b99819e111224cc2c1171608c40258509031a13dc0c880cd015610ba160c2c1173212644978be6893312646008b6c925f094403a882b2051126616080e917310b0624c850909ee028c21a902d16da13fc06784452062307c20783b507c6318462982c10081126628484f7014610d48168b6d09fe033c2229031183e103c0388371089240bc5f3818f060a0c4c2828191125e00a40218045174a2f140fa8c61102e167463682b109320a5c23b8ad2925f15d44978817079a3182818c071008e402c1f08575072d40be8168b6d019e142427f8779089140b681680cf0a1213fc22480cf0a1213fc129901d088940b65f38c0183ee3002815c86d070140a628484ff203a110a78ec5dd1e3a0102813c1f516a540660fa8006914f148419886fa9147063c0c8829f011e024c4518028812f025c2de80652031) (ReplayFast.packedGroup 6 0x1e663cc8965034e26d23ccc1ab0f3116962d28392992f010c824809480ab046402a415d8dda09e40ae4c8d992e38546d881f50402323270acc97040607e46464db1991e07ec6d34c97992e36c40f881fd191936c670a81f31969325e6e18db103ee325a78fcf1f208207d41008ca2a08332540fd8dae9e3f37dc66e81f31c5d0ac619c804d00a20ac2696c33b031a3296789904106352ebe0608bae96b73bb46824afd869234b2551c533084129c629984a8949f14ac4ed49c580320034097469f8d3e43b23fcc3f701863d723cfce0b0f3e303a3a6c34714d50cd651083350e9a0d44767474d84ce0cd453985430e9a1fe4312911d137e283c518832906922d6a3fccfc1066b28845358267138a29a419a8263194a098c73a87f893cf1c7460747f993f6283c5188a5503860c9c3fc82070c0a3c7a4eac34b064e44524e2ca4f066b0cd451047f98c563c2219ac335223a099c1318ca514d21fe44f48a9915722bf419481c3040e09cc3018ee08ff30cd41338263194a44743fc89d5138a271c4f3832722251fe619a826704c629a48948aa314e20b740e187f914e144a619a826704c629a4652873b049229fa5adc9fb222628c219ac33514411cee315832d0e750cd688e912b11860c7419a826314d226fc5ad8a991572070c10385210c06327c36991290f420a2c438801ea26f02ac6f491359f9610ca899c00b01d93c7e78f821ea2633cdc0c4512f85d2269a895ca6b04ce29a4897912b138944be133826314d22d6e4fd8a0f0386081c5ad512d8c0a029c110512b83861fe638e86030ff144a619485210c06056c77088690526007a893cc0f1e2a20ca892c2730df9448e0a181e105ad3d367e589cd03350b2e1658f4ca243180c6da511f8b36168c3714d459a8a28c213bc52b04ed43962958fa683b31dec0ec85a7085d3516872896e9a7b0314089819a98ef31dc1018d3c9a6734cc6a2820118ed1136226823a97730ca428d8bb8a23b062c4df511b89e23f5a887c52d0226443a3e4c7c91881446619282db18da445e7838f889f571764374424985ba077438e82491a82386a144c18b1f560a240cb40cb867a032a3fcce771bd2373210bc327042e0a4c14387f8a22b18ac889c2070f51444618f829ca21f031c0ce510d864a1bea885c40d165111a636084690971439e29581de8d1f174c34746fd840e0c9c3a4401f86561bf2007c00f003e04b2147cf270e920a3c10f5043a1ce180482150e7a1ce2a5a884c5a70c3102de05b823aa20b0d542a191050c9a1c62883c6c90e313efe1aa8fbea20b150c2c386d10ca61c62881c6d51fcd4406139829a81b313bc06c50ff87520fba87ec32b106543ee2b6865a8eef04dc3bb4f0184fe0b5217ecf0105f943e61fb8253089142061aa9080a1ef172c2c350f586020b523faceeb181d0a2614882890fea08727d5c3271f5532966528aa306962ae2879c3550d92096639a86b6813f096404f4fab8efe1e140ad87a105f60a1c10e477786961acc7d58c408097012c0ebc5a103ad092e34f87768273092c09c42498e3a18ac73c424584920bdc12250238d9e051c8114d3d83fa34f255ec6a30dd502a602980a8930b43cc55e82e9130943ce17282dd12fd43c60518432a1df43bc55e82e715d543be16e82e1158d43b635185868cab0c8410f464f8c9e1952094c00d025120a619d8828a1d7434c02282a8905304544148efc959f106c5678d04a10b421457582e5131d43a60fc8caaa1cf18245a04d278d2a349a872c13714c53cd61c38f34a1c7168c30d50e192521c844a546f79f861bda86fc5410e31434e15490d303a943767e18224a1b709e435286a103c51af637886bc8caf194432b8586a1b3118c294838709213d4e024804b055d05962948f52813f027c0b2486d90da115a86bc72114d5435634a80fd1fbd34c6224844707fa34c2867c6a70a56433a414d0d310520aa267cc35519f1434e15485ab0559088e197822321a33f0c37e420585560c6c0e08205043d433e0918ef2a19b0aac2d3904489d7134c1bc847909d6105a865c71b205d430686086fa857f0d343d282bea0df41bc10e473986a21ce2864c207043941be07e906ea18f17a437550c5881a1662861c529085d430626f8706a17f40742234ca586920d3457e4c9f869a29aa646cc9f191a07fc65250bda15e1d8c16a50bb8a0613d424947398e7241da85cc841107518560a18614a16f174432d49e793ce18ac4e3504788d21b043509046a16b183c859c46d0b0d42c632c825ca15f09e416850ad8672047c062819aa15721a4854ceeb1881422e1d48c7b8a7e110a63cd08b195531de63b8c7903fe31ea853cc0d18d207fc5e650a586ea142a5d4c54317b22ea42fc50a38de632e2850ce1b195607f46dc509f84f21b24169509d86a20d9284dcd410baa1c4a84cc06f0d712bd62388e5095672acc0ee8af4a12f14dc60750958c8e4192846cd412119424e28e84110df542462968844a11f17541cf8f5700f212fa846c39f1e2e111a845cc9d03ea33a2844c73120ed421e3958946a10b0bac1708984a1070c9437c50818daa1c6283fc6a7023a0aba7b1c3391ec60aa283ec5e907dd0846108846ca0f70ea41f45079861608ea83bc64720c541d62a19010a0e70ea4223507186f2106a837c1c1055d41b60df90409b0313bc6c0502385ae)))) (q (q (q (ReplayFast.packedGroup 6 0x38220bdc26702f645142a58b370492267c559899b1bf2375c1e98c9884932b444c080830492337a559c99f038625da4cfc24905d2399a2a5d14504c6099c07480eb0aba2acc2a58b4319a20ba44cf89771336070c227800699a32b5c5688981089e135475f4b43a25e2b8a2a5ce671c9a152c73b4ab38aba45140438763130a2acc4c98b431cce152e72f8d130a96103c5a04ab39bf2375c6858007001636cc207854f0d9e2aca5a1c99903e20a4c7188e2b0a962b8a0bdc17b1d862cde0c384b10edf1dbc64c8cb703e2329a3b7c76f03fa07dc6d9476f9b8a07cc70b417b952215548b7817b0cd109260bb824882f710cc075817b049305e465b417b82f60922334c9a3134e133c4cd42499b8a39347398e771cbe00fc1e9854b02ee1dba018c59f0b3616842f386db0dba19a41248b3700623b0c0b44b37849219a42cf859b0bca16842f385890db61b7430184030aaa451419a8729053e11544ce4a918a523fd253ec529092129be37986611972326c67881f104a632a24d4c9a907a625d66ee81fd1ca1092633485e50b42179c36d86dd049225d24d4ccc9193a32ec1dc81f119aa407465542499f6e09224cec0071d163b4c4bf803f08e23c841c2497f800e3b4c1498e628493180c300914504ce098c8218a8914ea29bc2648a8d0d9e1b1c53e8249152125d6334859f0b3617942d085e70db61b74018816912fe25d24ccce7303e238f24c9ce4d03e238824bfc0870aba4514131876312fe261673b8e0d03e239024bfc729066925d601881690aba099c07480eb19a225d47688d291cee3a7420783cb02f2264a4bac7290e3a25d44bf8b43166e11440bc8e5e92ff0d4436486c706ca35140a88333130a36424bac999133a25d44d48ecd06a23b944bf4cd19c1a3714005872902f21b1c4d44031806238346eb8dc51c121ca41e9803302f61dba018c1fd03e600c47268e731cee385c1e9872909621dbc0b38d9082d333bc6758cc5193232dc394803f03e2329c2588c8b02d21dbc1dc8cd122e33fdc410476f88e21dba334c59b0b421b6c36e91710cd245d68b98dfd03fa337a6fecdfd0de637fa8b9ce6d0de639aa71ace370de638d28b8c59b0b421b6c36e8df91cce456c0f88cdf22e238c2334c6691bfe39b40f88e3722e301bc1318762a2df456c8b6ccdf1d8703ac21946698de619a476151699bfe07f4736515b9bf207f47334129803204a2749cedb08e23a72671ce931d2a1bcc7474cdf99be33943798ce2a28b453c77245598a4615622aac5251fd615522acc49109f21562766c60508a23b341498e5e9bcf379c1dc8ddc901314842a9880909691dde13987769c5f0b6c1af4df38386001a699cc6d0d3637ca03ac0751ebd31de8ad8446988b31dc69949df8a26277a328c33b1889084632882108f530d243d44d7d864a35f2581c0731f7526267178b0309a22622717c4d5099e262a550c34b154101561358054913f227c0d3888a8757270c0d3897280ab19ec132868304da01541d580e101ba039c3cc833b03363e9c08f810f09de0344807905910c306e464643ab84da1a0c3408055088e0364076837110c20eb43cc833b015e02e40609145225615d41d5486184ca111c80e80ed0d0609b402a916901da03643cc84a70172381489d810f088e0a7c71784d5099e45b444b88609c5f38bc14f516d8992133c52d4e2f9c5e396c65983cf1c9145ae2cf83df203d45a60608798a0a733041e68cdc9fe30cbc37c46cd88920ffc06641cf823a1a9c829907e80ab19ec341826504d6015407080dd0312046408580d10312042c08c86cc80ab09ac13286830d021cfc22380d9203a45a406c856f17ba3c0c223916b0ace43fc89e80552166218202ad04700263fc429f844706e2004c02a81cf1a6145ae223901d0312061c08c807b191a02ac0ea83f122a545a668180ab1919459e4d98c41138543b65138c41148542ce87688bca00b072c02a4017802e00340664ff1888e0dc429f90470ace34c443086a51ea51b366468ff10312323408c900487570dc41d586cd07e242cc1d282a88acf042c2b351658a6a14cc533486186e236ac1d88860a2c70d6418d516189fa141c224515f8a7e12ea2ebc5d70b0d42ce0df90b2a2bb01341cb515b9b560eca859c31104fa42ca8acc4b1097132be65683bb195d392e72583bd1ca538be7178cdd03f2328a717c20303ee38ba158c2b1072942d62c3820d2169455e37d8eed068e45563e2835ea2874504660914319b9454e2b683b2a2a314042798494a29f0c2417f82aaa29b04540c44f1780ea3c5a8a5c4fd0a0e110a8a4c3d51d0d451e3c382310865451682c8ee6a283450474683bd1d59450e1dd8ccca2830f241ea8e7ea27f169c310456788d6159a78bcf170ec618da89ec1eb07261db42d482ae8b3b16742d082aaa27742941ca5139a272262c2658b12a2731344261898c8563014c15850a58676047c026819a84f709ec852457f8ae215fa852c31504fa4292895c33b20da0ab415581b920b107be0f784b8a25327e43048a52a22b02f401450078a5224bc7a281a107660e3c2339006a01315d480448598b4e21622b3c27b0acd3fe62b68ff88ff71fec22d4d4380ea350a81ac3392069444e0858154a1db06a444d504985fe1c62820cea51d7a0f2466b4d438a86350c3b183550e3136c651c81a91371) (ReplayFast.packedGroup 6 0x166c36e8554853b0b1c1e583b90dba1b6c2f385a10bca166c2cf8031038e048c09282e1080e2be483f829c880f1b7436d85e70b4217942cd859f0062071c091812505d61b3c3648279055619a47558721169641fc4d542c78dba1b6c2f385a10bca166c2cf8031038e048c0928325055e03f435682c71f6641fc4f1852105c22be436786c904f22d1c5a590690e4214dc5498de71db637c410c887b0f02065a163c6dd0db6179c2d085e50b36167c01881c702460494170829d0d9e1b2413c906905d626ac4bb87211bce3b6c10c917501d6348a14ec2eb130d04968a78b1720fe04944c8808305ca2bb43678b1d099a337c04a806d00de42ba091c29d0dba1b6c2cd859f0bce16842f280311c4238ac0e386ad160e048c59782c5152a1c8459a8b3316722acc71584c713363ecc4ee8343058a1c8459c853d08c2146419282af01fa11c473982c70e9e2ca2163c18b0c12101c20a8a8b032e41a43bf82710f621ef424f82c6858b2bd473d429d8db61b742cf859b1c560a7472a8dce853b0e0c72841238b3e071c09286db0b420abc091907f0dba166c2f385e51c560a7472782c507720f4c72b887919710a762cf81c7024a1b6c2d082af024641fc36e859b0bce17947158e3d053a3954162429d853a0b164cd81a513b90a761dc83d31cb221e465d41c78dba1b6c2f2859f0062071c56482c509b211cc14e44d9892e0bac4c0811713a606a42ac8ae288e71b6c2cf85e50bce071c56886dd0b3638ac71e8e5507070f2c73142c58bca071c0188ac90dba1b6c2f385a10b36167c56e82c5070638ac2388e3c87072b7456882e1157e1b3c3648ae10a9613143908ce322d245b457b42c58bca179c0e38ad100622b2436e86db053a0b8455f86cf0d922b846788ae6853b17942f381c715a2167c36d8dce838f1b7436d85e70b4217942cd859f00621624356832b12fe2c1c1738e2b038e2cbc34d8e4f1b9239ec239872116722ccc36486c715e60d0c139829d0f561ec43e582c5094607cc72b8835091d071e1738e2b06561ab4237849701fa13647278dc91cf6071c396872107062ce459987d30d923d2c57984dd04e604dc14e8f2b0f95136623782e71c5639ac68586f31b9a071c7c687d31e962cfc26b81ab09b12cfe24b8b3f0996266c08b81a913b9342e1738e770e5a2cfe2ac8b3492ff1b7436d85a10bca166c2cf8031167e25fc6858e6b1bfa390c16e829315da37e43678eba9c87390c7154dfd8dba16842cd859f0db639ac3798ec31c560f2c6fe4ec38dba1b6c2f2803105ba0a4c57686cf1bcd39ae71e82931bba1bcc6eb4d0b9b9e0b7457686cf0d922c745928e6b1dbe1c7c6854ebb963a39ae2648d0b8ab22c824bfc6db0b3e0b9c6e786dd0db6166c2f385a10bca167c1738e2b133e39547288e771a1625fa72ac6dd0db6166c2cf8e2b0de63934721c3cb1cbd379e2cf859b0b4237fc6ee8de71c1a0f4c41a8cd099e313143908ede967f2cfc36e86db0bca166c2cf803119e22c5c34d8e4305ba2bb436786c9163a2c942628edf0e3e15545904e439c56133c6768b2099e31b7436d85e50b36167c0188cf1167e0b9c71583cb07720f4c7218dfd1cee395465b8721106a1b1c2a54e438dba1b6c2f280311cf6395c65c872d106a1b1c6768b4c99e333c458b82e71c4338f47274b3f8dba1b6c2d085e50b36167c0188b3f162e0b9c6e78e2b1c4238f672886f31c9938ae8b98e669c431b6c2cd859f1b9e1b742f283cb07720f4c6fe8e771caa32dc39088350d8e2a5a6fec6f31cc5373e7358e4f0796398259fc69b167e33c41bc8b0f05ce1c847358a97098a3882678c69b19c6393c26282e705ba2c743678aec95ef2b741bc8ad6952f2d141bc8b4a95232be41bc8af68cd30bfc180817310420b42247ccad08e232e20bdc523092100c62cf859b0bca16842f386db0b921b74018817b091e11bc5488a970aba33c46e784d30cd1373e8b98dfd03e238d403782631ecd33c6133808704c603ac3b184332086133c8b98cc79bfa07c471a4b3f9dbe383c73d8ea3098a07c41bc83b9167e390c7fb8eba952f1b7436d85e70b4217942cd859f006205ec2478a9104ce2a2c3048ec316512a56261871f166525d64ba86f3198e376c0fe8e4e952345d41338a910aba410c2678dce9523099c8ba846f0aaa26a459a8a9709a619a40c3914502e62b8c67881c319a126a6267829e891f05ec018859f0b3617942d085e70db61b742478a5f04ce2a444d48559208526a6548826722ea26a438f8a950c122ca45a284c91c431b1c59f4a9595162a6c26486c7152926a68ba826704c62a444d48dcf965218245454d0ba1860f2c885497592ea3322599cb390d8e2cca678c3d3078e39140fe8dce96872d0c66881f1214632ea668cc9d0de6326a5a1cb430de642846648821077233525a1ccc719520ee44108cd295671b24579448f82f600c42cf859b0bca16842f385750ae61b6c36e848f15662d0c2ae8b48891f05ec018859f0b3617942d085e70aea15cc36d86dd15662d0c59789a309aa45cc17282e915f22b7413c848e9687125c0218095003203ac8a28127166f0cdc8724ab3810e099c07480eb0866266424b8f37133e0284185830306c9267e28084f3092126665498609167905ee018859f0b3617942d085e70db61b740bd454b95ce1a6c5a542499332)) (q (ReplayFast.packedGroup 6 0x39b46068c0b007e00040018cbb16ae39641df8e6280070f647314001807e1b6c36e8e7b1cda00c42e4800119760f9403480031b2a01b4596840307ca011c2f580950cba055c731854d09ba117c3fb880e80071b74606803f1816000465d8b571cb200c473686db1cf60f940348b2d0806011c1b785c9094617ac32e800300de386c09187dd0fee116c7314003812a055c01e85c50b7a386c73c81bb213218fc3b140018dba39b40258d9502ce016c0008d15005a021436e8e6d009636540178e590946016c1d140018dba39b40258d95005e3964251805b02ce00fc0698d4707421f743ef87e31fba3f643b080850002000c06a813b007608f415a85d51c35034e36e803f0076120c70d403b83e601846e6402f8dba303401f86db0102012c7368d9502ce0f7c06984991c36398c36e85c90db600c401f804b07be02047368d9502ce034c21d802f0806407c6058c0d007610ac2128e77091612cc1d98077087a351c73c85bf0cc617b411f87fb0c6900ee01f803107be1b7436d8081009639b46ca816701a6407c2e4843b005e1214294805b1816303468a8845005a108c04284b30eba0ecc40a8077087a351c2b48e78805f02047368d9502ce034c80f85291cf601a402d836f181606146b8839922a23bcc449802f01e213e41d980850d1e01dc3af856f0eea17bc083803b0ff20a143bd8dcc81a739ec0288053055e06146b88dcd052e25ea034c46f08ea407c0288d70809700fc36e804b1cb20f7c0b9404b807e1b6c36e8e7b1cda00c42588e1b009611bc23a8d7100a20e6c2018e631cda15342b0404b8dba12c470d804b01a6202a025c6dd009639b2030c2310155012e0bb84dd0a9a398a01fc6dd1ca239b436d8e7b007e32ec63087d70ec200cc030804b1b2a059c02d808480bb08c481c404b8dba394473686db1cf600fc65d8c610fae1d843e68f850066018401885c900d20fa42f4837100f612c470d805d009639e4220808503e605c46e68d710372013c07981d5005208c41148efe809701747288e6d1cf631843eb87610fa621540198595058a302c31281f31b9a06e402582850d3a1a1c2c38b2b1ae21edc02782a5054611b40ea830b20d5012e7318e6d058a39440eb89970096013c1198d150866125c73b840f0cc62cf2034c1731cb212c40348e1a807f018436e86db1cda0b147288e7b1cc616540b4849d106a39642518d950962386c0bd803f0fb505ee41a80691cb105a60b4854d09ad05a62ca880d007f3cb41be8f8d081a103c01f8e771a2a08e46e641238b8a3e6a030c6dd1ca20e0c73640379d160ee47554031824a048c2cf859b0b42179c36d85c90dba1d3c0188473006e0f4c1dc81691686334436781f100c2428466a807d0d7101863798a6f211e32a201bd17522b6337a018c74f024a048c018859f0b3617942d086db0b921b7401b806103924264364817a8393331c0d9cdf903e238c20bdcce30e561c743948b4d19da2c441bc85591631018636e86db0b36167c01b8ce306ce1d3c09185a10b1217246ff8edf1db606cc0f8803f052618042fe86031c6a07243bc90990f221e4c76e86cf0faa20d41c28eb10d2e16f43a340378e9e048c2cf859b0b42162436d85c90dba05ec1248603095e3a8c6ee8e6b03e2389424180eb0ef212c484c8d491a323a846cc86cf00c200dc41a81c91d0a1e4425185bd1f0a0e9a257c1230492180c300817b024a167c2d085890db61b741e5899c849305ec092859f0b3616842e486dd1d3a26141dc806f0d723adc367883482f71d3c09180310b3e166c2d086db0b921c74395817b0492375c4c984b100de1ae46cb86cf0d922c7c41a84a31d05092637986611bb63a7c0f887791c4505ee091872b0e3a1ca43a781250b421b6c1dc817b0c021bcc33082491bca3ae40f887791c4d092601885e50dba20d43638b4d19da2c420bdc1250772166c2d086db02f63acc266824882f704941dc83cb02461cac38e87290b3611c475480310b3e179436d88350d8e12bc5a6817b16311d3e3a781250dba1b6c2cd8e2b0b3e0e0c710474f8dba1b6c2cd859f1c56049471083cb1cbe1bcc730466986f211ea2aac03f0391152e8b48ce489b307f467744cd9fee20d2163cddd0796001a14ecddd1c1e11c46ff41c79b9236ec2388dc0824b179c14f41238bce0a7c09181c70dba1b6c2f385a10bca166c2cf8031053a338c266812505d613642a584c9058e268c2ac89a6858f1b7436d859b0b3e179c2d085e500620a7467181c7099a048c09282eb05c213642a584c920fe2be45a482c70d9209e45a590690e42266474e454b968e41fc4d244d9898a2992092c125098a2c72266c6dd0db616842f2859f0062179c2cd81c702460a7467186cf099a0494267855d164113361708a3288e725d46eb81fd19890a7609185a10db6071c82582af0dba179c2f2859b0b3e15d42b9829d06f211cc1dc83d3099e11c42668cd319d6326c5a181f10d9e409465444cd899a01bc0388e2703e23792266cc971b0a02cc2ae8b4088e7071c36d85a100621b742e485e70bca166c2cf8123053a290423784730d9e1b2413c82ab0cd213343968721169a33b454b44cd9d62127e1db8ec688e70b842378a9108e63b7c7498dff22ea07c484c8e3488e71cb43908afb15fe101e2928d3e85733ac40b990251b420ae471b42c78b3e) (ReplayFast.packedGroup 6 0x2e5c0738b7d0822116a022c635047a08fc80e8bd2800b01ac12b80450b5612142d9849900d6095c00281071e5a0104118c0eb171d041e1518106800b095c20685b30b1601ac62d800506fa079e7968498800b0d9c2d9858b0bda01ac12788391e5a3c3c00281e6808b121402281d5046201140ea82150b16095c03584a316fa104412790b90705128e02281d5042a16cc2c5825700d610341c1883f093320e40824485808a095c33185ed00d630742c9840d093207543a58215090a2e2224cc5ab18ce095c60e840d0cc618942fd83a309ea140c627849108e22cf434284710e7a0e162a68b3a85473cb415142578746095c2398c4684af095c60a80f118520724621858f00d60e14624824f10723cb40bd823117050e165fc80f11852072424c8c4284af03c461481c918860e8c035825717060e146238c150b1e05ec796883917f2093c6248499840607e45b1877917b50e16378913e84af03c461481c90932310a078c0f104ae310c1c28b8309332fe410180eb16c50e161d1838501e2095c621839d08e6311c2c7806b0a0e13f40bd8f2d10722fe40fc8bdb049e10f462444859e5205ea12bc39d22960e7433c86f10b8e141c27e86ed04ad03c61ce86f10a0e13f4376849901e2171c33c825682e31bc480140f1870a05c4206840f090a19741d1806b08e6318c5c6874b01ce16ac5cd80f108bd12161d1839d0a0e13f423684b1171905c624c83850746128c259846d18c6164c035817117c6121407384af171112ce25183a3073a01ac2598b2907d603a424244b38932128c0b883a308da0e7428384fd0cce2fa40fd8c2f16dd128e2518499073a141c27e843d0966133426b80e716f607ec0748b4e89af2e4c5bc81fb01d62d42266c39d0a0e13f45cc44b3873a141c27e8b890963039c22244a38cba12641c2839d00d6141c27e84a1087a128c6318be30b2612be7fe817a89470e14035849e89430e8c239449f8b6e163c78e406580ca1fca245c5e9126111b63789108870b0e8c1ce86f108da30742d0848b070a3082245c46d183a30541ce86f10a0e13f4376848b0cba198c611849b8b8e095e32d82570889122e2458499873a452a245c46d183a168460a83a30de21bbc0dc85c70b0e122c5be84110cf224f2245c46d00ba3072242c39d0a0e3ec2236cc15074601ac2db846d172e117c3f0883d08e6041461044738de2169c119862088db0e740748b5f03f62f4c06b914a88bf01942dd443d81ae111221dc5c72295109662a8239170905ee01c817a870b1864339914a858f17a442440f181e216dc7f442a39072093a129c38517c505c637886ed04a642da08ec2670e8501ae1da806b023a07ac0b882a307860ef460a42a396c60edc5af417180d60ed408e81eb02e22d8460883cf1851047615183a3024617242e680a9076a1e1c035817109fa0c3c18a8503058e047416984b9084a10ec5ba83c718b910ee21d8b6716ba2d6425081790576260a21dc3c717f607dc5ef442596c2108e5eb81f717ed0e8e28384f5086208e421742c7860e0c5435382ac85470a8c035817116d630c41e18c42854705c40358f9316c60f24614406b854601ac27e81710a0e1112162cc31183a0edc62142a3876a011404a817109ea140c15180a917ba1e1a151c2a3058a30b41db8c3e858b0f2c1dc8c288547304460a83bf183105c61da850709ea0b1415182c707463004075843503d605c21d3cbf303f22f4a1d1c1c907450a8e16281c9076a0a8c1d1cc1d074307ac030c50709ea15940308434870b07dc5ff42a3858a0f6c0fd8c15037216b41518bda870717b432f860a858f07241248b6a858b0b141bb8170858b072415ccc430796313a0e4c1b90b420722152c03303cd0a8e37886ef06e2175a12cc77d107509265b183d716cd072637886ef06e243da0bdc415070105c60b88c19079a30fa0b8c3d107ae30520b4c79912de059e51f81a5137d04ee36584b8824b04941e083cd1821049661483bb1829048e37886ef03720dbc2d68586820f1644238840d06f903c62c7858d1849035620685932056117a069d0c5081a21b2042cee5025d01b63938df080d30cdc0cd405b88e2165434e40538b8e19dc2f5404b824a17242f5403f86a2096201bc3f71ea100be03680430935000e1da86dd000600dc023803f22e200ba01fc6dd0002000c01b804700a600ea017c03f009600bc758404b878e0f64755403f99ca336c1df8cd4807742840fb804a806f000c0098015006217241da85eb0dba016c01b88350d8212cc31e80e91a6100de01b803a80071b74001803f00b7016c6648ce50796336a02dc05b07b20f4c745405b9d2a0f3c763403f8dba0004001803f00b6339462f8eb1093207dc71b405b876a1b74001803f00b60f6400086dd1d56313424c81f71c59016e018901f072e14a400086dd16ee335424c8cab178a2114030804b83e2327201fc03f077e0f1c66d403f99ca00be1e18ec680071b74001802f006f00dc24f8e94806f0e741df8036807b0304219402f81d6000c36e802f00773a1475883cb006d00be01885c9076a17ac1358031106a1b3c360800300021b7443385c921320ed441a84b302e60dc45e2881701d210cc69883b5130a00bc15c8d9d058e0f2c0f88e24805f246430488ea800703ac1da8031072e407c29485c90bd619fc42240018dba))) (q (q (ReplayFast.packedGroup 6 0xb120f3c1e72039016e344859700b6215c2f2875115ba180c2aa44b1800a2f3460684b103fa2dda258c005214e12cc6068005179a135c0758bb5096112ce6068005179a12cc26bc1f117dd13360758434896731343bc84b318d20f5c62f44b38a0e13f445144b198ea31340028bcd062e141c18384f5086a2e4411d841104322a22257c43517823d12251c331014e21aa250c31106060aa224dc5c9093300c42f5448b86e227ea242c1c3044111de00a80b3222911ce00a80b910bd10f66a88c8302b23222211d139084510ee0088fda882b10ec20a8d1d081a345a20ac411082a3a1a21dcebf1a3e103c7474423962a2c6c263898e86e736c452a4371935a06a44f8436f935a069c4ae406b863e374200ac06b0029072622a81058392303a00ac015020a108c46d425b81d2111a129c331032d0056133801482e30d3c31b40e58a6a303a068c71f1a0901f663c802783e6080471d40238c06340200ec0e3088d005613680150b0215cc1b9836f04b610f200ac10511b601f400a826d0876094a00ac07d0af615cc00a826d0bd500562c085730c4203947648573004e007400a802304c603440ea901881cb09b40b8407d86de0dc41f4807d088e039403e83711f5a0dbc1f4810511b6024c791889e88db00145df8bb308e22f2212dc07d06e60dc412d445b8a3211840808d32858f06546b3413d81d2002a03ec07d058e04f221ec61b085d10ee22a844f127910967f28e9880fb16042bd807d0cb604f408288db06e20dbc1f4809304c6108a03ec10511b601ac03e8423911606ac460407d80d61cd41a88ecf113d01ae035807d053d0f261a887351d9d0ef639690828777150c32d844687731d5c1d143a78d4e1b0a1d1c5db0ce10df61be8e4b19690e8630d8432870b14b479843839066180443887ed08350e0613c8355170d0df665783c907aa3912151c3251af509661958f1118d9095e049818884a724c42298932849f0d5484f406d8a6a01b2118c41508ee065a0e4cf6f0aa501f61b8836f00f904167e3853b0b0215ec1b88373088a041407188530cb505ee35586ea82e305c449e860911f905c6300860311e504f614f806b80d60dc40b8813d07720f441e58ea6827b0dc41b7813d1d020f5c73e413d878a0efc744406b876a01ac2bd857306e20dbc09e8e7f02f63ab42f5868301d619fc7588fc71d4a346c2198551081e24e20bdc371027a0dbc73f83cd1d4904f61b7813d02e30ed42b9857b0bd601ac1da857b003a0dcc074867918ed04f609e8e8707763af209ec3c1076e3a32091d141078e0f741e98e80820f0ee41e28cc280d701ac1b8836f020e330466683b719ad041e1b8836f020e0f0c1e78e7e820f0dc41b78e87077a3a92082c53b201d01ae035837106de03c465e83bf197d03c61e583b9199501ae1e9806a810314846af88a680fb024c1f4406b86e20dbc1ec83c71cf9018e7a183531ebd018619786030a261bea02bc3710f0e401c0f54045889e36c2020c3e50b3e205a019c5ef21f61862002c005024600cc00283a10a0e13f40208c2f07dd01060028061035e02a42d6836f0de2141c18c84fd09ea06e43478f5a8067072421d40058066001480e807d0461001601981c9000a094c00281fb04062f42019c3a301e200cc2398c32806703c460880331862095c002806b0a0e13f41528f2d03f620e45eb843d049e30d2019c00501e23044019808104ae0e8c03586f10dde06e42d080411866164c20683810fa22104022821500ae30d42e3858707d224c202bc6632019011607880050b421bc437781b908ba00542c385cd0845010607881c91822168412b83a300d61bc437786ed037208e42368171170219f461a840f1876122c2c385c90bc21c0461c4005800a03c40e48b6110ce085460885a104ae0e8c03586f10a0e13f437681b908e61d2c6198b810b2610340bd87d11082010432e8663093630d2020c6f10dde403461a85c70cf224f42c3400584ae03c4035800518222d8461884a11866103433380eb170204f4020400587460014022805708e62dba02bc4a100ae03ac5c6405784b20a8c2508c5503721bbc378837118d6173c2c385ab18de11c4082858f00e2095c1d1806b0dda00e420780411e5a20e4083865d0cb6110411e882b17362fa40318056820f01ac2ee85b9020e2fa2151c3710de21bbc0dc8c211846169c2e7858684b30e8c12c8473184109662d982570cca01ac2c785dd10723cb402082590a0e13f427a85030849096603585b304ae19942c785c30bb9041627a8503217617dc2484045800a0e8c2398c62800b0dc412b83a30de21bbc27a8503037200140228105183a319420685cf0b0e16ac6338c4f092211c462784fd09ea155c1c24105820a308c3bc83a6820b01c4082901d046320ac0f3c25122c1041e80e864b167904160828beb03f23012082c257081a199c2c5837107461bc437781b90b9e161c2d5810517da13d4281849117be11c459e867b0de62fba082c5b903f206e437786f106e2173c2c385ab04ae01ac08287451f01041603580390e8a01ac1be8bfb08e208c2022c00504ae01ac5b58b7116be199c206804504b20412022cb6b0b722d6403e882a800b095c035800516d62d7c2d98045169e079c02040458c4a039c8b04005890a16cc12b86630bda01ac002824f106e20ec42187f7008a) (ReplayFast.packedGroup 6 0x17f4459460ba166235a080c1010312182c4474101820206e431a860f18fe07c4641460f82ea183a31ac1bb0372354c64081fd1ac5183e0f98d548bfb06ec0dc869b0bfa321a305c103110917f66b081f31ad917de7db85dc82df17dc0b7817702f2320a2fbc5f7196605b464245f782ea05ac6b745ed90e221d43d0875b1c060bdc1af45dd9aae177444d81a5117917762ee88868bc306ec0df88628bbb17747e3857d0aea004c2f080930bd63edc495891d0bb614ec7d78623123e0e5c491845106f23a222f0c1891efe004c01285230a4e04ba2eec8b31f8e237c6ad83250afa15d40dd801b05ce177445b85c10bc223141d985eb0bb6394c73283bf1cb917860dd85c111a20b9c7e388df037e06e4049855d191a1ccc00085c711ca0b4c6e8853706a61f0c3fa88ae8bbb0b9c1a1825909b623322ebc2e11209173629c8dd48b9323e4682893a8b8f0d1c47245c59eca37c2080c0ff020222822e1c2dd05ce244a2e0c1470b8112ee25c84bb0d5a04cc3d945bf837621822dec1bb037e1b3c16945bb87ee31da2dcc5830aea186a091c45f1ec1041e039807b0f7d03c6091914301e2041c65e45178a7e0ea47e441eb874e07ac83f44eb8a2e13aa2dbc51706f2107a202c4050f7916ce0f48c8c8b570ea48af45a786f2105a2cbc6530c9a015a270c54309c1022e048808b0051165630c861b046e3d122bcc8651fad115e1e084571f2a16ea04dc09b009200520f1c57704f215e42b681e28b2702ac42c84328b231b2460f40c78716031c218458f88c214cc255458d827e050c23b42838a860ff43268448802b0054141458b802a44aa2c4c0152069161e00a90b48b030054836457b802a44c22b9c015194915a600a8d2c8acb005464b4561802a41622aac0150d3d140e00a910489bb005486d44cd802a195a258c0150c9d127e00a863c88db00545d44209802a082222fc0150da10c5e00a884a862b005430741e3802a078a152c0151e6d096e00a8f9e848b005479c421b802a368a06ac0151bc1019600a8fa280af00542c34029802a00a2015c26504d61974760802b1dae19fc76a825b1bf602ac60082391d22338469083cd03f638cc80e849f1d5d00b62a08bce805700ac2fd826d04ca09ac6a5802d1daa1a1438d825b1bf602ac10d402d81ce03a46708ec104d6197462c8c570d06120c06a8edd1c6601dc2a8802d076a0f3c74880dd00ae0c52015cec104ca09ac32e80651daa00ac67080d5203a38cc0fb8e6880573b04135831700550196760825b1bf602ac748824519c203ac69080651d5e407471981f91cd109161e681fb054a38cc3e6901d1f0a117c757421b9dae3b04748840d1daa0f346a580e901ce33841f88d21086607ec1018a89155e2c04122821b068a1e9c3e3835e84b707d41008e3319c2407412d43178d063b742a88ec081ab1a0c76e865d04ca154475783c312fa38cc7af800d08ba37ec0fe8e68805b120c0738e331a4200b406a83168057096c341826501d240742ae8e330cfe3b5c06c84470cba12c4670846d03e637ec055845d1d2200ac06a44b19dae316462b8b5710ce3a446818dfb081a2a3c10c80eb1a4111b61e783179d2202ac18ac1f31bf50a561e0891708bd0926023807107c20ecc260892f072d079e0738fa6824b118408ec5191a65016e14f805b023a0a540028125052a00141e281e709ba092214acbfb07ae2fe20f3c1ff176d04960ff8bbe823b016c0028125023a2ec2092c00503fe07e45d5411d83fe07d45e8405b896213f4281812500b61b7c36e811d052a00bc25e883503ce0c5414f8317077e155218bcbfb0526316a18acc3705262fda0f3c005177e2edc5ca829e823b0494258805b0a0e13d418a8b2d099a13f427a86830b3e1bc437681e70aae047218ac315024a12c4341805b0dba0c3c36f831705a6001418382ab0de213f427a86ed0a0612442368acd15ba2b7c55d834b0ac217ec2cd8bc503ce12e42b28ad915861acc1708c088acb1d0456d84550a6a343412f8a9c8ac3140c27a8491000a0c5418382ab0a0e15842ac446d88da15942b48471180e07c45f6456997f607c45ef456597e607c45e9456195ba18042178ad28ab300146018bc703e22fa218bc005062a0c1c15583170a0e13f418784f50a0617340759099176a17ac11d82d50b3e00bc2488437052a3d2414b8c21171a156462a847118dd156653b89cf014e2b4a14bc29714f629d214bc6090c062b5a02dc12509621a0c002830709ea0c54281829716ba2d545b3849b0dbe2dd41558b73052615642e68bb50bd62dbc2cf849116be11c402d4559800a2d545ae81f116b10a5e09284b10d06001414b8bbf053e0f4c1e38bb30c722eda14bc683052e167c2f585cd03fa07cc5e8429783fa0a5c14f455597f20a4c625429797f62fcc1e98b5c852b001414b8bb117920a545ce4297974e0a4c14b8b9e8573166c0f3c67d0c3504960028bc317fe04940fe8b6a824b0ae42aa87791026079c0238125053d15560028bc317fe07c45f144dd8ef2079a15ccc43000a2f0c5ff830709fa13d418a82b902fa0aa45d18ee7189e155c148854d13a206540758b88857313f414f8c43000a2f0c5ff830709ea0c5415c8c1d189e155c0c1854d0f1e0aac63382931441135e1b789fa89671bf43e2424984920f6c1ee8c3e858b2d6c3e24125824a)) (q (ReplayFast.packedGroup 6 0x822033c23704dd00e60dd81b9007203ac01d4039812a00e41338ee900cd025601785830aea186404a403b8076386c6e681f31975025601c81b9037a08ec19c874104ce19f2033c55d0c1500e601785830afa15d400d8025012a03a40758039026a17ac04983e307ca1efc7a2861d05a207c40008579029e18d47688d291d3a3adc01a80671b4904d601c85830aea09241bf813509ea0a721bfc5830aea13bc14ec61b108909262c185750c3a170209ac57d0aea3f242dc8845086613dc12440398b0615d400981b91796002c2d28d0f0072381c09a8517125e407c1d041358372001c2c185750c3a38343e68667127500e60dc800b000e15f42ba85eb076a0f942bc8dff1bba1b6c00081790a9a103c01c829d06fd02562ba802f0b06186c04a80d39156180c46f4095837606e47208e0d03e633ba017c1bb04ca09ac2df84910b8600bc07587cb115622bc3be8207119218243e881f31c8100be2df80ed0922034c2e185c70b7e09b40178679026a14ac04a87be8b830b440fa8ecb1a4a1f4c77142d183761f5204ac1bb0026006c0dc875105a23bf404a83a9001607fc2dec1f11c750b462ba858502f504d60dd81bf1f4e067417f833b0ea2170416885bd02691d460dd81b90caf39c470d81f51b9900be0dd81bf01b2111c3428fa7033a20d41f182ff067636ac017822705a2170400045c784d640222e1c0d3031a16fc2be857507ee03042968845086219d43e591610492111a069c0d3092209b4676860a81a700841358013019a12442df826d0afa15d40dc80ed0b8613d427b80d90f7e19e433a824901a61f3446440d38cba034c0fa81f11ce1034e0dd8e2d1c8238ec71290b3079a034a2e1c49104da3f3c30544918eee03ac2df867b088e036413681bb003600940df87c71f4e067417f833b0922170416982d1096e05f40a744918b7e19ec06c8777088e03ac3e3819d1efe03f47d3833b063a0bfc8b085750afa0634124826d0d0221142b7826b0376004c01281bf0372170c1d480930016206c24886950db20b4c2e3875111d9171e32b88d68b87006c2be80130766025401782770b86171c1af87c51dda1eca2e1c929123e170c20a47c784da3dfc30547778b7e19ec341826d037606e470a80ed0eee03046ac860a8eef028c136826b04ca1ddc19288ab11921ecc30485ec8eef2404476891f040e0cbc3048fc51a0916fe2df80e9037606e43bb8db9193a07dc6e6477784da039c07487cb0f8e16fc13581bb0eee1f567208e2d1a221f4e10c841111e11dde07481f303e21dda2dfc68301d216fa162c2c506bd1f461978d050c1233f23e6c0071a1e104470647cb837606e4340867f00fb01f463c8db903f6381a3e3cc71108a1ede296860a8f67232468288aa8f5706ec0de835721611e4e396872912551e460c6833d1e251df60dd81b918f232ac63e8679047e33ca3bbc1bb037232343418cba8bab175487047758e521c7c4a6476189ea13dc789475f8c8e41d23aec5131a1231b23a8c1c3120d1d3e0c683370ce51d1e19e818d0e861bb411b8f128e8b06ec0dc81dd05ba369a3a0c1bd03720cf411d45d58e5a1c7c49645998aaa166209dc4630a7e0ebc09d45998a560914779451ba04a4562166cd410baa1c420e5c1cb0b010b2616682c90635019e20783b70b323fb403344658a36040c23e403788ca00da39ec03115791cee3048ace80071b9400186ea8e0331b44dd46fd81fa065a378c093030d1b0e2a086c28da71cc483286c90c7619042aa86e48b1f0d3439d451f8986163a063c52d018d128e28f84a28da30b7c3bb46c3828e440a072c72301c9164639985908d73184481445a5800a2f32030c72900c10a3e193828e842f086410b4289865a0a2226ec35309b90ac62d282b08b0f127c2c3427b862609ea34fc233228d094612890f88d3b0cbc3694697894e44ea349c92f08b206440c783b108ee00a41c78f8285030a04349468f88c616aa344c3510e6a3dd2343c27f027e3ef233ec5f70c1519ce0de81bf0dda0d4418d466592561ca42ae89288cc7422c2808fd68cc30ecc223464f8cc222f22f0c013004a04bc08045d785b609cc88845c39246133c48e45c18b86175c4834579875215e211bc36105fe06f40dc8237047602fc305830f8b8222f211bc2370bc2160c2be870b061e0c342ba844701b203b412485948bc30d8417f80e7037a06e411d85e10b0615d477486188bc3160c2ba86190bbb42cc7d788d68b931c7c62045c18b8219822e3c1bb037e0d04168864e8b83178444d832306b606ec42985dd0b82171c47288b70e423f1c2e487c50cbd17f6228829e8bc3214c472889b06b6177419183470e421784332887b1f8e17222f0c89b0bc2198a2e4c521037e06e43c08eed0df2229c34a85fb055e0aac07e8339032e028c63885c90bfa20cc47845e18e420d6c2ee81bb037e06e446885371f8e237c33982d30bc2453c457869519ea279a339c2e1116d199635687050a6e2342331c89b06b6177419188e5068e1c8433188ab1f8e237c7888f0a8cc714840df81b906720aac34a82a28cc3408444d465f85c20d7a32bc1ab111e22442898d4e877b144c1de464f868622da325c5350e0d18fe289871f1fe118f61038f8a8587077416146358bfa23e430088f08c1f23dc39488f88bfb1824301893a820315d42c286ab0202) (ReplayFast.packedGroup 6 0x57e287836706da0da40af816b0a4a147a2c3cc2b07c22d92260c07122a613020efc07112ad0566287853706ce0db42c381df0ffe05622c6c50f06ce0db403480fd0e3e11ec31885528ad302041b3836b11b2227447385330356143c45f8e75119616342ca84170c1218042b445958102236422985888b1b0d9c1b683690fce1fac4028803095605660ac847a8b17131414f45898e7223822c3c36d06d614dc3de45858a3211ea2b4c8e104d222b22adc93518a62252040cd57010111b61b3836b0a3a357c68240818ad222747d7855b0aba232c14f871b0101077e1b6836908d906461fb81df08c606440c78583028a0ec469a4583834200a41c784928afb0d9c1b68c6d0af71a6c7c8456186ce0dac2b040818c020d9c1b584510101156e1b6836b0ab615a442988e70aba3ebc465851d0c023dfc2788527113a06940c588891afa024c29b88d30aeb0ea47eb86dd07dd15a67e388e08acb0ea43cd4561864a1474300872b1abe20ca2afc2791bd5156e7db88be88db11b440384aa8ab33414304855590e21fb420f4525900e17fc23d45038d8e3f5a276c36706da0dac28e87bd0fce21a420f8d050c0223ea26ec6011285133607e81888963024c07641858126061224fc601114d124663984ec88ef0ccc7cc44739ce233a40fb8e3a87ff1c044d843fd827614fc295818d08c612e47eb83b100b6077c1fe83ff002511b61b5836d0f71117e2f483f0889b04241824045808a0a7a21fc32106bd10ee29a8a60885b149c2ad442b86aa437c21d4429841e0282213c427196607cc6e0442783e207dc64a44259b5e07f470943e58052049c09680b521c9075e02781d687ab0cf47d343bb8a320e8616e8cf686ff21344278eeb1dda43021bac4531ddd0d8e2f1829e86c3168c2f880568027004c2cc431780261b4a18ac0130d25026e009809a8247004c091408b8026022a187c0130b190c36009859683c7004c0f14305802611ca168c01308ed005600980148573004c2c342a5802615ea14ec0130ac9096e00985608493004c2aa42458026140a11dc01309b908de00984cc8437004c25842098026127a0dfc01308d906f6009845e8377004c18b41b980260c520d0c0130549053e009825a826b004c12241018026086a06ac01301a9015e00980568053004c014409586ae0d540f44085869a3be2033c3590ae5009619d8bae804307746c4401b861a13fc2fc40138b0615d401080130036186c13382088037004c33a826d04d604d4010871b0b0615d431084270856006c7e785d480370fdc00d80250b0a1bb42a190770ee61d7c221830d034210fc04a8c1a802704d40108575002608dc033826d010a08ec2ea901f0ebe039c0da408580ce09b411b8135004215d4009823b072d019e11b80210e36053c0de826304ce3b643a7860f0c4a019c0df831d06660cd43948fc1120622a4486891b040e062c3d44067804208dc0a781bd0a861bb413181350afa006c042884501d6039c033863902020e1c34483b2820315d40dd8013004a16140dc901f0a2e0dd45c58428810b008411b814f037a0d443a78263026a1c6c2ba8013004a14a43b0901f010a0ccc19a82490202062445281a7112d092609a80e907c2019a11dc71b0baa191c81e4237826a008438d85750026157c7e74135846e3f1c11b826d026a008438d857d003600942ea864720ee3db47e0868505fe05542f483b31f5a111c07480e7030e3e9c3274237826a008438d823707ee33b40178d03218610cc10481bd09ee03ac3398333066a17843948940846f04d4010871b0412098c13381bf066617dc3078335037a3f043948903121a246c0e1874484131c6c2ae814e837f008438d85830afa06ec0dc826304ce18d416086730cb606f47e780d901d21dba0dec7750b0615f42ba858512961c744a3414f8b0615f42ba85850f26421c4944135826a09ac13380210e36160c2be85750b0a06f430c87930a4a421c3324135826a402421681bd04da053a0dec5830aea16520a7c0c10bb904d6010871b0b0615d48048ced1e8a186c13687b681a7345473184111ced02567bd837480cf160c2be83bb1f9100e674c84251d960f5466d402f81824242010c02f0b0615d40dd8039012a03ac010826706c60d8430d8761108a18d416085591e25008604a80eb00ce034c0104067805e00e404a806700430254074802f04de1eac01c80eb0b0615f42ba81bb0c361d0c2fb8c710c6a1564010870b108d008600981bd003600842b4830e80cf03a42c1857d0aea16140df823704c2019c32d874322c216242fb4067846e06fc2be85750b0a1bb42c485f701d2019c30540d3837a06e4182844c812b00e401780d3012a06ec009801b0372008464686df0b1617dc09a80ec80cf1bb43d580670f2209ba09ac0e300ce04d419b87611e4504d63a3826e81a700bc01c81350afa15d42c281bf029e038c03380d30dda3c4c1b1826f0b1219f2069c0670b0615f432d85830afa15d40dd81bf037232342f586dd05a608240c380d30c9d019e1b080668413006c012866302a9053e0178039012a03b209ac1bb03722d4a04ac1bb037232342c181bb0372025405f80c117ce18d43b74095837606e45a986df01ce160c04a860b01a7099c15c80d30edd02562c1857d0aea004c0dc80210e6617dc7d788471efe453c066865b09ea))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ca44d545c790d2262477582f88b873dbc07245c18032003409640c5818a00a22dfc6bf0435012e372800300961baa15fc62b040e0afc43445b9874a0fc22dac33d1a79166650f869b14b5156e2ad86290b6a19ba2cbcfc31031165631580848b1b3c54636458987ea0202117c20321d108a6114822f0635161e30086031519161607b88108afb1464886456b868e299a040c0810fc915a60408ffe8ac302042b5455b81021ad22acc5190d36007a2aac6a10d4a0822271c38708bd0a3e776910d1f0e138c147452584e62bf2276c34d224913861a18a2e83731cc40dc44dd86a21cd41b2436d9e163c1c21f436ba22e20ca0dfc5430d6e1afc0df42b98bd2207a0dcc7730c8e1afc5ec81b90572179434242f1864a1cac7bb416b8b3e0c32040c4ed010205ac0d484dd0a2a062c1b6836b117e239c270853505e21eec43d8873181e22c412f8f0b115913b6040816b0352062c2a188bf06a21cd477290f320c629cc45a8267117218944588331115a081c3d444e1917e09b447044dd810205ac0d48569117d12ee2a184e1037e1cf435b42818502015a255c3a720fe1a9c2d686e5218e06ec0f5863b0d7202aa236c0a3083317ec42243b187ee3dea1b4c0a71c150646294819082b30ea41fb8c7a818f14b40c683f70a7e145c063850b01ba038423580288103020446c81591139026e231851707ee3cd404d8f7a86cf323413580aa85e70ec48af4269870e267c218415982b209a417983671112132c469868911cd0d9e292888885e709a428981590a9e0bcc1b388cb0ffa233c267829f012611b21b3c15904d20bcc5fa88ca85e715342a785470a260d9c1b6836b08060da425d85fb0c0215f425582f30f7a1f9c20c80a31ee63bf40d784ed0ac215642618c6d121223a47ba833d20f10bce25585470a9e15342be8513097618041b4840311ce15540d7854f0ab601341cd859f119e144c2a782f30df21a542618c6d1f661372255c5470a9e15342be8513097618041b3836d06d6161405184190fce1fb43de8b690df21a5479788e706ce309c2b08115174211d42554561895631b42b045858a8e153c2a6857d0a2612ec300836906ce3dcc77e84ed0ab231b42b08e8a8afb144c1b4836706d621c43f684190146156a2b0c731121d13b64a2891109da23fa2adcefd0a26156445688b509db0cf451484ec8ab33dcc46744ed86ce0db434d8c6d08ff3e3c23f44dd9212243c36387310dc113362d4839b214a1aaa255c73112850bb60458f4f005109a60ac82ed11a612ac26684c309961c7c29a85130a9a09a427684dd11960da42aa826b11e9155679d88ac89bb1c7c46583690ac223ec527894284d3314c2ad826909ba12ea276c92512423cec1b488ee84d3314c2ad836904d223d2266c4c309961c7c44c88950a9a0da42c244ab91a6132c06084ab1ee6222225dc36706da0dac20b87ed10e22da437d44ab91a6130c46742ed85da144c0c684ab18a6067c79d8f73060e028c497855889570bb40ac84ab119d060608a85671dfa0c140a28087030112ae267829f012612ac08a85671dfa06040a2830489571c7c289846d86ce0db445a8c6d0d3621bc40184cd08fd0bb60ac888909aa134417688ce85f31c1438386ad0c4a198a176c52b0e3e14d4289836d06d611b417682f906960d1c1a687bd10d21be434a88c7117e22e445890d9066e3c8c46188cb01461cfc12f84ec88db129c231871f0a6a22d4463853f07520ff436788b905be09cc25d438988d20f9c1c4820886d31824236415982b222742be816b11a615542c483850a261c7c255819b014602fc1b4855889570e1419b833b0b0e22d425588ce8b131c7c2c488cf0956222408a88b48b13045c4444585949e22322aac8d30a4a0da6289836706d639d41b4855500d10da673a851306ce0dac1b48555814602fc46588ad0c12155406843699cea232c791852b01fa1c7c29a8369119e16342c28589089e200c179829f10de0ea48498b7e8b130db41b585190ee216161b3836d0b09161e2958513149e067405185588afb22740ac88e70afa161c1e489268b0f1a2445f457d82d615f42b088d31eda23822b0c4530ac115f6396851311a61b1c46583fd119e15f401288b4883f445c68243158c8200b20afc0e30629056644e858902b2107c6298f730b0e0204289815e8b0f02042ca88d8892304fc0a18304883f05642c4841f0a1a137c27185131e06124220fc41f0102236408a80fd0b0e1cb438f88bf0792239a20fc8cf0102236420f85951dfa22fc45a872d0955165605180bf0ab30d9c1b588bf115a232c3968558883f0d9c1b6836906d6377c03484ef014602fc45688cb0c12107c3f387ed100a21c453880d10d5a00fc4734491810224fc248890a8b130564040852d17ea39d4781838511b203f445f872d0b0f0db4467811d116912ae28c857c89230d9c1b6836b0a321a6c2484159911222740b584ab02b214942b48337026e39d446788b9119614ac5278f23115a028c1b388c30e7e1cec22988e08ad31c7c394858911cd14960d588be895705640b5889d06d20db429984ab100e1fa40d5836706d6233c45f852b0a2639d45278f23119622b40518609083d05ae04088d882bf147449b4159810223642b4836702b2305c2b4815908de12741b4816b185613040af8b6482d715a40ac83690b0e) (ReplayFast.packedGroup 6 0x290c1328511140a09ac4f882071a0a194443490a9144d194668287d110de07040e18803142e0cec3288279055228ec86a82aa8e7f09b43cc42d58dd20b5416985df20991c9e01a872712d11cbe1a38a588e4f06ac01a873f147118761bb83e8806b00d43a7873f12ca1dac393872f12e618744b8476b8ed61d3c39f803512ca25cc2a2826112ba1824682886910e23bac3ab806d0d5a09944b8874308a63eac33847758c1227f23b5cf6b00691d3e01a876b0e363e5c3b5873f0a8a1d3c260477184c21d1a3b5c1ab0e7e00d43a782610c3e3dac520860108a615143b4c7431da11d8606d80df005118c639686308ea334144d6474f84ca00d23a3c42113e11cfe13180348e170cdc59b8fa9060919960d389c287fb114c2104035806a1a241fe45f792d2069c4dc45e186923c221fec3fd0bee178450445f787fa29622f0c03507fa1c2c52b80e510f63bb452b84dd80c2099c4fa43fd87fa284c1fe895f006a0ff40d389af066e1c2c508872308a614d428886010e8e187c4f58061084221c40bb866509a21fb45058b371f52028c182841d01120fcc5b784dc87fb0ff44b9871f0a6a1d3c1fe870b12e10ff638583fd0bee1c2c1fe873f0bc200d2380c5110fde1f0452345e194da114c288860104ce27fc34582070e0221c431287a10fda20640518b371e46298427984d10842139c20b837921160a7a1fec71f0a6a1cfc288803507fa114c072862b10fe22043ab87ef0802154c268826713ee17b4867832b13d90ff61a685350e7e1c2c3a3867710d221cc77587ef0e0a1ab41fe8a5f0c4217823a3c26700691cfe385873f0baa25cc29a874712b61d3e22986011a011d1e29a8971066217b23a2c4530c561c023a0c32b0bd91cfe0d389c11386114c30087230a6a340239ec1a7135d1cde267875c8e1709b401a46ef83861f42372c44f0aa51ae63948b448d1734144ff46779a0a27f2332c95f09aa281a023c331065626c201ac035008e06ac4b4464594ae115452245ed8e3a449a029c67700a50db6395836c84d314a41344035880600d22e1c72b0b8513760c690e686230ce418844ab8e6212aa23bc34f08ed00de377803688b7131c22d44c18d522d321f0c3e109810c56398831488270ccc26e41e386a6078a17cc3210bd908c62098230806b00d4227829f006a011c0d5845312e23db42a8854912e6171c17c887b1dda3414135895c8b8f0d141a38a1288d70d145084047947200d4023844f053d011e01a85490aa2011c51c8a051486114c1a68a4105f221ec7768d050291011e29f83a908d21b1c2818645202615e4235908b00e61934332804701ba00a22e1c60122191006302866c806b00d40d5879912d2257c1a2872d064a170c4b98535224e25c4135895d1a0a10842e388690d9e3bac1fe82f90801171e4b189690e5a107a2e1c3250e5a0d1429f8f6d12e220cc7bb88750c4a1d6c840835f05c2258a2adc5c31ef1107e170810485e31894178434186423e22082c325083d00d63cc8965140a28e428886e5006a3fbc521834d0ab628ec1a084d1020a29022adca4f07fa27c43568b271a090d062e3814984d627c201aca390a2214fc24e86c71eda0ff451d84d10e16139c27284e9006a0cf44ed80bf033603f408e8a1702921ae201aca391482180437f88bb13e2187c1038d05065e1c0401a886910e2189431387ed0eae1c6420b834106f6056c345855a8e171b1c210875d13e2285c19e89db017e052435c819a8dcb1b9431845c78842171c0684701865e3dda0d8c1b10d9615e2372c7291eda2902370cf5719191b6e19d811f0335195e82386a500ad054e195815283df0e7c0f7915e88b3408c84741ef873e07ba05ad06b04fe02d20d8c3a908b20ea429f9073084e21940d8448f89de3faa06bc0d71a8511c610580a0832314fc0c8442787521efa212c71f1695083610684270849071e0e3848f041a195c0f88ca108e232a232bcc9b08e23242247c1fd03ee36dc6d784711b51071e0e38657084e07cc24746579c32384c2388e1089331b2c24c45bd8cae11ce2de81f903fe36e2117c473045e32ec0fd8e1a8b7b16f470340ef8ada03ba029cfb900a51b560c787948da71c7c509417b8d1a05ea200c967099e25aa106c427194502d61068029080202d232dc3ef07d200c41cd41b18362196a35cc4f10d26341c25c45078a0e422c02d40b5805202d4050401f8e6e007a1e8c3dd07a232fa354c72d0d511ad61ce83e88d531c7c3948b24808f0f9c02383ee8b53159c1764393829a3df2158c3930b520ac2331c6a90cc51aae23184b900f63f9a1c8c347068628d21c4c3770865050629f83a90bd20e240ac40b7828205140628065016d032630b80c9088210cc35c839100ad05ae028812e82bb167c1cd414b8752422c83d816b07dd05261aa86d5067a0634856815d0c6e082c0a58149005119f633e82768d2713c43b4467d9a9a4182188c3111ea9185e30b861100ad19ce1fd8134845f08bc2394667868e0d3455046658bc6179c02b4663871a29f2327c2e103ba3842307c1470ed503160a2860e816b02d40624649961231b456046418a1e144452846398d36294231ac4630a522f72318c71f148518862278f788c3b1924418460f828200a2305c71f12e517e638f85f78e5229b22f8c7291481178617c829e8bbb139408e45d58e3e)) (q (ReplayFast.packedGroup 6 0x3a4330401b8c3e1a0433a801b0cfe3fe4376817b022e0cfc18b86e90dd61a34056848d0492121c1b085f30a161c3c18d417b8dd6168c0bd4101828604fc080421d8f8a3c9c10e47e5a1d605fa3f1cef70bc109fe05981a0821b1dec89a40fb84fe043407d44ed89da21ea3f0c07b22251e7e1038085019e3da43cf4437886e44ca3efc32d1e191f7638d83348cab0e3c21844378ef637a421b421d8caa11b410e47db86be3e241a38ab8895f150c07187da818f14fc060818d07ee031c25747db8cb240423ecc2e30f91169e22885a689d7114427547d781ba1dda3eac0070822371226cc4d914a91ec619282db051e455237fc2e10f91136651f87b10dfe1d0c260876b0faa29a413083470c3e410c192851d0b8621c443a87a10eb635d44fd87b700d628843d489bf014e34a411080eb09b11f5653487b1068e1bfc260876b064a147430085c31aea21a47758a0f0f6e425c8118a628fa7038401447c9868e1f223e6c147030d1f2e00a81868f631ec451f47b581ce0362248cf73022e12440c147b18f621ed43008a688f8f0b9c12c47b58f6a29aa3e0c2db22011ed63da8a688f73447c30c47b584c21cac192851d106621d43ad87b5206e35d43dbc2e114611ed63648a0f068a01ac2a1871914411ece1aa91068f6329ac1378a7304de410c38d89fb0a3a443443a875b204e40ec51882e1087d1eae04380288f5309e441447958126453232fd10d10ea1d6c32f477d81461df414f479381463bf23c8c0931df51c661aa8f590c6e413c38c477d88a241c23bbc10b023200a2105c20b1b091dc654280a713ad1dae11b8fb712dd16de3ec87ed0b6d08de4b78fc7046d0da630483691a091d1e8558d0486d3402c438423792de0da411b470b8a6e17b21b4c97112ca25a41b489730e1609844af470b868e0c94395883310d23bac31590971bc61c0c4b684510d5a3f4c88d829e86d30c94395883310ea1d6c2c8896304c2257c1708f88846f25a44b889650c0225bc1b4851d064a1cac2e1887110e61e843ac870b12ba257c4a780a7032e0be411080fd03820a440718961055e1a843528237108d1c2e6ab896e87470a7c22883a286d325c44b286010a3a0c942e188710f42355c4ae8369129d1b4639a833485673dac24482b30d92187c6a290851b211a2e09881ba848b1b24122430581fa0a62087c33b1c0a043c1828fa687a73a2475e83d319b10bee1a682fa8ccb14742e146518e5a1ca458745f78f6a17822e8c02109a205c60b8841305bd13460d58a3882e305c401087270356294c50d8a3904da295c22d8a51149e2cdc4fa80a30997180c0308fc30909068e39881a285bf008452c802103560b7c51c44019e2a018216fc02105be295c13389f500c221a477580e504c6282217dc62b1d690b7e0d5802104da28e20b8c5f700430084396802102e20b7c17d85f106a2008438d8ece8703103c23d42fb82e200840d3872913810bbe7e6824f209e0e02172c72914c90b7e0b885f900410b5619988c285870d4436490f5118505c6393802102e20b0c16a84cb04da1c6c2a881a302a206f46cd42d584da28f2161c17104da00843938a3d219605440de8a17144e0b7c2a88d8c83cf41dc17f8647088e3eb40f341bd826e289a0d1c27906aa1b245b682d482e309b4318802183561c9c01081a3147a132c29981710e8e114c5208647147a132c398906502a2289c09b8da0834705c4209872702e2068c29984cb037a1ce416182e508a619dc51188710c12116c3d08a5f166e028c24242e589962a8a161c51113da0b0c4fe41e588a634220dec73903c9068e20989f90e9e09b4532860508a6187c682886f10e6200c0d184d509a205dc14f8a5b0e161cd40448cee83471fbc28885530e0213940518069166e03f452d859908f9008613382ef0e4e1e6425391390a2228f429980211482114c2a98823104a1ec47768261034606f2010c72702e21e6451e89db09de098450282e5144e054409b8731059a0082177c2670f321c9c5278a17147a116c51d42c388a6342487e41e5834e14443a789c10a66132c2298d090ed506f65138137140a290441982ef06920b0a0d1c17106aa1bb419c8279031a0c6c10581a30702093c154904d03ca096a0d1c0bf06aa1bb419c8279031a0c6c105906b039a06f431b8f59209a07942e8825b03461c62172d09502e306ac0b84299863e070c32a82fb053104b67da8f0102590b0e17282c282e319440b88a430e4e45942888a6d08a6299c2658553104a3bb4133868a82e305c432887270a6a14445208453147a132c2a988231dd603943b88a0482e3199432881710a6a144439386d108a61004265855310463bac0728c411406097c21089ee88031c9c36886db08a614d428880e50c5621fc44087570fde10042a989f909a2293c52d46d19466299462086b30da204dc43e8a230eaa129c42e8a5e82e31994328872704ce14d4288817108a61ddc265855310463bac072826308a610844f5477788a614d44fc86051a021b6e1318a0c82e3099c13189fd066e14d4508834d040e19dc4348871065e1f443048eeb0f42070c70587070e0a288c05186250d5a1b6c13c90d31e4605c458180d88ccb199439391650ca21d3c3cc85110996069c4e084530aa6208c77580e504c626ba3b5c04710651d3e0d389bc8ca31c9c136873f147a) (ReplayFast.packedGroup 6 0xfdc071815f090a028c21b4097812e09848288019012e030c18f806f05ce0d7c069c2590f8a3ba477680d2812b27ec00c852d00de0c7c1af87c50f5a3c9c01e8a690c060252069ca5d137e14a420c88a6812f00f400c84af04dd025606083050339022629680c680df00f43958a68807b288401e8a3e80bf3b84145805e807b09ac4fd82e7007a1d34044825904ca0c943ed87c51e4e00640e1806f040e432414780a30bf606d452e4089840200f601e8a20810712cc1a0403d807a28fa02fc6f7043d00f6398805f05ce09ac01e81f3003209ac0868dcc80bf09ac34085fb00de020c4fd403d8e3600f47e090ee807b28fc02f86f30bf61c6c132801904d601bc044902f14fe077432386850bd2177c0f4848b1c320e143c7803c811340bc10381c3068a09ac1928019021a28c41398bad05f9017e132801904d6017c877848d05ce41944c78a850cf219d40e1810d012d017e51f871b003209ac0378089021a017c04a90650cf207d43bc8166812b09941358a7f03ba191c3428e170bbe025484d405f83860064135805e81131c6c13580190cea184c306808303761c4c17f8baf0915020e00c86130cea183409183450386081c0418baf05fe06ec3894083865644747708273146101be1328a0e80bf04346e24043851e1f1200cc0830032099c4fd401980be010c00c84d9091a01bc56a8ac715ca0c9428e831722ad01be02184d9091a020c02f8019011209848218a8f15322a14195806e8113010c02f801901de13642468a550656147437d88750eb61f6c51f408380be010c00c82150c3e410c04182630112034c56a8a9f15c62b9419782fb1a09034e13182152086187c0e18e0d1b8a0ba43b580970dbe382452a87d10d3634141038ab510e22adc62987a1225a271a04bc1f902ce116409e4089903a24544cb81d681070854821861f09b21d0c2468e7680df14748ab405f8086006438d83350981010e135805f132e19e433f868304ca09b41e28043091a01bc3b581f1010603ac59680871ebe26147168e251a22103410c8a8e810700ec24190be8087010c73b8dcd1cc6070c54780d3081a17a42f2915d1ca1017e136805f0796288202fc05f01d609ac40e83c504ca09b402181f31b9a33fc34087d514a9017e1e2826504da09ac02f806f0382385480e81fd03fe333c66c83ef053e0efc66e406f81120b9c53c8ad500de2a7a02fc26b04ca0f14136804303e6017c3bd81d303a227342b68097001a053411b83f1053e020c6588cb5079a32b20a6d02307e20ecc1be829e812f062411b814d0879017e1328c8d203a19746e68dc3191e001c04b8dbd0d02311402f80e719fe1f5422b43cb85ce28fa1e2c26d00320802044ca8501122c32124c01b0491080686b8a3e80230044006815483eb07d40fcc1f903fe07c471c41f99c0207e46d941f59cde37140fa8e1682f709b4368401980321cd40bd41d7878a075c0fc8203194d075e71c81f719cd059e0b381d703fa07fc67341d7996e0804737417b803209b419a41679b8a38041018c988153055c0b4401981521364246801901d6059c130861f208605ea0b3c4d902ae09bc096c0bf02d102a600c80e70152179406bc731050606ec3b940a98e6200641358fcb04ca03ac81886751ff241942d9401b80360f441e9401b87960f5c1ec8cc2803302a406b84d9003229a452a8601025a09844cb801b091a3712096c0d709b22954534860102ce02a400c84d902ae12341378d13067a293c0cd81d70b823d7c3b78b2d07aa397a077ca690c022952054c0d709b203bc246826102ae00640b3833d149e066c2e08a6914aa18047378d130bb60a7c054817b011e1d8c7ab8355025902a626c848d1cde385c0fa8dc51cbe02a41eac40f1c990f167378cb703f6385a18bc60115c50ace66c9041078a332a124d05319ad03be06b84d901de410c0ab82b283e7070c4fd417b996e05dc73341279b0a00a2077c26f01af035c34180190bca1a2c3b940d78032191c3988684816b407406b8446812f05ec0034089955201be10387d0808729e456a8a9f020a2b1a00dc9fb0386288200cc5fb003609841358235046613640778157091a010c80a859b076a18642f780191f9a00b40f48d4502a2361c6c98cfb1af207cc64480e907c6025a00cc26b09b209840ab80891ebe0064006806f02de170452781268113022413584d902ae121a044c6dd076a09ac26c848d0a0a055c12480e907c6023c04483d502563ed44ed80b50d2635146c38d9319f6025e69780971b15092613584d9091a05bc1068157025617044ed817702c613bc64487b31e7902d61aa82d7085602d2021c01b04c209ac077831700863f040f44043862e006c13584d9091a08cc0ab822d046a1bb4646848701d2059c4ed819b09de17040218cf907ca3ed436a82490e1a17bc3dc4249805a092218bc01b04d603bc26c8157090e0c5a246c2e905d62b1a243ca4f02d10c5e1308157046a0c5c7b385c107ab066c0b4431782ae08cc11682350dda323407481671442066c1ea82e90b82010c27884ef07ca3ed436a83550e1212f4124c00b1a8a09246c342959b9a39c42de82011ece01bc65d401b8c3e3fe433a82650cfe1a046f4801b20ca00b484281e902a235146c38d79049307d46c7417b9b860a546de401b8c3e1a0433a8ff9003600b40c48093010e))) (q (q (ReplayFast.packedGroup 6 0x60639687291321000e001826d006a000c0c080d0821b0434224418194ca0604529827b039a099c4fc41cd875626f40538240830329940e682670301073638d87231dca0d44533418193f239d44de8f0b10d23bac072841314cd00d600180d1039a09b41338403006a060419986890bf20ebc1e5822506920d348118a34879727f44ff83310a6a17b2112c18b0bf2144410380a7065a090433b88730eb21bf411243c58f421f7a112cd05065e182411243af935a270c3a289c087571e4c120438d8e3e1ae218cc1330de108de3948424839b000c0688319039a09b452b868914b2039443d8eed09b9073613682670d1217e431a87fd046e0a7c1c689fd14da408c519839d0c4a07321cec34d0fc6192a1c6c37d08aa0e3429a80e510f6220477687ef1e163de44fb438d88aa27fc2ed875300c10e2e2ef86790cfe1d9402b437d88aa270c4dd85350ab50dc604687aa866b04ec4e043198006034413687270d1239d418283ab01ca21ec7768061062f099c1b7431581460902182c971034e2702120c2070b2e0182001c0d10006052451e824104f606a44de8bfd1dfa27e4051872d06d109ee010896c8483000c0a48a52844b21a4438815b0f4209c482d82248293000c02580d102921cb40a4824104d61c9c0c0902303520dc420f89b2829309ec31882410e4e06044da814905f70cc405386091a0a21c43d08e0a84831c9c0c08db0829f1cc41fb875f0c8e150c3b98bd901c2110c35f82b9029d05661038240829f053c34241418a5a00bc0608fa4806f14fc01b83190321000e025800302821cb451e41419eda18c2001c159009615140ff8141053e07342aa867b0005073629f856720223f8c06e8777039a062215ec9f7099e27ca13dc73104f50ade28a850f1375012e02582278e5a17c2025c04b14ca012c0688227147a294c28882b70c02170c0d48871137a1e845fe8efd1e3227e215bc5d112d9089e0258159947a009405bc1a91379012e0258a4102b202da0e6c08d005102de3938181016d05660258a41004a02de0d489c08097034402580b70e4e411c2898159035236c422983250c02170c6f1887110e6270c3f687ef02960a7c0f589bb1ef2139c2d3415983021c9a05bc3450a8a06a401281ff0ace18d44dd8287053e0c9422a84cf187a3b1c72d87430d8e157c05b8ec513660dc409d82b70c7904ee03089ac8193253c785895c8097012c06840b7a08e159c09d83390192194c326830d0cae185c0e6905d016e089a064c0c304160fdc21c8fe318f600a41d780c882771b1c376853f208e1a9c231813b125e20043558663174a015a025d04700961c9c51c81810c0226d4453886910e221cc77587a101ca1f7c52189f10d8e157c513814b053e07ac51d84cf02b1052e281850102950566229870101460af2025c545004a07fc4da81590e86290c072887b1dda3c2c25a89f10d2a030c82e820b0b52012a0acc3f70a8a07fc31a8a3b004a26d482386c70abe289c0a5829f08aa133c0ac80c3057b082c72d8d1d1d8a065415e8d731b3605143bb4159804a26d42a281ff13e2081c030885110e218943d0843902b23f8c40c80dd053e1ddc0ca84cf1ae50ba606e8444850f0ea4049851707d2038406e8286854f026c51d428b8a7e3c92068ca010197032c068826701a209b45088413142614d43698513039e27ac505832f0c060184434886f10e221cc40288030fda1d6414589af0542281c04982a704ae061c50680fd0266130c230851f08f60e7430e42a784ae03f40cb80a7046e2822150c4cf04d10a2e1368a110ffa04540348a0904ae1df2068c28b140a284c0d489af17fa1ff40c087a913d6282450680d114050a3639483fc851728140d4872d135e2fc477e8bfd0ffa3c0c0c08a0b13d6282450684c30a6610842298a110c8e1ed204cc0990b11089e36384bf0dce089c3498435085e3d4c8b54287871600a20a5c093029505760ae83ee84f70c545ea802d0c76195a134c51300c2115468442378126095c28b8119043303743e542178eee0622065c2171401031e06380ca842f086410b84130da5086610b895f02e2009439e4217842e1cb4502421792be1744104c54503fd08062fd87f883ff00940b441e583ca127a0fcc52f04f5026e497805b01361a3a01bc92f006e141a0fac5350c56181477840378c860fdc01b8209029e0e3486141f386424322068c0d11e2a17220f8cd090b8507a6364871882f7148419380a702f63414434887302b61d6414641d383120a9c37541d18a52160a0bdc609014e4374682415f866e3d3201ed0d1043d006600c803d04ce39d4131826d02f6057c5718a7913a22a7c2c78ae482bf00f413389fb03a2057c01e80191cea26fc0ce803d04c6283a0e8c03d04da29a20dacc6d0d36040c150419d8652081c78581c30c0633f20bdc17b0079057e01e826d0fb9053607e8256807b00f451f413d8ff200dc30b41238f4221c4785410d87ee14a47ae8f1b1e8903be09f8f00812f0e1c04b8f7a807b00f451040d39b0a1f4c076409787f210cc871826880df081c301805f050e085c348403d863e01bc00c80970e9a00f413080c305ce034c3ed403d85ce00f204ac3771e8900f601e80970e9a025201ec019007a01bc04b874d14d209bc3a1831f09160b9c035860306da070c12c87c51aea27842d28f270a1a) (ReplayFast.packedGroup 6 0x9bc06684530856154c2998275032910ae0d4882508233bb43a8440f8072103c2a6821a847f08fc85f8dae881f15142458039024e44dc1f6c2e703863702104c209095e05621f3c2072192087c051841101da207400343b7936a1e241124399936a08940668375814e2eec30287850f42121218ac265135e0d143e342759ed60292121c039043509064da8bb90449086e0938545091644dc6f94209868e20b40fac75b00d5049e0938a1683ab448c1a980ef0051049e0d489b0824b045c2958fd109261a8c8ae411b8c022a0208ac4670731032e08d838f092d02f626482688167081c0bd408f85b61f22042c4c3024900e62898039010a0a1413280c8810b00e404287270ba201a42a2895d12e225b44b4816908a614cc25383fd0841021601c8069041101ce05e808f01d900e601c8efd017202bc039407f8a660a8203cc60305f101ce08a833b0856453202ac9f113ea07c44fe4045947a29940f88a52807300e40228355211201a403c826e808b00e4142807900061274039814f00aa01a414280790006086c2998545008a122a02ac073007201a414280790006086c398805480e701a414280790006086c299854509160334039807b84d20a7a039c069019a0a1403c8003093a032c2a2848b0126061c0c4810b02aa01cc18a84b080770a346d8403980d20a1403c8003043614cc24e80cb0a8a122c0ac807b053e0724066807f008a0214043808d007600e40c18303027e0c3c093403b82160b4401d4085830e0624187803a80ff01a41428079000614cc10d815900f60a7c24e854509160c6410286b310f621f444085ff1dda1d543f78553039e0894230885d0c7e12a40998695076e0f0423d80fd02fe0abc046878708ba07541e68e9680f701a40ac807900f6120c049828500f2032c1a68069000614cc2a2848b040e0334607862b03ea021443f8db1019e1e9c258824301660c3c0ed817f00fe1dda10dc4c3039e089203dc07b01260a1403c8003093a41f40c487e1030d01ee034828500f2000c102887b1dda15142458061019901e61209027048240b403c829f04821514034848b019a073c11284cf1ed609d40524079848201a404981cf0122086c0c48187044a02940858155098601e403d820d015611741f64319944e06a44d942758a6609a2120c06904820994066424180d2073c11281950a8a122c12082a1053d090603485450916073c1128093012206240c38241041e16a43bb80a500f201ec261820d01560fa2120c093030e02441128db10482130c05280c501b60ea432d857882b305645214241832a0a32112c9bb035228ea102d0ed0352459a0cac5351fde05660d489c2819b27040d48a40816f004400b8f410199029605b8a3c81230464048818880d30a140348263019102661f3820480d30a1413180cb000612742998099094e04543fe80690f5209b405184130f2a0c6414f843d048213246e5855281330a14131800301960ccc209826d039e026413c834f014a0cbc1038159138229b41ba819510f61e0477688a7081e17ec34a8d83208a0aac07e85ad21e2065a0cac28501960d3413c80030a66192c38286250d5a0fdc1698637203a41341878fad0ada15dc30d843482b314cc030824110d221bc4388eeb10061e844f3869d138629840e08195098611847ce82aa814b073c29989fd13fe27dc4f384c310f60724776829f081e024c34a9045055608bc2d683f08133073c1368413050a098c001853301960ccc18c832f040e029446e89c114da297c519818b069a31041ce8461044a21ec43f88810c5e18b43dd8eed0e921e9c453827502b2181c04c40a5840e0cbc2998061048221a443888731dd61e943d089e70d3a270c4718a3514c207140c587df014a0d242f0846102b618a431387bb04ea162218cc53313fa27fc4f789f713ce1acc261846110fa07243aa829f063212b21bac32f085e295c438860913423c1215cc49f0c020dd20e9c4c90dc9015604985e903a6152a022cdb1008a108201dc54502d20464085803b010e164c14e80dd1b0a412c1fb85550f1e0364218403b80aa03b4069803b01ba00541858f16807309e40e782ad05521f942aa8787061e050c2b185930572015401c44838a8a05a404985e908be41f41b3d01d06cd115e0c7846704f5112e39a82ee83e7406c0f94445935a314c4f8443d904620947758eed1a0a28ac5298c4114b110de030842f8cee295a215c0870b0243aa212ca5f0986299220fc5e9012643fa20cc6cf0c1d086e82386c71062417c10d440f896a3fc44d6440d8e5a25921fec96b098625b2107c20f01b60fec05980a087cf001415543e3870e0f9a1e1c3c31d590f560758592845f1674822403b845e117401d40c98006034406483d487a3096c0cd40c987a2032413689708193104c4b9860b212e21ec4408eed0fde0f8c13380c887c7104c3058533094e39d44b5851312d2130c71f43d58a8a07fc1e885130f32129c19d853312ca25a44b5872d098611840f8897104d625741b48d050842028c207886f0336200c6fa41f18e5a114c0f843d187a20f541f183e584da0c121f1c3d107aa104c0d389c30e3e425c43d8eed04ce04ea1eac3d1082639d416f43d1835615140ff802114710f362b8856d0dad0eae29483f701c203741688655005109ee37685430895073652f806113ed)) (q (ReplayFast.packedGroup 6 0x45c299804508a61084047c4c9029d01e608b819f0f9e0bfc18180a309220da4068848901c61964362825d21320622022c03b0072286c0158027022e1f3c24880a314560b6c02281c304ca28240f98340808b295c03c8436804f00ec3208015005600e40138a532252166404785490a9a113c022829f0e6217a40498edb02763b7a047c0390076009c3208a1f02b221c43f6912914a6296c04784e709ca151c20b811d06f203f40a7c257053d023e01c803b004e00ac00a815910ea1d6c43987ef10e21d5c2cc912914a6296c310829f0126023c39885e91da63b4409dc3f10afe1332047d1290072287c1908a650cda02e43128243145d009e00a808f00760c8401c814f0e62009c26184c9143a0a7c0ac85e910ea415c3ad80b91459009e39880391546113c14f809320fa17a467283f120ae1dec09d9025004d053e00a808f064200ec01c814f0a9a130c2128a1d02b23ddc43a86250eb602e41218a2c829f00ec30f808f0a66190401c842108a6297c33b8a230d361824230886910de200c628840481730d0c717408f8a6600ec1908039143629442618159010a1a6c3ae886f01fa1ebc036873103861f047e08a2a80db095c3224015805600ec01c814f002a045c3e780a3092201b41b48d0510d23bac04782651419023e1328a130b92280a036c3211436294c52c808f1455005601d8641005600e40e6815910d23bac00a80a3017202bc0e98a5114c2296c1b4806d0b92282c35681d51459074e0a7802b22ca00ec01c8209053e024c2f483ef075a11340c440158c82459400a829f041229440e98a5a841318841044015812612c406e8189030e044c00a420994361cbc34d82e70545081618a8f1e839b209477681599a0a0ef431c8a1a829f00ac01d8545029e045c3e787430c3e02e4057843710d23bac051815914ae29b4532836900da172450886ad03aa28ca0acc6031db61534768414fa2ca00ec2a287430c3e07340a78158839b294477a8a5e82b3187c320815914ae10943048eda82b3187c0ac854d0c063b6a0acc5530986161c768414f8c820c844128eed006d050616e9100807700ec01541158d3631b47c78480814b28943e38a608117324c3d580ec80772ebc18183850212443c0608bf51b0a034c0458140806f00e403086f9039a1a6c511402b8056038c01b8115007615142458db105f6281201bc02b01c6053c08a818b007600e42a2848b024e28141048529006e0eac05280fb08ae0c640ac84ed040908262a2848b0056038c01d8115140a081c1968039024e1454112810318da1a6c437887310061d6412080a30436070c2a6803d090217ec1c4414f822a00ec01580390a8a122c09380cd01c60674502413b8e6237fa08ac03b136903ee09f80fa807706a401d40cf9446289407280d0807700ec4dc8039136226b406789af01af081c37740cf81c600aa039c54308a60bc43d9403b807601cc0ac403b807602ce7b6814e80e700e4015834701ba0384093851305ce096415189bb0d2a068408a83aa807700ac06780cd00e60654257803b135d01ce2a2848b019a00ac06780e3135e081c2ca89c30077150c2a2848b040e0d1401c8127027621a430187a50f62091c18c86250f6500ae039803b01ae08242a2848b0072049c0158db1043a26d45218a0503160d34059402b807600e410d913704ca087401d8545091600e409381c30a9a00ac6ff421d807601cc10e80d78c8e03642b7873101ae17942fa8684843b08242e3821d007215142458127035236c419089af05ce070c1af901b07cd087610480730a5200e42a2848b024e06a419089af040e0b9c0e1821d06810826132803a828b04fc0144083828a0bca01dc26f0076153404189b50a2a29044f88039142e08fc6d88605014e082413a841d07e619642a1844884eb36c405386050fe21e8c2424209810627c4520803b047e36c4302854d0a8a187c3b4403b84de020c4da8a4113e200ec6d8860508a6029c380887300c100ee2578083148227c40ca803b010629040398275041e024c1c384b107d20eb4104427580720a7c22a821a84130b44233820884870d5436486328107020c6d88545091606a401c8127048601ac20887c484870bdc3774083810608fe2a6824284133cd41d681a0810701cc01c85450916049c0d480cd041236c411f89af075e07c41a284e90a660294361831904e60b6c041423f9b62114c01c81270a8a122c11f829f09623f2c6f9423f847e029413a8f6b032909d66d881f18a2207c211fcdb108a6151424586050a2214cc2a983b9104d082628980cd04de00e40938545091601cc104829f01260e1c25883f100ba0fb2104c3b500b608240c880a48413115429982090aa501ce0398db10072049c2a2848b04ea0eda039c039024e1514245807304ea086c2a69137038637fc132802b8a9a34ec502867b047e00aa039c275081e29041128039024e151424580730a9a086c1ba8db080e700e4093840f044a040c13a8a410a8a122c1cc8db1048644dc22a81c3053e35740498073025e03cc0c3440f84ea26d218ac265203909d601c85450916049c112840f1b6209d42a384c3099e1534052829f01260c542f483f10ef637ca18ac1a90a8a122c0668315135e0ebc3638578862b18147b5907302b218941a3887684eb08940d48039024e0c542078db1056e) (ReplayFast.packedGroup 6 0xac6298061022600e401b815900f60ed40498187038608346e08c95209a080c1b18df680f714d403d4113938606745094061802a00ac03080af86a201e639a84ba80c300e4511801500f20182015c02b13ee02bc068c26d002902be01589fd015e005473a89f5007227b41e4826313fe27ac29a8740815f00ac00a803913da26b40818c6d010a21a44fc8eeb0d1227fc29a89e700ff098c4f540458bba1d7201bc9cd103a0622015c01504da00aa00fc69b0c12070c00f402b806e297c00a802b079200dc21d8e7504c601fa01bc039002a00ac1e48263008a0494049803714da14d412b8113021203f473a861f0a26288c2128a57142210bc19382ed0f9a1824103834d10d202bc5198eeb1e4609cc67b870509e213bc0ad82bb03de2f9201bc045098600540158e750792098c09282570212044c06883270126144c01b88691dd604cc0728a0d05da1f340578a031e460d2c279864b0c4a422a099c13314cd034601c80d082670bb406e81b081a3034450d87451449049602289a914be005401583c9008a39d413189a9087601fe03f83270876294453085ed141501fe01c829715a62b7c06884531a0100ae00a81250d120adc015807e824b01fc0228015084a033c1318125098606745054125833a2832067c9bd098626ea03fc045002a00e451189b1143a0cb426784c31432287c0498689144a14d4301807f04c60342022c015008a1a2400a826d008a00540678e750c3e098c01c815f2046116409281c31bf2370430182dd1465049630f82970366399a067c0cf0a26011400a802b84c6408c0928327038600ac099813b0b1e280a09dc18b03860c9c16e89d5036a282a015c9c1135e00ac4d9413394be28cc16e81b4824b270c5308a3502060e82067c513002a00e4023803700f321a47758263019d01b629a81c9053d011600a826d00f2011403680150792064c288835b02ae45941318d05051a21a45368a6511ba297c5088eeb08c206b41a687050c9604ec3c586af0d6218b41bd856880f300e40368a1f0a660a34511406d802a09b400a80791cea00e450d8a5114a6021429980fd00da1d7203fc62b0f3d01e600a826d008901563648fcd05860b4c0a1882a808b0054022834f00aa1b2439a8fcd0586230c0a1830110560b4a02ac055064e0054289916500f20a7c12b80fd006e21a4775807f010a297c53089e7022f098c505407f94ca299c4f386da80f301fc02ac513007226c450f8a1d00aa0cb4230803704ae024c434886f01fa061c402880308f604cc1bb86b50a3d01162898039008a0154193829f006e21bc401807909ca14cc4de8a5b0b32119203cc07904d2045a03fd16500f201fc08bca6514be023e081808480ff4594134407993820a844dd4055943e2874511807f1431011612b8093138a061c0798154805718ac1ce4015802a00ac4f8403b8126117a015c02b007601e40228015147601e404780551a0a182443888730fda1fbc026841f053d01e6047802b00aa005401c8d050c1221c43f6812500f2024c2f483f106ee1dec08b854d000e106c0518f7303862b0a08bc0930bd208141f740798282341443787af053e113c50b842109922c4c08b84910f9e2ba4051873b00f20ddc80b41418a6628f2092c0551a0a21cc3f788710fda182404780150072013414f80930bd20fc41bb877b024a05040acc54d1be50506288814d0229049604985e907e21dec1f78ac509860812047c02b0076023c022801500aa182401c812515922c5c34d8d0510de21c443987af0fda1fbc026829f01261f3403c8aec824b00ac01d808f008a005402a86090c3e00e42a284531a0a21c443987ed0fde0504026812482832b0c68288710f420cbc22986090a8a070c34e8f77154a18944188768824b056414f408f8076187c0158055002a00e4092811709221f3c0518fcb028218240478ac915da0b740e18dc4811f14cc047828c82832b142658b1c824b005451e8015147614cc00a805509860a345204079864e070c0a04055802a00ec51c4015802a0154092841f007627d4288803913da00ac14f844f00f227dc15e869b18da1cdc1bc886f09ca31ca092c055002a00e44f6831f007627d42a289fd0c3e1804229883310e221cc3f687ef024a05663b4814b8a820ea4234814a824b00ec4fa802b053e013403c89f680ab0054015803913da27e402a81250f861f147758eed18da0ef44fb86950922067c7e889ef05fe13e42e489ff0e623762092c01513f2015401c89ed063e0b9c7c4826513d501562998015005600e44f6831f007627d428889fd00aa20cc261887513ee1d6c24880b913dd009e0438508802b00e4015803b002a009c09280270a220c84304814f85ce070c6ba82f70fa104ee2bd8d04824b1444682860910e221cc3f687ef024a024c0c38321028e28541a1865e824b0a7c0268a1d00f3045c23181250f9d0136227851106f218842738416804f00ec0158039002a009c022c11704ee1f3c02680af0cfa03140c24027943629440ac886f0f5e1a6c19081c305ce0a6c17a8258802b00ac013803b007200545298a1f092234142708a2f10ea0b6c3ad843e802b00ac013819f05fe005484480790056009c08b87cf0146011409d8369142101e60158027022e1f3c0518015008a01e42488265027619dc519860905b60be209dc02b004e)))) (q (q (q (ReplayFast.packedGroup 6 0xcc425184c308c2065c34a8783218e200c3348a36806f007c0478fbf006d023e38d801f0956095c39685130a6612742a289b5147228ec4f88a370316029c2308609089e1e341f985430c8e41dc3b981f908860bfc0b987e4806f054c010872d136a28e45028a2713e2062c05382730692182434840218e5a285a00fc08f003e39d4113401f803e023c01080370ba90086047801f00420cdc38d909c804319440108180803f023c38d80cb0d5239d419b8ecf18a6230c133838d0612144c11b88290e521c7c5198ae7153609cc16e8327003d032e1e48227011f09b431880b3011d02d62f480c109c60e1c7bd83e300e219cc6df408f811e09b405a840c811f1cb4289808f0e36153c2a880cb012641f42f48cd720ae3af41cf81fb1c51032e2a885330e3609b451b8a39093a150c32390770372032c3b98bd905fe27c41d982d9033e182400680e114760e54076844908c20de405183f3182616da047c71b14e6023a064c13f1b8d02d601084d0811f098c13286a880d701ac0398069805606ac0d3851300d239d40128a1680d3000c2a28169136201a403d407380d6116c142802b093a06ac03980c11cea0e145d78ee9060628ec4f88121022203240e180d30756002a039c0030e7d01ae0018073011e144c035806912c1023e01580030a8a07fc4b0407384da00ac0228baf06060e1407e8285093a000c042896b0242044403980c9000600ac774895d175e0c0c06081c301c2002c06940738182361409a406984be01a2015c02b0006023c133826300e601aa047c02b000602d40478261007225a44b2897112ba2584288831f0c0a053a047c0b500061c9c015808f12d225b44b283fd12e214cc0f840b5800600ac132806b04d601ca047c045000600ac0358a4f00e725a44ae80d712bd01ae03d8960808b1e64001c00704ce000a01ac183030e021c0d04003806a001c135826100e6290403580b51476023c24e814b000628dc50b8455099e040c022408f80e602d451d800700d609ac5208261004e00d40a08a3d0986033451c80c3019e115451b808f02b2285a067ca3b0a8628143ae8a1703d2289c84681dd1c51033628a81e4816b00d4039800700d60cc42a1826b148209845028027011628e42298f77022618942ec85db0f6628dc513809307e20fbc0ee80b506ee0eb41c181a1058d01ae003826b00e629041308a05006a14545218fef181e21ec2ff8eed019a28ec0678a3906621bec63685fb142e16c400183770986118423d814d00d5033e03980cd14763fbc003826b148209845028a43181e22043f7887f0eae18ac01a851508a618842a9866f146e130c2ec809321fe28f2066c0731fde001c1358a4104c228145218c0f10f63bb401a8515066217b437d82011471022e2a180c30a521fe405e8be10c220eac0dd90110ca60c3409e8313049501ce0d4803480db199c556834915dd01ae520806d140900d6003826b0069013618f8dee809707ac1584035800e099c01a8007009602fc5fe82611e760cf40cd804d142e03f451c8a05148228ec87e8453010a21a40228a3d1dd6133c0728a370296290a026c04b000e02fc19e819b021203f479d8bfd0b6a035401a804d00d6297c636869b010a21bc53287af0bae1f34519406b800e16d405f8bfd04c23cec19e819b021203f406a804d00e6022c1a2806a8117282c636869b010a21bc50687af0f9a175c501407394122944042911914a61f34515404d800e286c50e8a230c02199443888730fda1fbc013804d00520a7c07084b0809726d40668133135e0d1401a8db10116012c067831f0a2201ca067c9bd0a2226c42af831905c20d0c1928d76809700d46d880cd011614440038261135e0d140258127063e01ce03983190c020b6c6ba404b819a00d46d885330095022e4da80351b6203344e1808b068e01ae03587c51dda1992045c007019a00d46d889b1011626f4130814881170654025c1f1093a13240678791136d00d60038ee9136a001c092808b02663ba44d7834513761f1c0038ee9019a04940458133018626c402580350275022e06185290ff202f47a283ab071e08b4045413b8a66033c4d78543000e009c289813b0aa611544db81598962095c070877682770c94416875b1f1207a41708318826709840034125800e3ba44da8007018609847748513138603344d780e510f617fc776910d0bf61fe421983ff06fa26ec1bb8003136e1184261814d08f5045628c811482271ca415c410d8bca0e2a068c72904d1032e39881e681730c7c05c4005800a08a2064c26b226d02f6294845681632ff43d44035893a00d2057c0e1051501fe0ab817080f70a140644003850a000a01bc15705bd00ae0ab85d08043100c01040278162082a00ac71d1bc5001e00a826d002a00ac0578037002a00ac6298007135a27d41e5807e800f00dc00a802b00f600e44f6852904da27f405783f7004e27fc02d89f30a6a064422a89f90992202472d86950526032c0ec8006804f0e1c12b83b1004e09fa03dc037002a00ac1ad844480f320d4223403781a200da030c5330179017e1fb852908ae0eac0864037806e00541a88079005500de030807b038600ac00a8c531382062c536811314220d34103817b14ae14a42898039006e12940e1820703160c9c6e0805f08da0a2203dc07b0227098c00a407b802a) (ReplayFast.packedGroup 6 0x46e001896e822b000c507411380062baa088c003167504260018a5c81f7000c58a40e58006298a06bc00313c9034e00188d481a3000c52540cf800628c2066c003147d032e0018a68818f000c58640c180062c1205ec00312b102e600189fa816b000c54240ad8006275a04ec00313d1026e00189c6812f000c554409580062c8a047c00314d5022e0018ab88113000c54c4085a0de065a03fc5ab1fae1b3c1c9407d88f6349c23c407b8e3a2902039c73300e60d5c02c40738b7e3cfa035c5271c0901a60018035147d017e00189be809b000c52a40358026006600180188027214c009401f8bb61bd2009c00f003e00d4026872b0c063c2c437887110ea1ebc3d0875b00d2289405c8a3500be083c0098a6105ce040c14c405f8e56062c19085c700be284a034c72b1e16180c2908a2500d22962026cfc714d900d6007801f006a01341a3836d05ce287a026c5370e4a0d1c29086031e1621a477590970e0e18947d7884701c628040348a08806b14ec7d786231f8e01fc52b878914bd007e4e189bd064201ea009c0fb0c4600d427c814303a1003e03e800f14ce004c1a387250a76188c2cc8a1f00d612d2009cfc714c9003e00789ff001e098429d855d0e36171c31180a4801f007c03e8faf0e4a14dc1a38323001e27d42f6849f13d601cc434400f84c20c8c29b8725009a136c7bf850d001e28240098a50801f1c9429b8323031618042f6849f141621cc08184610eb2065c0078d7c809b286c2f682611401007e00f8fc704c227f200fcd5b00fe3f1c508853b0c46007c026407f9f8e288a03ec9bd138626c418f807b9f5e14dc7e389c113721c941a386650bda21a44d780739dd636b4383406b83ea21d2034c8730eb221c43d08321014e44b40cb829105f101866f6901080bf01bc1b64055a126065a022c00321ad006e124801b008a0f4c1e78e8c808b0f6c8a4403f95de2b2c1dd8b188063071c584402f8c9231b487e8b168057071c58b402388c2131408e40218e561c84536401f8f861f147758eed18da298484b8a5e80271634607400f8a321a6c204840b08fe1562003c6030235000e00381a90356000c4a7801f00562ebc1838385001e000c00381ab0061003e00f802b0006001c0d5835b0a8a01ac4b88169004a03041c28ee912c203f4009895c800f003c131800f000600840c983e5000600840c981a712be003c003801f01ca21ec7768f0b062d001e0018021034e001c4b94021800600840078263129e1cf41368007138614d400f89c1181e21ec77682670669003e00780218042008c132801f00563ba44f88025142e0e1407e8baf060e03040178089147900be520801f005602140308a3b07620a7a011c021000601ec00f802300d225e2011c01f00563ba4017806b070a03f429680c1031a008c2a6803f054e28f201fc01f0056025408a402f940a01140038fef148227c420089e68047000c00f802b070a03f477480c1000e3fbc0c680550046017c51d80b5053e00bc26a803e805f007c0158baf063a144c2a9802f1049017e001801f00562ebc1838385000e3fbc2a2846f0eba02242114023808a001c7f7801f1482281401189f080ab011400f802b000e3fbc035808500be025c14f84c900a9017e5418b1700462a92022c0071485000e00f8002807f263404d898a805f3bb469b802e80171cc41774007800e002c00f8545000607fc0154007803e000c003803f0356258201fc0070016285a003c0070016003e00f8044800f007c0158baf05fe003c0d58003000e01cc3988f7512d9001e00781ab003e00ac774800700060e1407e80c10dda25c40098031811225b2009c01f000600ac042806112d6025c14f400f803e00ac018800f0d8e15040c686ed08c6059425c83f907f61aac00981350b9e41243cb400f803e00ac05980310d8e150400f802b00060a1401f852d01820634017800f1e8a1e5c78d9048807f00c400f802b0a5a1bb40634031803e00ac060803f0061015652080d113e100fe2a1808b0166017a018c01f0056002c1c280fd147a021451d400f9e8a161413d4007803e001c4ae400b9492007c007815700fe01ec73a800b034e26c2005c01f001e01fc73a800b0d121d3a005c00f003e116c0d3849d00fe39d40ab807b06a21cd44dd8543017a022c0df8fc1226e023c35b82cd075600c4005807c801f099c00740398e6a3b62007c735001d008600f80ca801f007c00380390e720d4437685431db23f0401f86250c9a1ab4010818d066e003c18d80ad0f2e00aa010c01f000e00e44b0836f060a01540ce8020801f0cdc04e8213166e003c0cd40cb9cea00aa02ac95112aa254c2fb82dd0a49007e02a801f0bf101561368054803f0154344801f04da0b9202ac2270c621cb47b68a3d003f007c13180ca80431cf44af401f80aa008400f8729060901563948055004217e202ac71b01960d447728021019a062c5088a2306521c6c1a88ee51446099c1b289fd0602033c02a8a32819f070c103834904e60b7477086f305f90336010801f1381032e0108226811f070c4d6402184da008201bc1c10f0e3e8410f40218c62008400f8798804302cc38d8a73037200dc07e8fbf003e144c04781cf02a6008439689b51472281451389f10316029c1398349040e07b40cb408f803e1c6c3968513136a28e451d89f1014e)) (q (ReplayFast.packedGroup 6 0x13d44298339004e098413380bb0456039c3cd83ad00cd003e19c80270002099c09680ed01c20f440b44001801e000400f803f04ce007c0008d39001e00ac01a80291f5e004c2ae871b002a09844298189030e03cc080812f01da0144027802f07e2176436f80310c02012c02381c71549012e0e38b18808f18ac1a6866b008e0dfa015cf7f09e215d42ae4029801e061c00f8f7f004e003c0088107005203cc0c440138002007c69c8015001e09ac1308267009615747bf84f509e214ec0a78189030e03cc0cc812f01da0144027802f20f60fc400986df0055012e00f8001001e00fe7d7804a8067076c0ee824f019d00be80e807507dd0006017826b04c2003c00a801f1f5e295c1338001162e2c1c1bc8d3913b22aac01984590f9a2bb40ee806914460ac4032803e80d3040c0348d651ad2320438b83dd1ad501a63b68e1f00cb32841ec8e1c806700bc135800f002a007c7d78a5704ce000458b8b0706f234e458e84c5007e06240c380f3025e013c3b68dd3198207f47244001805e00541358a5f002a00cc007802f003e3ebc000826b14ae293453284c5007f100c1bc82b11c9233040fb820303fa387c74687151ba500060198073005e007c69c8015001e09ac13085391baa295c1588a5f000227744e4837908b21f343278a3280031f3451982e1000100ce017801504d6297c135800f002a00bc00f8d39006a14e46ea8a4d007e00cc00d403f84c209ac0078015005e007c69c8035007e407429c8dd50e2e172c2ae85eb0dbe16840e3403f806a14e46ea803f093634ac25c403f949a03c4019c76d031100be00f855d0e363ebc14f8d3904ce008c01789b90bb60c9422886011ff500be1338d39053e3ebc2ae871b004600bc3998f7f09ee13d4278855d0e36009c7d78d39001e00cc0098189030e041c3bb4033802a29441308a09004e003c13380830f9a0d64515911914360ce415880690ace01942b9402f8bb600ba011c9b51472176c011402f8e56008e228860101f5005600a8523003d00567bf801e801f030400f80e901d6024c0468087029e11c41b8800f0342148c233849509261a8c0c1839701f231c2007c0eb01d2007c0608093011a09ac1308033003e03a4075814f08e20dc40b8810b01fa0304039809301aa0234135826104ce31c41ca800f204600d40118415053e005419583311395005600a84c516322a943858b16802b2c745538b1f08a20052011cb0116122c2c0118ac0801f023404980eb003e31c41ca80e9029e11c41b8817101e603d407b810b031e1574060807301aa09ac1308267042a0d64002802f001e171c29c84bd0d5a126436c86c10d9616bc02b884720d6189418e803f0e06029201fc87b11063bb43ad835f007e19941738a1a807f288c6368a5e805f03ac074801f029e11c41b8817101ea063c079826104ce03041ac8005011a024c638839501ee042c07e855d00e6021c135806d007e04fc29c84bd0d5a126436c86c10d9616bc02b884720d6189418e870310f63bb401786491066288a0b8c0e9003e021c04980eb030602340a78471018a04fa0a7c4f315e104fe3cd8957108d00ce6bf8f470066211a07cc235045a024c039805b01d203ac1308267027e13cc27b80f8827f08d4116809300e6016c00f80e901d60984133855709f613fc07cc47106e204fc07c91628183214c00f40739ab6007a02ac7330a7a2cc2000c1a512e2148419180cb000228442358f89054635d43e287811dda14ec7d7862314ae030c52f8231004e015489e8093018101562908e491c8e11d402a40599f72419c83487b506210006065814f14da1ccc039835700b21a9400086ea829f0c8c1a3835f0f863bac2908d750bf60a8c34a80cb04c2030c0a78dd50a62123c6f8859f1fc1053e0b885210646032c0398a6d068e0d7c6ba87c50bf61e0413080c318e2028c3a5814e82e30c8c06586950d4a12d443a875b1f120d7c508834700e629b20b2cf33004a04f20afc0a106e10576301832f06860b8c6ba415984c604520a7c6fd055d052e0c78687059603ba089c76f08ba075a07dceef114d01f60e0807c81a3180430189f481871dd452b404b804e030200fc01f0186009c00c804b01831e4412b877702320eb40ae850880970064130826b04ce030c068871b09823efc2a1804b074e0b34065872b012e044c06380fb0182077422883791c39034600c8bfd04d6099c06180cb01a20dcc22885db13be1804338884f1dda443424f80ac80d302ec802401f804e0dc406a80870126053c133801f027e01a414e8182803f09ac0138371031e023406a80870126099c061801904c203a419c829d0b0241a415482ad000a1a544ef83590a86052c14181bb0e221c6c14f837301961144300801e829f009c0ac814f06e105660c38027018a023400c81190311054e02f80cb093e0132001c003029b0c946ba40c3818608cc0a640c380320ce401380c30126021c046829d0b020aa2061c0c30032009c07680e1042d05360a680c3004e1fe42198d811f9203b41b883e1029f159c00c414d81c2009c00c87770ff2030c7b182570d3d052e19c9067061a09f47f941498d7e1a847b8827d0dc60bfc1174003800641420a0c0030f6d04f6001876a8277000c3b8413580063512099c0030e99049e001911c824b000c82141218006327a08ec0032075) (ReplayFast.packedGroup 6 0x240db400f801600e406580e504ca408c00c810b04ca00b4000908d015e0a1c3bb82d101ba03b421c8593001e190c33d84730529007e01c80b50195003601984610032046407e803901961464048858b08f60ddc21986750139002e01c80cb04da000401985190106081c014803100020064016803308de146401c80cb04ca09b40148083001a033c005804320461ff4093820708060a14069805f011e039429b846104ae010443d87070e0a18bc31686af0ac2020400f815b0f7a06dc00483f4803f00640008039019609b4014803308de00b43ce8869114e12d42fd869500e20abc0bf830f006d003601c80cb056a000400680ab003e0f5400d401f8cfe0174219400d8002099400c803b006611bc25082af0d420434006882f01124074819801e811300b464685bd0d0201c2006c00d011a1b8201dc093007606142f480ab1d363232020cf271dda12d434a82af0082028c01b408380321ff40008039019609b42454039800200e430180b880e300cc2378019000203ac2c98093011a10cc41782ae8073000405c808300e208f400c803902420d24067844b019900e6038802d00661464000806300ae1bec75a80710c4a018c0008057005a00cc28c86fb011200e475a862b011d02761fb84310ac6036403b87d68123024c10c84b0811308f432e8046810701c411e865d06b6011a038c001005a018c0ac8115019a017c05c8f0b034a046c4388757041e180c00c807106da050413c81e30c2a1ddc12b80950cd6189407185ba80e3033408e90270265018e012801880af0cc419789ac806700640008033039e0422019c03301760422019c0190826056400c83330066032c01680010242042425386a7039e049c02b81c1055609c4031808901060272031c0b90b1e017a02bc05f00e2135a022c0a9017900ce00c8033094e0422019c00104da006408481cf02d100b638d8063008a000400c80330122030401d802d017e015c81886751ff241dc3b9854306120bfc866836108860b6400d40578cfe17942ef813100ad030603180450166018c00080190066073c1368067227902fe02280b300c500ce0008033017102ee00c84a702d100ce00c806304da0994022802d006605a2022c04500c602d613680cc814b1cac52f409f8a760ba204ac5db053d0246398814881171cac0ae406f865e01ba016c853005a0062042c0cb0cca018c092857d0221020e198863d1e1500b67b5802d0e621a24023402da08e1b1c0168f7506120bfc186859d207d01fe269829e80f33edc7e385e30bce157436e86df0126061c12b80f30002187c1378d2b01263dfc0158211020e0a040aa40518126061c12b8853004e0fc40d78051074a0e6c37384b7079a0b3c64640678126019c2f4803b20fa09941b340678002024c30f812500ce059c0d783f080cf018c0008019024a187c137809300ce33bc73b81fd00f23832033c5e70002019c3a140798002024422e406380c6032a03ac5a1129101ce06880c280e3048c34e406d831205bc09e401b80360fc414f4069834a26ca033c4af0912187c10881ba80cb1064811406380c61cac06640638e360064199836506a21c74047405984760aba013c3ef004e0a7a00fc3eb003d014e1bc829e80833c9c3c08084806704540668207094e042438d835d0a3200cc3fe8efd0f2a0134051829f0d2e182411183790d2a388411c8fb28067033438d872b019601141ae8115034604d40a880330a860b346c3403d82b202e401e80cf094e042419785190082104c047403d85aa1c6c13c80b9040e129c084865d066e06343d48e750236013409285190fa234140e0886f10e200f415588030f421fb407e869509d620647ef829f014603941d48fa709ea3eb4213809f08ed013e29c8d2b0a35012e09980b9009a0cbc162403d86661d9a018c1c50d32181c01e402f8276031a014c325065e02d2013c027005e00a40188ccc808f000413740438086025c1a6809480870d1c1a2808a8083180c38e82bf0df500fe1a2820700860d02018c02f07823372017c02700520f5c1df8cce80530f6c1ec83c2804f0acc82083dd078e3a9a011c9b9034a28e200fc0f1053d005607487bf03be0362009c9c1034a2902002c16102ea322a000c0131efe099c00a8faf000a14ec31180e9108e157451c800104ce34e4312871b0a1a04f4074826b136a0cc451d8a4101fe008c24f8f77053e21bc439842710061d6451e8197098e11841c040158026157438d8faf1a7200041358261027a06941758325137226bc1b589c08027001407580e90032005419c802713b6066c12d80710f7d003e1fb800f1b5601e2007c041156210ca002c00104ce001409e8faf1dd205a2002c0130aba1ccc0098f7f0aba3ebc007800504d6098400f805320023eb402c86ba803f004c29d8623000a003c7d782b100360a7a00ac00104ce05a2009c267000205a405f816f004e003c12d80e101d9003e00080191a7214ec311800e800b000400280191a7214ec7d78623027a003e095816e800b000419c800f1a7214ec7bf8faf0aba188c27884f7027a004c13c816f025201fc7dd8015055606bc00283f100c61b7416b40158dbe16e2009c001001e3ebc09e8f7f09ee214c013826104ce423400980ed01c20d6400a81cb000900560b7820d1e7a058c0bb81791911004e0078f7f09ee))) (q (q (ReplayFast.packedGroup 6 0x2c0094005800a3f1c0014005800a003400380010006005c4e089ad1362180c6da84db00110016006800b0002000c0028a4113e226d43018527004a043c035811f10b60cbc30f8a3901d634fc521807b0a6e1d1c2f68a27140a07840894005801a002c001800504f216441928021001e27044e18537002226e40238347000e000c1a982eb06be1f0c775853b04a21712008c01d000d003e003800100060094253806b0676216c039800901fa03ac26384610a324434437880308fa11ec34a83770556017400d4005893a001c0ab81510002000c0078527004a129c42d80730c3e002407585191a7e0e4401080050299003e192849d02ae05444e089b30e560b8c09b87d91b2a1ccc4e1400d801e00340d28006801b000c0058a41000227c40068a4300f63c2c43987590a42004412980a71f5e28e2008c007000203f407f80090d4e4152006c00b148200044f88603093a001c0ab80030b2200340a881bd0012131c203861f1b3d003e0078009000e0694003800b000229044f89121142d003e26d8002801b0154001400780063ebc09e8011001a000c2ae871b029e001c00b800b00023f1c023833f001e005407480db01be0a9400f401586a603b4214809306e2016c0a5400f800603ac26d801e800f005c001800b0002265c2ae8683008e0d4c00780eb0dba1f3409c818700da03bc19f861f006a012409780070c460b0427e82c90029003e00580030aba1a0c02383530006053c2ae86dd027203bc5de80e902bd0036008813d001a021c07580e900060004695814f001e0dc43bb80c8801f09e4050842906160c0c875817d2179003609e8011000605940018187028601b43bb814f013e000c0c3806d0232051c77d800d001e0f7c028400f800601e41f8400d9042000c000800d076614ec00785d301ba051416b400d80ee0032013c00100e50046001813d0022009c049802a802b000430f8014804f005c00080031f8e187c00580471faa3f4c27a8027030e01b4014804f00ea0052013c003029e002c00080e901d602340438429108e0dc40628255049a009c0c1402980da1db400d401580e61dba008c13d000200440758187002e02da008c13d0022024c00a4027853a0cfc36a4015800600547bf4011827a002c0018fc7008e061c036801101e61d84076400f81da003c366401f830e01b400d80f302d5007600089ad00ae1474001866501161cac43a80690eb60bac1af83470b22270a003c00b0002001c54386030c12295a00cc6dd004d005e6ab8002801f173c22083b3001b005c076400b9f6e000a004c00914763edc0844009800227dc0058a5f001a298439283470012287419381090c06003c505801906be05343e184df0a3a14ec0718eeb00c2294200cc00905ce2872007c6030e4a0d1c103803f051e01bc43d84e9181d00364298108801300240078a3b001a002c52f800113ee042405286030032294468282f90146029c42d89ba8033006450584af00110066005800f14760294004800d000227dc52f8345020a0db452880251375003e2098009801e26ec0048a3b14c200044fb800b14be163c08b400f8212002451d8a610016297c00089f71cea265452880a30c0a0cbc38e8d0510e21e847058116801329840058a5f000227dc0848725001226ec293802502ca0cec7d38a5105d6028c30282f90cc9003608482e10b2228b2005cfc7021100260848fc70a420c94390810914be0694000896b13ee3c2c301887110e61d5c3ac853b1baa2944053819701fa095c1d1400380320034001800b06b609e4004803308de00b4000800f04ca18540f1841901960494042806710e202541d987570cd6189400e400f8032003400180b1001e002c1ad8009003e18241b9401f8016003400c8003016200cc28c800f06b60024237802d221a21bc1b9880300ca019c029801f0136035c10384610b1601f43e8401f814e0da408a400380661464005800f06420d6c00c800d04f20024237802d000204f401480cb024a187c04282c110de21c440187a1034a007c00180a902f205b4026811506761a740e082ab0d2a1a94350847d048a13942f6808e803f0064006800b001e0c841ad827906a6007c0224029801204f4005800d005a006400081a305d6012a007c0010171002e00080b90002002405a812500320034019802d0a320cbc37d88710f42003c05880290016382a014c019001a003c0588001001202d4092802d0066146419786fb10e61d6443887a10c3e056404b802f015a065c11080fd0382084402c400f8002002405a8125005a00cc28c832f0df621c43d0861f058200640068279001e056404b816906a6007e19d86bd04760262007c001001202d4092802d0066146419786fb10e21e8400c8e0b001e002e005802e801f02d40658019000200f4066400d801a03340a0800100661464004802d001e032c132804d0172041408a400f81a204740a6400d801200b400c800102b209b4005c0cb007a054c026805f01720f1443840098072032c136800900c605a2004c0390196099408a802d0066000401c80cb04da00a4005800f08c2007c1a280190ffa1464201828500be062c24580d3040e02cc018808f0a6e1bfc0068eeb02b61ef438380090e09003607e80010072032c1368029006614643bf87ff032e028c00640098c5e18b435785890ac2) (ReplayFast.packedGroup 2 0xc841af87c51dda09646828a1f004a294a007c007000a00340058a3d034a26f2006c0031f8e000c7bf80010026187c0018d5700220034003800b09e2148c00a8017001e17f4011400f800e003c75f4017800615947eb83a901d2006200ac0270027173400140118aba000a007c07f001100360018d57000e)) (q (ReplayFast.packedGroup 1 0x28f4007800d000a002428c800114ce1c840084001801a001400089f9000e000c216859114ca022c5174011801a0014003856b05d60004006800513f2) (ReplayFast.packedGroup 0 0x30a76188c002800d0016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29121 : (runProg 6 (evenMask 217) (s29121,get4 s29121 0) p29121).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4209 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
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
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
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
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [12] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [12] 0 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 27] [12] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6429 := (m.poolC false [18, 53] [12] 0 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [12] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6601 := (m.poolC false [39, 43] [12] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6633 := (m.poolC false [43, 53] [12] 0 0 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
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
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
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
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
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
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  intro h15 h16 h20 h62 h72 h79 h80 h84 h88 h92 h103 h104 h108 h124 h126
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have good : Claims4 f s29121 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3708,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u20 Z1005 20),(R (R Z5222 u15 15) u79 79),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R u109 Z1917 109),(R Z6514 u92 92),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u62 Z2748 62),Z7552,(R u62 Z2748 62),(R u62 Z2748 62)⟩⟩,⟨⟨Z141,Z3885,Z141,Z141⟩,⟨(R u93 Z1293 93),Z5455,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2162,Z6751,Z2162,Z2162⟩,⟨(R u88 Z2881 88),Z7735,(R u88 Z2881 88),(R u88 Z2881 88)⟩⟩,⟨⟨Z475,Z4378,Z475,Z475⟩,⟨(R u93 Z1485 93),Z5708,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2322 109),Z6949,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3216⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z4987,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨Z1735,Z6068,Z1735,Z1735⟩,⟨(R u113 Z2516 113),(R Z7313 u108 108),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3452⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3756,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1118 u24 24),(R (R Z5242 u15 15) u79 79),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1950,Z6552,Z1950,Z1950⟩,⟨(R Z2785 u126 126),Z7592,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z244,Z4138,Z244,Z244⟩,⟨Z1333,Z5521,Z1333,Z1333⟩,⟨Z2197,Z6808,Z2197,Z2197⟩,⟨(R u124 Z2976 124),Z7765,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z503,Z4519,Z503,Z503⟩,⟨(R u29 Z1502 29),Z5743,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u62 (R u45 Z2339 45) 62),(R Z7018 u108 108),(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,(R u62 Z3268 62)⟩,⟨⟨(R Z721 u80 80),Z5037,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R Z1787 u39 39),Z6193,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2552 113),(R Z7382 u108 108),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3531⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3813,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1169 u24 24),(R (R Z5264 u15 15) u79 79),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u103 Z2022 103),(R Z6606 u104 104),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2818,Z7626,Z2818,Z2818⟩⟩,⟨⟨(R u72 Z288 72),(R (R Z4212 u15 15) u79 79),(R u72 Z288 72),(R u72 Z288 72)⟩,⟨Z1380,Z5599,Z1380,Z1380⟩,⟨(R Z2240 u108 108),(R Z6841 u108 108),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u124 Z3028 124),(R (R Z7799 u104 104) u108 108),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z542,Z4658,Z542,Z542⟩,⟨Z1553,Z5807,Z1553,Z1553⟩,⟨(R u109 Z2420 109),Z7091,(R u109 Z2420 109),(R u109 Z2420 109)⟩,(R u124 Z3309 124)⟩,⟨⟨Z883,(R (R Z5069 u15 15) u79 79),Z883,Z883⟩,⟨Z1824,Z6378,Z1824,Z1824⟩,⟨(R u49 Z2589 49),(R (R Z7515 u92 92) u108 108),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3857,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u88 (R u72 Z1230 72) 88),(R (R Z5297 u15 15) u79 79),(R u88 (R u72 Z1230 72) 88),(R u88 (R u72 Z1230 72) 88)⟩,⟨(R u45 Z2084 45),Z6654,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2842,(R (R Z7709 u92 92) u104 104),Z2842,Z2842⟩⟩,⟨⟨(R u103 (R u72 Z333 72) 103),(R (R Z4239 u15 15) u79 79),(R u103 (R u72 Z333 72) 103),(R u103 (R u72 Z333 72) 103)⟩,⟨(R u20 Z1418 20),Z5639,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R u45 Z2299 45),(R Z6865 u108 108),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u124 (R Z3099 u108 108) 124),Z7835,(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩⟩,⟨⟨(R u16 Z571 16),(R (R Z4924 u15 15) u79 79),(R u16 Z571 16),(R u16 Z571 16)⟩,⟨(R u88 Z1641 88),Z5996,(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨(R u49 Z2490 49),Z7212,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3359⟩,⟨⟨Z979,Z5173,Z979,Z979⟩,⟨Z1848,Z6426,Z1848,Z1848⟩,⟨Z2660,(R Z7532 u108 108),Z2660,Z2660⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3719,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u93 Z1070 93),(R (R Z5226 u15 15) u79 79),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1931,(R Z6528 u92 92),Z1931,Z1931⟩,⟨(R u62 Z2754 62),Z7558,(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨(R u72 Z174 72),(R (R Z4055 u15 15) u79 79),(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1310,Z5464,Z1310,Z1310⟩,⟨Z2179,(R Z6768 u92 92),Z2179,Z2179⟩,⟨(R u49 Z2895 49),(R Z7742 u104 104),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z486,Z4447,Z486,Z486⟩,⟨(R u93 Z1489 93),Z5718,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2326 109),Z6953,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3244⟩,⟨⟨(R (R (R Z617 u80 80) u92 92) u108 108),Z5002,(R (R (R Z617 u80 80) u92 92) u108 108),(R (R (R Z617 u80 80) u92 92) u108 108)⟩,⟨Z1750,Z6080,Z1750,Z1750⟩,⟨Z2522,Z7331,Z2522,Z2522⟩,Z3458⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3762,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u88 Z1122 88),(R (R Z5248 u15 15) u79 79),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1968,(R Z6572 u104 104),Z1968,Z1968⟩,⟨Z2794,(R (R Z7605 u104 104) u108 108),Z2794,Z2794⟩⟩,⟨⟨(R Z268 u8 8),Z4174,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R Z1354 u92 92),Z5537,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨Z2210,Z6815,Z2210,Z2210⟩,⟨Z2992,(R Z7771 u104 104),Z2992,Z2992⟩⟩,⟨⟨Z507,Z4534,Z507,Z507⟩,⟨(R u29 Z1506 29),Z5757,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2360 109),Z7030,(R u109 Z2360 109),(R u109 Z2360 109)⟩,(R u62 Z3278 62)⟩,⟨⟨(R u16 Z793 16),Z5050,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u103 Z1796 103),Z6350,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2556 113),Z7491,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3561⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3824,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1173 u24 24),(R (R Z5271 u15 15) u79 79),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R (R u103 Z2027 103) u104 104),(R Z6616 u104 104),(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨Z2822,(R (R Z7690 u92 92) u108 108),Z2822,Z2822⟩⟩,⟨⟨Z292,(R (R Z4218 u15 15) u79 79),Z292,Z292⟩,⟨Z1400,Z5604,Z1400,Z1400⟩,⟨Z2247,Z6847,Z2247,Z2247⟩,⟨(R u124 Z3032 124),(R Z7803 u104 104),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z554,Z4696,Z554,Z554⟩,⟨(R u29 Z1564 29),Z5843,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u16 Z2444 16),Z7136,(R u16 Z2444 16),(R u16 Z2444 16)⟩,Z3321⟩,⟨⟨Z908,Z5111,Z908,Z908⟩,⟨Z1828,Z6392,Z1828,Z1828⟩,⟨(R u113 Z2603 113),(R Z7519 u92 92),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3873,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u88 Z1242 88),(R (R Z5303 u15 15) u79 79),(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨(R u109 Z2121 109),Z6672,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2854,(R (R Z7714 u92 92) u108 108),Z2854,Z2854⟩⟩,⟨⟨(R u88 (R u72 Z385 72) 88),Z4319,(R u88 (R u72 Z385 72) 88),(R u88 (R u72 Z385 72) 88)⟩,⟨(R u20 Z1427 20),Z5657,(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨(R u45 Z2305 45),Z6873,(R u45 Z2305 45),(R u45 Z2305 45)⟩,(R u124 (R (R Z3103 u92 92) u108 108) 124)⟩,⟨⟨Z575,(R (R Z4928 u15 15) u79 79),Z575,Z575⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6006,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2499 49),(R Z7220 u108 108),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3376⟩,⟨⟨(R Z984 u84 84),Z5186,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R (R Z1866 u104 104) u108 108),Z6432,(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨(R u124 Z2671 124),(R (R Z7539 u104 104) u108 108),(R u124 Z2671 124),(R u124 Z2671 124)⟩,Z3672⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3729,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u93 Z1083 93),(R (R Z5231 u15 15) u79 79),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1940,Z6536,Z1940,Z1940⟩,⟨Z2770,(R Z7578 u92 92),Z2770,Z2770⟩⟩,⟨⟨Z182,Z4074,Z182,Z182⟩,⟨Z1321,Z5480,Z1321,Z1321⟩,⟨(R Z2183 u108 108),Z6796,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u113 Z2934 113),(R Z7750 u108 108),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z492,Z4467,Z492,Z492⟩,⟨(R u93 Z1493 93),Z5724,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2331 45),Z6970,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3258⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5008,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1757,Z6100,Z1757,Z1757⟩,⟨(R u49 Z2527 49),(R Z7348 u92 92),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3488⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3767,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u88 Z1133 88),(R (R Z5253 u15 15) u79 79),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨(R Z1972 u104 104),Z6580,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R Z2808 u39 39),(R Z7613 u108 108),(R Z2808 u39 39),(R Z2808 u39 39)⟩⟩,⟨⟨(R u72 Z276 72),(R (R Z4199 u15 15) u79 79),(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1358,Z5546,Z1358,Z1358⟩,⟨Z2230,(R (R Z6831 u92 92) u104 104),Z2230,Z2230⟩,⟨Z3016,(R Z7781 u108 108),Z3016,Z3016⟩⟩,⟨⟨Z511,Z4556,Z511,Z511⟩,⟨(R u62 (R u29 Z1510 29) 62),Z5774,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨Z2382,Z7082,Z2382,Z2382⟩,(R u124 Z3295 124)⟩,⟨⟨(R u16 (R Z803 u8 8) 16),(R (R Z5060 u15 15) u79 79),(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨(R u103 Z1809 103),(R Z6360 u92 92),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨Z2575,Z7495,Z2575,Z2575⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3829,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u88 Z1180 88),(R (R Z5278 u15 15) u79 79),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z2042,(R Z6633 u108 108),Z2042,Z2042⟩,⟨(R u103 Z2829 103),(R Z7696 u92 92),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R (R Z321 u8 8) u15 15),(R (R Z4230 u15 15) u79 79),(R (R Z321 u8 8) u15 15),(R (R Z321 u8 8) u15 15)⟩,⟨(R Z1407 u92 92),Z5613,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨Z2255,Z6851,Z2255,Z2255⟩,⟨Z3038,(R Z7811 u104 104),Z3038,Z3038⟩⟩,⟨⟨(R Z561 u79 79),Z4906,(R Z561 u79 79),(R Z561 u79 79)⟩,⟨(R u93 Z1583 93),Z5960,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u16 Z2455 16),(R Z7177 u92 92),(R u16 Z2455 16),(R u16 Z2455 16)⟩,Z3328⟩,⟨⟨(R Z930 u84 84),Z5122,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1832,(R Z6408 u92 92),Z1832,Z1832⟩,⟨(R u113 Z2614 113),(R Z7523 u104 104),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3877,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1254,Z5426,Z1254,Z1254⟩,⟨Z2150,Z6682,Z2150,Z2150⟩,⟨(R Z2866 u24 24),(R Z7722 u92 92),(R Z2866 u24 24),(R Z2866 u24 24)⟩⟩,⟨⟨(R u1 Z408 1),Z4334,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1470 29),Z5666,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2314 109),Z6878,(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z580,(R (R Z4933 u15 15) u79 79),Z580,Z580⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6016,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2508 113),(R Z7247 u92 92),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3385⟩,⟨⟨(R u20 Z991 20),(R (R Z5211 u15 15) u79 79),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R (R Z1870 u104 104) u108 108),(R Z6494 u92 92),(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨(R u113 Z2713 113),(R Z7543 u104 104),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3679⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3735,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1114,(R (R Z5237 u15 15) u79 79),Z1114,Z1114⟩,⟨Z1946,(R Z6544 u108 108),Z1946,Z1946⟩,⟨(R Z2781 u126 126),(R Z7585 u92 92),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R u1 Z207 1),Z4095,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1328,Z5502,Z1328,Z1328⟩,⟨Z2187,Z6801,Z2187,Z2187⟩,⟨(R u62 Z2963 62),Z7758,(R u62 Z2963 62),(R u62 Z2963 62)⟩⟩,⟨⟨Z499,Z4478,Z499,Z499⟩,⟨(R u93 Z1498 93),Z5737,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u62 (R u45 Z2335 45) 62),Z7000,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,Z3263⟩,⟨⟨Z715,Z5016,Z715,Z715⟩,⟨Z1762,Z6150,Z1762,Z1762⟩,⟨(R u49 Z2532 49),Z7361,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3794,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1140,(R (R Z5259 u15 15) u79 79),Z1140,Z1140⟩,⟨(R Z1976 u104 104),Z6596,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R Z2813 u39 39),Z7618,(R Z2813 u39 39),(R Z2813 u39 39)⟩⟩,⟨⟨(R u72 Z284 72),(R (R Z4207 u15 15) u79 79),(R u72 Z284 72),(R u72 Z284 72)⟩,⟨Z1368,Z5580,Z1368,Z1368⟩,⟨(R Z2236 u108 108),(R Z6836 u92 92),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R Z3022 u60 60),Z7791,(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨(R Z534 u15 15),Z4604,(R Z534 u15 15),(R Z534 u15 15)⟩,⟨(R u93 Z1531 93),Z5785,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2409 109),(R Z7087 u104 104),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3299⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5064 u15 15) u79 79),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1820,(R Z6370 u104 104),Z1820,Z1820⟩,⟨(R u49 Z2579 49),Z7500,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3591⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3852,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1190,(R (R Z5284 u15 15) u79 79),Z1190,Z1190⟩,⟨(R (R Z2052 u8 8) u39 39),(R Z6640 u108 108),(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨(R u103 Z2833 103),(R Z7704 u92 92),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R (R (R Z325 u8 8) u15 15) u39 39),(R (R Z4235 u15 15) u79 79),(R (R (R Z325 u8 8) u15 15) u39 39),(R (R (R Z325 u8 8) u15 15) u39 39)⟩,⟨(R Z1411 u92 92),Z5632,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R Z2266 u60 60),(R Z6857 u104 104),(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R u124 Z3079 124),(R Z7825 u108 108),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R u16 Z566 16),Z4916,(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R Z1604 u79 79),Z5980,(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R (R Z2484 u80 80) u108 108),Z7206,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,Z3337⟩,⟨⟨Z934,Z5144,Z934,Z934⟩,⟨Z1836,(R Z6418 u104 104),Z1836,Z1836⟩,⟨Z2628,Z7527,Z2628,Z2628⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3881,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u93 Z1281 93),Z5438,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2157,(R Z6737 u92 92),Z2157,Z2157⟩,⟨(R u88 Z2873 88),(R Z7729 u92 92),(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨(R u65 Z446 65),Z4354,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1475 29),Z5689,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2318 109),Z6918,(R u109 Z2318 109),(R u109 Z2318 109)⟩,(R u62 (R Z3181 u61 61) 62)⟩,⟨⟨(R u16 Z584 16),Z4980,(R u16 Z584 16),(R u16 Z584 16)⟩,⟨Z1723,Z6032,Z1723,Z1723⟩,⟨(R u113 Z2512 113),(R Z7309 u92 92),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3420⟩,⟨⟨(R u20 Z998 20),(R (R Z5216 u15 15) u79 79),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨(R u109 Z1905 109),(R (R Z6504 u92 92) u104 104),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2731,(R Z7547 u108 108),Z2731,Z2731⟩,Z3692⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3710,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u20 Z1009 20),(R (R Z5223 u15 15) u79 79),(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1924,(R Z6516 u92 92),Z1924,Z1924⟩,⟨(R u62 Z2749 62),Z7553,(R u62 Z2749 62),(R u62 Z2749 62)⟩⟩,⟨⟨(R u20 Z161 20),Z3886,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨Z1304,Z5457,Z1304,Z1304⟩,⟨Z2170,(R Z6753 u92 92),Z2170,Z2170⟩,⟨(R u88 Z2884 88),Z7736,(R u88 Z2884 88),(R u88 Z2884 88)⟩⟩,⟨⟨Z478,Z4406,Z478,Z478⟩,⟨(R u93 Z1486 93),Z5710,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2323 109),Z6950,(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R Z3233 u61 61)⟩,⟨⟨(R (R (R Z614 u80 80) u92 92) u108 108),Z4996,(R (R (R Z614 u80 80) u92 92) u108 108),(R (R (R Z614 u80 80) u92 92) u108 108)⟩,⟨Z1736,(R Z6072 u104 104),Z1736,Z1736⟩,⟨(R u113 Z2517 113),Z7314,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3454⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3758,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1119 u24 24),(R (R Z5243 u15 15) u79 79),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1956,Z6556,Z1956,Z1956⟩,⟨(R Z2786 u126 126),Z7594,(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨Z247,Z4146,Z247,Z247⟩,⟨Z1341,Z5527,Z1341,Z1341⟩,⟨Z2198,(R Z6811 u108 108),Z2198,Z2198⟩,⟨(R u124 Z2986 124),Z7767,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z504,Z4526,Z504,Z504⟩,⟨(R u29 Z1503 29),Z5746,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2356 109),(R Z7021 u108 108),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3272⟩,⟨⟨Z722,Z5038,Z722,Z722⟩,⟨(R Z1788 u39 39),Z6212,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2553 113),Z7390,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3534⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3818,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1170 u24 24),(R (R Z5267 u15 15) u79 79),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R (R u103 Z2024 103) u104 104),(R Z6608 u104 104),(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨(R u103 Z2819 103),Z7631,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R u72 Z289 72),(R (R Z4213 u15 15) u79 79),(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1381,Z5601,Z1381,Z1381⟩,⟨Z2243,Z6842,Z2243,Z2243⟩,⟨(R u124 Z3029 124),(R (R Z7800 u104 104) u108 108),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z546,Z4659,Z546,Z546⟩,⟨(R u29 Z1554 29),Z5810,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z7093,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,(R Z3314 u126 126)⟩,⟨⟨(R u20 Z894 20),(R (R Z5072 u15 15) u79 79),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨Z1825,Z6380,Z1825,Z1825⟩,⟨(R u49 Z2590 49),(R Z7516 u92 92),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3861,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u88 (R u72 Z1235 72) 88),(R (R Z5298 u15 15) u79 79),(R u88 (R u72 Z1235 72) 88),(R u88 (R u72 Z1235 72) 88)⟩,⟨(R u109 Z2110 109),Z6656,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2843,(R (R Z7711 u92 92) u104 104),Z2843,Z2843⟩⟩,⟨⟨(R u103 (R u72 Z336 72) 103),(R (R Z4249 u15 15) u79 79),(R u103 (R u72 Z336 72) 103),(R u103 (R u72 Z336 72) 103)⟩,⟨Z1419,Z5643,Z1419,Z1419⟩,⟨(R u45 Z2301 45),(R Z6866 u108 108),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u124 (R Z3100 u92 92) 124),Z7836,(R u124 (R Z3100 u92 92) 124),(R u124 (R Z3100 u92 92) 124)⟩⟩,⟨⟨(R u16 Z572 16),(R (R Z4925 u15 15) u79 79),(R u16 Z572 16),(R u16 Z572 16)⟩,⟨(R u88 Z1647 88),(R Z6000 u104 104),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u49 Z2491 49),(R Z7216 u92 92),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3372⟩,⟨⟨Z980,Z5174,Z980,Z980⟩,⟨Z1854,Z6428,Z1854,Z1854⟩,⟨(R u124 Z2662 124),Z7533,(R u124 Z2662 124),(R u124 Z2662 124)⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3725,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u93 Z1076 93),(R (R Z5228 u15 15) u79 79),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1934,(R Z6530 u92 92),Z1934,Z1934⟩,⟨Z2757,Z7559,Z2757,Z2757⟩⟩,⟨⟨Z176,(R (R Z4056 u15 15) u79 79),Z176,Z176⟩,⟨Z1311,Z5469,Z1311,Z1311⟩,⟨Z2180,Z6774,Z2180,Z2180⟩,⟨(R u49 Z2908 49),(R Z7747 u104 104),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z488,Z4451,Z488,Z488⟩,⟨(R u93 Z1490 93),Z5719,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2328 109),Z6954,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3246⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5005,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1751,Z6082,Z1751,Z1751⟩,⟨(R u49 Z2523 49),(R Z7344 u92 92),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3470⟩⟩,⟨⟨⟨Z35,Z3763,Z35,Z35⟩,⟨(R u88 Z1124 88),(R (R Z5249 u15 15) u79 79),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1969,(R Z6573 u108 108),Z1969,Z1969⟩,⟨Z2796,(R Z7607 u104 104),Z2796,Z2796⟩⟩,⟨⟨(R Z269 u8 8),(R (R Z4194 u15 15) u79 79),(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R Z1355 u92 92),Z5538,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨Z2211,Z6817,Z2211,Z2211⟩,⟨(R Z2997 u126 126),(R Z7775 u104 104),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z508,Z4538,Z508,Z508⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5760,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u109 Z2362 109),Z7039,(R u109 Z2362 109),(R u109 Z2362 109)⟩,(R u62 Z3279 62)⟩,⟨⟨(R u16 Z796 16),Z5053,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u103 Z1797 103),Z6352,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2557 113),Z7492,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3825,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u88 Z1175 88),(R (R Z5272 u15 15) u79 79),(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨(R (R u103 Z2028 103) u104 104),(R Z6620 u104 104),(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨(R u103 Z2823 103),(R Z7691 u92 92),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z293,(R (R Z4219 u15 15) u79 79),Z293,Z293⟩,⟨Z1401,Z5607,Z1401,Z1401⟩,⟨Z2249,(R Z6848 u104 104),Z2249,Z2249⟩,⟨(R u124 Z3033 124),(R Z7807 u104 104),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z558,Z4706,Z558,Z558⟩,⟨(R u29 Z1566 29),Z5849,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2452,(R Z7154 u108 108),Z2452,Z2452⟩,Z3324⟩,⟨⟨Z926,Z5116,Z926,Z926⟩,⟨Z1829,Z6398,Z1829,Z1829⟩,⟨(R u113 Z2604 113),(R Z7520 u92 92),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3874,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u88 (R u72 Z1243 72) 88),(R (R Z5306 u15 15) u79 79),(R u88 (R u72 Z1243 72) 88),(R u88 (R u72 Z1243 72) 88)⟩,⟨(R u109 Z2122 109),Z6676,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z2862 u24 24),(R (R Z7715 u92 92) u108 108),(R Z2862 u24 24),(R Z2862 u24 24)⟩⟩,⟨⟨(R u88 (R u72 Z391 72) 88),Z4322,(R u88 (R u72 Z391 72) 88),(R u88 (R u72 Z391 72) 88)⟩,⟨(R u20 Z1430 20),Z5658,(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨(R u45 Z2306 45),Z6875,(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R u124 (R (R Z3104 u92 92) u108 108) 124)⟩,⟨⟨(R u16 Z576 16),(R (R Z4930 u15 15) u79 79),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6008,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2505 49),Z7221,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3380⟩,⟨⟨(R Z985 u84 84),(R (R Z5208 u15 15) u79 79),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R Z1867 u104 104),Z6436,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R Z2677 u84 84),(R Z7540 u104 104),(R Z2677 u84 84),(R Z2677 u84 84)⟩,Z3674⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3730,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1091,(R (R Z5234 u15 15) u79 79),Z1091,Z1091⟩,⟨Z1941,(R Z6537 u104 104),Z1941,Z1941⟩,⟨Z2772,(R (R Z7581 u92 92) u108 108),Z2772,Z2772⟩⟩,⟨⟨(R u72 Z185 72),Z4082,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨Z1322,Z5490,Z1322,Z1322⟩,⟨(R Z2184 u108 108),(R Z6798 u104 104),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z2942,(R Z7751 u108 108),Z2942,Z2942⟩⟩,⟨⟨Z496,Z4470,Z496,Z496⟩,⟨(R u93 Z1494 93),Z5732,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u62 (R u45 Z2332 45) 62),(R Z6987 u92 92),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,Z3259⟩,⟨⟨Z671,Z5012,Z671,Z671⟩,⟨Z1759,Z6120,Z1759,Z1759⟩,⟨(R u49 Z2528 49),(R Z7349 u92 92),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3495⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3773,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u88 Z1134 88),(R (R Z5254 u15 15) u79 79),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R Z1973 u104 104),Z6584,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2809,(R Z7614 u108 108),Z2809,Z2809⟩⟩,⟨⟨(R u72 Z277 72),(R (R Z4202 u15 15) u79 79),(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R Z1359 u92 92),Z5554,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨Z2232,(R (R Z6832 u92 92) u108 108),Z2232,Z2232⟩,⟨Z3018,Z7788,Z3018,Z3018⟩⟩,⟨⟨Z512,Z4576,Z512,Z512⟩,⟨(R u93 Z1527 93),Z5775,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2383 45),(R Z7084 u92 92),(R u45 Z2383 45),(R u45 Z2383 45)⟩,(R u124 Z3296 124)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5061 u15 15) u79 79),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1815,Z6364,Z1815,Z1815⟩,⟨(R u49 Z2576 49),Z7496,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3830,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u88 Z1181 88),(R (R Z5279 u15 15) u79 79),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z2044,(R Z6634 u108 108),Z2044,Z2044⟩,⟨(R u103 Z2830 103),(R Z7699 u92 92),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R (R (R Z322 u8 8) u15 15) u39 39),(R (R Z4231 u15 15) u79 79),(R (R (R Z322 u8 8) u15 15) u39 39),(R (R (R Z322 u8 8) u15 15) u39 39)⟩,⟨(R Z1408 u92 92),Z5618,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨Z2257,Z6853,Z2257,Z2257⟩,⟨Z3043,(R Z7816 u104 104),Z3043,Z3043⟩⟩,⟨⟨(R Z563 u79 79),Z4907,(R Z563 u79 79),(R Z563 u79 79)⟩,⟨(R u93 Z1590 93),Z5974,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2456,Z7202,Z2456,Z2456⟩,Z3331⟩,⟨⟨(R Z931 u84 84),Z5123,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1833,Z6412,Z1833,Z1833⟩,⟨(R u113 Z2615 113),(R Z7524 u108 108),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3878,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u29 Z1255 29),Z5432,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2151,Z6684,Z2151,Z2151⟩,⟨Z2867,(R Z7724 u92 92),Z2867,Z2867⟩⟩,⟨⟨(R u65 Z434 65),Z4336,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1471 29),Z5668,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2315 109),Z6880,(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u62 Z3169 62)⟩,⟨⟨Z581,(R (R Z4936 u15 15) u79 79),Z581,Z581⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6020,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2509 113),(R (R Z7265 u104 104) u108 108),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3386⟩,⟨⟨(R u20 Z992 20),(R (R Z5212 u15 15) u79 79),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1871,(R Z6496 u92 92),Z1871,Z1871⟩,⟨(R u113 Z2714 113),(R Z7544 u104 104),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3737,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1115,(R (R Z5238 u15 15) u79 79),Z1115,Z1115⟩,⟨Z1947,Z6546,Z1947,Z1947⟩,⟨(R Z2782 u126 126),(R Z7587 u92 92),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4122 u15 15) u79 79),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1329,Z5505,Z1329,Z1329⟩,⟨(R Z2188 u108 108),Z6803,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u62 Z2965 62),Z7761,(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z500,Z4498,Z500,Z500⟩,⟨(R u93 Z1499 93),Z5738,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2336 45),(R Z7002 u108 108),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3264⟩,⟨⟨(R Z718 u80 80),Z5017,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1763,Z6152,Z1763,Z1763⟩,⟨(R u113 Z2549 113),(R (R Z7370 u104 104) u108 108),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3506⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3795,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1146,(R (R Z5261 u15 15) u79 79),Z1146,Z1146⟩,⟨(R u103 Z2016 103),Z6600,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2815,Z7622,Z2815,Z2815⟩⟩,⟨⟨(R u72 Z285 72),(R (R Z4209 u15 15) u79 79),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1369,Z5591,Z1369,Z1369⟩,⟨(R Z2237 u108 108),(R Z6838 u92 92),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R Z3023 u60 60),Z7795,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z536,Z4606,Z536,Z536⟩,⟨(R u93 Z1532 93),Z5797,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z7088 u108 108),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3300⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5066 u15 15) u79 79),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1821,(R Z6372 u104 104),Z1821,Z1821⟩,⟨(R u49 Z2586 49),(R Z7512 u92 92),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3593⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3854,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1193,(R (R Z5292 u15 15) u79 79),Z1193,Z1193⟩,⟨(R (R Z2053 u8 8) u39 39),(R Z6644 u108 108),(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨Z2835,(R (R (R Z7705 u92 92) u104 104) u108 108),Z2835,Z2835⟩⟩,⟨⟨(R u72 Z329 72),(R (R Z4236 u15 15) u79 79),(R u72 Z329 72),(R u72 Z329 72)⟩,⟨Z1414,Z5633,Z1414,Z1414⟩,⟨(R Z2267 u60 60),(R Z6862 u104 104),(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R u124 Z3080 124),(R Z7826 u108 108),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z568,Z4917,Z568,Z568⟩,⟨Z1606,(R Z5986 u92 92),Z1606,Z1606⟩,⟨(R (R Z2485 u80 80) u104 104),(R Z7207 u104 104),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,Z3339⟩,⟨⟨Z936,Z5152,Z936,Z936⟩,⟨Z1837,(R Z6420 u104 104),Z1837,Z1837⟩,⟨(R u20 Z2647 20),Z7528,(R u20 Z2647 20),(R u20 Z2647 20)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3882,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u93 Z1286 93),Z5439,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2158,Z6742,Z2158,Z2158⟩,⟨(R u88 Z2875 88),(R Z7731 u92 92),(R u88 Z2875 88),(R u88 Z2875 88)⟩⟩,⟨⟨Z455,Z4355,Z455,Z455⟩,⟨(R u29 Z1477 29),Z5698,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2319 109),(R Z6921 u92 92),(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R u62 (R Z3182 u61 61) 62)⟩,⟨⟨Z585,Z4981,Z585,Z585⟩,⟨Z1729,Z6052,Z1729,Z1729⟩,⟨(R u113 Z2513 113),Z7310,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3427⟩,⟨⟨(R u20 Z999 20),(R (R Z5217 u15 15) u79 79),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨(R u109 Z1906 109),(R (R Z6508 u92 92) u108 108),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2734,(R Z7548 u108 108),Z2734,Z2734⟩,Z3694⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3716,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1042,(R (R Z5224 u15 15) u79 79),Z1042,Z1042⟩,⟨Z1925,(R Z6520 u92 92),Z1925,Z1925⟩,⟨Z2750,Z7555,Z2750,Z2750⟩⟩,⟨⟨(R Z163 u8 8),Z4050,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1307,Z5459,Z1307,Z1307⟩,⟨Z2171,(R Z6757 u108 108),Z2171,Z2171⟩,⟨(R Z2887 u104 104),Z7740,(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨Z481,Z4422,Z481,Z481⟩,⟨(R u93 Z1487 93),Z5712,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2324 109),(R Z6951 u104 104),(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R Z3234 u61 61)⟩,⟨⟨(R (R Z615 u92 92) u108 108),Z4997,(R (R Z615 u92 92) u108 108),(R (R Z615 u92 92) u108 108)⟩,⟨Z1737,(R Z6074 u108 108),Z1737,Z1737⟩,⟨(R u113 Z2519 113),Z7316,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3455⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3759,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1120,(R (R Z5246 u15 15) u79 79),Z1120,Z1120⟩,⟨Z1957,Z6560,Z1957,Z1957⟩,⟨Z2787,Z7596,Z2787,Z2787⟩⟩,⟨⟨Z255,Z4162,Z255,Z255⟩,⟨Z1350,Z5535,Z1350,Z1350⟩,⟨Z2199,Z6812,Z2199,Z2199⟩,⟨(R u124 Z2987 124),(R (R Z7769 u104 104) u108 108),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z505,Z4527,Z505,Z505⟩,⟨(R u62 (R u29 Z1504 29) 62),Z5749,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u109 Z2357 109),Z7026,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3273⟩,⟨⟨(R u16 Z789 16),Z5043,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨Z1789,Z6214,Z1789,Z1789⟩,⟨(R u113 Z2554 113),Z7391,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3536⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3822,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1171 u24 24),(R (R Z5268 u15 15) u79 79),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R (R u103 Z2025 103) u104 104),(R Z6610 u104 104),(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨Z2820,(R Z7688 u92 92),Z2820,Z2820⟩⟩,⟨⟨Z290,(R (R Z4214 u15 15) u79 79),Z290,Z290⟩,⟨Z1382,Z5602,Z1382,Z1382⟩,⟨Z2244,Z6843,Z2244,Z2244⟩,⟨(R u124 Z3030 124),(R (R Z7801 u104 104) u108 108),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z547,Z4671,Z547,Z547⟩,⟨(R u29 Z1555 29),Z5813,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2435,(R Z7122 u92 92),Z2435,Z2435⟩,Z3317⟩,⟨⟨(R u20 Z896 20),Z5097,(R u20 Z896 20),(R u20 Z896 20)⟩,⟨Z1826,Z6382,Z1826,Z1826⟩,⟨(R u49 Z2591 49),(R Z7517 u92 92),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3866,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u88 (R u72 Z1237 72) 88),(R (R Z5299 u15 15) u79 79),(R u88 (R u72 Z1237 72) 88),(R u88 (R u72 Z1237 72) 88)⟩,⟨(R u109 Z2115 109),Z6660,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2846,(R (R Z7712 u92 92) u108 108),Z2846,Z2846⟩⟩,⟨⟨(R u72 Z380 72),(R (R Z4250 u15 15) u79 79),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u20 Z1421 20),Z5646,(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨(R u45 Z2302 45),(R Z6868 u108 108),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u124 (R (R Z3101 u92 92) u108 108) 124),Z7844,(R u124 (R (R Z3101 u92 92) u108 108) 124),(R u124 (R (R Z3101 u92 92) u108 108) 124)⟩⟩,⟨⟨Z573,(R (R Z4926 u15 15) u79 79),Z573,Z573⟩,⟨(R (R Z1655 u80 80) u92 92),(R Z6001 u108 108),(R (R Z1655 u80 80) u92 92),(R (R Z1655 u80 80) u92 92)⟩,⟨(R u49 Z2492 49),Z7217,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3373⟩,⟨⟨Z982,Z5178,Z982,Z982⟩,⟨Z1860,Z6429,Z1860,Z1860⟩,⟨(R u124 Z2665 124),Z7536,(R u124 Z2665 124),(R u124 Z2665 124)⟩,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3726,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u93 Z1077 93),(R (R Z5229 u15 15) u79 79),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1936,(R Z6532 u92 92),Z1936,Z1936⟩,⟨Z2763,Z7560,Z2763,Z2763⟩⟩,⟨⟨(R u72 Z178 72),Z4063,(R u72 Z178 72),(R u72 Z178 72)⟩,⟨Z1315,Z5475,Z1315,Z1315⟩,⟨Z2181,Z6793,Z2181,Z2181⟩,⟨(R u113 Z2921 113),(R Z7748 u108 108),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z489,Z4454,Z489,Z489⟩,⟨(R u93 Z1491 93),Z5720,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2329,Z6955,Z2329,Z2329⟩,Z3255⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5006,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1755,Z6084,Z1755,Z1755⟩,⟨(R u49 Z2524 49),(R (R Z7345 u92 92) u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3471⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3764,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u88 Z1125 88),(R (R Z5251 u15 15) u79 79),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1970,(R Z6576 u108 108),Z1970,Z1970⟩,⟨Z2802,(R Z7611 u104 104),Z2802,Z2802⟩⟩,⟨⟨(R Z270 u8 8),(R (R Z4195 u15 15) u79 79),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R Z1356 u92 92),Z5541,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨Z2212,(R Z6829 u92 92),Z2212,Z2212⟩,⟨Z2999,(R Z7776 u108 108),Z2999,Z2999⟩⟩,⟨⟨Z509,Z4550,Z509,Z509⟩,⟨(R u29 Z1508 29),Z5769,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2364 109),Z7054,(R u109 Z2364 109),(R u109 Z2364 109)⟩,(R u62 Z3280 62)⟩,⟨⟨(R u16 (R (R Z798 u8 8) u15 15) 16),(R (R Z5058 u15 15) u79 79),(R u16 (R (R Z798 u8 8) u15 15) 16),(R u16 (R (R Z798 u8 8) u15 15) 16)⟩,⟨(R u103 Z1798 103),(R Z6357 u92 92),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2558 113),(R Z7493 u104 104),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3826,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u88 Z1178 88),(R (R Z5273 u15 15) u79 79),(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨(R u103 Z2029 103),(R Z6628 u104 104),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u103 Z2827 103),(R Z7692 u92 92),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z298,(R (R Z4226 u15 15) u79 79),Z298,Z298⟩,⟨Z1403,Z5610,Z1403,Z1403⟩,⟨Z2251,(R Z6849 u108 108),Z2251,Z2251⟩,⟨(R u124 Z3034 124),(R Z7809 u104 104),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R Z559 u79 79),Z4718,(R Z559 u79 79),(R Z559 u79 79)⟩,⟨(R u29 Z1568 29),Z5865,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u16 Z2453 16),Z7165,(R u16 Z2453 16),(R u16 Z2453 16)⟩,Z3326⟩,⟨⟨Z927,Z5117,Z927,Z927⟩,⟨Z1830,Z6400,Z1830,Z1830⟩,⟨(R u113 Z2605 113),(R Z7521 u92 92),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3875,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u88 (R u72 Z1247 72) 88),(R (R Z5309 u15 15) u79 79),(R u88 (R u72 Z1247 72) 88),(R u88 (R u72 Z1247 72) 88)⟩,⟨Z2133,Z6678,Z2133,Z2133⟩,⟨(R Z2864 u24 24),(R (R Z7717 u92 92) u108 108),(R Z2864 u24 24),(R Z2864 u24 24)⟩⟩,⟨⟨(R (R (R u72 Z401 72) u80 80) u104 104),Z4326,(R (R (R u72 Z401 72) u80 80) u104 104),(R (R (R u72 Z401 72) u80 80) u104 104)⟩,⟨(R u29 Z1468 29),Z5659,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R (R u45 Z2312 45) u61 61),Z6876,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R u16 Z577 16),(R (R Z4931 u15 15) u79 79),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6010,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2506 113),Z7224,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3382⟩,⟨⟨(R Z986 u84 84),(R (R Z5209 u15 15) u79 79),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R Z1868 u108 108),Z6440,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u49 Z2682 49),(R Z7541 u104 104),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3732,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1095,(R (R Z5235 u15 15) u79 79),Z1095,Z1095⟩,⟨Z1943,(R Z6540 u104 104),Z1943,Z1943⟩,⟨Z2773,(R Z7582 u92 92),Z2773,Z2773⟩⟩,⟨⟨(R Z191 u84 84),Z4087,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1323,Z5495,Z1323,Z1323⟩,⟨(R Z2185 u108 108),(R Z6799 u108 108),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2946,(R Z7753 u108 108),Z2946,Z2946⟩⟩,⟨⟨Z497,Z4474,Z497,Z497⟩,⟨(R u93 Z1495 93),Z5733,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2333 45),(R Z6991 u92 92),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3260⟩,⟨⟨(R u16 Z682 16),Z5014,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨Z1760,(R Z6126 u92 92),Z1760,Z1760⟩,⟨(R u49 Z2530 49),(R Z7352 u92 92),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3496⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3774,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u88 Z1136 88),(R (R Z5257 u15 15) u79 79),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨(R Z1974 u104 104),Z6588,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R Z2810 u39 39),(R Z7615 u108 108),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z281,(R (R Z4203 u15 15) u79 79),Z281,Z281⟩,⟨Z1360,Z5567,Z1360,Z1360⟩,⟨Z2233,(R Z6833 u92 92),Z2233,Z2233⟩,⟨(R Z3020 u60 60),Z7789,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z516,Z4595,Z516,Z516⟩,⟨(R u93 Z1528 93),Z5779,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2385 45),Z7085,(R u45 Z2385 45),(R u45 Z2385 45)⟩,(R u124 Z3297 124)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5062 u15 15) u79 79),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1818,Z6366,Z1818,Z1818⟩,⟨(R u49 Z2577 49),Z7497,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3577⟩⟩,⟨⟨⟨Z87,Z3847,Z87,Z87⟩,⟨(R u88 Z1183 88),(R (R Z5280 u15 15) u79 79),(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨Z2047,(R Z6636 u108 108),Z2047,Z2047⟩,⟨Z2831,(R Z7700 u92 92),Z2831,Z2831⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),(R (R Z4233 u15 15) u79 79),(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨(R Z1409 u92 92),Z5620,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨Z2260,Z6855,Z2260,Z2260⟩,⟨Z3044,(R Z7819 u108 108),Z3044,Z3044⟩⟩,⟨⟨(R Z564 u79 79),Z4909,(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u93 Z1592 93),Z5976,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R (R Z2482 u104 104) u108 108),(R Z7204 u92 92),(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,Z3333⟩,⟨⟨(R Z932 u84 84),Z5133,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1834,Z6414,Z1834,Z1834⟩,⟨(R u113 Z2616 113),Z7525,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3879,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u29 Z1267 29),Z5434,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2152,Z6688,Z2152,Z2152⟩,⟨(R u88 Z2870 88),(R Z7725 u92 92),(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨(R u65 Z440 65),Z4343,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1473 29),Z5675,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2316 109),Z6887,(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u62 (R Z3179 u61 61) 62)⟩,⟨⟨(R u16 Z582 16),Z4961,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6024,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2510 113),Z7285,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3413⟩,⟨⟨(R u20 Z993 20),(R (R Z5213 u15 15) u79 79),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R Z1894 u39 39),(R Z6498 u92 92),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u113 Z2719 113),(R Z7545 u104 104),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3738,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1116 u24 24),(R (R Z5240 u15 15) u79 79),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1948,Z6548,Z1948,Z1948⟩,⟨Z2783,(R Z7589 u104 104),Z2783,Z2783⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4123 u15 15) u79 79),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1330,Z5514,Z1330,Z1330⟩,⟨Z2189,Z6805,Z2189,Z2189⟩,⟨(R Z2970 u60 60),Z7762,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z501,Z4514,Z501,Z501⟩,⟨Z1500,Z5739,Z1500,Z1500⟩,⟨(R u62 (R u45 Z2337 45) 62),(R (R Z7009 u104 104) u108 108),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,(R u62 Z3266 62)⟩,⟨⟨(R Z719 u80 80),Z5024,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1765,Z6180,Z1765,Z1765⟩,⟨(R u113 Z2550 113),(R Z7376 u104 104),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3527⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3799,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1148,(R (R Z5262 u15 15) u79 79),Z1148,Z1148⟩,⟨(R u103 Z2020 103),(R (R Z6601 u104 104) u108 108),(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R u103 Z2816 103),Z7624,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R u72 Z286 72),(R (R Z4210 u15 15) u79 79),(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1370,Z5593,Z1370,Z1370⟩,⟨(R Z2238 u108 108),Z6839,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R Z3024 u60 60),(R (R Z7797 u104 104) u108 108),(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨(R Z537 u15 15),Z4608,(R Z537 u15 15),(R Z537 u15 15)⟩,⟨(R u93 Z1534 93),Z5798,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2411 109),Z7089,(R u109 Z2411 109),(R u109 Z2411 109)⟩,(R u124 Z3307 124)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5067 u15 15) u79 79),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1822,(R Z6374 u108 108),Z1822,Z1822⟩,⟨(R u49 Z2587 49),(R Z7513 u92 92),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3594⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3855,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1200,(R (R Z5293 u15 15) u79 79),Z1200,Z1200⟩,⟨(R (R Z2055 u8 8) u39 39),(R Z6648 u108 108),(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,⟨Z2840,(R (R Z7706 u92 92) u104 104),Z2840,Z2840⟩⟩,⟨⟨(R u103 (R u72 Z330 72) 103),(R (R Z4237 u15 15) u79 79),(R u103 (R u72 Z330 72) 103),(R u103 (R u72 Z330 72) 103)⟩,⟨(R u20 Z1415 20),Z5634,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R Z2268 u60 60),(R Z6863 u108 108),(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R u124 Z3083 124),(R Z7829 u108 108),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z569,(R (R Z4922 u15 15) u79 79),Z569,Z569⟩,⟨(R u16 Z1625 16),(R Z5988 u92 92),(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R (R (R Z2486 u80 80) u104 104) u108 108),(R Z7208 u108 108),(R (R (R Z2486 u80 80) u104 104) u108 108),(R (R (R Z2486 u80 80) u104 104) u108 108)⟩,Z3351⟩,⟨⟨(R u20 Z941 20),Z5153,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨Z1838,(R Z6422 u108 108),Z1838,Z1838⟩,⟨(R Z2649 u60 60),Z7530,(R Z2649 u60 60),(R Z2649 u60 60)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3883,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u93 Z1287 93),Z5445,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2159,Z6747,Z2159,Z2159⟩,⟨Z2877,(R Z7733 u104 104),Z2877,Z2877⟩⟩,⟨⟨Z459,Z4356,Z459,Z459⟩,⟨(R (R u29 Z1483 29) u61 61),Z5701,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 Z2320 109),Z6946,(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R u62 (R Z3183 u61 61) 62)⟩,⟨⟨Z593,Z4984,Z593,Z593⟩,⟨Z1733,Z6064,Z1733,Z1733⟩,⟨(R u113 Z2514 113),Z7311,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3430⟩,⟨⟨(R u20 Z1003 20),(R (R Z5218 u15 15) u79 79),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z6510 u92 92),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u62 Z2736 62),(R Z7549 u108 108),(R u62 Z2736 62),(R u62 Z2736 62)⟩,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3718,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u29 Z1044 29),(R (R Z5225 u15 15) u79 79),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1930,(R Z6524 u92 92),Z1930,Z1930⟩,⟨(R u62 Z2752 62),Z7556,(R u62 Z2752 62),(R u62 Z2752 62)⟩⟩,⟨⟨(R u72 Z172 72),(R (R Z4054 u15 15) u79 79),(R u72 Z172 72),(R u72 Z172 72)⟩,⟨Z1309,Z5460,Z1309,Z1309⟩,⟨Z2172,Z6761,Z2172,Z2172⟩,⟨Z2893,(R (R Z7741 u104 104) u108 108),Z2893,Z2893⟩⟩,⟨⟨Z483,Z4426,Z483,Z483⟩,⟨(R u93 Z1488 93),Z5713,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2325 109),(R Z6952 u108 108),(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R Z3235 u61 61)⟩,⟨⟨(R (R (R Z616 u80 80) u92 92) u108 108),Z4998,(R (R (R Z616 u80 80) u92 92) u108 108),(R (R (R Z616 u80 80) u92 92) u108 108)⟩,⟨Z1749,(R Z6076 u108 108),Z1749,Z1749⟩,⟨(R u113 Z2521 113),(R Z7321 u92 92),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3761,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1121 u24 24),(R (R Z5247 u15 15) u79 79),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1967,Z6565,Z1967,Z1967⟩,⟨Z2791,Z7602,Z2791,Z2791⟩⟩,⟨⟨Z267,Z4170,Z267,Z267⟩,⟨Z1353,Z5536,Z1353,Z1353⟩,⟨Z2209,Z6813,Z2209,Z2209⟩,⟨(R u124 Z2988 124),(R Z7770 u104 104),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z506,Z4531,Z506,Z506⟩,⟨(R u29 Z1505 29),Z5756,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2359 109),Z7029,(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3274⟩,⟨⟨(R u16 Z790 16),Z5047,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R Z1791 u39 39),Z6224,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2555 113),(R Z7490 u92 92),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3540⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3823,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1172 u24 24),(R (R Z5270 u15 15) u79 79),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R (R u103 Z2026 103) u104 104),(R Z6612 u104 104),(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨(R u103 Z2821 103),(R (R Z7689 u92 92) u104 104),(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨Z291,(R (R Z4215 u15 15) u79 79),Z291,Z291⟩,⟨Z1383,Z5603,Z1383,Z1383⟩,⟨Z2246,Z6845,Z2246,Z2246⟩,⟨(R u124 Z3031 124),(R (R Z7802 u104 104) u108 108),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z548,Z4694,Z548,Z548⟩,⟨(R u29 Z1557 29),Z5839,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u16 Z2442 16),(R Z7127 u92 92),(R u16 Z2442 16),(R u16 Z2442 16)⟩,Z3318⟩,⟨⟨(R u20 Z897 20),Z5110,(R u20 Z897 20),(R u20 Z897 20)⟩,⟨Z1827,Z6384,Z1827,Z1827⟩,⟨(R u113 Z2602 113),(R Z7518 u92 92),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3617⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3868,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u88 (R u72 Z1241 72) 88),(R (R Z5302 u15 15) u79 79),(R u88 (R u72 Z1241 72) 88),(R u88 (R u72 Z1241 72) 88)⟩,⟨(R u109 Z2116 109),Z6664,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2852,(R (R Z7713 u92 92) u108 108),Z2852,Z2852⟩⟩,⟨⟨(R u88 (R u72 Z382 72) 88),(R (R Z4251 u15 15) u79 79),(R u88 (R u72 Z382 72) 88),(R u88 (R u72 Z382 72) 88)⟩,⟨(R u20 Z1424 20),Z5649,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u45 Z2303 45),Z6869,(R u45 Z2303 45),(R u45 Z2303 45)⟩,(R u124 (R (R Z3102 u92 92) u108 108) 124)⟩,⟨⟨Z574,(R (R Z4927 u15 15) u79 79),Z574,Z574⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6004 u108 108),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2496 49),(R Z7219 u104 104),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3375⟩,⟨⟨(R Z983 u84 84),Z5183,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R (R Z1865 u104 104) u108 108),Z6430,(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨(R u124 Z2668 124),Z7538,(R u124 Z2668 124),(R u124 Z2668 124)⟩,Z3671⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3727,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u93 Z1082 93),(R (R Z5230 u15 15) u79 79),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1937,Z6534,Z1937,Z1937⟩,⟨Z2764,Z7565,Z2764,Z2764⟩⟩,⟨⟨(R u72 Z180 72),Z4070,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨Z1316,Z5476,Z1316,Z1316⟩,⟨Z2182,(R Z6795 u92 92),Z2182,Z2182⟩,⟨(R u113 Z2933 113),(R Z7749 u108 108),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z491,Z4455,Z491,Z491⟩,⟨(R u93 Z1492 93),Z5721,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2330 45),Z6958,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3256⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5007,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1756,Z6092,Z1756,Z1756⟩,⟨(R u49 Z2525 49),(R Z7347 u92 92),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3472⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3765,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u88 Z1132 88),(R (R Z5252 u15 15) u79 79),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R Z1971 u104 104),Z6578,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2805,(R Z7612 u108 108),Z2805,Z2805⟩⟩,⟨⟨(R u72 Z275 72),(R (R Z4198 u15 15) u79 79),(R u72 Z275 72),(R u72 Z275 72)⟩,⟨(R Z1357 u92 92),Z5542,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨Z2229,(R Z6830 u92 92),Z2229,Z2229⟩,⟨Z3011,(R Z7778 u108 108),Z3011,Z3011⟩⟩,⟨⟨Z510,Z4554,Z510,Z510⟩,⟨(R u62 (R u29 Z1509 29) 62),Z5770,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R Z2381 u126 126),(R Z7057 u92 92),(R Z2381 u126 126),(R Z2381 u126 126)⟩,Z3284⟩,⟨⟨(R u16 (R (R Z799 u8 8) u15 15) 16),(R (R Z5059 u15 15) u79 79),(R u16 (R (R Z799 u8 8) u15 15) 16),(R u16 (R (R Z799 u8 8) u15 15) 16)⟩,⟨(R u103 Z1808 103),(R Z6358 u92 92),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2574,(R Z7494 u108 108),Z2574,Z2574⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3827,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u88 Z1179 88),(R (R Z5276 u15 15) u79 79),(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z2041,(R Z6632 u108 108),Z2041,Z2041⟩,⟨Z2828,(R Z7694 u92 92),Z2828,Z2828⟩⟩,⟨⟨Z300,(R (R Z4227 u15 15) u79 79),Z300,Z300⟩,⟨Z1406,Z5612,Z1406,Z1406⟩,⟨Z2253,Z6850,Z2253,Z2253⟩,⟨(R u124 Z3035 124),(R Z7810 u104 104),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R Z560 u79 79),(R (R Z4904 u15 15) u79 79),(R Z560 u79 79),(R Z560 u79 79)⟩,⟨(R u93 Z1580 93),Z5956,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u16 Z2454 16),Z7174,(R u16 Z2454 16),(R u16 Z2454 16)⟩,Z3327⟩,⟨⟨Z929,Z5120,Z929,Z929⟩,⟨Z1831,(R Z6406 u92 92),Z1831,Z1831⟩,⟨(R u113 Z2613 113),Z7522,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3876,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u88 (R Z1249 u84 84) 88),Z5422,(R u88 (R Z1249 u84 84) 88),(R u88 (R Z1249 u84 84) 88)⟩,⟨Z2136,Z6680,Z2136,Z2136⟩,⟨(R Z2865 u24 24),(R Z7718 u92 92),(R Z2865 u24 24),(R Z2865 u24 24)⟩⟩,⟨⟨Z406,Z4327,Z406,Z406⟩,⟨(R u29 Z1469 29),Z5662,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2313 109),Z6877,(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u16 Z578 16),(R (R Z4932 u15 15) u79 79),(R u16 Z578 16),(R u16 Z578 16)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6012,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2507 113),(R (R Z7241 u92 92) u108 108),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3384⟩,⟨⟨Z988,(R (R Z5210 u15 15) u79 79),Z988,Z988⟩,⟨(R (R Z1869 u104 104) u108 108),Z6448,(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨(R u113 Z2708 113),(R Z7542 u104 104),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3677⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3733,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1101,(R (R Z5236 u15 15) u79 79),Z1101,Z1101⟩,⟨Z1945,(R Z6541 u108 108),Z1945,Z1945⟩,⟨Z2779,(R Z7583 u92 92),Z2779,Z2779⟩⟩,⟨⟨(R u1 Z195 1),Z4094,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1327,Z5499,Z1327,Z1327⟩,⟨(R Z2186 u108 108),Z6800,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u62 Z2952 62),Z7757,(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨Z498,Z4475,Z498,Z498⟩,⟨(R u93 Z1497 93),Z5734,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2334 45),(R Z6994 u108 108),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3261⟩,⟨⟨Z696,Z5015,Z696,Z696⟩,⟨Z1761,Z6132,Z1761,Z1761⟩,⟨(R u49 Z2531 49),Z7357,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3501⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3793,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u88 Z1137 88),(R (R Z5258 u15 15) u79 79),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1975,Z6592,Z1975,Z1975⟩,⟨(R Z2812 u39 39),(R Z7617 u108 108),(R Z2812 u39 39),(R Z2812 u39 39)⟩⟩,⟨⟨Z283,(R (R Z4206 u15 15) u79 79),Z283,Z283⟩,⟨Z1364,Z5577,Z1364,Z1364⟩,⟨Z2235,(R Z6834 u92 92),Z2235,Z2235⟩,⟨(R Z3021 u60 60),Z7790,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨Z522,Z4603,Z522,Z522⟩,⟨(R u93 Z1529 93),Z5782,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2394 45),Z7086,(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3298⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5063 u15 15) u79 79),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1819,Z6368,Z1819,Z1819⟩,⟨(R u49 Z2578 49),Z7498,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3589⟩⟩,⟨⟨⟨Z88,Z3849,Z88,Z88⟩,⟨(R u88 Z1184 88),(R (R Z5281 u15 15) u79 79),(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨(R Z2051 u39 39),(R Z6638 u108 108),(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨(R u103 Z2832 103),(R Z7702 u92 92),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R (R (R Z324 u8 8) u15 15) u39 39),(R (R Z4234 u15 15) u79 79),(R (R (R Z324 u8 8) u15 15) u39 39),(R (R (R Z324 u8 8) u15 15) u39 39)⟩,⟨(R Z1410 u92 92),Z5621,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R Z2263 u60 60),(R (R Z6856 u104 104) u108 108),(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨Z3051,(R Z7823 u108 108),Z3051,Z3051⟩⟩,⟨⟨Z565,Z4911,Z565,Z565⟩,⟨(R u93 Z1594 93),Z5978,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R (R (R Z2483 u80 80) u104 104) u108 108),Z7205,(R (R (R Z2483 u80 80) u104 104) u108 108),(R (R (R Z2483 u80 80) u104 104) u108 108)⟩,Z3335⟩,⟨⟨(R Z933 u84 84),Z5143,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1835,Z6416,Z1835,Z1835⟩,⟨(R u113 Z2617 113),Z7526,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3880,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1278,Z5436,Z1278,Z1278⟩,⟨Z2156,Z6734,Z2156,Z2156⟩,⟨Z2871,(R Z7726 u92 92),Z2871,Z2871⟩⟩,⟨⟨(R u65 Z441 65),Z4350,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u29 Z1474 29),Z5676,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2317 109),Z6903,(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u62 (R Z3180 u61 61) 62)⟩,⟨⟨(R u16 Z583 16),Z4962,(R u16 Z583 16),(R u16 Z583 16)⟩,⟨Z1712,Z6028,Z1712,Z1712⟩,⟨(R u113 Z2511 113),Z7307,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3417⟩,⟨⟨(R u20 Z997 20),(R (R Z5215 u15 15) u79 79),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z6500 u92 92),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u113 Z2720 113),(R Z7546 u108 108),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3739,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1117 u24 24),(R (R Z5241 u15 15) u79 79),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1949,Z6550,Z1949,Z1949⟩,⟨(R Z2784 u126 126),(R Z7590 u108 108),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4124 u15 15) u79 79),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1332,Z5516,Z1332,Z1332⟩,⟨Z2196,(R Z6807 u92 92),Z2196,Z2196⟩,⟨(R u124 Z2975 124),Z7763,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z502,Z4518,Z502,Z502⟩,⟨(R u29 Z1501 29),Z5742,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2338 45),(R Z7017 u108 108),(R u45 Z2338 45),(R u45 Z2338 45)⟩,(R u62 Z3267 62)⟩,⟨⟨(R Z720 u80 80),Z5025,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R Z1786 u39 39),(R Z6192 u92 92),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2551 113),(R Z7378 u108 108),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3528⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3811,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1167,(R (R Z5263 u15 15) u79 79),Z1167,Z1167⟩,⟨(R u103 Z2021 103),(R (R Z6604 u104 104) u108 108),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2817,Z7625,Z2817,Z2817⟩⟩,⟨⟨(R u72 Z287 72),(R (R Z4211 u15 15) u79 79),(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z1375,Z5594,Z1375,Z1375⟩,⟨(R Z2239 u108 108),(R Z6840 u104 104),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u124 Z3026 124),(R (R Z7798 u104 104) u108 108),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z541,Z4655,Z541,Z541⟩,⟨(R Z1552 u126 126),Z5803,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z7090,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,(R u124 Z3308 124)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5068 u15 15) u79 79),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1823,(R Z6376 u108 108),Z1823,Z1823⟩,⟨(R u49 Z2588 49),(R (R Z7514 u92 92) u104 104),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3595⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3856,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u88 Z1229 88),(R (R Z5294 u15 15) u79 79),(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨(R Z2056 u8 8),(R Z6652 u108 108),(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨Z2841,(R (R Z7707 u92 92) u104 104),Z2841,Z2841⟩⟩,⟨⟨(R u72 Z332 72),(R (R Z4238 u15 15) u79 79),(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1416,Z5637,Z1416,Z1416⟩,⟨(R u45 Z2297 45),(R Z6864 u108 108),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u124 Z3089 124),(R Z7831 u108 108),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R u16 Z570 16),(R (R Z4923 u15 15) u79 79),(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R Z1628 u24 24),Z5992,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R (R (R Z2487 u80 80) u104 104) u108 108),Z7209,(R (R (R Z2487 u80 80) u104 104) u108 108),(R (R (R Z2487 u80 80) u104 104) u108 108)⟩,Z3352⟩,⟨⟨Z962,Z5160,Z962,Z962⟩,⟨Z1847,(R Z6424 u108 108),Z1847,Z1847⟩,⟨(R u124 Z2659 124),(R Z7531 u104 104),(R u124 Z2659 124),(R u124 Z2659 124)⟩,Z3647⟩⟩,⟨⟨⟨Z139,Z3884,Z139,Z139⟩,⟨(R u93 Z1292 93),Z5449,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2161,Z6750,Z2161,Z2161⟩,⟨(R u88 Z2879 88),(R Z7734 u108 108),(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨Z472,Z4367,Z472,Z472⟩,⟨(R u93 Z1484 93),Z5704,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2321 109),(R Z6948 u92 92),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3211⟩,⟨⟨(R (R Z612 u80 80) u92 92),Z4986,(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨Z1734,Z6065,Z1734,Z1734⟩,⟨(R u113 Z2515 113),(R Z7312 u104 104),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3451⟩,⟨⟨(R u20 Z1004 20),(R (R Z5221 u15 15) u79 79),(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z6512 u92 92),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u62 Z2742 62),(R Z7551 u108 108),(R u62 Z2742 62),(R u62 Z2742 62)⟩,Z3707⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29121 ok29121)
